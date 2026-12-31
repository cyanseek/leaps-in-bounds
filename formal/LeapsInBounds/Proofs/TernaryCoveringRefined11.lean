module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# A radius-one cover of the ternary eleven-cube needs at least 7861 words

We refine the four-face argument of TernaryCoveringFourFace11. For the
section S of each four-face, with g = |S|, the new local inequality is

  11871 g + (sum of the four axis scores) ≥ 42664 + 218 debit(g).

The total debit is nonnegative by the same parallel-triple argument.
A three-dimensional slice has eight extensions. We charge for holes,
deducting eight times the weight of the distinct hits in each extension.
Three changes make the estimate stronger.

* For empty slices we count projections both directly and clamped to
  [3,6]. If any direction reaches six, the clamped sum is at least
  6 + 7 · 3. Otherwise clamping only increases the sum.
* For pairs we use all three possible distances. For triples spanning
  a binary box we use the ball about the corner of missing symbols.
* In addition to deleting rare symbols at a common threshold, we can
  keep just the large classes of one column. The resulting bounds on
  projection sizes settle every profile with at least seven words.

For smaller sections we order the columns by profile, rename their
symbols and use transpositions to discard nonminimal prefixes. Bit masks
count the distinct projections, with each represented by its first row.
All finite checks are by kernel reduction. Summing the inequality gives

  11871 |C| ≥ 2187 · 42664 = 7860 · 11871 + 108.
-/

open Finset

namespace LeapsInBounds.Proofs.TernaryCoveringRefined11

abbrev I := Fin 11
abbrev A := Fin 3
abbrev W := I → A

def Inside (F : Finset I) (S : Finset W) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i, i ∉ F → x i = y i

def slice (S : Finset W) (i : I) (a : A) : Finset W :=
  S.filter fun w => w i = a

@[simp] theorem mem_slice {x : W} {S : Finset W} {i : I} {a : A} :
    x ∈ slice S i a ↔ x ∈ S ∧ x i = a := mem_filter

theorem slice_sum (S : Finset W) (i : I) : ∑ a, (slice S i a).card = S.card := by
  simpa [slice] using sum_card_fiberwise_eq_card_filter S univ (fun w => w i)

def tile (F : Finset I) (x : W) : Finset W :=
  univ.filter fun y => ∀ j, j ∉ F → y j = x j

theorem mem_tile {F : Finset I} {x y : W} :
    y ∈ tile F x ↔ ∀ j, j ∉ F → y j = x j := by
  simp [tile]

theorem tile_card (F : Finset I) (x : W) : (tile F x).card = 3 ^ F.card := by
  let f : (↥F → A) → W := fun v j => if h : j ∈ F then v ⟨j, h⟩ else x j
  have hinj : Function.Injective f := by
    intro v w h
    funext j
    simpa [f, j.property] using congrFun h j.val
  have h : tile F x = univ.image f := by
    ext y
    rw [mem_tile, mem_image]
    constructor
    · intro hy
      refine ⟨fun j => y j.val, mem_univ _, ?_⟩
      funext j
      by_cases hj : j ∈ F
      · simp [f, hj]
      · simp [f, hj, hy j hj]
    · rintro ⟨v, _, rfl⟩ j hj
      simp [f, hj]
  rw [h, card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_coe]
  simp [A]

def sectionCode (C : Finset W) (F : Finset I) (x : W) : Finset W :=
  C.filter fun c => c ∈ tile F x

theorem mem_section {C : Finset W} {F : Finset I} {x c : W} :
    c ∈ sectionCode C F x ↔ c ∈ C ∧ ∀ j, j ∉ F → c j = x j := by
  rw [sectionCode, mem_filter, mem_tile]

theorem section_inside (C : Finset W) (F : Finset I) (x : W) :
    Inside F (sectionCode C F x) := by
  intro c hc d hd j hj
  exact ((mem_section.mp hc).2 j hj).trans ((mem_section.mp hd).2 j hj).symm

theorem section_swap {i : I} {F : Finset I} (hi : i ∈ F)
    (C : Finset W) (x : W) (a : A) :
    sectionCode C F (Function.update x i a) = sectionCode C F x := by
  ext c
  rw [mem_section, mem_section]
  have e : ∀ j, j ∉ F → Function.update x i a j = x j :=
    fun j hj => Function.update_of_ne (fun (h : j = i) => hj (h.symm ▸ hi)) _ _
  constructor <;> rintro ⟨hc, h⟩
  · exact ⟨hc, fun j hj => (h j hj).trans (e j hj)⟩
  · exact ⟨hc, fun j hj => (h j hj).trans (e j hj).symm⟩

theorem section_slice (C : Finset W) (x : W) {J : Finset I} {i : I}
    (hi : i ∉ J) :
    slice (sectionCode C (insert i J) x) i (x i) = sectionCode C J x := by
  ext c
  rw [mem_slice, mem_section, mem_section]
  constructor
  · rintro ⟨⟨hc, h⟩, he⟩
    refine ⟨hc, fun j hj => ?_⟩
    by_cases e : j = i
    · exact e.symm ▸ he
    · exact h j (by simp [e, hj])
  · rintro ⟨hc, h⟩
    exact ⟨⟨hc, fun j hj => h j (fun he => hj (mem_insert_of_mem he))⟩, h i hi⟩

theorem section_sum (C : Finset W) (F : Finset I) :
    ∑ x : W, (sectionCode C F x).card = C.card * 3 ^ F.card := by
  have h (x c : W) : c ∈ tile F x ↔ x ∈ tile F c := by
    rw [mem_tile, mem_tile]
    exact ⟨fun e j hj => (e j hj).symm, fun e j hj => (e j hj).symm⟩
  simp only [sectionCode, card_filter]
  rw [sum_comm]
  have eq (c : W) : ∑ x : W, (if c ∈ tile F x then 1 else 0) = 3 ^ F.card := by
    conv_lhs => arg 2; ext x; simp only [h x c]
    rw [← card_filter, filter_mem_eq_inter, univ_inter, tile_card]
  simp only [eq, sum_const, smul_eq_mul]

/-- The closed radius-one ball using only directions in J. -/
def smallBall (J : Finset I) (u : W) : Finset W :=
  insert u (J.biUnion fun i => (univ.erase (u i)).image (Function.update u i))

theorem ball_bound (J : Finset I) (u : W) :
    (smallBall J u).card ≤ 2 * J.card + 1 := by
  apply (card_insert_le _ _).trans
  have h : (J.biUnion fun i => (univ.erase (u i)).image (Function.update u i)).card
      ≤ ∑ _ ∈ J, 2 := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    apply card_image_le.trans
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp [A]
  simp only [sum_const, smul_eq_mul] at h
  omega

theorem unique_change {y u : W} (hd : hammingDist y u ≤ 1)
    {i : I} (hi : y i ≠ u i) : ∀ j, j ≠ i → y j = u j := by
  intro j hj
  by_contra h
  exact hj (card_le_one_iff.mp hd (mem_filter.mpr ⟨mem_univ j, h⟩)
    (mem_filter.mpr ⟨mem_univ i, hi⟩))

theorem in_ball {J : Finset I} {x y u : W}
    (hy : y ∈ tile J x) (hu : u ∈ tile J x)
    (hd : hammingDist y u ≤ 1) : y ∈ smallBall J u := by
  by_cases he : y = u
  · exact mem_insert.mpr (.inl he)
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext he)
  have hiJ : i ∈ J := by
    by_contra h
    exact hi (((mem_tile.mp hy) i h).trans ((mem_tile.mp hu) i h).symm)
  refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨i, hiJ, mem_image.mpr
    ⟨y i, mem_erase.mpr ⟨hi, mem_univ _⟩, ?_⟩⟩))
  funext j
  by_cases hj : j = i
  · simp [hj]
  · exact (Function.update_of_ne hj _ _).trans (unique_change hd hi j hj).symm

def oldPoints (C : Finset W) (J : Finset I) (x : W) : Finset W :=
  (sectionCode C J x).biUnion (smallBall J)

theorem old_bound (C : Finset W) (J : Finset I) (x : W) :
    (oldPoints C J x).card ≤ (sectionCode C J x).card * (2 * J.card + 1) := by
  unfold oldPoints
  apply card_biUnion_le.trans
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum (s := sectionCode C J x) (fun u _ => ball_bound J u))

/-! A slice pays only for distinct projections hitting the indicated holes.
The caps are the sizes of the corresponding sets of holes. -/

def proj (S : Finset W) (i : I) (a : A) := S.image (fun x => Function.update x i a)

def hit (T : Finset W) (p : W → Prop) [DecidablePred p] (b : ℕ) :=
  min b (T.filter p).card

def lone (P : Finset W) (r : ℕ) (z : W) := ∀ x ∈ P, r ≤ hammingDist z x

def good (P : Finset W) (d : ℕ) := P.card = 2 ∧ ∃ x ∈ P, ∃ y ∈ P, hammingDist x y = d

instance (P : Finset W) (r : ℕ) : DecidablePred (lone P r) :=
  fun z => by unfold lone; infer_instance
instance (P : Finset W) (d : ℕ) : Decidable (good P d) := by unfold good; infer_instance
variable {F J : Finset I} {i j k l : I} {S P T : Finset W} {a : A} {x y u v : W}

theorem axes3 (hf : J.card = 3) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ J = {i,j,k} := by
  obtain ⟨i, s, hi, rfl, hs⟩ := card_eq_succ.mp hf
  obtain ⟨j, t, hj, rfl, ht⟩ := card_eq_succ.mp hs
  obtain ⟨k, rfl⟩ := card_eq_one.mp ht
  simp only [mem_insert, mem_singleton, not_or] at hi hj
  exact ⟨i,j,k,hi.1,hi.2,hj,rfl⟩

theorem dist3 (h : Inside {i,j,k} S) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (hx : x ∈ S) (hy : y ∈ S) :
    hammingDist x y = (if x i = y i then 0 else 1) + (if x j = y j then 0 else 1) +
      (if x k = y k then 0 else 1) := by
  have he : (univ.filter fun m => x m ≠ y m) = ({i,j,k} : Finset I).filter
      (fun m => x m ≠ y m) := by
    ext m
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hm => ⟨by by_contra hn; exact hm (h x hx y hy m hn),hm⟩, And.right⟩
  rw [hammingDist, he, card_filter, sum_insert (by simp [a,b]), sum_pair c]
  simp [ite_not, add_assoc]

theorem tiles_inside (J : Finset I) (x : W) : Inside J (tile J x) :=
  fun _ hu _ hv t ht => (mem_tile.mp hu t ht).trans (mem_tile.mp hv t ht).symm

theorem proj_mem (hx : x ∈ slice S i a) : x ∈ proj S i a := by
  obtain ⟨hxS,rfl⟩ := mem_slice.mp hx
  exact mem_image.mpr ⟨x,hxS,by simp⟩

theorem proj_le (S : Finset W) (i : I) (a : A) : (proj S i a).card ≤ S.card :=
  card_image_le

abbrev Cube := A × A × A

theorem coverOne {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hy : y ∈ tile J x) (outside : ¬ ∃ u ∈ sectionCode C J x, hammingDist y u ≤ 1) :
    ∃ i ∈ univ \ J, y ∈ proj (sectionCode C (insert i J) x) i (x i) := by
  obtain ⟨c, hc, hd⟩ := cov y
  have hne : y ≠ c := by
    intro he
    subst c
    exact outside ⟨y, mem_filter.mpr ⟨hc, hy⟩, hd⟩
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext hne)
  have hm : ∀ j, j ∉ J → j ≠ i → c j = x j :=
    fun j hj hji => (unique_change hd hi j hji).symm.trans (mem_tile.mp hy j hj)
  have hiJ : i ∉ J := by
    intro h
    apply outside
    refine ⟨c, mem_section.mpr ⟨hc, fun j hj => hm j hj ?_⟩, hd⟩
    exact fun e => hj (e.symm ▸ h)
  have hQ : c ∈ sectionCode C (insert i J) x := by
    refine mem_section.mpr ⟨hc, fun j hj => hm j ?_ ?_⟩
    · exact fun he => hj (mem_insert_of_mem he)
    · exact fun he => hj (mem_insert.mpr (.inl he))
  have update_eq : Function.update c i (x i) = y := by
    funext j
    by_cases hj : j = i
    · subst j
      exact (Function.update_self _ _ _).trans (mem_tile.mp hy i hiJ).symm
    · exact (Function.update_of_ne hj _ _).trans (unique_change hd hi j hj).symm
  exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,hiJ⟩,mem_image.mpr ⟨c,hQ,update_eq⟩⟩

def reach (C : Finset W) (J : Finset I) (x : W) (i : I) :=
  proj (sectionCode C (insert i J) x) i (x i)

theorem need {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (p : W → Prop) [DecidablePred p] (b : ℕ)
    (h : b ≤ ((tile J x).filter p).card)
    (hp : ∀ z, p z → ∀ u ∈ sectionCode C J x, 2 ≤ hammingDist z u) :
    b ≤ ∑ i ∈ univ \ J, hit (reach C J x i) p b := by
  let D (i : I) := (reach C J x i).filter p
  by_cases ex : ∃ i ∈ univ \ J, b ≤ (D i).card
  · obtain ⟨i,hi,hb⟩ := ex
    exact le_trans (le_min le_rfl hb) (single_le_sum (f := fun j => hit (reach C J x j) p b)
      (fun _ _ => Nat.zero_le _) hi)
  have sub : (tile J x).filter p ⊆ (univ \ J).biUnion D := by
    intro y hy
    obtain ⟨hy',py⟩ := mem_filter.mp hy
    obtain ⟨i,hi,hi'⟩ := coverOne cov hy' (by
      rintro ⟨u,hu,hd⟩
      have := hp y py u hu
      omega)
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hi',py⟩⟩
  exact h.trans ((card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum
    fun i hi => le_min (le_of_not_ge (fun he => ex ⟨i,hi,he⟩)) le_rfl)))

/-! Count holes of a pair in coordinates with the first point at the origin. -/

def dc (p b : Cube) :=
  (if p.1 = b.1 then 0 else 1) + (if p.2.1 = b.2.1 then 0 else 1) +
    (if p.2.2 = b.2.2 then 0 else 1)

def orig : Cube := (0,0,0)

theorem chart (hj : J.card = 3) (hu : u ∈ tile J x) (hv : v ∈ tile J x) :
    ∃ b : Cube, dc orig b = hammingDist u v ∧
    ∃ f : Cube → W, Function.Injective f ∧ ∀ p, f p ∈ tile J x ∧
      hammingDist (f p) u = dc p orig ∧ hammingDist (f p) v = dc p b := by
  obtain ⟨i,j,k,a,b,c,rfl⟩ := axes3 hj
  have h := tiles_inside {i,j,k} x
  let e (i : I) := Equiv.swap (0:A) (u i)
  let t : Cube := ((e i).symm (v i),(e j).symm (v j),(e k).symm (v k))
  have E (d : I) : e d 0 = u d := by simp [e]
  have R (d : I) (z : A) : z = (e d).symm (v d) ↔ e d z = v d := (e d).eq_symm_apply
  have M (d : I) (z : A) : e d z = u d ↔ z = 0 := by
    rw [← E d,(e d).injective.eq_iff]
  refine ⟨t,?_,?_⟩
  · rw [dist3 h a b c hu hv]
    simp only [dc,t,orig,R,E]
  let f (p : Cube) : W := fun z =>
    if z = i then e i p.1 else if z = j then e j p.2.1 else if z = k then e k p.2.2 else x z
  refine ⟨f,?_,?_⟩
  · intro p q he
    refine Prod.ext ((e i).injective ?_) (Prod.ext ((e j).injective ?_) ((e k).injective ?_))
    · simpa [f] using congrFun he i
    · simpa [f,a.symm] using congrFun he j
    · simpa [f,b.symm,c.symm] using congrFun he k
  intro p
  have hfp : f p ∈ tile {i,j,k} x := by
    apply mem_tile.mpr
    intro z hz
    simp only [mem_insert,mem_singleton,not_or] at hz
    simp [f,hz]
  refine ⟨hfp,?_,?_⟩
  · rw [dist3 h a b c hfp hu]
    simp [f,a.symm,b.symm,c.symm,dc,M,orig]
    rfl
  · rw [dist3 h a b c hfp hv]
    simp [f,a.symm,b.symm,c.symm,dc,R,t]

def opposite (J : Finset I) (x u : W) : Finset W :=
  (tile J x).filter fun y => ∀ j ∈ J, y j ≠ u j

theorem opposite_bound {J : Finset I} (hJ : J.card = 3) (x u : W) :
    8 ≤ (opposite J x u).card := by
  let D (i : I) := (univ : Finset A).erase (u i)
  have hd (i : I) : Fintype.card (↥(D i)) = 2 := by
    rw [Fintype.card_coe]
    dsimp [D]
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp [A]
  let e (i : I) := (Fintype.equivFinOfCardEq (hd i)).symm
  let p (v : ↥J → Fin 2) : W := fun i => if h : i ∈ J then e i (v ⟨i,h⟩) else x i
  have hc : (univ : Finset (↥J → Fin 2)).card = 8 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, hJ, Fintype.card_fin]
    decide
  rw [← hc]
  apply card_le_card_of_injOn p
  · intro v _
    change p v ∈ opposite J x u
    rw [opposite, mem_filter, mem_tile]
    refine ⟨fun i hi => by simp [p, hi], ?_⟩
    intro i hi
    simpa only [p, dite_eq_left hi] using (mem_erase.mp (e i (v ⟨i,hi⟩)).property).1
  · intro v _ w _ he
    funext i
    apply (e i.val).injective
    apply Subtype.ext
    simpa only [p, dite_eq_left i.property] using congrFun he i.val

theorem exists_pair {d : ℕ} (h : good P d) (hpos : 0 < d) : ∃ u v, P = {u,v} ∧ hammingDist u v = d := by
  obtain ⟨hc,u,hu,v,hv,hd⟩ := h
  have hn : u ≠ v := by rintro rfl; simp at hd; omega
  refine ⟨u,v,(eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv)) ?_).symm,hd⟩
  simp [hc,hn]

theorem fixed_directions (hj : J.card = 3) : (univ \ J).card = 8 := by
  rw [card_sdiff_of_subset (subset_univ _), hj, card_univ]
  simp [I]

/-! Choose axes in nondecreasing order of an arbitrary integer key. -/
theorem ordered (hf : F.card = 4) (w : I → ℕ) :
    ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ F = {i,j,k,l} ∧
      w i ≤ w j ∧ w j ≤ w k ∧ w k ≤ w l := by
  obtain ⟨i,hi,mi⟩ := F.exists_min_image w (card_pos.mp (by omega))
  have h3 : (F.erase i).card = 3 := by rw [card_erase_of_mem hi,hf]
  obtain ⟨j,hj,mj⟩ := (F.erase i).exists_min_image w (card_pos.mp (by omega))
  have h2 : ((F.erase i).erase j).card = 2 := by rw [card_erase_of_mem hj,h3]
  obtain ⟨k,hk,mk⟩ := ((F.erase i).erase j).exists_min_image w (card_pos.mp (by omega))
  have h1 : (((F.erase i).erase j).erase k).card = 1 := by rw [card_erase_of_mem hk,h2]
  obtain ⟨l,hl⟩ := card_eq_one.mp h1
  have h : F = {i,j,k,l} := by rw [← hl,insert_erase hk,insert_erase hj,insert_erase hi]
  have hl' : l ∈ ((F.erase i).erase j).erase k := by simp [hl]
  have wk := mk l (mem_erase.mp hl').2
  have wj := mj k (mem_erase.mp hk).2
  have wi := mi j (mem_erase.mp hj).2
  simp only [mem_erase] at hl' hj hk
  exact ⟨i,j,k,l,hj.1.symm,hk.2.1.symm,hl'.2.2.1.symm,hk.1.symm,hl'.2.1.symm,
    hl'.1.symm,h,wi,wj,wk⟩

theorem sum4 (f : I → ℤ) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : i ≠ l)
    (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l) :
    ∑ m ∈ ({i,j,k,l} : Finset I), f m = f i + f j + f k + f l := by
  rw [sum_insert (by simp [h1,h2,h3]),sum_insert (by simp [h4,h5]),sum_pair h6]
  simp [add_assoc]

theorem inside_mono (h : Inside F S) (hp : P ⊆ S) : Inside F P :=
  fun _ hu _ hv => h _ (hp hu) _ (hp hv)

theorem inside_proj (h : Inside {i,j,k,l} S) (a : A) : Inside {j,k,l} (proj S i a) := by
  intro x hx y hy m hm
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  by_cases he : m = i
  · simp [he]
  rw [Function.update_of_ne he,Function.update_of_ne he]
  exact h _ hu _ hv m (by simp only [mem_insert,not_or]; exact ⟨he,by simpa using hm⟩)

theorem same_word (h : Inside {i,j,k} T) (hx : x ∈ T) (hy : y ∈ T)
    (a : x i = y i) (b : x j = y j) (c : x k = y k) : x = y := by
  funext z
  by_cases hz : z ∈ ({i,j,k} : Finset I)
  · simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  exact h _ hx _ hy z hz

def rare (T : Finset W) (i : I) (B : Finset A) := T.filter fun z => z i ∉ B

theorem proj_rare (S : Finset W) (i j : I) (a : A) (B : Finset A) (h : i ≠ j) :
    (rare (proj S i a) j B).card ≤ (rare S j B).card := by
  refine le_trans (card_le_card ?_) (proj_le (rare S j B) i a)
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h1
  rw [Function.update_of_ne h.symm] at h2
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h2⟩,rfl⟩

def box (U V Z : Finset A) : Finset Cube := U ×ˢ V ×ˢ Z
def take3 (i j k : I) (x : W) : Cube := (x i, x j, x k)

theorem box_count (h : Inside {i,j,k} T) (U V Z : Finset A) :
    T.card ≤ U.card * V.card * Z.card + (rare T i U).card + (rare T j V).card +
      (rare T k Z).card ∧
    (U.card * V.card * Z.card + (rare T i U).card + (rare T j V).card +
      (rare T k Z).card ≤ T.card →
      box U V Z ⊆ T.image (take3 i j k) ∧
      ∀ x ∈ T, (x i ∈ U ∧ x j ∈ V) ∨ (x i ∈ U ∧ x k ∈ Z) ∨ (x j ∈ V ∧ x k ∈ Z)) := by
  let A₁ := rare T i U
  let A₂ := rare T j V
  let A₃ := rare T k Z
  let R := (A₁ ∪ A₂) ∪ A₃
  let B := (T \ R).image (take3 i j k)
  have sub : R ⊆ T := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)
  have hb : B ⊆ box U V Z := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    simpa [R,A₁,A₂,A₃,rare,hx,box,take3,not_or,and_assoc] using hn
  have hc : B.card = (T \ R).card := by
    refine card_image_of_injOn (fun x hx y hy he => ?_)
    simp only [take3,Prod.mk.injEq] at he
    exact same_word h (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 he.1 he.2.1 he.2.2
  have ha := card_sdiff_add_card_eq_card sub
  have hsize : (box U V Z).card = U.card * V.card * Z.card := by
    simp [box,mul_assoc]
  have hh := card_le_card hb
  have e₁ := card_union_add_card_inter A₁ A₂
  have e₂ := card_union_add_card_inter (A₁ ∪ A₂) A₃
  change B.card ≤ _ at hh
  change R.card + _ = _ at e₂
  change _ ≤ _ + A₁.card + A₂.card + A₃.card ∧
    (_ + A₁.card + A₂.card + A₃.card ≤ _ → _)
  refine ⟨by omega,fun he => ?_⟩
  have hb' := eq_of_subset_of_card_le hb (by omega)
  have hx : A₁ ∩ A₂ = ∅ := card_eq_zero.mp (by omega)
  have hy : (A₁ ∪ A₂) ∩ A₃ = ∅ := card_eq_zero.mp (by omega)
  constructor
  · rw [← hb']
    exact image_mono _ sdiff_subset
  intro x ht
  have n1 : x ∉ A₁ ∩ A₂ := by simp [hx]
  have n2 : x ∉ (A₁ ∪ A₂) ∩ A₃ := by simp [hy]
  simp only [A₁,A₂,A₃,rare,mem_inter,mem_union,mem_filter,ht,true_and] at n1 n2
  tauto

/-- At capacity every retained triple occurs and every point agrees with
the retained box in at least two positions. So there is no isolated point
unless the projection itself has size one. -/
theorem tight (h : Inside {i,j,k} T) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    {U V Z : Finset A} (hu : U.Nonempty) (hv : V.Nonempty) (hz : Z.Nonempty)
    (he : U.card * V.card * Z.card + (rare T i U).card + (rare T j V).card +
      (rare T k Z).card ≤ T.card)
    (hx : x ∈ T) (hy : y ∈ T) (hxy : 2 ≤ hammingDist y x) :
    ∃ z ∈ T, z ≠ x ∧ hammingDist z x ≤ 1 := by
  by_contra! hn
  obtain ⟨sub,p⟩ := (box_count h U V Z).2 he
  have e (r s t : A) (hr : r ∈ U) (hs : s ∈ V) (ht : t ∈ Z)
      (close : (r = x i ∧ s = x j) ∨ (r = x i ∧ t = x k) ∨ (s = x j ∧ t = x k)) :
      r = x i ∧ s = x j ∧ t = x k := by
    obtain ⟨z,hz',eq⟩ := mem_image.mp (sub (show (r,s,t) ∈ box U V Z by simp [box,hr,hs,ht]))
    simp only [take3,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    by_cases hh : z = x
    · simp [hh]
    have hd := hn z hz' hh
    rw [dist3 h a b c hz' hx] at hd
    split_ifs at hd <;> first | omega | tauto
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hv
  obtain ⟨t,ht⟩ := hz
  have h₁ : x i ∈ U ∧ x j ∈ V ∧ x k ∈ Z := by
    rcases p x hx with ⟨h1,h2⟩|⟨h1,h3⟩|⟨h2,h3⟩
    · exact ⟨h1,h2,(e _ _ _ h1 h2 ht (.inl ⟨rfl,rfl⟩)).2.2 ▸ ht⟩
    · exact ⟨h1,(e _ _ _ h1 hs h3 (.inr (.inl ⟨rfl,rfl⟩))).2.1 ▸ hs,h3⟩
    · exact ⟨(e _ _ _ hr h2 h3 (.inr (.inr ⟨rfl,rfl⟩))).1 ▸ hr,h2,h3⟩
  have u (m : y i ∈ U) := (e _ _ _ m h₁.2.1 h₁.2.2 (.inr (.inr ⟨rfl,rfl⟩))).1
  have v (m : y j ∈ V) := (e _ _ _ h₁.1 m h₁.2.2 (.inr (.inl ⟨rfl,rfl⟩))).2.1
  have z (m : y k ∈ Z) := (e _ _ _ h₁.1 h₁.2.1 m (.inl ⟨rfl,rfl⟩)).2.2
  rw [dist3 h a b c hy hx] at hxy
  rcases p y hy with ⟨h1,h2⟩|⟨h1,h3⟩|⟨h2,h3⟩
  · simp only [u h1,v h2,↓reduceIte] at hxy
    split at hxy <;> omega
  · simp only [u h1,z h3,↓reduceIte] at hxy
    split at hxy <;> omega
  · simp only [v h2,z h3,↓reduceIte] at hxy
    split at hxy <;> omega

def kept (S : Finset W) (i : I) (r : ℕ) := univ.filter fun a => r ≤ (slice S i a).card

def cap (S : Finset W) (j k l : I) (r : ℕ) :=
  let U := kept S j r
  let V := kept S k r
  let Z := kept S l r
  U.card * V.card * Z.card + (rare S j U).card + (rare S k V).card + (rare S l Z).card

def free (S : Finset W) (i : I) (a : A) := (proj S i a).filter (lone (slice S i a) 2)

theorem free_le (S : Finset W) (i : I) (a : A) :
    (free S i a).card + (slice S i a).card ≤ (proj S i a).card := by
  have sub : free S i a ∪ slice S i a ⊆ proj S i a :=
    union_subset (filter_subset _ _) (fun _ h => proj_mem h)
  have d : Disjoint (free S i a) (slice S i a) := by
    apply disjoint_left.mpr
    intro u hu hv
    have h := (mem_filter.mp hu).2 u hv
    simp at h
  rw [← card_union_of_disjoint d]
  exact card_le_card sub

theorem one_cap (h : Inside {i,j,k,l} S) (hi : i ≠ j) (hi' : i ≠ k) (hi'' : i ≠ l)
    (a : A) (r : ℕ) :
    (proj S i a).card ≤ cap S j k l r ∧
    ((kept S j r).Nonempty → (kept S k r).Nonempty → (kept S l r).Nonempty →
     j ≠ k → j ≠ l → k ≠ l → (slice S i a).card = 1 →
      (free S i a).card ≤ cap S j k l r - 2) := by
  let T := proj S i a
  have hT := inside_proj h a
  have h₀ := (box_count hT (kept S j r) (kept S k r) (kept S l r)).1
  have u := proj_rare S i j a (kept S j r) hi
  have v := proj_rare S i k a (kept S k r) hi'
  have w := proj_rare S i l a (kept S l r) hi''
  unfold cap
  dsimp only
  refine ⟨by omega,?_⟩
  intro hu hv hw hj hj' hk hs
  have hf := free_le S i a
  by_contra! bad
  obtain ⟨x,hx⟩ := card_eq_one.mp hs
  have hx' : x ∈ T := proj_mem (show x ∈ slice S i a by simp [hx])
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (free S i a).card by omega)
  obtain ⟨hy',hd⟩ := mem_filter.mp hy
  obtain ⟨z,hz,hn,hz'⟩ := tight hT hj hj' hk hu hv hw (by omega)
    hx' hy' (hd x (by simp [hx]))
  have sub : free S i a ⊆ T \ {x,z} := by
    intro m hm
    obtain ⟨ht,hl⟩ := mem_filter.mp hm
    have hh := hl x (by simp [hx])
    refine mem_sdiff.mpr ⟨ht,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · simp at hh
    · omega
  have ht : ({x,z} : Finset W) ⊆ T := insert_subset hx' (singleton_subset_iff.mpr hz)
  have hc := card_sdiff_add_card_eq_card ht
  have he : ({x,z} : Finset W).card = 2 := by simp [hn.symm]
  have hh := card_le_card sub
  change (free S i a).card ≤ (T \ {x,z}).card at hh
  unfold T at *
  omega

/-! For large sections a profile records the numbers of empty, singleton
and doubleton slices. The remaining symbols occur at least three times. -/
abbrev Row := ℕ × ℕ × ℕ

def key (p : Row) := 16 * p.1 + 4 * p.2.1 + p.2.2
def width (p : Row) := 3 - p.1
def wide (p : Row) := 3 - p.1 - p.2.1
def thick (p : Row) := 3 - p.1 - p.2.1 - p.2.2
def tail2 (p : Row) := p.2.1 + 2 * p.2.2

def room (q r s : Row) :=
  let a := width q * width r * width s
  let b := wide q * wide r * wide s + q.2.1 + r.2.1 + s.2.1
  let c := thick q * thick r * thick s
  if c = 0 then min a b else min (min a b) (c + tail2 q + tail2 r + tail2 s)

def rows : List Row :=
  [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0),(1,0,1),(1,1,0),(2,0,0)]

def choices (g : ℕ) : List Row :=
  if g ≤ 6 then (0,0,3) :: (0,1,2) :: rows else rows

def number (S : Finset W) (i : I) (m : ℕ) :=
  (univ.filter fun a => (slice S i a).card = m).card
def row (S : Finset W) (i : I) : Row := (number S i 0,number S i 1,number S i 2)

theorem agg (S : Finset W) (i : I) (w : ℕ → ℤ) (hw : ∀ m, 3 ≤ m → w m = 0) :
    (∑ a, w (slice S i a).card) =
      number S i 0 * w 0 + number S i 1 * w 1 + number S i 2 * w 2 := by
  unfold number
  rw [← sum_boole,← sum_boole,← sum_boole,sum_mul,sum_mul,sum_mul,← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  generalize (slice S i a).card = m
  by_cases h : 3 ≤ m
  · simp [hw m h,show m ≠ 0 by omega,show m ≠ 1 by omega,show m ≠ 2 by omega]
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl|rfl|rfl <;> simp

theorem sizes (S : Finset W) (i : I) :
    (kept S i 1).card + number S i 0 = 3 ∧
    (kept S i 2).card + number S i 0 + number S i 1 = 3 ∧
    (kept S i 3).card + number S i 0 + number S i 1 + number S i 2 = 3 := by
  have h (r : ℕ) :
      ∑ a, (if (slice S i a).card < r then (1 : ℤ) else 0) = 3 - ((kept S i r).card : ℤ) := by
    have he := card_filter_add_card_filter_not (s := (univ : Finset A))
      (fun a => r ≤ (slice S i a).card)
    simp only [not_le,card_univ,Fintype.card_fin] at he
    rw [sum_boole,kept]
    change _ + _ = 3 at he
    omega
  have h1 := (agg S i (fun m => if m < 1 then 1 else 0) (by intros; split <;> omega)).symm.trans
    (h 1)
  have h2 := (agg S i (fun m => if m < 2 then 1 else 0) (by intros; split <;> omega)).symm.trans
    (h 2)
  have h3 := (agg S i (fun m => if m < 3 then 1 else 0) (by intros; split <;> omega)).symm.trans
    (h 3)
  norm_num at h1 h2 h3
  omega

theorem rare_sizes (S : Finset W) (i : I) :
    (rare S i (kept S i 1)).card = 0 ∧
    (rare S i (kept S i 2)).card = number S i 1 ∧
    (rare S i (kept S i 3)).card = number S i 1 + 2 * number S i 2 := by
  have h (r : ℕ) : (∑ a, if (slice S i a).card < r then ((slice S i a).card : ℤ) else 0) =
      ((rare S i (kept S i r)).card : ℤ) := by
    rw [← sum_filter, ← Nat.cast_sum]
    have he (B : Finset A) : (∑ a ∈ B, (slice S i a).card) =
        (S.filter fun x => x i ∈ B).card := sum_card_fiberwise_eq_card_filter S B (fun x => x i)
    rw [he]
    simp [rare,kept]
  have h1 := (agg S i (fun m => if m < 1 then m else 0) (by intros; split <;> omega)).symm.trans (h 1)
  have h2 := (agg S i (fun m => if m < 2 then m else 0) (by intros; split <;> omega)).symm.trans (h 2)
  have h3 := (agg S i (fun m => if m < 3 then m else 0) (by intros; split <;> omega)).symm.trans (h 3)
  norm_num at h1 h2 h3
  omega

theorem keep_pos (hg : 5 ≤ S.card) (i : I) :
    (kept S i 1).Nonempty ∧ (kept S i 2).Nonempty := by
  have h : (kept S i 2).Nonempty := by
    by_contra! he
    have hh : rare S i (kept S i 2) = S := by simp [rare,he]
    have hx := (rare_sizes S i).2.1
    have := sizes S i
    rw [hh] at hx
    omega
  obtain ⟨a,ha⟩ := h
  exact ⟨⟨a,mem_filter.mpr ⟨mem_univ _,le_trans (by decide : 1 ≤ 2) (mem_filter.mp ha).2⟩⟩,a,ha⟩

theorem possible_row (a b c : ℕ) (h : a+b+c ≤ 2) : (a,b,c) ∈ rows := by
  have hall : ((List.range 3).all fun x => (List.range 3).all fun y =>
      (List.range 3).all fun z => decide (x+y+z ≤ 2 → (x,y,z) ∈ rows)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hall
  exact hall a (by omega) b (by omega) c (by omega) h

theorem row_mem (hg : 5 ≤ S.card) (i : I) : row S i ∈ choices (min S.card 27) := by
  have hp := card_pos.mpr (keep_pos hg i).2
  have h := sizes S i
  by_cases he : (kept S i 3).card = 0
  · have hr := (rare_sizes S i).2.2
    have he' : rare S i (kept S i 3) = S := by simp [rare,card_eq_zero.mp he]
    rw [he'] at hr
    have hc : min S.card 27 ≤ 6 := by omega
    simp only [row,choices,hc,↓reduceIte,List.mem_cons,Prod.mk.injEq]
    omega
  · have hx : row S i ∈ rows := by
      apply possible_row
      omega
    unfold choices
    split
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    exact hx

theorem dims (S : Finset W) (i : I) :
    (kept S i 1).card = width (row S i) ∧ (kept S i 2).card = wide (row S i) ∧
    (kept S i 3).card = thick (row S i) := by
  have := sizes S i
  simp only [width,wide,thick,row]
  omega

theorem room_eq (S : Finset W) (j k l : I) :
    room (row S j) (row S k) (row S l) =
    min (cap S j k l 1) (if (kept S j 3).card * (kept S k 3).card * (kept S l 3).card = 0 then
      cap S j k l 2 else min (cap S j k l 2) (cap S j k l 3)) := by
  simp only [room,cap, (rare_sizes S j).1, (rare_sizes S k).1, (rare_sizes S l).1,
    (rare_sizes S j).2.1, (rare_sizes S k).2.1, (rare_sizes S l).2.1,
    (rare_sizes S j).2.2, (rare_sizes S k).2.2, (rare_sizes S l).2.2,
    (dims S j).1,(dims S k).1,(dims S l).1,(dims S j).2.1,(dims S k).2.1,(dims S l).2.1,
    (dims S j).2.2,(dims S k).2.2,(dims S l).2.2,Nat.add_zero]
  split
  · rfl
  · rw [min_assoc]
    rfl

theorem room_le (p q r : Row) : room p q r ≤ 27 := by
  have h : width p * width q * width r ≤ 3 * 3 * 3 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.sub_le _ _)
  unfold room
  dsimp only
  split <;> omega

theorem projection_bounds (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card)
    (ab : i ≠ j) (ac : i ≠ k) (ad : i ≠ l) (bc : j ≠ k) (bd : j ≠ l) (cd : k ≠ l) (a : A) :
    (proj S i a).card ≤ min (min S.card 27) (room (row S j) (row S k) (row S l)) ∧
    ((slice S i a).card = 1 → (free S i a).card ≤
      min (min S.card 27 - 1) (room (row S j) (row S k) (row S l) - 2)) := by
  have h₁ := one_cap h ab ac ad a 1
  have h₂ := one_cap h ab ac ad a 2
  have h₃ := one_cap h ab ac ad a 3
  have h0 := proj_le S i a
  have h4 := room_le (row S j) (row S k) (row S l)
  rw [room_eq] at h4 ⊢
  have hp : (proj S i a).card ≤ min (cap S j k l 1)
      (if (kept S j 3).card * (kept S k 3).card * (kept S l 3).card = 0 then cap S j k l 2
       else min (cap S j k l 2) (cap S j k l 3)) := by split <;> omega
  refine ⟨le_min (le_min h0 (hp.trans h4)) hp, fun hs => ?_⟩
  have lim := hp.trans h4
  have a₁ := h₁.2 (keep_pos hg j).1 (keep_pos hg k).1 (keep_pos hg l).1 bc bd cd hs
  have a₂ := h₂.2 (keep_pos hg j).2 (keep_pos hg k).2 (keep_pos hg l).2 bc bd cd hs
  have hf := free_le S i a
  split
  · omega
  · rename_i hh
    simp only [Nat.mul_eq_zero,not_or] at hh
    have a₃ := h₃.2 (card_pos.mp (Nat.pos_of_ne_zero hh.1.1))
      (card_pos.mp (Nat.pos_of_ne_zero hh.1.2)) (card_pos.mp (Nat.pos_of_ne_zero hh.2)) bc bd cd hs
    omega

def swapSymbol (i : I) : W × A ≃ W × A where
  toFun t := (Function.update t.1 i t.2, t.1 i)
  invFun t := (Function.update t.1 i t.2, t.1 i)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨x, a⟩; simp

def debit (g : ℕ) : ℤ :=
  if g ≤ 3 then 27 * (g : ℤ) - 103 else 42 * (g : ℤ) - 154

theorem seven_axes {F : Finset I} (hf : F.card = 4) : (univ \ F).card = 7 := by
  rw [card_sdiff_of_subset (subset_univ _), hf, card_univ]
  simp [I]

theorem free_demand {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hf : F.card = 4) (x : W) :
    81 ≤ 9 * (sectionCode C F x).card +
      ∑ i ∈ univ \ F, (free (sectionCode C (insert i F) x) i (x i)).card := by
  let P := sectionCode C F x
  have ht : 81 - 9 * P.card ≤ ((tile F x).filter (lone P 2)).card := by
    have sub : tile F x ⊆ oldPoints C F x ∪ (tile F x).filter (lone P 2) := by
      intro y hy
      by_cases hl : lone P 2 y
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hy,hl⟩))
      unfold lone at hl
      push Not at hl
      obtain ⟨z,hz,hd⟩ := hl
      exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨z,hz,in_ball hy (mem_filter.mp hz).2
        (by omega)⟩))
    have hh := (card_le_card sub).trans (card_union_le _ _)
    rw [tile_card,hf] at hh
    have ho := old_bound C F x
    rw [hf] at ho
    unfold P at *
    omega
  have h := need (C := C) cov _ _ ht (fun _ h => h)
  apply Nat.sub_le_iff_le_add'.mp
  apply h.trans
  apply sum_le_sum
  intro i hi
  rw [free,section_slice C x (mem_sdiff.mp hi).2]
  exact min_le_right _ _

theorem demand {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {F : Finset I} (hf : F.card = 4) (x : W) :
    81 ≤ 2 * (sectionCode C F x).card +
      ∑ i ∈ univ \ F, (sectionCode C (insert i F) x).card := by
  have hb := free_demand cov hf x
  have hh : (∑ i ∈ univ \ F, ((free (sectionCode C (insert i F) x) i (x i)).card +
      (sectionCode C F x).card)) ≤ ∑ i ∈ univ \ F, (sectionCode C (insert i F) x).card := by
    apply sum_le_sum
    intro i hi
    conv_lhs => rhs; rw [← section_slice C x (mem_sdiff.mp hi).2]
    exact (free_le _ _ _).trans (proj_le _ _ _)
  rw [sum_add_distrib,sum_const,seven_axes hf,smul_eq_mul] at hh
  omega

def bill (g z : ℕ) : ℤ :=
  if g ≤ 3 then 140 + 21 * (g : ℤ) - 21 * z else 42 * (g : ℤ) - 154

/-- Here z is the size of the whole five-face. -/
theorem three_bills (a b c z : ℕ) (h : a + b + c = z) :
    0 ≤ bill a z + bill b z + bill c z := by
  unfold bill
  split_ifs <;> omega

def layerBill (S : Finset W) (i : I) (a : A) : ℤ :=
  bill (slice S i a).card S.card

theorem combined_bill (S : Finset W) (i : I) : 0 ≤ ∑ a, layerBill S i a := by
  have h := slice_sum S i
  have e : (univ : Finset A) = {0, 1, 2} := by decide
  rw [e, sum_insert (by decide), sum_pair (by decide), ← add_assoc] at h ⊢
  exact three_bills _ _ _ _ h

theorem bill_total (C : Finset W) (x : W) {F : Finset I} (hf : F.card = 4)
    (cov : CoveringCode.IsCovering 1 C) :
    (∑ i ∈ univ \ F, layerBill (sectionCode C (insert i F) x) i (x i))
      ≤ 7 * debit (sectionCode C F x).card := by
  have h : (∑ i ∈ univ \ F, layerBill (sectionCode C (insert i F) x) i (x i)) =
      ∑ i ∈ univ \ F, bill (sectionCode C F x).card (sectionCode C (insert i F) x).card :=
    sum_congr rfl fun _ hi => by rw [layerBill, section_slice C x (mem_sdiff.mp hi).2]
  rw [h]
  have ht := demand cov hf x
  by_cases hsmall : (sectionCode C F x).card ≤ 3
  · simp only [debit, bill, hsmall, ↓reduceIte]
    rw [sum_sub_distrib, sum_const, seven_axes hf, nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum]
    omega
  simp only [debit, bill, hsmall, ↓reduceIte]
  rw [sum_const, seven_axes hf, nsmul_eq_mul]
  omega

theorem bill_nonneg (C : Finset W) {F : Finset I} {i : I} (hi : i ∈ F) :
    0 ≤ ∑ x : W, layerBill (sectionCode C F x) i (x i) := by
  have e := (swapSymbol i).sum_comp
    (fun t : W × A => layerBill (sectionCode C F t.1) i t.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [swapSymbol, Equiv.coe_fn_mk, section_swap hi, sum_const, card_univ,
    nsmul_eq_mul] at e
  rw [← mul_sum] at e
  have hb := sum_nonneg (s := (univ : Finset W))
    (fun x _ => combined_bill (sectionCode C F x) i)
  change (3 : ℤ) * _ = _ at e
  omega

theorem debit_nonneg {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    {F : Finset I} (hf : F.card = 4) :
    0 ≤ ∑ x : W, debit (sectionCode C F x).card := by
  have h := sum_le_sum (s := (univ : Finset W)) (fun x _ => bill_total C x hf cov)
  rw [sum_comm, ← mul_sum] at h
  have hn := sum_nonneg (s := univ \ F)
    (fun i _ => bill_nonneg C (F := insert i F) (mem_insert_self _ _))
  omega

/-! We split the price of an empty slice between the actual number of
projections and that number clamped to [3,6]. Either total is at least 27.
For a triple spanning a binary box the seven points at distance at most one
from the opposite corner are holes. Only a projection leaving that box can
pay for one of them. -/

def clamp (v : ℕ) := max 3 (min 6 v)

def emptyCost (v : ℕ) := 592 * v + 120 * clamp v

def symbols (P : Finset W) (j : I) := P.image fun z => z j
def active (P : Finset W) := univ.filter fun j => 2 ≤ (symbols P j).card
def binary (P : Finset W) := ∀ j, (symbols P j).card ≤ 2
instance (P : Finset W) : Decidable (binary P) := by unfold binary; infer_instance
def triple (P : Finset W) := P.card = 3 ∧ (active P).card = 3 ∧ binary P
instance (P : Finset W) : Decidable (triple P) := by unfold triple; infer_instance

def escape (T : Finset W) := if binary T then 0 else min 7 (T.card - 3)
def distant (P : Finset W) (z : W) := lone P 2 z ∧ ∃ x ∈ P, 3 ≤ hammingDist z x
instance (P : Finset W) : DecidablePred (distant P) := fun z => by unfold distant; infer_instance

def layer (P T : Finset W) : ℤ :=
  if P.card = 0 then 2403 - (emptyCost T.card : ℤ)
  else if P.card = 1 then 1084 - 424 * (hit T (lone P 2) 20 : ℤ) - 24 * hit T (lone P 3) 8
  else if good P 1 then 48 - 24 * (hit T (lone P 2) 16 : ℤ)
  else if good P 2 then 105 - 56 * (hit T (lone P 2) 15 : ℤ)
  else if good P 3 then 14 - 16 * (hit T (distant P) 7 : ℤ)
  else if triple P then 35 - 40 * (escape T : ℤ) else 0

def charge (S : Finset W) (i : I) (a : A) := layer (slice S i a) (proj S i a)
def score (S : Finset W) (i : I) := ∑ a, charge S i a
theorem score_eq (S : Finset W) (i : I) :
    score S i = ∑ a, charge S i a := rfl

theorem clamp_sum {D : Finset I} (hd : D.card = 8) (v : I → ℕ) (hv : 27 ≤ ∑ i ∈ D, v i) :
    27 ≤ ∑ i ∈ D, clamp (v i) := by
  by_cases e : ∃ i ∈ D, 6 ≤ v i
  · obtain ⟨i,hi,hle⟩ := e
    rw [← add_sum_erase _ _ hi]
    have hh : (∑ _j ∈ D.erase i, 3 : ℕ) ≤ ∑ j ∈ D.erase i, clamp (v j) :=
      sum_le_sum fun _ _ => le_max_left _ _
    rw [sum_const,card_erase_of_mem hi,hd,smul_eq_mul] at hh
    unfold clamp
    unfold clamp at hh
    omega
  push Not at e
  exact hv.trans (sum_le_sum fun i hi => by have := e i hi; unfold clamp; omega)

theorem active_subset (h : Inside J P) : active P ⊆ J := by
  intro j hj
  by_contra hn
  have hu : (symbols P j).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact h _ hx _ hy j hn
  exact (by decide : ¬ 2 ≤ 1) ((mem_filter.mp hj).2.trans hu)

theorem symbol_mono (h : P ⊆ T) (j : I) : symbols P j ⊆ symbols T j := image_mono _ h

theorem price_triple {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hj : J.card = 3) (hp : triple (sectionCode C J x)) :
    7 ≤ ∑ i ∈ univ \ J, escape (reach C J x i) := by
  let P := sectionCode C J x
  have ha : active P = J :=
    eq_of_subset_of_card_le (active_subset (section_inside C J x)) (le_of_eq (hj.trans hp.2.1.symm))
  have hex (j : I) : ∃ a : A, a ∉ symbols P j := by
    obtain ⟨a,_,h⟩ := exists_mem_notMem_of_card_lt_card
      (show (symbols P j).card < (univ : Finset A).card by
        rw [card_univ,Fintype.card_fin]; exact lt_of_le_of_lt (hp.2.2 j) (by decide))
    exact ⟨a,h⟩
  choose b hb using hex
  let u : W := fun j => if j ∈ J then b j else x j
  have hu : u ∈ tile J x := mem_tile.mpr fun j hn => by simp [u,hn]
  have far (T : Finset W) (ht : P ⊆ T) (hbin : binary T) (z : W) (hz : z ∈ T) :
      3 ≤ hammingDist z u := by
    apply hj.ge.trans
    apply card_le_card
    intro j hj'
    have hh : 2 ≤ (symbols P j).card := (mem_filter.mp (show j ∈ active P by rwa [ha])).2
    have eq := eq_of_subset_of_card_le (symbol_mono ht j) ((hbin j).trans hh)
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [u,ite_eq_left hj']
    intro e
    apply hb j
    rw [eq,← e]
    exact mem_image.mpr ⟨z,hz,rfl⟩
  let near := fun z : W => hammingDist z u ≤ 1
  have h7 : 7 ≤ ((tile J x).filter near).card := by
    obtain ⟨_,_,f,hinj,hf⟩ := chart hj hu hu
    have hc : 7 ≤ (univ.filter fun p : Cube => dc p orig ≤ 1).card := by decide +kernel
    apply hc.trans (card_le_card_of_injOn f _ hinj.injOn)
    intro p h
    exact mem_filter.mpr ⟨(hf p).1, (hf p).2.1.trans_le (mem_filter.mp h).2⟩
  have hh := need cov near 7 h7 (fun z hz y hy => by
    have hz' : hammingDist z u ≤ 1 := hz
    have := far P (Subset.refl _) hp.2.2 y hy
    have ht := hammingDist_triangle y z u
    rw [hammingDist_comm y z] at ht
    omega)
  apply hh.trans
  apply sum_le_sum
  intro i hi
  let T := reach C J x i
  have sub : P ⊆ T := by
    intro z hz
    apply proj_mem
    rw [section_slice C x (mem_sdiff.mp hi).2]
    exact hz
  change hit T near 7 ≤ escape T
  unfold escape hit
  split
  · rename_i hb'
    have h0 : T.filter near = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have := far T sub hb' _ (mem_filter.mp hz).1
      have : hammingDist z u ≤ 1 := (mem_filter.mp hz).2
      omega
    simp [h0]
  · apply min_le_min le_rfl
    have hsub : T.filter near ⊆ T \ P := by
      intro z hz
      refine mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun h => ?_⟩
      have := far P (Subset.refl _) hp.2.2 z h
      have : hammingDist z u ≤ 1 := (mem_filter.mp hz).2
      omega
    have hc := card_sdiff_add_card_eq_card sub
    have he : P.card = 3 := hp.1
    exact (card_le_card hsub).trans (by omega)

def wanted (P : Finset W) (d : ℕ) (z : W) := lone P 2 z ∧
    (d = 3 → ∃ x ∈ P, 3 ≤ hammingDist z x)
instance (P : Finset W) (d : ℕ) : DecidablePred (wanted P d) :=
  fun z => by unfold wanted; infer_instance

def countPair (d : ℕ) := if d = 1 then 16 else if d = 2 then 15 else 7

theorem pairCount {C : Finset W} {d : ℕ} (hj : J.card = 3)
    (hp : good (sectionCode C J x) d) (hd : 0 < d) :
    countPair d ≤ ((tile J x).filter (wanted (sectionCode C J x) d)).card := by
  obtain ⟨u,v,huv,rfl⟩ := exists_pair hp hd
  have hu : u ∈ tile J x := (mem_filter.mp (show u ∈ sectionCode C J x by simp [huv])).2
  have hv : v ∈ tile J x := (mem_filter.mp (show v ∈ sectionCode C J x by simp [huv])).2
  obtain ⟨b,hb,f,inj,h⟩ := chart hj hu hv
  have H : ∀ q : Cube, 0 < dc orig q → countPair (dc orig q) ≤
      (univ.filter fun p : Cube => 2 ≤ dc p orig ∧ 2 ≤ dc p q ∧
        (dc orig q = 3 → 3 ≤ dc p orig ∨ 3 ≤ dc p q)).card := by decide +kernel
  have hc := H b (by rwa [hb])
  rw [hb] at hc
  refine hc.trans (card_le_card_of_injOn f ?_ inj.injOn)
  intro p h'
  refine mem_filter.mpr ⟨(h p).1,?_⟩
  have hp' := (mem_filter.mp h').2
  simp [wanted,lone,huv,(h p).2.1,(h p).2.2]
  exact ⟨⟨hp'.1,hp'.2.1⟩,hp'.2.2⟩

theorem charge_sum {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hj : J.card = 3) (x : W) :
    (∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i)) ≤ 0 := by
  have e : (∑ i ∈ univ \ J, charge (sectionCode C (insert i J) x) i (x i)) =
      ∑ i ∈ univ \ J, layer (sectionCode C J x) (reach C J x i) :=
    sum_congr rfl fun _ hi => by rw [charge, section_slice C x (mem_sdiff.mp hi).2]; rfl
  rw [e]
  by_cases he : (sectionCode C J x).card = 0
  · have h : 27 ≤ ∑ i ∈ univ \ J, (reach C J x i).card := by
      have hh := need (J := J) (x := x) cov (fun _ => True) 27
        (by simp [tile_card,hj]) (by simp [card_eq_zero.mp he])
      exact hh.trans (sum_le_sum fun _ _ => (min_le_right _ _).trans (card_le_card (filter_subset _ _)))
    have hh := clamp_sum (fixed_directions hj) _ h
    simp only [layer,he,emptyCost,↓reduceIte]
    rw [sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,← Nat.cast_sum,
        sum_add_distrib,← mul_sum,← mul_sum]
    omega
  by_cases hs : (sectionCode C J x).card = 1
  · obtain ⟨u,hu⟩ := card_eq_one.mp hs
    have h : 20 ≤ ((tile J x).filter (lone (sectionCode C J x) 2)).card := by
      have sub : tile J x ⊆ oldPoints C J x ∪ (tile J x).filter (lone (sectionCode C J x) 2) := by
        intro y hy
        by_cases hl : lone (sectionCode C J x) 2 y
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hy,hl⟩))
        unfold lone at hl
        push Not at hl
        obtain ⟨z,hz,hd⟩ := hl
        exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨z,hz,in_ball hy (mem_filter.mp hz).2
          (by omega)⟩))
      have ht := (card_le_card sub).trans (card_union_le _ _)
      rw [tile_card,hj] at ht
      have ho := old_bound C J x
      rw [hj,hs] at ho
      omega
    have hh : 8 ≤ ((tile J x).filter (lone (sectionCode C J x) 3)).card := by
      apply (opposite_bound hj x u).trans
      apply card_le_card
      intro y hy
      obtain ⟨hm,ht⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hm,?_⟩
      rw [hu]
      intro z hz
      rw [mem_singleton.mp hz]
      apply hj.ge.trans
      exact card_le_card fun j hj' => mem_filter.mpr ⟨mem_univ _,ht j hj'⟩
    have h₁ := need cov _ _ h (fun _ hp => hp)
    have h₂ := need cov _ _ hh (fun _ hp z hz => le_trans (by decide : 2 ≤ 3) (hp z hz))
    simp only [layer,hs,Nat.one_ne_zero,↓reduceIte]
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,
      ← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum]
    omega
  by_cases hp1 : good (sectionCode C J x) 1
  · have hc : 16 ≤ ((tile J x).filter (lone (sectionCode C J x) 2)).card := by
      simpa only [show countPair 1 = 16 by decide,show wanted (sectionCode C J x) 1 =
          lone (sectionCode C J x) 2 by funext z; simp [wanted]] using
        pairCount hj hp1 (by decide)
    have hh := need cov _ _ hc (fun _ h => h)
    simp only [layer,he,hs,hp1,↓reduceIte]
    rw [sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,← mul_sum,← Nat.cast_sum]
    omega
  by_cases hp2 : good (sectionCode C J x) 2
  · have hc : 15 ≤ ((tile J x).filter (lone (sectionCode C J x) 2)).card := by
      simpa only [show countPair 2 = 15 by decide,show wanted (sectionCode C J x) 2 =
          lone (sectionCode C J x) 2 by funext z; simp [wanted]] using
        pairCount hj hp2 (by decide)
    have hh := need cov _ _ hc (fun _ h => h)
    simp only [layer,he,hs,hp1,hp2,↓reduceIte]
    rw [sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,← mul_sum,← Nat.cast_sum]
    omega
  by_cases hp3 : good (sectionCode C J x) 3
  · have hc : 7 ≤ ((tile J x).filter (distant (sectionCode C J x))).card := by
      simpa only [show countPair 3 = 7 by decide,show wanted (sectionCode C J x) 3 =
          distant (sectionCode C J x) by funext z; simp [wanted,distant]] using
        pairCount hj hp3 (by decide)
    have hh := need cov _ _ hc (fun _ h => h.1)
    simp only [layer,he,hs,hp1,hp2,hp3,↓reduceIte]
    rw [sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,← mul_sum,← Nat.cast_sum]
    omega
  by_cases ht : triple (sectionCode C J x)
  · have hh := price_triple cov hj ht
    simp only [layer,he,hs,hp1,hp2,hp3,ht,↓reduceIte]
    rw [sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,← mul_sum,← Nat.cast_sum]
    omega
  simp [layer,he,hs,hp1,hp2,hp3,ht]

/-- Swapping a root symbol with the slice label leaves the four-face
unchanged. Consequently every root-indexed summand occurs three times. -/
theorem score_sum (C : Finset W) {F : Finset I} {i : I} (hi : i ∈ F) :
    ∑ x : W, score (sectionCode C F x) i =
      3 * ∑ x : W, charge (sectionCode C F x) i (x i) := by
  have e := (swapSymbol i).sum_comp
    (fun t : W × A => charge (sectionCode C F t.1) i t.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [swapSymbol, Equiv.coe_fn_mk, section_swap hi, sum_const, card_univ,
    nsmul_eq_mul, ← score_eq] at e
  rw [mul_sum]
  simpa [A] using e.symm

def directions (d : ℕ) : Finset (Finset I) := powersetCard d univ

theorem mem_directions {d : ℕ} {F : Finset I} :
    F ∈ directions d ↔ F.card = d := by
  simp [directions]

set_option maxRecDepth 4096 in
/-- Count incidences by either a four-face with one free direction marked,
or a three-face with one fixed direction marked. -/
theorem reindex (f : Finset I → I → ℤ) :
    (∑ F ∈ directions 4, ∑ i ∈ F, f F i) =
      ∑ J ∈ directions 3, ∑ i ∈ univ \ J, f (insert i J) i := by
  rw [sum_sigma' (σ := fun _ => I), sum_sigma' (σ := fun _ => I)]
  refine sum_bij' (fun t _ => ⟨t.1.erase t.2, t.2⟩)
    (fun t _ => ⟨insert t.2 t.1, t.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨F, i⟩ ht
    obtain ⟨hF, hi⟩ := mem_sigma.mp ht
    refine mem_sigma.mpr ⟨mem_directions.mpr ?_, mem_sdiff.mpr ⟨mem_univ _, notMem_erase _ _⟩⟩
    simp [card_erase_of_mem hi, mem_directions.mp hF]
  · rintro ⟨J, i⟩ ht
    obtain ⟨hJ, hi⟩ := mem_sigma.mp ht
    refine mem_sigma.mpr ⟨mem_directions.mpr ?_, mem_insert_self _ _⟩
    simp [card_insert_of_notMem (mem_sdiff.mp hi).2, mem_directions.mp hJ]
  · rintro ⟨F, i⟩ ht
    simp only [insert_erase (mem_sigma.mp ht).2]
  · rintro ⟨J, i⟩ ht
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp ht).2).2]
  · rintro ⟨F, i⟩ ht
    simp only [insert_erase (mem_sigma.mp ht).2]

theorem scores_nonpos {C : Finset W} (cov : CoveringCode.IsCovering 1 C) :
    (∑ F ∈ directions 4, ∑ x : W, ∑ i ∈ F, score (sectionCode C F x) i) ≤ 0 := by
  have h : (∑ F ∈ directions 4, ∑ x : W, ∑ i ∈ F, score (sectionCode C F x) i) =
      ∑ F ∈ directions 4, ∑ i ∈ F, ∑ x : W, score (sectionCode C F x) i := by
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [h, reindex]
  apply sum_nonpos
  intro J hJ
  have hs : (∑ i ∈ univ \ J, ∑ x : W, score (sectionCode C (insert i J) x) i) =
      3 * ∑ i ∈ univ \ J, ∑ x : W, charge (sectionCode C (insert i J) x) i (x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => score_sum C (mem_insert_self _ _)
  rw [hs, sum_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (by decide) (sum_nonpos fun x _ => charge_sum cov (mem_directions.mp hJ) x)

/-! Keep one axis only on its large symbol classes, with no restriction
on the other two. This extra cut matters, for instance, for three
binary columns of type (0,2,5), whose joint image has size at most six. -/

def cut (p q r : Row) := thick p * width q * width r + tail2 p
def ceiling3 (g : ℕ) (q r s : Row) :=
  min (min g (room q r s)) (min (cut q r s) (min (cut r q s) (cut s q r)))

def narrow (q r s : ℕ) := q ≤ 2 ∧ r ≤ 2 ∧ s ≤ 2
instance (q r s : ℕ) : Decidable (narrow q r s) := by unfold narrow; infer_instance

def exposed (q r s : ℕ) := 2 ≤ q ∧ 2 ≤ r ∧ 2 ≤ s ∧ ¬ narrow q r s
instance (q r s : ℕ) : Decidable (exposed q r s) := by unfold exposed; infer_instance

def pairCost (t : ℕ) :=
  max (24 * min t 16 - 48) (max (56 * min t 15 - 105) (16 * min t 7 - 14))

def tripCost (v q r s : ℕ) :=
  if exposed q r s then 40 * min 7 (v-3) - 35 else 0

def baseCost (p : Row) := p.1 * 2403 + p.2.1 * 1084
def cost (g : ℕ) (p q r s : Row) :=
  let v := ceiling3 g q r s
  let h := min 20 (min (g-1) (room q r s-2))
  p.1 * emptyCost v + p.2.1 * (424 * h + 24 * min h 8) +
    p.2.2 * pairCost (v-2) + thick p * tripCost v (width q) (width r) (width s)

def largeTest (g : ℕ) (p q r s : Row) : Bool :=
  decide (42664 + 9156*g +
    cost g p q r s + cost g q p r s + cost g r p q s + cost g s p q r ≤
    11871*g + 33572 + baseCost p + baseCost q + baseCost r + baseCost s)

def sweep (L : List Row) (G : List ℕ) : Bool :=
  L.all fun p => L.all fun q => decide (key p > key q) ||
    L.all fun r => decide (key q > key r) ||
      L.all fun s => decide (key r > key s) || G.all (fun g => largeTest g p q r s)

def testGroups : List (List ℕ) :=
  [[7,8,9],[10,11,12],[13,14,15],[16,17,18],[19,20,21],[22,23,24],[25,26,27]]

set_option maxHeartbeats 5000000 in
theorem sweep0 : sweep (choices 7) [7,8,9] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep1 : sweep (choices 10) [10,11,12] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep2 : sweep (choices 13) [13,14,15] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep3 : sweep (choices 16) [16,17,18] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep4 : sweep (choices 19) [19,20,21] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep5 : sweep (choices 22) [22,23,24] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep6 : sweep (choices 25) [25,26,27] = true := by decide +kernel

theorem largeTable : (testGroups.all fun t => sweep (choices (t.headD 0)) t) = true := by
  simp only [testGroups,List.all_cons,List.headD_cons,sweep0,sweep1,sweep2,sweep3,sweep4,sweep5,sweep6,List.all_nil,Bool.and_self]

theorem large_ok (g : ℕ) (p q r s : Row) (h : 7 ≤ g) (hh : g ≤ 27)
    (hp : p ∈ choices g) (hq : q ∈ choices g) (hr : r ∈ choices g) (hs : s ∈ choices g)
    (u : key p ≤ key q) (v : key q ≤ key r) (w : key r ≤ key s) :
    largeTest g p q r s = true := by
  have hmem : ((List.range 28).all fun x => decide (7 ≤ x →
      ∃ t ∈ testGroups, x ∈ t ∧ choices (t.headD 0) = choices x)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hmem
  obtain ⟨t,ht,hg,hc⟩ := hmem g (by omega) h
  have h₀ := List.all_eq_true.mp largeTable t ht
  rw [hc] at h₀
  simp only [sweep,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h₀
  exact (((h₀ p hp q hq).resolve_left (not_lt.mpr u) r hr).resolve_left (not_lt.mpr v)
    s hs).resolve_left (not_lt.mpr w) g hg

theorem keep_sym (S : Finset W) (j : I) : symbols S j = kept S j 1 := by
  ext a
  simp only [symbols,mem_image,kept,mem_filter,mem_univ,true_and]
  rw [show (1 ≤ (slice S j a).card) ↔ 0 < (slice S j a).card by rfl,card_pos]
  simp [Finset.Nonempty]

theorem symbol_count (S : Finset W) (a : A) (ab : i ≠ j) :
    (symbols (proj S i a) j).card = width (row S j) := by
  have he : symbols (proj S i a) j = symbols S j := by
    simp [symbols,proj,image_image,Function.comp_def,Function.update_of_ne ab.symm]
  rw [he,keep_sym,(dims S j).1]

theorem binary_of (h : Inside {i,j,k,l} S) (a : A)
    (ab : i ≠ j) (ac : i ≠ k) (ad : i ≠ l)
    (h₂ : narrow (width (row S j)) (width (row S k)) (width (row S l))) :
    binary (proj S i a) := by
  intro t
  have := active_subset (inside_proj h a)
  by_contra! bad
  have hm : t ∈ active (proj S i a) := mem_filter.mpr ⟨mem_univ _,bad.le⟩
  have ht := this hm
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · rw [symbol_count S a ab] at bad; exact bad.not_ge h₂.1
  · rw [symbol_count S a ac] at bad; exact bad.not_ge h₂.2.1
  · rw [symbol_count S a ad] at bad; exact bad.not_ge h₂.2.2

theorem full_span (h : Inside {i,j,k,l} S)
    (ab : i ≠ j) (ac : i ≠ k) (ad : i ≠ l) (bc : j ≠ k) (bd : j ≠ l) (cd : k ≠ l)
    (ht : triple (slice S i a)) :
    2 ≤ width (row S j) ∧ 2 ≤ width (row S k) ∧ 2 ≤ width (row S l) := by
  have sub : slice S i a ⊆ proj S i a := fun _ h => proj_mem h
  have hc : ({j,k,l} : Finset I).card = 3 := by simp [bc,bd,cd]
  have ha := eq_of_subset_of_card_le (active_subset (inside_mono (inside_proj h a) sub))
    (le_of_eq (hc.trans ht.2.1.symm))
  have bound (t : I) (hm : t ∈ ({j,k,l} : Finset I)) (he : i ≠ t) : 2 ≤ width (row S t) := by
    rw [← ha] at hm
    rw [← symbol_count S a he]
    exact (mem_filter.mp hm).2.trans (card_le_card (symbol_mono sub _))
  exact ⟨bound j (by simp) ab,bound k (by simp) ac,bound l (by simp) ad⟩

theorem cut_le (h : Inside {i,j,k,l} S)
    (ab : i ≠ j) (ac : i ≠ k) (ad : i ≠ l) (a : A) :
    (proj S i a).card ≤ cut (row S j) (row S k) (row S l) := by
  have h₀ := (box_count (inside_proj h a) (kept S j 3) (kept S k 1) (kept S l 1)).1
  have u := (proj_rare S i j a (kept S j 3) ab).trans_eq (rare_sizes S j).2.2
  have v := (proj_rare S i k a (kept S k 1) ac).trans_eq (rare_sizes S k).1
  have w := (proj_rare S i l a (kept S l 1) ad).trans_eq (rare_sizes S l).1
  rw [(dims S j).2.2,(dims S k).1,(dims S l).1] at h₀
  unfold cut tail2
  change _ ≤ _ + (number S j 1 + 2 * number S j 2)
  omega

theorem extra_bounds (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card)
    (ab : i ≠ j) (ac : i ≠ k) (ad : i ≠ l) (bc : j ≠ k) (bd : j ≠ l) (cd : k ≠ l) (a : A) :
    (proj S i a).card ≤ ceiling3 (min S.card 27) (row S j) (row S k) (row S l) := by
  refine le_min (projection_bounds h hg ab ac ad bc bd cd a).1
    (le_min (cut_le h ab ac ad a) (le_min ?_ ?_))
  · exact cut_le (show Inside {i,k,j,l} S by rw [insert_comm k];exact h) ac ab ad a
  · exact cut_le (show Inside {i,l,j,k} S by
      rw [insert_comm l,show ({l,k} : Finset I) = {k,l} by exact pair_comm _ _]
      exact h) ad ab ac a

def localFloor (v h w m : ℕ) : ℤ :=
  if m = 0 then 2403 - (emptyCost v : ℤ)
  else if m = 1 then 1084 - (424 * (h : ℤ) + 24 * min h 8)
  else if m = 2 then -(pairCost (v-2) : ℤ)
  else -(w : ℤ)

theorem empty_mono {u v : ℕ} (h : u ≤ v) : emptyCost u ≤ emptyCost v := by
  unfold emptyCost clamp
  omega

theorem trip_le (h : Inside {i,j,k,l} S)
    (ab : i ≠ j) (ac : i ≠ k) (ad : i ≠ l) (bc : j ≠ k) (bd : j ≠ l) (cd : k ≠ l)
    (ht : triple (slice S i a)) (v : ℕ) (hv : (proj S i a).card ≤ v) :
    40 * escape (proj S i a) ≤
      tripCost v (width (row S j)) (width (row S k)) (width (row S l)) + 35 := by
  obtain ⟨u,w,z⟩ := full_span h ab ac ad bc bd cd ht
  unfold escape
  split
  · omega
  · rename_i hn
    have ne := mt (binary_of h a ab ac ad) hn
    rw [tripCost,ite_eq_left (show exposed _ _ _ from ⟨u,w,z,ne⟩)]
    omega

theorem lower_layer (S : Finset W) (i : I) (a : A) (v h w : ℕ)
    (ht : (proj S i a).card ≤ v)
    (hf : (slice S i a).card = 1 → min 20 (free S i a).card ≤ h)
    (hw : triple (slice S i a) → 40 * escape (proj S i a) ≤ w + 35) :
    localFloor v h w (slice S i a).card ≤ charge S i a := by
  have bound (p : W → Prop) [DecidablePred p] (h : ∀ z, p z → lone (slice S i a) 2 z)
      (b : ℕ) : hit (proj S i a) p b ≤ min b (free S i a).card :=
    min_le_min le_rfl (card_le_card (fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1,h z (mem_filter.mp hz).2⟩))
  have hc := free_le S i a
  unfold localFloor charge layer
  by_cases he : (slice S i a).card = 0
  · simp only [he, ↓reduceIte]
    have := empty_mono ht
    omega
  by_cases hs : (slice S i a).card = 1
  · simp only [ite_eq_right he, ite_eq_left hs]
    have h1 := bound _ (fun _ h => h) 20
    have h2 := bound (lone (slice S i a) 3) (fun _ h _ hm =>
      Nat.le_trans (by decide : 2 ≤ 3) (h _ hm)) 8
    have := hf hs
    omega
  simp only [ite_eq_right he,ite_eq_right hs]
  by_cases hp : good (slice S i a) 1
  · rw [ite_eq_left hp.1,ite_eq_left hp]
    have := hp.1
    have hh := bound _ (fun _ h => h) 16
    have hu : 24 * min (v-2) 16 - 48 ≤ pairCost (v-2) := le_max_left _ _
    omega
  rw [ite_eq_right hp]
  by_cases hq : good (slice S i a) 2
  · rw [ite_eq_left hq.1,ite_eq_left hq]
    have := hq.1
    have hh := bound _ (fun _ h => h) 15
    have hu : 56 * min (v-2) 15 - 105 ≤ pairCost (v-2) :=
      (le_max_left _ _).trans (le_max_right _ _)
    omega
  rw [ite_eq_right hq]
  by_cases hr : good (slice S i a) 3
  · rw [ite_eq_left hr.1,ite_eq_left hr]
    have := hr.1
    have hh := bound (distant (slice S i a)) (fun _ h => h.1) 7
    have hu : 16 * min (v-2) 7 - 14 ≤ pairCost (v-2) :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega
  rw [ite_eq_right hr]
  split
  · split
    · rename_i h₃
      have := h₃.1
      omega
    omega
  · split
    · rename_i h₃
      have := hw h₃
      omega
    omega

theorem cost_eq (S : Finset W) (i : I) (g : ℕ) (q r s : Row) :
    (baseCost (row S i) : ℤ) - cost g (row S i) q r s =
      ∑ a, localFloor (ceiling3 g q r s) (min 20 (min (g-1) (room q r s-2)))
        (tripCost (ceiling3 g q r s) (width q) (width r) (width s)) (slice S i a).card := by
  let v := ceiling3 g q r s
  let h := min 20 (min (g-1) (room q r s-2))
  let w := tripCost v (width q) (width r) (width s)
  have ha := agg S i (fun m => localFloor v h w m + w) (by
    intro m hm
    simp [localFloor,show m ≠ 0 by omega,show m ≠ 1 by omega,show m ≠ 2 by omega])
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
  have h3 : ((thick (row S i) : ℕ) : ℤ) =
      3 - number S i 0 - number S i 1 - number S i 2 := by
    rw [← (dims S i).2.2]
    have := sizes S i
    omega
  rw [show (∑ a, localFloor v h w (slice S i a).card) = _ from eq_sub_of_add_eq ha]
  unfold baseCost cost
  simp only [localFloor, ↓reduceIte,Nat.one_ne_zero, OfNat.ofNat_ne_zero,
    show (2 : ℕ) ≠ 1 by decide]
  push_cast
  rw [h3]
  simp only [v,h,w,row]
  push_cast
  ring

theorem axis_floor (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card)
    (ab : i ≠ j) (ac : i ≠ k) (ad : i ≠ l) (bc : j ≠ k) (bd : j ≠ l) (cd : k ≠ l) :
    (baseCost (row S i) : ℤ) - cost (min S.card 27) (row S i) (row S j) (row S k) (row S l)
      ≤ score S i := by
  rw [cost_eq]
  apply sum_le_sum
  intro a _
  have ht := extra_bounds h hg ab ac ad bc bd cd a
  apply lower_layer _ _ _ _ _ _ ht
  · exact fun hs => min_le_min le_rfl ((projection_bounds h hg ab ac ad bc bd cd a).2 hs)
  · exact fun hp => trip_le h ab ac ad bc bd cd hp _ ht

theorem from_large (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card)
    (a : i ≠ j) (b : i ≠ k) (c : i ≠ l) (d : j ≠ k) (e : j ≠ l) (f : k ≠ l)
    (ht : largeTest (min S.card 27) (row S i) (row S j) (row S k) (row S l) = true) :
    42664 + 218 * debit S.card ≤ 11871 * (S.card : ℤ) + ∑ m ∈ ({i,j,k,l} : Finset I), score S m := by
  have hi := axis_floor h hg a b c d e f
  have hj := axis_floor (show Inside {j,i,k,l} S by rw [insert_comm]; exact h) hg a.symm d e b c f
  have hk := axis_floor (show Inside {k,i,j,l} S by
    rw [insert_comm k,insert_comm k]; exact h) hg b.symm d.symm f a c e
  have hl := axis_floor (show Inside {l,i,j,k} S by
    rw [insert_comm l,insert_comm l,show ({l,k} : Finset I) = {k,l} by exact pair_comm _ _]
    exact h) hg c.symm e.symm f.symm a b d
  rw [largeTest,decide_eq_true_eq] at ht
  rw [sum4 (score S) a b c d e f,debit,ite_eq_right (by omega)]
  omega

theorem large_bound (hf : F.card = 4) (h : Inside F S) (hg : 7 ≤ S.card) :
    42664 + 218 * debit S.card ≤ 11871 * (S.card : ℤ) + ∑ i ∈ F, score S i := by
  obtain ⟨i,j,k,l,a,b,c,d,e,f,rfl,u,v,w⟩ := ordered hf (fun i => key (row S i))
  apply from_large h (by omega) a b c d e f
  exact large_ok _ _ _ _ _ (by omega) (min_le_right _ _) (row_mem (by omega) i)
    (row_mem (by omega) j) (row_mem (by omega) k) (row_mem (by omega) l) u v w

def enumeration (S : Finset W) (v : ℕ → W) := Set.InjOn v ↑(range S.card) ∧
  (range S.card).image v = S

theorem listing (S : Finset W) : ∃ v, enumeration S v := by
  let e := (equivFinOfCardEq (s := S) rfl).symm
  let v (i : ℕ) := if h : i < S.card then (e ⟨i,h⟩).val else (fun _ : I => (0 : A))
  refine ⟨v,?_,?_⟩
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    simp only [v,hi',hj',↓reduceDIte] at he
    exact congrArg Fin.val (e.injective (Subtype.ext he))
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      simp only [v,mem_range.mp hi,↓reduceDIte]
      exact Subtype.property _
    intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    refine mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,?_⟩
    simp [v,i.isLt,hi]

variable {v₀ : ℕ → W}

theorem reads (hv : enumeration S v₀) (n : ℕ) (hn : n < S.card) : v₀ n ∈ S := by
  have hh := mem_image_of_mem v₀ (mem_range.mpr hn)
  rw [hv.2] at hh
  exact hh

abbrev E := ℕ × ℕ × ℕ
def digit (c r : ℕ) := (c / 3^r) % 3

def flags : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | g+1, p => flags g p + if p g then 2^g else 0

def cnt (m : ℕ) := (38688605477795291639177638255174619524745213742638081737860757693208305674782301095493395244431646846014899907793992 >>> (3 * (m % 128))) % 8
def block (g c a : ℕ) := (List.range g).filter fun x => digit c x == a
def eqm (g c x : ℕ) := flags g fun y => digit c x == digit c y
def fullBits (g : ℕ) := 2^g - 1

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | g+1,f => pack g f + 3^g * f g

def ren : List Cube := [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
def colour (t : Cube) (a : A) : A :=
  if a = 0 then t.1 else if a = 1 then t.2.1 else t.2.2

def flip (t : Cube) (a : ℕ) : ℕ :=
  if a = 0 then t.1.val else if a = 1 then t.2.1.val else t.2.2.val

def trans (g p x y : ℕ) (t : Cube) := pack g fun r =>
  flip t (digit p (if r = x then y else if r = y then x else r))
def lower (g p : ℕ) := decide (trans g p 0 0 (0,2,1) < p)

def swaps (g : ℕ) : List (ℕ × ℕ) :=
  (List.range g).flatMap fun y => (List.range y).map fun x => (x,y)

def move (g p z : ℕ) (t : Cube) :=
  let w := (swaps g)[z]?.getD (0,0)
  trans g p w.1 w.2 t

def better (g p z : ℕ) := ren.any fun t => decide (move g p z t < p)
def fixed (g p z : ℕ) := ren.any fun t => decide (move g p z t = p)
def makeE (g p : ℕ) : E :=
  (p,flags (swaps g).length (better g p),flags (swaps g).length (fixed g p))

def pop (g p m : ℕ) := (if (block g p 0).length = m then 1 else 0) +
  (if (block g p 1).length = m then 1 else 0) + (if (block g p 2).length = m then 1 else 0)
def kind (g p : ℕ) : Row := (pop g p 0,pop g p 1,pop g p 2)

theorem flag_bound (g : ℕ) (p : ℕ → Bool) : flags g p < 2^g := by
  induction g with
  | zero => simp [flags]
  | succ g ih => rw [flags,pow_succ]; split <;> omega

theorem flag_spec (g : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (flags g p).testBit i = true ↔ i < g ∧ p i = true := by
  induction g with
  | zero => simp [flags]
  | succ g ih =>
    have e : flags (g+1) p = 2^g * (if p g then 1 else 0) + flags g p := by
      rw [flags]
      split <;> simp [add_comm]
    rw [e,Nat.testBit_two_pow_mul_add _ (flag_bound g p)]
    rcases lt_trichotomy i g with hi|rfl|hi
    · rw [ite_eq_left hi,ih]
      simp [hi,show i < g+1 by omega]
    · cases h : p i <;> simp
    · rw [ite_eq_right (by omega),Nat.testBit_lt_two_pow (by
        have := Nat.pow_le_pow_right (by decide : 2 > 0) (show 1 ≤ i - g by omega)
        split <;> omega)]
      simp [show ¬ i < g+1 by omega]

theorem cnt_spec (u : ℕ) : cnt u = ((range 7).filter fun i => u.testBit i).card := by
  have hh : ((List.range 128).all fun m => decide
      (cnt m = ((range 7).filter fun i => m.testBit i).card)) = true := by decide +kernel
  have hc := List.all_eq_true.mp hh (u % 128) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [decide_eq_true_eq,show cnt (u % 128) = cnt u by simp [cnt]] at hc
  rw [hc]
  apply congrArg Finset.card
  apply filter_congr
  intro i hi
  change (u % 2^7).testBit i = true ↔ _
  rw [Nat.testBit_mod_two_pow,decide_eq_true (mem_range.mp hi),Bool.true_and]

theorem cnt_le (u : ℕ) : cnt u ≤ 7 := by
  rw [cnt_spec]
  exact le_trans (card_filter_le _ _) (card_range _).le

theorem pack_bound {f : ℕ → ℕ} {g : ℕ} (h : ∀ x < g, f x < 3) : pack g f < 3^g := by
  induction g with
  | zero => simp [pack]
  | succ g ih =>
    have h1 := ih (fun x hx => h x (by omega))
    have h2 := Nat.mul_le_mul_left (3^g) (show f g ≤ 2 from Nat.le_of_lt_succ (h g (by omega)))
    rw [pack,pow_succ]
    omega

theorem digit_pack {f : ℕ → ℕ} {g : ℕ} (h : ∀ x < g, f x < 3)
    {i : ℕ} (hi : i < g) : digit (pack g f) i = f i := by
  unfold digit
  induction g with
  | zero => omega
  | succ g ih =>
    have h1 (x) (hx : x < g) := h x (by omega)
    rw [pack]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (pack_bound h1),
        zero_add,Nat.mod_eq_of_lt (h i hi)]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ g by omega)
      have eq : 3 ^ g * f g = 3^i * (3 * (3^k * f g)) := by
        conv_lhs => lhs; rw [hk,pow_add,pow_succ]
        ring
      rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]
      exact ih h1 hl

theorem colours (t : Cube) (h : t ∈ ren) : Function.Injective (colour t) := by
  have H : ∀ t ∈ ren, ∀ a b : A, colour t a = colour t b → a = b := by decide +kernel
  exact fun a b => H t h a b

noncomputable def tint (t : Cube) (h : t ∈ ren) :=
  Equiv.ofBijective (colour t) (Finite.injective_iff_bijective.mp (colours t h))

theorem tint_val (t : Cube) (ht : t ∈ ren) (a : A) :
    (tint t ht a).val = flip t a.val := by
  change (colour t a).val = _
  fin_cases a <;> rfl

def code (g : ℕ) (v : ℕ → W) (i : I) (e : A ≃ A) := pack g fun x => (e (v x i)).val

theorem read_code (g : ℕ) (v : ℕ → W) (i : I) (e : A ≃ A) {x : ℕ} (hx : x < g) :
    digit (code g v i e) x = (e (v x i)).val := digit_pack (fun _ _ => Fin.isLt _) hx

theorem pack_congr {g : ℕ} {f h : ℕ → ℕ} (he : ∀ x < g, f x = h x) :
    pack g f = pack g h := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [pack,pack,he g (by omega),ih (fun x hx => he x (by omega))]

theorem first_bound (g : ℕ) (v : ℕ → W) (i : I) (e : A ≃ A)
    (he : ∀ f, code g v i e ≤ code g v i f) : code g v i e < 3^(g-1) := by
  cases g with
  | zero => simp [code,pack]
  | succ g =>
    let f := Equiv.swap (v g i) (0:A)
    apply lt_of_le_of_lt (he f)
    unfold code
    rw [pack,show (f (v g i)).val = 0 by simp [f],Nat.mul_zero,Nat.add_zero]
    exact pack_bound (fun _ _ => Fin.isLt _)

theorem swap_mem {g x y r : ℕ} (hx : x < g) (hy : y < g) (hr : r < g) :
    Equiv.swap x y r < g := by
  by_cases h : r = x
  · simpa [h] using hy
  by_cases h' : r = y
  · simpa [h'] using hx
  rwa [Equiv.swap_apply_of_ne_of_ne h h']

theorem trans_eq {g x y : ℕ} (hx : x < g) (hy : y < g) (v : ℕ → W) (i : I) (e : A ≃ A)
    (t : Cube) (ht : t ∈ ren) :
    trans g (code g v i e) x y t = code g (v ∘ Equiv.swap x y) i (e.trans (tint t ht)) := by
  unfold trans code
  apply pack_congr
  intro r hr
  have hr' : (if r = x then y else if r = y then x else r) = Equiv.swap x y r := by
    by_cases he : r = x
    · simp [he]
    by_cases he' : r = y
    · simp [he']
    simp [he,he',Equiv.swap_apply_of_ne_of_ne he he']
  rw [hr',digit_pack (fun _ _ => Fin.isLt _) (swap_mem hx hy hr)]
  exact (tint_val t ht _).symm

theorem change_rows (hv : enumeration S v₀) {x y : ℕ} (hx : x < S.card) (hy : y < S.card) :
    enumeration S (v₀ ∘ Equiv.swap x y) := by
  let σ := Equiv.swap x y
  have hm (r : ℕ) (hr : r ∈ range S.card) : σ r ∈ range S.card :=
    mem_range.mpr (swap_mem hx hy (mem_range.mp hr))
  refine ⟨fun a ha b hb h => σ.injective (hv.1 (hm _ ha) (hm _ hb) h),?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    exact reads hv _ (mem_range.mp (hm _ hr))
  intro hz
  have hz' : z ∈ (range S.card).image v₀ := by rw [hv.2]; exact hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz'
  exact mem_image.mpr ⟨σ r,hm _ hr,by simp [σ]⟩

theorem block_card (hv : enumeration S v₀) (i : I) (e : A ≃ A) (b : A) :
    let L := block S.card (code S.card v₀ i e) b.val
    (slice S i (e.symm b)).card = L.length ∧ slice S i (e.symm b) = L.toFinset.image v₀ ∧
    ∀ r ∈ L, r < S.card := by
  let L := block S.card (code S.card v₀ i e) b.val
  have sub (r : ℕ) (hr : r ∈ L) : r < S.card :=
    List.mem_range.mp (List.mem_filter.mp hr).1
  have hs : slice S i (e.symm b) = L.toFinset.image v₀ := by
    ext x
    rw [mem_slice,show x ∈ S ↔ x ∈ (range S.card).image v₀ by rw [hv.2]]
    simp only [mem_image,mem_range,List.mem_toFinset,L,block,List.mem_filter,
      List.mem_range,beq_iff_eq]
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,h⟩
      exact ⟨r,⟨hr,by rw [read_code _ _ _ _ hr,h,e.apply_symm_apply]⟩,rfl⟩
    · rintro ⟨r,⟨hr,hd⟩,rfl⟩
      rw [read_code _ _ _ _ hr] at hd
      exact ⟨⟨r,hr,rfl⟩,e.eq_symm_apply.mpr (Fin.ext hd)⟩
  refine ⟨?_,hs,sub⟩
  rw [hs,card_image_of_injOn]
  · exact List.toFinset_card_of_nodup (List.nodup_range.filter _)
  exact hv.1.mono (fun r hr => mem_range.mpr (sub r (List.mem_toFinset.mp hr)))

theorem code_kind (hv : enumeration S v₀) (i : I) (e : A ≃ A) :
    kind S.card (code S.card v₀ i e) = row S i := by
  have h (m : ℕ) : pop S.card (code S.card v₀ i e) m = number S i m := by
    rw [number,card_filter,← e.symm.sum_comp (fun a => if (slice S i a).card = m then 1 else 0),
        show (univ : Finset A) = {0,1,2} by decide,sum_insert (by decide),sum_pair (by decide),
        ← add_assoc,(block_card hv i e 0).1,(block_card hv i e 1).1,(block_card hv i e 2).1]
    rfl
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

def pool : ℕ → Row → List E
  | 0, (3,0,0) => [(0,0,0)]
  | 1, (2,1,0) => [(0,0,0)]
  | 2, (2,0,1) => [(0,0,1)]
  | 2, (1,2,0) => [(1,0,1)]
  | 3, (2,0,0) => [(0,0,7)]
  | 3, (1,1,1) => [(1,0,4),(3,1,2),(4,6,1)]
  | 3, (0,3,0) => [(5,0,7)]
  | 4, (2,0,0) => [(0,0,63)]
  | 4, (1,1,0) => [(1,0,52),(3,1,42),(9,6,25),(13,56,7)]
  | 4, (1,0,2) => [(4,0,33),(10,12,18),(12,51,12)]
  | 4, (0,2,1) => [(5,0,33),(11,4,18),(14,48,12),(15,3,12),(16,41,18),(17,30,33)]
  | 5, (2,0,0) => [(0,0,1023)]
  | 5, (1,1,0) => [(1,0,948),(3,1,874),(9,6,729),(27,56,455),(40,960,63)]
  | 5, (1,0,1) => [(4,0,801),(10,4,658),(12,3,588),(13,0,519),(28,112,396),(30,169,338),(31,224,281),(36,798,225),(37,852,170),(39,907,116)]
  | 5, (0,2,0) => [(5,0,801),(11,4,658),(15,3,588),(29,48,396),(33,41,338),(41,896,116),(43,833,170),(45,30,225),(49,710,281),(53,504,519)]
  | 5, (0,1,2) => [(14,0,516),(16,1,514),(17,6,513),(32,160,272),(34,97,264),(35,56,257),(38,788,160),(42,779,96),(44,960,33),(46,86,136),(47,124,130),(48,655,80),(50,972,18),(51,443,68),(52,1011,12)]
  | 6, (2,0,0) => [(0,0,32767)]
  | 6, (1,1,0) => [(1,0,31668),(3,1,30570),(9,6,28377),(27,56,24007),(81,960,15423),(121,31744,1023)]
  | 6, (1,0,1) => [(4,0,29473),(10,4,27282),(12,3,26188),(28,48,22924),(30,41,21842),(36,30,19681),(40,0,16447),(82,1920,14452),(84,2881,13482),(90,4806,11545),(94,7680,8647),(108,25080,7687),(112,27936,4825),(118,29844,2922),(120,30795,1972)]
  | 6, (0,2,0) => [(5,0,29473),(11,4,27282),(15,3,26188),(29,48,22924),(33,41,21842),(45,30,19681),(83,896,14452),(87,833,13482),(99,710,11545),(122,30720,1972),(124,29697,2922),(130,27654,4825),(135,504,7687),(148,23608,8647),(161,16320,16447)]
  | 6, (1,0,0) => [(13,0,25095),(31,32,20761),(37,20,18602),(39,11,17524),(85,3840,12513),(91,5764,10578),(93,6723,9612),(109,26032,6732),(111,26985,5778),(117,28894,3873)]
  | 6, (0,1,1) => [(14,0,25092),(16,1,25090),(17,6,25089),(32,32,20752),(34,33,20744),(35,56,20737),(38,20,18592),(41,0,16436),(42,11,17504),(43,1,16426),(46,22,18568),(47,60,18562),(48,15,17488),(49,6,16409),(51,59,17476),(53,56,16391),(86,2816,12448),(88,1793,12384),(89,960,12321),(92,4740,10512),(95,6656,8580),(96,4675,9480),(97,5633,8514),(100,1670,10320),(101,964,10258),(102,2631,9352),(103,3590,8385),(105,963,9228),(107,960,8199),(110,25008,6660),(113,26912,4752),(114,24937,5634),(115,25889,4680),(119,28820,2848),(123,28747,1824),(125,31744,801),(126,24798,3585),(127,25750,2632),(129,26703,1680),(131,31748,658),(133,31747,588),(134,31744,519),(136,1464,6212),(137,2032,6156),(138,2425,5250),(139,3384,4289),(141,3049,5138),(143,4064,4121),(144,20734,3329),(145,21692,2370),(147,22651,1412),(149,31856,396),(151,31913,338),(152,31968,281),(153,13278,3105),(155,14292,2090),(157,32542,225),(158,32596,170),(159,15307,1076),(160,32651,116)]
  | 6, (0,0,3) => [(44,0,16417),(50,12,16402),(52,51,16396),(98,4608,8449),(104,2628,8322),(106,1923,8260),(116,24864,4609),(128,25748,2562),(132,30795,1540),(140,3440,4232),(142,4009,4176),(146,21748,2312),(150,30955,1296),(154,14238,2144),(156,31583,1184)]
  | _,_ => []

def valid (g p : ℕ) : Bool :=
  lower g p || (pool g (kind g p)).contains (makeE g p)

set_option maxHeartbeats 6000000 in
theorem allValid : ((List.range 7).all fun g =>
    (List.range (3^(g-1))).all (valid g)) = true := by decide +kernel

theorem valid_all (g p : ℕ) (hg : g ≤ 6) (hp : p < 3^(g-1)) : valid g p = true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp allValid _ (List.mem_range.mpr (by omega : g < 7))) _
    (List.mem_range.mpr hp)

def feasible (S : Finset W) (i j k l : I) (p q r s : ℕ) :=
  ∃ v, enumeration S v ∧ ∃ a b c d : A ≃ A,
    code S.card v i a = p ∧ code S.card v j b = q ∧
    code S.card v k c = r ∧ code S.card v l d = s

def Least (P : ℕ → ℕ → ℕ → ℕ → Prop) (p q r s : ℕ) :=
  ∀ a b c d, P a b c d →
    p ≤ a ∧ (a = p → q ≤ b) ∧ (a = p → b = q → r ≤ c) ∧ (a = p → b = q → c = r → s ≤ d)

theorem first4 (P : ℕ → ℕ → ℕ → ℕ → Prop) (h : ∃ a b c d, P a b c d) :
    ∃ p q r s, P p q r s ∧ Least P p q r s := by
  classical
  have h₁ := Nat.find_spec h
  have h₂ := Nat.find_spec h₁
  have h₃ := Nat.find_spec h₂
  refine ⟨_,_,_,_,Nat.find_spec h₃,?_⟩
  intro a b c d hd
  refine ⟨Nat.find_min' h ⟨b,c,d,hd⟩,?_,?_,?_⟩
  · rintro rfl
    exact Nat.find_min' h₁ ⟨c,d,hd⟩
  · intro e f
    rw [e,f] at hd
    exact Nat.find_min' h₂ ⟨d,hd⟩
  · intro e f g
    rw [e,f,g] at hd
    exact Nat.find_min' h₃ hd

theorem in_pool (hg : S.card ≤ 6) (hv : enumeration S v₀) (i : I) (a : A ≃ A)
    (hm : ∀ e, code S.card v₀ i a ≤ code S.card v₀ i e) :
    makeE S.card (code S.card v₀ i a) ∈ pool S.card (row S i) := by
  have h := valid_all _ _ hg (first_bound _ _ _ _ hm)
  rw [valid,Bool.or_eq_true,code_kind hv] at h
  rcases h with h|h
  · rw [lower,decide_eq_true_eq] at h
    cases hg' : S.card with
    | zero => rw [hg'] at h; simp [trans,pack,code] at h
    | succ g =>
      have h0 : 0 < S.card := by omega
      rw [trans_eq h0 h0 v₀ i a _ (by decide),Equiv.swap_self] at h
      exact False.elim (not_lt_of_ge (hm _) h)
  · exact List.contains_iff_mem.mp h

theorem swapped {p q r s z : ℕ} (h : feasible S i j k l p q r s)
    (hz : z < (swaps S.card).length)
    {t u v w : Cube} (ht : t ∈ ren) (hu : u ∈ ren) (hv : v ∈ ren) (hw : w ∈ ren) :
    feasible S i j k l (move S.card p z t) (move S.card q z u) (move S.card r z v)
      (move S.card s z w) := by
  obtain ⟨f,hf,a,b,c,d,rfl,rfl,rfl,rfl⟩ := h
  have hmem := List.getElem_mem hz
  generalize he : (swaps S.card)[z] = xy at hmem
  obtain ⟨x,y⟩ := xy
  simp only [swaps,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq] at hmem
  obtain ⟨_,hy,_,hx,rfl,rfl⟩ := hmem
  have h' := lt_trans hx hy
  refine ⟨_,change_rows hf h' hy,a.trans (tint t ht),b.trans (tint u hu),
    c.trans (tint v hv),d.trans (tint w hw),?_⟩
  simp only [move,List.getElem?_eq_getElem hz,he,Option.getD_some]
  exact ⟨(trans_eq h' hy _ _ _ _ ht).symm,(trans_eq h' hy _ _ _ _ hu).symm,
    (trans_eq h' hy _ _ _ _ hv).symm,(trans_eq h' hy _ _ _ _ hw).symm⟩

theorem nodrop {p q r s : ℕ} (h : feasible S i j k l p q r s)
    (hl : Least (feasible S i j k l) p q r s) :
    (makeE S.card p).2.1 = 0 ∧
    (makeE S.card q).2.1 &&& (makeE S.card p).2.2 = 0 ∧
    (makeE S.card r).2.1 &&& (makeE S.card p).2.2 &&& (makeE S.card q).2.2 = 0 ∧
    (makeE S.card s).2.1 &&& (makeE S.card p).2.2 &&& (makeE S.card q).2.2 &&&
      (makeE S.card r).2.2 = 0 := by
  have hn : (0,1,2) ∈ ren := by decide
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    by_contra ne
    obtain ⟨z,hz⟩ := Nat.exists_testBit_of_ne_zero ne
    simp only [Nat.testBit_and,Bool.and_eq_true,makeE,flag_spec,better,fixed,
      List.any_eq_true,decide_eq_true_eq] at hz
  · obtain ⟨hz,t,ht,lt⟩ := hz
    exact (not_lt_of_ge (hl _ _ _ _ (swapped h hz ht hn hn hn)).1) lt
  · obtain ⟨⟨hz,u,hu,lt⟩,_,t,ht,e⟩ := hz
    exact (not_lt_of_ge ((hl _ _ _ _ (swapped h hz ht hu hn hn)).2.1 e)) lt
  · obtain ⟨⟨⟨hz,v,hv,lt⟩,_,t,ht,e⟩,_,u,hu,f⟩ := hz
    exact (not_lt_of_ge ((hl _ _ _ _ (swapped h hz ht hu hv hn)).2.2.1 e f)) lt
  · obtain ⟨⟨⟨⟨hz,w,hw,lt⟩,_,t,ht,e⟩,_,u,hu,f⟩,_,v,hv,g⟩ := hz
    exact (not_lt_of_ge ((hl _ _ _ _ (swapped h hz ht hu hv hw)).2.2.2 e f g)) lt

def same (g q r s x : ℕ) := eqm g q x &&& eqm g r x &&& eqm g s x
def reps (g q r s : ℕ) := flags g fun x => same g q r s x &&& (2^x-1) == 0
def three (g q r s x : ℕ) := fullBits g ^^^ (eqm g q x ||| eqm g r x ||| eqm g s x)
def two (g q r s x : ℕ) :=
  let a := eqm g q x
  let b := eqm g r x
  let c := eqm g s x
  (a ||| b ||| c) ^^^ ((a &&& b) ||| (a &&& c) ||| (b &&& c))

def holesBits (g q r s x y : ℕ) :=
  (two g q r s x ||| three g q r s x) &&& (two g q r s y ||| three g q r s y)

def farBits (g q r s x y : ℕ) :=
  holesBits g q r s x y &&& (three g q r s x ||| three g q r s y)

def varies (p x y z : ℕ) := digit p x ≠ digit p y ∨ digit p x ≠ digit p z
instance (p x y z : ℕ) : Decidable (varies p x y z) := by unfold varies; infer_instance

def bonus (g q r s x y z : ℕ) :=
  let b := width (kind g q)
  let c := width (kind g r)
  let d := width (kind g s)
  if narrow b c d ∧ varies q x y z ∧ varies r x y z ∧ varies s x y z then 10035
  else 10000 - tripCost g b c d

def billCell (g q r s m : ℕ) : List ℕ → ℕ
  | [] => 12403 - emptyCost (cnt m)
  | [x] => 11084 - (424 * cnt (m &&& two g q r s x) + 448 * cnt (m &&& three g q r s x))
  | [x,y] =>
    if (two g q r s x).testBit y then 10105 - 56 * cnt (m &&& holesBits g q r s x y)
    else if (three g q r s x).testBit y then 10014 - 16 * cnt (m &&& farBits g q r s x y)
    else 10048 - 24 * cnt (m &&& holesBits g q r s x y)
  | [x,y,z] => bonus g q r s x y z
  | _ => 10000

def valCol (g p q r s : ℕ) :=
  let f := billCell g q r s (reps g q r s)
  f (block g p 0) + f (block g p 1) + f (block g p 2)
def test4 (g p q r s : ℕ) : Bool :=
  decide (cnt (flags g fun x =>
    (same g q r s x &&& eqm g p x) &&& (2^x-1) == 0) ≠ g) ||
  decide (42664 + 120000 + (if g ≤ 3 then 5886 else 9156) * g ≤
    11871*g + (if g ≤ 3 then 22454 else 33572) +
    valCol g p q r s + valCol g q p r s + valCol g r p q s + valCol g s p q r)

def full (g : ℕ) (P Q R S : List E) (a b c : Bool) :=
  P.all fun p => p.2.1 != 0 ||
    Q.all fun q => (a && decide (p.1 > q.1)) || (q.2.1 &&& p.2.2 != 0) ||
      R.all fun r => (b && decide (q.1 > r.1)) || (r.2.1 &&& p.2.2 &&& q.2.2 != 0) ||
        S.all fun s => (c && decide (r.1 > s.1)) || (s.2.1 &&& p.2.2 &&& q.2.2 &&& r.2.2 != 0) ||
          test4 g p.1 q.1 r.1 s.1

def priority (g : ℕ) (p : Row) := (500 - (pool g p).length) * 100 + key p

def types : ℕ → List Row
  | 0 => [(3,0,0)]
  | 1 => [(2,1,0)]
  | 2 => [(2,0,1),(1,2,0)]
  | 3 => [(2,0,0),(1,1,1),(0,3,0)]
  | 4 => [(2,0,0),(1,1,0),(1,0,2),(0,2,1)]
  | 5 => [(2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,1,2)]
  | _ => [(2,0,0),(1,1,0),(1,0,1),(0,2,0),(1,0,0),(0,1,1),(0,0,3)]

def tupleCheck (g : ℕ) (p q r s : Row) :=
  (decide (5 ≤ g) && largeTest g p q r s) ||
    full g (pool g p) (pool g q) (pool g r) (pool g s)
      (priority g p == priority g q) (priority g q == priority g r) (priority g r == priority g s)

def lastTwo (g : ℕ) (p q : Row) :=
  (types g).all fun r => decide (priority g q > priority g r) ||
    (types g).all fun s => decide (priority g r > priority g s) || tupleCheck g p q r s

def lastThree (g : ℕ) (p : Row) :=
  (types g).all fun q => decide (priority g p > priority g q) || lastTwo g p q

def localCheck (g : ℕ) := (types g).all (lastThree g)

def orderOf (S : Finset W) (i : I) := priority S.card (row S i)
def orderedCols (F : Finset I) (S : Finset W) (p q r s : ℕ) :=
  ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ F = {i,j,k,l} ∧
    orderOf S i ≤ orderOf S j ∧ orderOf S j ≤ orderOf S k ∧ orderOf S k ≤ orderOf S l ∧
    feasible S i j k l p q r s

theorem some_cols (hf : F.card = 4) (S : Finset W) : ∃ p q r s, orderedCols F S p q r s := by
  obtain ⟨i,j,k,l,a,b,c,d,e,f,h,u,v,w⟩ := ordered hf (orderOf S)
  obtain ⟨z,hz⟩ := listing S
  let t := Equiv.refl A
  exact ⟨_,_,_,_,i,j,k,l,a,b,c,d,e,f,h,u,v,w,z,hz,t,t,t,t,rfl,rfl,rfl,rfl⟩

theorem ordered_nums (hf : F = {i,j,k,l}) (ab : i ≠ j) (ac : i ≠ k) (ad : i ≠ l)
    (bc : j ≠ k) (bd : j ≠ l) (cd : k ≠ l)
    (u : orderOf S i ≤ orderOf S j) (v : orderOf S j ≤ orderOf S k) (w : orderOf S k ≤ orderOf S l)
    {p q r s : ℕ} (h : feasible S i j k l p q r s)
    (hl : Least (orderedCols F S) p q r s) :
    (orderOf S i = orderOf S j → p ≤ q) ∧ (orderOf S j = orderOf S k → q ≤ r) ∧
    (orderOf S k = orderOf S l → r ≤ s) := by
  obtain ⟨z,hz,a,b,c,d,hp,hq,hr,hs⟩ := h
  refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_⟩
  · exact (hl q p r s ⟨j,i,k,l,ab.symm,bc,bd,ac,ad,cd,by rw [insert_comm];exact hf,
      eq.ge,u.trans v,w,z,hz,b,a,c,d,hq,hp,hr,hs⟩).1
  · exact (hl p r q s ⟨i,k,j,l,ac,ab,ad,bc.symm,cd,bd,by rw [insert_comm k];exact hf,
      u.trans v,eq.ge,v.trans w,z,hz,a,c,b,d,hp,hr,hq,hs⟩).2.1 rfl
  · exact (hl p q s r ⟨i,j,l,k,ab,ad,ac,bd,bc,cd.symm,by rw [pair_comm l];exact hf,
      u,v.trans w,eq.ge,z,hz,a,b,d,c,hp,hq,hs,hr⟩).2.2.1 rfl rfl

theorem type_mem {g : ℕ} (hg : g ≤ 6) (p : Row) (hp : p.1 ≤ 3 ∧ p.2.1 ≤ 3 ∧ p.2.2 ≤ 3) (h : pool g p ≠ []) :
    p ∈ types g := by
  have ht : ((List.range 7).all fun n => (List.range 4).all fun a =>
      (List.range 4).all fun b => (List.range 4).all fun c =>
        decide (pool n (a,b,c) = [] ∨ (a,b,c) ∈ types n)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  exact (ht g (by omega) p.1 (by omega) p.2.1 (by omega) p.2.2 (by omega)).resolve_left
    h

theorem chosen {p q r s : ℕ} (hg : S.card ≤ 6)
    (hv : enumeration S v₀) {a b c d : A ≃ A}
    (hp : code S.card v₀ i a = p) (hq : code S.card v₀ j b = q)
    (hr : code S.card v₀ k c = r) (hs : code S.card v₀ l d = s)
    (hl : Least (feasible S i j k l) p q r s) :
    makeE S.card p ∈ pool S.card (row S i) ∧ makeE S.card q ∈ pool S.card (row S j) ∧
    makeE S.card r ∈ pool S.card (row S k) ∧ makeE S.card s ∈ pool S.card (row S l) := by
  subst p q r s
  refine ⟨in_pool hg hv i a ?_,in_pool hg hv j b ?_,in_pool hg hv k c ?_,in_pool hg hv l d ?_⟩
  · exact fun e => (hl _ _ _ _ ⟨_,hv,e,b,c,d,rfl,rfl,rfl,rfl⟩).1
  · exact fun e => (hl _ _ _ _ ⟨_,hv,a,e,c,d,rfl,rfl,rfl,rfl⟩).2.1 rfl
  · exact fun e => (hl _ _ _ _ ⟨_,hv,a,b,e,d,rfl,rfl,rfl,rfl⟩).2.2.1 rfl rfl
  · exact fun e => (hl _ _ _ _ ⟨_,hv,a,b,c,e,rfl,rfl,rfl,rfl⟩).2.2.2 rfl rfl rfl

theorem select_test {g p q r s : ℕ}
    (hp : makeE g p ∈ pool g (row S i)) (hq : makeE g q ∈ pool g (row S j))
    (hr : makeE g r ∈ pool g (row S k)) (hs : makeE g s ∈ pool g (row S l))
    (u : priority g (row S i) ≤ priority g (row S j))
    (v : priority g (row S j) ≤ priority g (row S k))
    (w : priority g (row S k) ≤ priority g (row S l)) (ht : localCheck g = true)
    (ord : (priority g (row S i) = priority g (row S j) → p ≤ q) ∧
      (priority g (row S j) = priority g (row S k) → q ≤ r) ∧
      (priority g (row S k) = priority g (row S l) → r ≤ s))
    (hg : g ≤ 6)
    (nd : (makeE g p).2.1 = 0 ∧
      (makeE g q).2.1 &&& (makeE g p).2.2 = 0 ∧
      (makeE g r).2.1 &&& (makeE g p).2.2 &&& (makeE g q).2.2 = 0 ∧
      (makeE g s).2.1 &&& (makeE g p).2.2 &&& (makeE g q).2.2 &&&
        (makeE g r).2.2 = 0) :
    (5 ≤ g ∧ largeTest g (row S i) (row S j) (row S k) (row S l) = true) ∨
      test4 g p q r s = true := by
  have H (a : I) {x : E} (h : x ∈ pool g (row S a)) : row S a ∈ types g := by
    apply type_mem hg _ _ (List.ne_nil_of_mem h)
    have := sizes S a
    simp only [row]
    omega
  simp only [localCheck,lastThree,lastTwo,List.all_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at ht
  have h := (((ht _ (H i hp) _ (H j hq)).resolve_left (not_lt.mpr u) _ (H k hr)).resolve_left
    (not_lt.mpr v) _ (H l hs)).resolve_left (not_lt.mpr w)
  simp only [tupleCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  refine h.imp_right ?_
  intro h
  simp only [full,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,bne_iff_ne] at h
  have h₁ := (h _ hp).resolve_left (not_not.mpr nd.1)
  have h₂ := (h₁ _ hq).resolve_left (not_or.mpr
    ⟨fun h => (not_lt_of_ge (ord.1 h.1)) h.2,not_not.mpr nd.2.1⟩)
  have h₃ := (h₂ _ hr).resolve_left (not_or.mpr
    ⟨fun h => (not_lt_of_ge (ord.2.1 h.1)) h.2,not_not.mpr nd.2.2.1⟩)
  exact (h₃ _ hs).resolve_left (not_or.mpr
    ⟨fun h => (not_lt_of_ge (ord.2.2 h.1)) h.2,not_not.mpr nd.2.2.2⟩)

/-! Link the bit masks to Hamming distances. The least row with a given
projection is its representative, even if more than one word hits it. -/

def Data3 (g q r s : ℕ) (f : ℕ → W) : Prop :=
  ∀ x < g, ∀ y < g,
    ((same g q r s x).testBit y = true ↔ f y = f x) ∧
    ((two g q r s x).testBit y = true ↔ hammingDist (f y) (f x) = 2) ∧
    ((three g q r s x).testBit y = true ↔ hammingDist (f y) (f x) = 3)

def projectedRow (v : ℕ → W) (i : I) (a : A) (x : ℕ) := Function.update (v x) i a

theorem eqm_spec (i : I) (e : A ≃ A) {x y g : ℕ} (hx : x < g) (hy : y < g) :
    (eqm g (code g v₀ i e) x).testBit y = decide (v₀ y i = v₀ x i) := by
  rw [Bool.eq_iff_iff,eqm,flag_spec,read_code _ _ _ _ hx,read_code _ _ _ _ hy]
  rw [and_iff_right hy,beq_iff_eq,Fin.val_inj,e.injective.eq_iff,decide_eq_true_eq,eq_comm]

theorem data3 (h : Inside {i,j,k,l} S) (hv : enumeration S v₀)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (a : A) (b c d : A ≃ A) :
    Data3 S.card (code S.card v₀ j b) (code S.card v₀ k c) (code S.card v₀ l d)
      (projectedRow v₀ i a) := by
  intro x hx y hy
  have hh := inside_proj h a
  have hx' : projectedRow v₀ i a x ∈ proj S i a := mem_image.mpr ⟨_,reads hv _ hx,rfl⟩
  have hy' : projectedRow v₀ i a y ∈ proj S i a := mem_image.mpr ⟨_,reads hv _ hy,rfl⟩
  have e := dist3 hh jk jl kl hy' hx'
  rw [← hammingDist_eq_zero,e]
  simp only [same,two,three,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,eqm_spec _ _ hx hy,
    fullBits,Nat.testBit_two_pow_sub_one,hy,decide_true,projectedRow,Function.update_of_ne ij.symm,
    Function.update_of_ne ik.symm,Function.update_of_ne il.symm]
  split_ifs <;> simp_all only [decide_true,decide_false,Bool.and_true,
    Bool.and_false,Bool.or_true,Bool.or_false] <;> decide

theorem least_same {f : ℕ → W} {g q r s x : ℕ}
    (h : Data3 g q r s f) (hx : x < g) :
    (reps g q r s).testBit x = true ↔ ∀ y < x, f y ≠ f x := by
  rw [reps,flag_spec,and_iff_right hx,beq_iff_eq]
  constructor
  · intro he y hy hf
    have hb := (h x hx y (by omega)).1.mpr hf
    have := congrArg (fun m : ℕ => m.testBit y) he
    simp [hb,hy] at this
  intro hh
  apply Nat.eq_of_testBit_eq
  intro y
  by_cases hy : y < x
  · have hb := mt (h x hx y (by omega)).1.mp (hh y hy)
    simp [hb]
  simp [hy]

theorem covered {q r s : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (h : Data3 S.card q r s (projectedRow v₀ i a))
    (p : W → Prop) [DecidablePred p] (B : ℕ)
    (hc : ∀ x < S.card, p (projectedRow v₀ i a x) → B.testBit x = true) :
    ((proj S i a).filter p).card ≤ cnt (reps S.card q r s &&& B) := by
  let f := projectedRow v₀ i a
  rw [cnt_spec]
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro z hz
  obtain ⟨hz',hp⟩ := mem_filter.mp hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz'
  let R := (range S.card).filter fun x => f x = Function.update w i a
  have hn : R.Nonempty := by
    have hw' : w ∈ (range S.card).image v₀ := by rw [hv.2];exact hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw'
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  let x := R.min' hn
  obtain ⟨hx,he⟩ := mem_filter.mp (R.min'_mem hn)
  have hx' := mem_range.mp hx
  have hr : (reps S.card q r s).testBit x = true := by
    rw [least_same h hx']
    intro y hy hyx
    have hle : x ≤ y := R.min'_le y (mem_filter.mpr
      ⟨mem_range.mpr (lt_trans hy hx'),hyx.trans he⟩)
    omega
  have hbit := hc _ hx' (by rw [show projectedRow v₀ i a x = _ from he]; exact hp)
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le hx' hg),
    by rw [Nat.testBit_and,hr,hbit]; rfl⟩,he⟩

theorem all_distinct (h : Inside {i,j,k,l} S) (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (a b c d : A ≃ A) :
    cnt (flags S.card fun x =>
      (same S.card (code S.card v₀ j b) (code S.card v₀ k c) (code S.card v₀ l d) x &&&
        eqm S.card (code S.card v₀ i a) x) &&& (2^x-1) == 0) = S.card := by
  rw [cnt_spec]
  refine Eq.trans (b := (range S.card).card) (congrArg Finset.card ?_) (card_range _)
  ext x
  rw [mem_filter,mem_range,flag_spec,mem_range,beq_iff_eq]
  refine ⟨fun h => h.2.1,fun hx => ⟨by omega,hx,?_⟩⟩
  apply Nat.eq_of_testBit_eq
  intro y
  by_cases hy : y < x
  · have hy' := lt_trans hy hx
    simp only [same,Nat.testBit_and,eqm_spec _ _ hx hy',Nat.testBit_two_pow_sub_one,
      hy,decide_true,Bool.and_true,Nat.zero_testBit,Bool.eq_false_iff]
    intro hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hr
    obtain ⟨⟨⟨hj,hk⟩,hl⟩,hi⟩ := hr
    have he : v₀ y = v₀ x := by
      funext t
      by_cases ht : t ∈ ({i,j,k,l} : Finset I)
      · simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl|rfl|rfl <;> assumption
      exact h _ (reads hv _ hy') _ (reads hv _ hx) t ht
    exact (ne_of_lt hy) (hv.1 (mem_range.mpr hy') (mem_range.mpr hx) he)
  simp [hy]

theorem bit_empty {q r s : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (h : Data3 S.card q r s (projectedRow v₀ i a)) :
    (proj S i a).card ≤ cnt (reps S.card q r s) := by
  have hc := covered hv hg h (fun _ => True) (fullBits S.card)
    (by intro x hx _; simp [fullBits,hx])
  have he : reps S.card q r s &&& fullBits S.card = reps S.card q r s := by
    rw [fullBits,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (flag_bound _ _)
  simpa [he] using hc

theorem bit_single {q r s : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (h : Data3 S.card q r s (projectedRow v₀ i a))
    (hm : ∀ z ∈ proj S i a, ∀ w ∈ proj S i a, hammingDist z w ≤ 3)
    {x : ℕ} (hx : x < S.card) (hs : slice S i a = {v₀ x}) :
    let m := reps S.card q r s
    let a₂ := cnt (m &&& two S.card q r s x)
    let a₃ := cnt (m &&& three S.card q r s x)
    hit (proj S i a) (lone {v₀ x} 2) 20 ≤ a₂ + a₃ ∧
    hit (proj S i a) (lone {v₀ x} 3) 8 ≤ a₃ := by
  have he : projectedRow v₀ i a x = v₀ x := by
    have h₀ := (mem_slice.mp (show v₀ x ∈ slice S i a by simp [hs])).2
    simp [projectedRow,← h₀]
  have hp := proj_mem (show v₀ x ∈ slice S i a by simp [hs])
  have hh (y : ℕ) (hy : y < S.card) : hammingDist (projectedRow v₀ i a y) (v₀ x) ≤ 3 :=
    hm _ (mem_image.mpr ⟨_,reads hv _ hy,rfl⟩) _ hp
  have h₂ := covered hv hg h (fun z => hammingDist z (v₀ x) = 2) (two S.card q r s x)
    (fun y hy hz => (h x hx y hy).2.1.mpr (by rw [he];exact hz))
  have h₃ := covered hv hg h (lone {v₀ x} 3) (three S.card q r s x)
    (fun y hy hz => (h x hx y hy).2.2.mpr (by
      rw [he]
      exact le_antisymm (hh y hy) (hz _ (mem_singleton_self _))))
  refine ⟨(min_le_right _ _).trans ?_, (min_le_right _ _).trans h₃⟩
  apply le_trans _ (Nat.add_le_add h₂ h₃)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z hz
  obtain ⟨ht,hl⟩ := mem_filter.mp hz
  rcases (hl _ (mem_singleton_self _)).eq_or_lt with e|e
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,e.symm⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨ht,by simpa [lone] using (show 3 ≤ _ from e)⟩)

theorem bit_pair {q r s : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (h : Data3 S.card q r s (projectedRow v₀ i a))
    (hm : ∀ z ∈ proj S i a, ∀ w ∈ proj S i a, hammingDist z w ≤ 3)
    {x y : ℕ} (hx : x < S.card) (hy : y < S.card) (hs : slice S i a = {v₀ x,v₀ y}) :
    ((two S.card q r s x).testBit y = true ↔ hammingDist (v₀ x) (v₀ y) = 2) ∧
    ((three S.card q r s x).testBit y = true ↔ hammingDist (v₀ x) (v₀ y) = 3) ∧
    ((proj S i a).filter (lone {v₀ x,v₀ y} 2)).card ≤
      cnt (reps S.card q r s &&& holesBits S.card q r s x y) ∧
    ((proj S i a).filter (distant {v₀ x,v₀ y})).card ≤
      cnt (reps S.card q r s &&& farBits S.card q r s x y) := by
  have he (z : ℕ) (hz : v₀ z ∈ slice S i a) : projectedRow v₀ i a z = v₀ z := by
    simp [projectedRow,← (mem_slice.mp hz).2]
  have ex := he x (by simp [hs])
  have ey := he y (by simp [hs])
  have hr := (h x hx y hy).2
  rw [ex,ey,hammingDist_comm] at hr
  have hmax (z : ℕ) (hz : z < S.card) (w : ℕ) (hw : v₀ w ∈ slice S i a) :
      hammingDist (projectedRow v₀ i a z) (v₀ w) ≤ 3 :=
    hm _ (mem_image.mpr ⟨_,reads hv _ hz,rfl⟩) _ (proj_mem hw)
  refine ⟨hr.1,hr.2,covered hv hg h _ _ ?_,covered hv hg h _ _ ?_⟩
  all_goals
    intro z hz hmem
    have hx' := hmax z hz x (by simp [hs])
    have hy' := hmax z hz y (by simp [hs])
    simp [distant,lone] at hmem
    simp only [farBits,holesBits,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
      Bool.and_eq_true,(h x hx z hz).2.1,(h x hx z hz).2.2,(h y hy z hz).2.2,
      (h y hy z hz).2.1,ex,ey]
    omega

theorem good_two (hne : x ≠ y) (m : ℕ) (hm : 0 < m) :
    good {x,y} m ↔ hammingDist x y = m := by
  simp [good,hne,hammingDist_comm y x,show (0:ℕ) ≠ m by omega]

theorem bonus_ok (h : Inside {i,j,k,l} S) (hv : enumeration S v₀)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (b c d : A ≃ A) {x y z : ℕ} (hx : x < S.card) (hy : y < S.card) (hz : z < S.card)
    (hc : (slice S i a).card = 3) (hs : slice S i a = {v₀ x,v₀ y,v₀ z}) :
    (bonus S.card (code S.card v₀ j b) (code S.card v₀ k c) (code S.card v₀ l d)
        x y z : ℤ) ≤ 10000 + charge S i a := by
  have hn (m : ℕ) : ¬ good (slice S i a) m := fun h => by have := h.1; omega
  rw [charge,layer,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (hn 1),
    ite_eq_right (hn 2),ite_eq_right (hn 3),bonus]
  simp only [code_kind hv]
  split
  · rename_i hg
    obtain ⟨h₂,hj,hk,hl⟩ := hg
    have hbin := binary_of h a ij ik il h₂
    have hvary (t : I) (e : A ≃ A) (ht : varies (code S.card v₀ t e) x y z) :
        t ∈ active (slice S i a) := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_contra! hh
      have he := card_le_one.mp (show (symbols (slice S i a) t).card ≤ 1 by omega)
      have hxy : v₀ x t = v₀ y t :=
        he _ (mem_image.mpr ⟨_,by simp [hs],rfl⟩) _ (mem_image.mpr ⟨_,by simp [hs],rfl⟩)
      have hxz : v₀ x t = v₀ z t :=
        he _ (mem_image.mpr ⟨_,by simp [hs],rfl⟩) _ (mem_image.mpr ⟨_,by simp [hs],rfl⟩)
      rw [varies,read_code _ _ _ _ hx,read_code _ _ _ _ hy,read_code _ _ _ _ hz,
        ← hxy,← hxz] at ht
      simp at ht
    have he : active (slice S i a) = {j,k,l} :=
      Subset.antisymm (active_subset (inside_mono (inside_proj h a) (fun _ h => proj_mem h)))
        (insert_subset (hvary j b hj) (insert_subset (hvary k c hk)
          (singleton_subset_iff.mpr (hvary l d hl))))
    have ht : triple (slice S i a) :=
      ⟨hc,by rw [he]; simp [jk,jl,kl],
       fun m => (card_le_card (symbol_mono (fun _ h => proj_mem h) _)).trans (hbin m)⟩
    rw [ite_eq_left ht,escape,ite_eq_left hbin]
    norm_num
  · by_cases ht : triple (slice S i a)
    · rw [ite_eq_left ht]
      have hb := trip_le h ij ik il jk jl kl ht _ (proj_le S i a)
      have hh : escape (proj S i a) ≤ 7 := by unfold escape; split <;> omega
      omega
    · rw [ite_eq_right ht]
      omega

theorem cell_bound {q r s : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (h : Data3 S.card q r s (projectedRow v₀ i a))
    (hm : ∀ z ∈ proj S i a, ∀ w ∈ proj S i a, hammingDist z w ≤ 3)
    (h3 : ∀ x y z, x < S.card → y < S.card → z < S.card →
      (slice S i a).card = 3 → slice S i a = {v₀ x,v₀ y,v₀ z} →
      (bonus S.card q r s x y z : ℤ) ≤ 10000 + charge S i a)
    (L : List ℕ) (hc : (slice S i a).card = L.length)
    (hs : slice S i a = L.toFinset.image v₀) (sub : ∀ r ∈ L, r < S.card) :
    (billCell S.card q r s (reps S.card q r s) L : ℤ) ≤ 10000 + charge S i a := by
  match L with
  | [] =>
    have hb := bit_empty hv hg h
    have ht := cnt_le (reps S.card q r s)
    have hm := empty_mono hb
    have he := empty_mono ht
    rw [show emptyCost 7 = 4864 by decide] at he
    rw [charge,layer,hc,billCell]
    simp only [List.length_nil,↓reduceIte]
    omega
  | [x] =>
    have hx := sub x (by simp)
    simp at hs
    obtain ⟨hb,ht⟩ := bit_single hv hg h hm hx hs
    have h₂ := cnt_le (reps S.card q r s &&& two S.card q r s x)
    have h₃ := cnt_le (reps S.card q r s &&& three S.card q r s x)
    rw [charge,layer,hc,hs,billCell]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_ne_zero,↓reduceIte]
    omega
  | [x,y] =>
    have hx := sub x (by simp)
    have hy := sub y (by simp)
    simp at hs
    have hne : v₀ x ≠ v₀ y := by
      intro he
      simp [hs,he] at hc
    obtain ⟨h₂,h₃,ht,hu⟩ := bit_pair hv hg h hm hx hy hs
    have hb := cnt_le (reps S.card q r s &&& holesBits S.card q r s x y)
    have hf := cnt_le (reps S.card q r s &&& farBits S.card q r s x y)
    have hd := hm _ (proj_mem (show v₀ x ∈ slice S i a by simp [hs]))
      _ (proj_mem (show v₀ y ∈ slice S i a by simp [hs]))
    have hd' : hammingDist (v₀ x) (v₀ y) ≠ 0 := mt hammingDist_eq_zero.mp hne
    rw [charge,layer,hc,hs,billCell]
    simp only [ite_eq_right (show [x,y].length ≠ 0 by simp),
      ite_eq_right (show [x,y].length ≠ 1 by simp),good_two hne 1 (by decide),
      good_two hne 2 (by decide),good_two hne 3 (by decide),h₂,h₃,hit]
    split_ifs <;> omega
  | [x,y,z] =>
    simp only [billCell]
    simp at hc hs
    exact h3 x y z (sub _ (by simp)) (sub _ (by simp)) (sub _ (by simp)) hc hs
  | x::y::z::w::xs =>
    have hl : 4 ≤ (slice S i a).card := by simp [hc]
    have hn (d : ℕ) : ¬ good (slice S i a) d := fun h => by have := h.1; omega
    have ht : ¬ triple (slice S i a) := fun h => by have := h.1; omega
    rw [charge,layer,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (hn 1),ite_eq_right (hn 2),ite_eq_right (hn 3),ite_eq_right ht]
    simp [billCell]

theorem col_bound (h : Inside {i,j,k,l} S) (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (a b c d : A ≃ A) :
    (valCol S.card (code S.card v₀ i a) (code S.card v₀ j b) (code S.card v₀ k c)
      (code S.card v₀ l d) : ℤ) ≤ 30000 + score S i := by
  have hh (t : A) := by
    obtain ⟨hc,hs,sub⟩ := block_card hv i a t
    have hm : ∀ z ∈ proj S i (a.symm t), ∀ w ∈ proj S i (a.symm t), hammingDist z w ≤ 3 := by
      intro z hz w hw
      rw [dist3 (inside_proj h _) jk jl kl hz hw]
      split_ifs <;> decide
    exact cell_bound hv hg (data3 h hv ij ik il jk jl kl (a.symm t) b c d) hm
      (fun _ _ _ => bonus_ok h hv ij ik il jk jl kl b c d) _ hc hs sub
  rw [score,← a.symm.sum_comp (charge S i),show (univ : Finset A) = {0,1,2} by decide,
    sum_insert (by decide),sum_pair (by decide),← add_assoc]
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  unfold valCol
  simp only [show (0 : A).val = 0 by rfl,show (1 : A).val = 1 by rfl,
    show (2 : A).val = 2 by rfl] at h0 h1 h2
  dsimp only
  omega

theorem short_check : ∀ g ∈ List.range 5, localCheck g = true := by decide +kernel

set_option maxHeartbeats 14000000 in
theorem five_check : localCheck 5 = true := by
  unfold localCheck
  simp only [types,List.all_cons,Bool.and_eq_true,List.all_nil,and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxHeartbeats 9500000 in
theorem six_0 : lastThree 6 (2,0,0) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem six_1 : lastThree 6 (1,1,0) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem six_2 : lastThree 6 (1,0,1) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem six_3 : lastThree 6 (0,2,0) = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem six_4 : lastThree 6 (1,0,0) = true := by decide +kernel
set_option maxHeartbeats 8500000 in
theorem pair_0 : lastTwo 6 (0,1,1) (2,0,0) = true := by decide +kernel
set_option maxHeartbeats 8500000 in
theorem pair_1 : lastTwo 6 (0,1,1) (1,1,0) = true := by decide +kernel
set_option maxHeartbeats 8500000 in
theorem pair_2 : lastTwo 6 (0,1,1) (1,0,1) = true := by decide +kernel
set_option maxHeartbeats 8500000 in
theorem pair_3 : lastTwo 6 (0,1,1) (0,2,0) = true := by decide +kernel
set_option maxHeartbeats 8500000 in
theorem pair_4 : lastTwo 6 (0,1,1) (1,0,0) = true := by decide +kernel
def oneLeft (r : Row) :=
  (types 6).all fun s => decide (priority 6 r > priority 6 s) ||
    tupleCheck 6 (0,1,1) (0,1,1) r s
set_option maxHeartbeats 7000000 in
theorem tri_0 : oneLeft (2,0,0) = true := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem tri_1 : oneLeft (1,1,0) = true := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem tri_2 : oneLeft (1,0,1) = true := by decide +kernel
set_option maxHeartbeats 7500000 in
theorem last_0 : (decide (priority 6 (0,2,0) > priority 6 (2,0,0)) ||
    tupleCheck 6 (0,1,1) (0,1,1) (0,2,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 7500000 in
theorem last_1 : (decide (priority 6 (0,2,0) > priority 6 (1,1,0)) ||
    tupleCheck 6 (0,1,1) (0,1,1) (0,2,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 7500000 in
theorem last_2 : (decide (priority 6 (0,2,0) > priority 6 (1,0,1)) ||
    tupleCheck 6 (0,1,1) (0,1,1) (0,2,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 7500000 in
theorem last_3 : (decide (priority 6 (0,2,0) > priority 6 (0,2,0)) ||
    tupleCheck 6 (0,1,1) (0,1,1) (0,2,0) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 7500000 in
theorem last_4 : (decide (priority 6 (0,2,0) > priority 6 (1,0,0)) ||
    tupleCheck 6 (0,1,1) (0,1,1) (0,2,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 7500000 in
theorem last_5 : (decide (priority 6 (0,2,0) > priority 6 (0,1,1)) ||
    tupleCheck 6 (0,1,1) (0,1,1) (0,2,0) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 7500000 in
theorem last_6 : (decide (priority 6 (0,2,0) > priority 6 (0,0,3)) ||
    tupleCheck 6 (0,1,1) (0,1,1) (0,2,0) (0,0,3)) = true := by decide +kernel
theorem tri_3 : oneLeft (0,2,0) = true := by
  simp only [oneLeft,types,List.all_cons,List.all_nil,last_0,last_1,last_2,last_3,last_4,last_5,last_6,Bool.and_self]
set_option maxHeartbeats 7000000 in
theorem tri_4 : oneLeft (1,0,0) = true := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem tri_5 : oneLeft (0,1,1) = true := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem tri_6 : oneLeft (0,0,3) = true := by decide +kernel
theorem pair_5 : lastTwo 6 (0,1,1) (0,1,1) = true := by
  change ((types 6).all fun r => decide (priority 6 (0,1,1) > priority 6 r) || oneLeft r) = true
  simp only [types,List.all_cons,List.all_nil,tri_0,tri_1,tri_2,tri_3,tri_4,tri_5,tri_6,Bool.or_true,Bool.and_self]
set_option maxHeartbeats 8500000 in
theorem pair_6 : lastTwo 6 (0,1,1) (0,0,3) = true := by decide +kernel
theorem six_5 : lastThree 6 (0,1,1) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,pair_0,pair_1,pair_2,pair_3,pair_4,pair_5,pair_6,Bool.or_true,Bool.and_self]
set_option maxHeartbeats 9500000 in
theorem six_6 : lastThree 6 (0,0,3) = true := by decide +kernel
theorem six_check : localCheck 6 = true := by
  simp only [localCheck,types,List.all_cons,List.all_nil,six_0,six_1,six_2,six_3,six_4,six_5,six_6,Bool.and_self]

theorem tests (g : ℕ) (h : g ≤ 6) : localCheck g = true := by
  rcases (show g < 5 ∨ g = 5 ∨ g = 6 by omega) with h|rfl|rfl
  · exact short_check _ (List.mem_range.mpr h)
  · exact five_check
  · exact six_check

theorem from_matrix (h : Inside {i,j,k,l} S) (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (a : i ≠ j) (b : i ≠ k) (c : i ≠ l) (d : j ≠ k) (e : j ≠ l) (f : k ≠ l)
    (A₁ A₂ A₃ A₄ : A ≃ A)
    (ht : test4 S.card (code S.card v₀ i A₁) (code S.card v₀ j A₂) (code S.card v₀ k A₃)
      (code S.card v₀ l A₄) = true) :
    42664 + 218 * debit S.card ≤ 11871 * (S.card : ℤ) + ∑ m ∈ ({i,j,k,l} : Finset I), score S m := by
  have hi := col_bound h hv hg a b c d e f A₁ A₂ A₃ A₄
  have hj := col_bound (show Inside {j,i,k,l} S by rw [insert_comm]; exact h)
    hv hg a.symm d e b c f A₂ A₁ A₃ A₄
  have hk := col_bound (show Inside {k,i,j,l} S by rw [insert_comm k,insert_comm k]; exact h)
    hv hg b.symm d.symm f a c e A₃ A₁ A₂ A₄
  have hl := col_bound (show Inside {l,i,j,k} S by
    rw [insert_comm l,insert_comm l,show ({l,k} : Finset I) = {k,l} by exact pair_comm _ _]
    exact h) hv hg c.symm e.symm f.symm a b d A₄ A₁ A₂ A₃
  rw [test4,all_distinct h hv hg A₁ A₂ A₃ A₄] at ht
  simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_or,decide_eq_true_eq] at ht
  rw [sum4 (score S) a b c d e f,debit]
  split_ifs at * <;> omega

theorem small_bound (hf : F.card = 4) (h : Inside F S) (hg : S.card ≤ 6) :
    42664 + 218 * debit S.card ≤ 11871 * (S.card : ℤ) + ∑ i ∈ F, score S i := by
  obtain ⟨p,q,r,s,hc,hl⟩ := first4 _ (some_cols hf S)
  obtain ⟨i,j,k,l,ab,ac,ad,bc,bd,cd,rfl,u,v,w,he⟩ := hc
  have ord := ordered_nums rfl ab ac ad bc bd cd u v w he hl
  have hm : Least (feasible S i j k l) p q r s :=
    fun _ _ _ _ hz => hl _ _ _ _ ⟨i,j,k,l,ab,ac,ad,bc,bd,cd,rfl,u,v,w,hz⟩
  have nd := nodrop he hm
  obtain ⟨z,hz,a,b,c,d,rfl,rfl,rfl,rfl⟩ := he
  obtain ⟨hp,hq,hr,hs⟩ := chosen (i:=i) (j:=j) (k:=k) (l:=l)
    (a:=a) (b:=b) (c:=c) (d:=d) hg hz rfl rfl rfl rfl hm
  rcases select_test hp hq hr hs u v w (tests S.card hg) ord hg nd with ⟨h5,ht⟩|ht
  · apply from_large h h5 ab ac ad bc bd cd
    rw [min_eq_left (by omega : S.card ≤ 27)]
    exact ht
  · exact from_matrix h hz (by omega) ab ac ad bc bd cd a b c d ht

theorem face_bound (hf : F.card = 4) (h : Inside F S) :
    (0 : ℤ) ≤ (11871 * (S.card : ℤ) - 42664) - 218 * debit S.card + ∑ i ∈ F, score S i := by
  have ht := (le_or_gt S.card 6).elim (small_bound hf h) (large_bound hf h)
  omega

public theorem lower_11_1 : LeapsInBounds.CoveringCode.LowerBound 3 11 1 7861 := by
  intro C cov
  have hh := sum_nonneg (s := directions 4) fun F hF =>
    sum_nonneg (s := (univ : Finset W)) fun x _ =>
      face_bound (mem_directions.mp hF) (section_inside C F x)
  have hb := scores_nonpos cov
  have hd := sum_nonneg (s := directions 4) fun _ hF => debit_nonneg cov (mem_directions.mp hF)
  simp only [sum_add_distrib] at hh
  have aux (F : Finset I) : (∑ x : W,
      (11871 * ((sectionCode C F x).card : ℤ) - 42664 - 218 * debit (sectionCode C F x).card)) =
      ∑ x : W, (11871 * ((sectionCode C F x).card : ℤ) - 42664) -
        218 * ∑ x : W, debit (sectionCode C F x).card := by rw [sum_sub_distrib,← mul_sum]
  simp only [aux] at hh
  rw [sum_sub_distrib,← mul_sum] at hh
  have hu : 0 ≤ ∑ F ∈ directions 4, ∑ x : W,
      (11871 * ((sectionCode C F x).card : ℤ) - 42664) := by omega
  have hw : (univ : Finset W).card = 177147 := by
    rw [card_univ,Fintype.card_fun]
    simp [I,A]
  have hF : (directions 4).card = 330 := by
    rw [directions,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have e : (∑ F ∈ directions 4, ∑ x : W,
      (11871 * ((sectionCode C F x).card : ℤ) - 42664)) =
      ∑ _ ∈ directions 4, (11871 * ((C.card : ℤ) * 81) - 177147 * 42664) := by
    apply sum_congr rfl
    intro F h
    rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,section_sum,mem_directions.mp h,
      sum_const,hw,nsmul_eq_mul]
    simp
  rw [e,sum_const,hF,nsmul_eq_mul] at hu
  omega

end LeapsInBounds.Proofs.TernaryCoveringRefined11
