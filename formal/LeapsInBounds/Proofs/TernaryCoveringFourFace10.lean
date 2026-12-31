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
# A radius-one cover of the ternary ten-cube needs at least 2872 words

This refines the four-face counts in TernaryCoveringParallelFaces and
TernaryCoveringSingletons. On a section S let g be its size. We prove

  35884 g + debit + (sum of the four axis scores) ≥ 141321.

Each score charges holes in three-dimensional slices. Empty slices use
weight 367, singleton slices use 260 or 277, and antipodal pairs use
61 or 54. The debit groups sections into parallel triples. A diagonal
loses at least one hit from a partner with over seven words per occupied
coordinate plane on average. This permits a slightly higher price on
the diagonal.

For g ≤ 4 we allow repeated hits, so a matrix of pairwise distances
suffices after renaming symbols and sorting columns. For g ≥ 5 we count
outside a box of symbols occurring at least once, twice or three times.
If a projection fills a bound then it has no isolated point. This saves
a hit on singleton slices. The small integer tables reduce in the kernel.

The two correction terms have nonpositive sums. Hence
35884 |C| ≥ 729 · 141321 = 2871 · 35884 + 45.
-/

open Finset

namespace LeapsInBounds.Proofs.TernaryCoveringFourFace10

abbrev I := Fin 10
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

def good (P : Finset W) := P.card = 2 ∧ ∃ x ∈ P, ∃ y ∈ P, hammingDist x y = 3

def both (P : Finset W) (z : W) := ∀ x ∈ P, hammingDist z x = 2

def either (P : Finset W) (z : W) := lone P 2 z ∧ ∃ x ∈ P, hammingDist z x = 2

instance (P : Finset W) (r : ℕ) : DecidablePred (lone P r) :=
  fun z => by unfold lone; infer_instance
instance (P : Finset W) : Decidable (good P) := by unfold good; infer_instance
instance (P : Finset W) : DecidablePred (both P) :=
  fun z => by unfold both; infer_instance
instance (P : Finset W) : DecidablePred (either P) :=
  fun z => by unfold either; infer_instance

def layer (P T : Finset W) : ℤ :=
  if P.card = 0 then 367 * (27 - 7 * (T.card : ℤ))
  else if P.card = 1 then 5336 - 7 * (260 * (hit T (lone P 2) 20 : ℤ) +
    17 * hit T (lone P 3) 8)
  else if good P then 690 - 7 * (54 * (hit T (either P) 12 : ℤ) +
    7 * hit T (both P) 6)
  else 0

def charge (S : Finset W) (i : I) (a : A) := layer (slice S i a) (proj S i a)
def score (S : Finset W) (i : I) := ∑ a, charge S i a
theorem score_eq (S : Finset W) (i : I) :
    score S i = ∑ a, charge S i a := rfl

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

/-! Count the two kinds of holes of a pair at distance three in coordinates
where the pair is 000 and 111. -/

def dc (p : Cube) (b : A) :=
  (if p.1 = b then 0 else 1) + (if p.2.1 = b then 0 else 1) + (if p.2.2 = b then 0 else 1)

theorem chart (hj : J.card = 3) (hu : u ∈ tile J x) (hv : v ∈ tile J x)
    (hd : hammingDist u v = 3) :
    ∃ f : Cube → W, Function.Injective f ∧ ∀ p, f p ∈ tile J x ∧
      hammingDist (f p) u = dc p 0 ∧ hammingDist (f p) v = dc p 1 := by
  obtain ⟨i,j,k,a,b,c,rfl⟩ := axes3 hj
  have h := tiles_inside {i,j,k} x
  rw [dist3 h a b c hu hv] at hd
  have H : u i ≠ v i ∧ u j ≠ v j ∧ u k ≠ v k := by
    split_ifs at hd <;> simp_all
  have e (s t : A) (hne : s ≠ t) : ∃ f : A → A, Function.Injective f ∧ f 0 = s ∧ f 1 = t := by
    let a := Equiv.swap (0:A) s
    let b := Equiv.swap (a 1) t
    have hn : s ≠ a 1 := by
      have : a 0 ≠ a 1 := a.injective.ne (by decide)
      simpa [a] using this
    refine ⟨b ∘ a,b.injective.comp a.injective,?_,by simp [b]⟩
    change b (a 0) = _
    rw [show a 0 = s by simp [a]]
    exact Equiv.swap_apply_of_ne_of_ne hn hne
  obtain ⟨r,hr,r0,r1⟩ := e _ _ H.1
  obtain ⟨s,hs,s0,s1⟩ := e _ _ H.2.1
  obtain ⟨t,ht,t0,t1⟩ := e _ _ H.2.2
  let f (p : Cube) : W := fun z =>
    if z = i then r p.1 else if z = j then s p.2.1 else if z = k then t p.2.2 else x z
  refine ⟨f,?_,?_⟩
  · intro p q he
    refine Prod.ext (hr ?_) (Prod.ext (hs ?_) (ht ?_))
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
  · rw [dist3 h a b c hfp hu, ← r0, ← s0, ← t0]
    simp [f,a.symm,b.symm,c.symm,hr.eq_iff,hs.eq_iff,ht.eq_iff,dc]
  · rw [dist3 h a b c hfp hv, ← r1, ← s1, ← t1]
    simp [f,a.symm,b.symm,c.symm,hr.eq_iff,hs.eq_iff,ht.eq_iff,dc]

theorem pairCount (hj : J.card = 3) (hu : u ∈ tile J x) (hv : v ∈ tile J x)
    (hd : hammingDist u v = 3) :
    12 ≤ ((tile J x).filter (either {u,v})).card ∧
    6 ≤ ((tile J x).filter (both {u,v})).card := by
  obtain ⟨f,inj,h⟩ := chart hj hu hv hd
  have h₁ : 12 ≤ (univ.filter (fun p : Cube => min (dc p 0) (dc p 1) = 2)).card := by
    decide +kernel
  have h₂ : 6 ≤ (univ.filter (fun p : Cube => dc p 0 = 2 ∧ dc p 1 = 2)).card := by
    decide +kernel
  constructor
  · refine h₁.trans (card_le_card_of_injOn f ?_ inj.injOn)
    intro p hp
    have hp' := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨(h p).1,?_⟩
    simp [either,lone,(h p).2.1,(h p).2.2]
    omega
  · refine h₂.trans (card_le_card_of_injOn f ?_ inj.injOn)
    intro p hp
    refine mem_filter.mpr ⟨(h p).1,?_⟩
    simpa [both,(h p).2.1,(h p).2.2] using (mem_filter.mp hp).2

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

theorem exists_pair (h : good P) : ∃ u v, P = {u,v} ∧ hammingDist u v = 3 := by
  obtain ⟨hc,u,hu,v,hv,hd⟩ := h
  have hn : u ≠ v := by rintro rfl; simp at hd
  refine ⟨u,v,(eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv)) ?_).symm,hd⟩
  simp [hc,hn]

theorem fixed_directions (hj : J.card = 3) : (univ \ J).card = 7 := by
  rw [card_sdiff_of_subset (subset_univ _), hj, card_univ]
  simp [I]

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
    simp only [layer,he,↓reduceIte]
    rw [← mul_sum,sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,← mul_sum,
        ← Nat.cast_sum]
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
    rw [sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,← mul_sum,sum_add_distrib,
      ← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum]
    omega
  by_cases hp : good (sectionCode C J x)
  · obtain ⟨u,v,huv,hd⟩ := exists_pair hp
    have hc := pairCount hj
      (show u ∈ tile J x from (mem_filter.mp (show u ∈ sectionCode C J x by simp [huv])).2)
      (show v ∈ tile J x from (mem_filter.mp (show v ∈ sectionCode C J x by simp [huv])).2) hd
    rw [← huv] at hc
    have h₁ := need cov _ _ hc.1 (fun _ h => h.1)
    have h₂ := need cov _ _ hc.2 (fun _ h z hz => (h z hz).ge)
    simp only [layer,he,hs,hp,↓reduceIte]
    rw [sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,← mul_sum,sum_add_distrib,
      ← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum]
    omega
  simp [layer,he,hs,hp]

def swapSymbol (i : I) : W × A ≃ W × A where
  toFun t := (Function.update t.1 i t.2, t.1 i)
  invFun t := (Function.update t.1 i t.2, t.1 i)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨x, a⟩; simp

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

def baseCost (p : Row) := p.1 * 9909 + p.2.1 * 5336
def cost (g : ℕ) (p : Row) (y : ℕ) :=
  let v := min g y
  let h := min 20 (min (g-1) (y-2))
  let t := min 12 (v-2)
  p.1 * (2569 * v) + p.2.1 * (1820 * h + 119 * min h 8) +
    p.2.2 * ((378 * t + 49 * min t 6) - 690)

def tax (g : ℕ) (b : Bool) :=
  6 * (if b then 2683 else 2696) * max (g-4) (2*g-10)

def largeTest (g : ℕ) (p q r s : Row) : Bool :=
  decide (141321 + tax g (decide (7 * width s * width r < g)) +
    cost g p (room q r s) + cost g q (room p r s) +
    cost g r (room p q s) + cost g s (room p q r) ≤
    35884 * g + baseCost p + baseCost q + baseCost r + baseCost s)

def rows : List Row :=
  [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0),(1,0,1),(1,1,0),(2,0,0)]

def choices (g : ℕ) : List Row :=
  if g ≤ 6 then (0,0,3) :: (0,1,2) :: rows else rows

def sweep (L : List Row) (G : List ℕ) : Bool :=
  L.all fun p => L.all fun q => decide (key p > key q) ||
    L.all fun r => decide (key q > key r) ||
      L.all fun s => decide (key r > key s) || G.all (fun g => largeTest g p q r s)

def testGroups : List (List ℕ) :=
  [[5,6],[7,8,9],[10,11,12],[13,14,15],[16,17,18],[19,20,21],[22,23,24],[25,26,27]]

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

def Diag (F : Finset I) (S : Finset W) :=
  S.card = 3 ∧ ∀ i ∈ F, ∀ a : A, ∃ x ∈ S, x i = a
def Dense (F : Finset I) (S : Finset W) :=
  ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ 7 * width (row S i) * width (row S j) < S.card

instance (F : Finset I) (S : Finset W) : Decidable (Diag F S) := by unfold Diag; infer_instance
instance (F : Finset I) (S : Finset W) : Decidable (Dense F S) := by unfold Dense; infer_instance

def factor (F : Finset I) (S : Finset W) : ℤ := if Diag F S then 2696 else 2683
def debit (F : Finset I) (S : Finset W) : ℤ :=
  if S.card ≤ 3 then factor F S * (33 - 9 * (S.card : ℤ))
  else -(tax S.card (decide (Dense F S)) : ℤ)

/-! If a three-word diagonal is projected against a parallel section,
each coordinate plane can send at most seven useful points. -/

theorem kept_card (S : Finset W) (i : I) : (kept S i 1).card = width (row S i) := by
  have := sizes S i
  simp only [row,width]
  omega

theorem occurs (hx : x ∈ S) (i : I) : x i ∈ kept S i 1 :=
  mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨x,mem_slice.mpr ⟨hx,rfl⟩⟩⟩

theorem diag_inj (hd : Diag F P) (hi : i ∈ F) (hx : x ∈ P) (hy : y ∈ P)
    (he : x i = y i) : x = y := by
  have eq : P.image (fun z => z i) = univ :=
    eq_univ_of_forall fun a => mem_image.mpr (hd.2 i hi a)
  have hh : (P.image (fun z => z i)).card = P.card := by rw [eq,hd.1]; simp [A]
  exact card_image_iff.mp hh hx hy he

theorem close_plane (h : Inside {j,k,l,i} (P ∪ T)) (hx : x ∈ T) (hu : u ∈ P)
    (hj : x j = u j) (hl : x l = u l) (hi : x i = u i) (hd : lone P 2 x) : False := by
  have h₀ : hammingDist x u ≤ 1 := by
    apply card_le_one_iff.mpr
    have E (m : I) (hm : x m ≠ u m) : m = k := by
      have hM : m ∈ ({j,k,l,i} : Finset I) := by
        by_contra ht
        exact hm (h x (mem_union_right _ hx) u (mem_union_left _ hu) m ht)
      simp only [mem_insert,mem_singleton] at hM
      rcases hM with rfl|rfl|rfl|rfl <;> first | rfl | contradiction
    exact fun _ _ h1 h2 => (E _ (mem_filter.mp h1).2).trans (E _ (mem_filter.mp h2).2).symm
  have := hd u hu
  omega

theorem plane (h : Inside {j,k,l,i} (P ∪ T)) (hd : Diag {j,k,l,i} P)
    (ht : ∀ z ∈ T, lone P 2 z) (a b : A) :
    (T.filter fun z => (z j,z k) = (a,b)).card ≤ 7 := by
  obtain ⟨u,hu,hj⟩ := hd.2 j (by simp) a
  obtain ⟨v,hv,hk⟩ := hd.2 k (by simp) b
  let Y := T.filter fun z => (z j,z k) = (a,b)
  let f (z : W) := (z l,z i)
  have H (z : W) (hz : z ∈ Y) : z ∈ T ∧ z j = a ∧ z k = b := by
    simpa [Y,Prod.mk.injEq] using hz
  have inj : Set.InjOn f ↑Y := by
    intro x hx y hy he
    obtain ⟨hx,xj,xk⟩ := H x hx
    obtain ⟨hy,yj,yk⟩ := H y hy
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    funext z
    by_cases hz : z ∈ ({j,k,l,i} : Finset I)
    · simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact xj.trans yj.symm
      · exact xk.trans yk.symm
      · exact h1
      · exact h2
    exact h _ (mem_union_right _ hx) _ (mem_union_right _ hy) z hz
  have avoid (p : A × A) (hp : p ∉ Y.image f) (hp' : p ≠ f u) : Y.card ≤ 7 := by
    have hu' : f u ∉ Y.image f := by
      intro hm
      obtain ⟨z,hz,he⟩ := mem_image.mp hm
      obtain ⟨hz',zj,_⟩ := H z hz
      exact close_plane h hz' hu (zj.trans hj.symm) (congrArg Prod.fst he) (congrArg Prod.snd he)
        (ht z hz')
    have sub : Y.image f ⊆ (univ.erase p).erase (f u) := by
      intro t ht'
      exact mem_erase.mpr ⟨fun he => hu' (he ▸ ht'),mem_erase.mpr ⟨fun he => hp (he ▸ ht'),
        mem_univ _⟩⟩
    have hn := card_le_card sub
    rw [card_image_of_injOn inj,card_erase_of_mem (mem_erase.mpr ⟨hp'.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ] at hn
    simpa [A] using hn
  by_cases he : v l = u l
  · have he' := diag_inj hd (show l ∈ ({j,k,l,i} : Finset I) by simp) hv hu he
    subst v
    have ex : ∃ t : A, t ≠ u l := exists_ne _
    obtain ⟨t,hn⟩ := ex
    refine avoid (t,u i) ?_ (fun e => hn (congrArg Prod.fst e))
    intro hm
    obtain ⟨z,hz,he⟩ := mem_image.mp hm
    obtain ⟨hz',zj,zk⟩ := H z hz
    have h' : Inside {j,l,k,i} (P ∪ T) := by rw [insert_comm l]; exact h
    exact close_plane h' hz' hu (zj.trans hj.symm) (zk.trans hk.symm)
      (congrArg Prod.snd he) (ht z hz')
  refine avoid (f v) ?_ (fun e => he (congrArg Prod.fst e))
  intro hm
  obtain ⟨z,hz,he⟩ := mem_image.mp hm
  obtain ⟨hz',_,zk⟩ := H z hz
  have h' : Inside {k,j,l,i} (P ∪ T) := by rw [insert_comm]; exact h
  exact close_plane h' hz' hv (zk.trans hk.symm) (congrArg Prod.fst he)
    (congrArg Prod.snd he) (ht z hz')

def sent (P V : Finset W) (i : I) (a : A) := (proj V i a).filter (lone P 2)

theorem sent_le (P V : Finset W) (i : I) (a : A) :
    (sent P V i a).card ≤ V.card :=
  (card_le_card (filter_subset _ _)).trans (proj_le V i a)

theorem plane_loss (hf : F.card = 4) (hi : i ∉ F) (h : Inside (insert i F) S)
    (a b : A) (hd : Diag F (slice S i a)) (hs : Dense F (slice S i b)) :
    (sent (slice S i a) (slice S i b) i a).card < (slice S i b).card := by
  let P := slice S i a
  let V := slice S i b
  let T := sent P V i a
  have ht (z : W) (hz : z ∈ T) : lone P 2 z := (mem_filter.mp hz).2
  have hT : Inside F (P ∪ T) := by
    have sub : P ∪ T ⊆ proj S i a := by
      refine union_subset (fun z hz => proj_mem hz) ?_
      exact Subset.trans (filter_subset _ _) (image_mono _ (filter_subset _ _))
    apply inside_mono _ sub
    intro x hx y hy m hm
    obtain ⟨x,hxS,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hyS,rfl⟩ := mem_image.mp hy
    by_cases he : m = i
    · simp [he]
    rw [Function.update_of_ne he,Function.update_of_ne he]
    exact h x hxS y hyS m (by simp [he,hm])
  obtain ⟨j,hj,k,hk,hn,hw⟩ := hs
  have hk' : k ∈ F.erase j := mem_erase.mpr ⟨hn.symm,hk⟩
  obtain ⟨l,m,_,he⟩ := card_eq_two.mp (show ((F.erase j).erase k).card = 2 by
    rw [card_erase_of_mem hk',card_erase_of_mem hj,hf])
  have he' : F = {j,k,l,m} := by rw [← he,insert_erase hk',insert_erase hj]
  have hp (t : A × A) : (T.filter fun z => (z j,z k) = t).card ≤ 7 :=
    plane (he' ▸ hT : Inside {j,k,l,m} (P ∪ T)) (he' ▸ hd) ht t.1 t.2
  let B := kept V j 1 ×ˢ kept V k 1
  have all : (T.filter fun z => (z j,z k) ∈ B) = T := by
    refine filter_true_of_mem (fun z hz => ?_)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)),
        Function.update_of_ne (show k ≠ i from fun e => hi (e ▸ hk))]
    exact mem_product.mpr ⟨occurs hx j,occurs hx k⟩
  have hsum := sum_le_sum (s := B) (fun t _ => hp t)
  rw [sum_card_fiberwise_eq_card_filter T B (fun z => (z j,z k)), all, sum_const,smul_eq_mul]
    at hsum
  apply hsum.trans_lt
  change _ < V.card
  unfold B
  rw [card_product,kept_card,kept_card]
  rw [mul_comm _ 7,← mul_assoc]
  exact hw

theorem free_two (S : Finset W) (i : I) (a b c : A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (free S i a).card ≤ (sent (slice S i a) (slice S i b) i a).card +
      (sent (slice S i a) (slice S i c) i a).card := by
  have hall : ({a,b,c} : Finset A) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [A,hab,hac,hbc])
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨hx',hp⟩ := mem_filter.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
  have hm : z i ∈ ({a,b,c} : Finset A) := by simp [hall]
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with ha|hb|hc
  · have hn := hp z (mem_slice.mpr ⟨hz,ha⟩)
    simp [← ha] at hn
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨z,mem_slice.mpr ⟨hz,hb⟩,rfl⟩,hp⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr ⟨z,mem_slice.mpr ⟨hz,hc⟩,rfl⟩,hp⟩)

/-! Divide the charge of a small section among its six extra
directions. A large section pays either one whole bill or two half bills. -/

def rate (F : Finset I) (V : Finset W) : ℤ := if Dense F V then 2683 else 2696
def fee (F : Finset I) (V : Finset W) (t : ℕ) : ℤ := rate F V * (V.card - t : ℕ)
def budget (F : Finset I) (V : Finset W) := max (fee F V 4) (2 * fee F V 5)
def bill (F : Finset I) (S : Finset W) (i : I) (a : A) : ℤ :=
  let P := slice S i a
  if P.card ≤ 3 then factor F P * ((free S i a).card - 8 : ℤ) else -budget F P

theorem fee_bound (hf : F.card = 4) (hi : i ∉ F) (h : Inside (insert i F) S)
    (a b : A) (t : ℕ) (hx : (slice S i b).card ≤ 81) :
    factor F (slice S i a) * (((sent (slice S i a) (slice S i b) i a).card : ℤ) - t)
      ≤ fee F (slice S i b) t := by
  have hs := sent_le (slice S i a) (slice S i b) i a
  unfold fee factor rate
  split_ifs with hd hb
  · have := plane_loss hf hi h a b hd hb
    omega
  all_goals omega

def limit (F : Finset I) (P Q : Finset W) :=
  if P.card ≤ 3 then fee F Q 5 else if Q.card ≤ 3 then fee F P 5
  else fee F P 4 + fee F Q 4

theorem bill_bound (hf : F.card = 4) (hi : i ∉ F) (h : Inside (insert i F) S)
    (hc : ∀ t, (slice S i t).card ≤ 81)
    (a b c : A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hs : (slice S i a).card ≤ 3) :
    bill F S i a ≤ limit F (slice S i b) (slice S i c) := by
  have h₁ := free_two S i a b c ab ac bc
  have h₂ := sent_le (slice S i a) (slice S i b) i a
  have h₃ := sent_le (slice S i a) (slice S i c) i a
  have h₄ := fee_bound hf hi h a b 4 (hc b)
  have h₅ := fee_bound hf hi h a c 4 (hc c)
  have h₆ := fee_bound hf hi h a b 5 (hc b)
  have h₇ := fee_bound hf hi h a c 5 (hc c)
  simp only [bill,limit,hs,↓reduceIte]
  unfold factor at *
  split_ifs at * <;> omega

theorem fee_small (h : P.card ≤ 3) : fee F P 5 = 0 := by
  simp [fee,Nat.sub_eq_zero_of_le (show P.card ≤ 5 by omega)]
theorem budget_nn (F : Finset I) (P : Finset W) : 0 ≤ budget F P := by
  apply le_trans _ (le_max_left _ _)
  unfold fee rate
  split <;> omega

theorem combined_bill (hf : F.card = 4) (hi : i ∉ F) (h : Inside (insert i F) S)
    (hc : ∀ t, (slice S i t).card ≤ 81) : (∑ a, bill F S i a) ≤ 0 := by
  have h₀ := bill_bound hf hi h hc 0 1 2 (by decide) (by decide) (by decide)
  have h₁ := bill_bound hf hi h hc 1 2 0 (by decide) (by decide) (by decide)
  have h₂ := bill_bound hf hi h hc 2 0 1 (by decide) (by decide) (by decide)
  have H (a : A) : ¬(slice S i a).card ≤ 3 → bill F S i a = -budget F (slice S i a) :=
    fun ha => by simp [bill,ha]
  have E (a : A) : (slice S i a).card ≤ 3 → fee F (slice S i a) 5 = 0 := fun ha => fee_small ha
  have B (a : A) : fee F (slice S i a) 4 ≤ budget F (slice S i a) ∧
      2 * fee F (slice S i a) 5 ≤ budget F (slice S i a) ∧ 0 ≤ budget F (slice S i a) :=
    ⟨le_max_left _ _,le_max_right _ _,budget_nn _ _⟩
  have b₀ := B 0
  have b₁ := B 1
  have b₂ := B 2
  have e₀ := E 0
  have e₁ := E 1
  have e₂ := E 2
  have x₀ := H 0
  have x₁ := H 1
  have x₂ := H 2
  rw [show (univ : Finset A) = {0,1,2} by decide,sum_insert (by decide),sum_pair (by decide)]
  by_cases h0 : (slice S i 0).card ≤ 3 <;> by_cases h1 : (slice S i 1).card ≤ 3 <;>
    by_cases h2 : (slice S i 2).card ≤ 3 <;>
    simp only [limit,h0,h1,h2,↓reduceIte,not_true_eq_false,not_false_eq_true,true_implies,false_implies] at h₀ h₁ h₂ e₀ e₁ e₂ x₀ x₁ x₂ <;> omega

theorem bill_nonpos (C : Finset W) (hf : F.card = 4) (hi : i ∉ F) :
    (∑ x : W, bill F (sectionCode C (insert i F) x) i (x i)) ≤ 0 := by
  have e := (swapSymbol i).sum_comp
    (fun t : W × A => bill F (sectionCode C (insert i F) t.1) i t.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [swapSymbol, Equiv.coe_fn_mk, section_swap (mem_insert_self i F),sum_const,
    card_univ,nsmul_eq_mul] at e
  rw [← mul_sum] at e
  have hc (x : W) (t : A) : (slice (sectionCode C (insert i F) x) i t).card ≤ 81 := by
    have ht := section_slice C (Function.update x i t) hi
    rw [section_swap (mem_insert_self i F),Function.update_self] at ht
    rw [ht]
    refine le_trans (card_le_card (show sectionCode C F (Function.update x i t) ⊆
        tile F (Function.update x i t) from fun _ hz => (mem_filter.mp hz).2)) ?_
    rw [tile_card,hf]
    decide
  have hb := sum_nonpos (s := (univ : Finset W))
    (fun x _ => combined_bill hf hi (section_inside C (insert i F) x) (hc x))
  change (3 : ℤ) * _ = _ at e
  omega

theorem six_axes (hf : F.card = 4) : (univ \ F).card = 6 := by
  rw [card_sdiff_of_subset (subset_univ _),hf,card_univ]
  simp [I]

theorem demand {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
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

theorem budget_eq (F : Finset I) (P : Finset W) :
    (tax P.card (decide (Dense F P)) : ℤ) = 6 * budget F P := by
  unfold tax budget fee rate
  simp only [decide_eq_true_eq]
  split <;> omega

theorem bill_total (C : Finset W) (x : W) (hf : F.card = 4)
    (cov : CoveringCode.IsCovering 1 C) :
    debit F (sectionCode C F x) ≤
      ∑ i ∈ univ \ F, bill F (sectionCode C (insert i F) x) i (x i) := by
  let P := sectionCode C F x
  have h : (∑ i ∈ univ \ F, bill F (sectionCode C (insert i F) x) i (x i)) =
      ∑ i ∈ univ \ F, if P.card ≤ 3 then factor F P *
        (((free (sectionCode C (insert i F) x) i (x i)).card : ℤ) - 8) else -budget F P :=
    sum_congr rfl fun _ hi => by simp only [bill,P,section_slice C x (mem_sdiff.mp hi).2]
  rw [h]
  change debit F P ≤ _
  by_cases hp : P.card ≤ 3
  · simp only [debit,hp,↓reduceIte]
    rw [← mul_sum,sum_sub_distrib,← Nat.cast_sum,sum_const,six_axes hf,nsmul_eq_mul]
    have ht := demand cov hf x
    unfold factor P
    split <;> omega
  simp only [debit,hp,↓reduceIte,budget_eq]
  rw [sum_const,six_axes hf,nsmul_eq_mul]
  omega

theorem debit_nonpos {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hf : F.card = 4) : (∑ x : W, debit F (sectionCode C F x)) ≤ 0 := by
  have h := sum_le_sum (s := (univ : Finset W)) (fun x _ => bill_total C x hf cov)
  rw [sum_comm (s := (univ : Finset W)) (t := univ \ F)] at h
  have hn := sum_nonpos (s := univ \ F)
    (fun _ hi => bill_nonpos C hf (mem_sdiff.mp hi).2)
  omega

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

def localFloor (g y m : ℕ) : ℤ :=
  let h := min 20 (min (g-1) (y-2))
  let t := min 12 (min g y-2)
  if m = 0 then 9909 - 2569 * (min g y : ℕ)
  else if m = 1 then 5336 - (1820 * (h : ℤ) + 119 * min h 8)
  else if m = 2 then -(((378 * t + 49 * min t 6) - 690 : ℕ) : ℤ)
  else 0

theorem lower_layer (S : Finset W) (i : I) (a : A) (g y : ℕ)
    (ht : (proj S i a).card ≤ min g y)
    (hf : (slice S i a).card = 1 → (free S i a).card ≤ min (g-1) (y-2)) :
    localFloor g y (slice S i a).card ≤ charge S i a := by
  have bound (p : W → Prop) [DecidablePred p] (h : ∀ z, p z → lone (slice S i a) 2 z)
      (b : ℕ) : hit (proj S i a) p b ≤ min b (free S i a).card :=
    min_le_min le_rfl (card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,h z (mem_filter.mp hz).2⟩))
  have h1 := bound _ (fun _ h => h) 20
  have h2 := bound (lone (slice S i a) 3) (fun _ h _ hm => Nat.le_trans (by decide : 2 ≤ 3) (h _ hm)) 8
  have h3 := bound (either (slice S i a)) (fun _ h => h.1) 12
  have h4 := bound (both (slice S i a)) (fun _ h _ hm => (h _ hm).ge) 6
  have hc := free_le S i a
  unfold localFloor charge layer
  dsimp only
  by_cases he : (slice S i a).card = 0
  · simp only [he, ↓reduceIte]
    omega
  by_cases hs : (slice S i a).card = 1
  · simp only [ite_eq_right he, ite_eq_left hs]
    have := hf hs
    omega
  simp only [ite_eq_right he, ite_eq_right hs]
  by_cases hp : good (slice S i a)
  · have := hp.1
    rw [ite_eq_left this, ite_eq_left hp]
    omega
  rw [ite_eq_right hp]
  split <;> omega

theorem sum_costs (a b c v h t : ℕ) :
    ((a*9909 + b*5336 : ℕ) : ℤ) -
    ((a*(2569*v)+b*(1820*h+119*min h 8)+c*(378*t+49*min t 6-690) : ℕ) : ℤ) =
    a * (9909 - 2569 * (v : ℤ)) + b * (5336 - (1820 * (h : ℤ) + 119 * min h 8)) +
      c * (-((378*t+49*min t 6-690 : ℕ) : ℤ)) := by
  generalize min h 8 = x
  generalize 378*t+49*min t 6-690 = z
  push_cast
  ring

theorem axis_eq (p : Row) (g y : ℕ) :
    (baseCost p : ℤ) - cost g p y =
      p.1 * localFloor g y 0 + p.2.1 * localFloor g y 1 + p.2.2 * localFloor g y 2 := by
  exact sum_costs p.1 p.2.1 p.2.2 (min g y) (min 20 (min (g-1) (y-2))) (min 12 (min g y-2))

theorem axis_floor (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card)
    (ab : i ≠ j) (ac : i ≠ k) (ad : i ≠ l) (bc : j ≠ k) (bd : j ≠ l) (cd : k ≠ l) :
    (baseCost (row S i) : ℤ) - cost (min S.card 27) (row S i) (room (row S j) (row S k) (row S l))
      ≤ score S i := by
  let g := min S.card 27
  let y := room (row S j) (row S k) (row S l)
  rw [axis_eq]
  refine le_trans (b := ∑ a, localFloor g y (slice S i a).card) ?_ ?_
  · rw [agg S i (localFloor g y) (by
      intro m hm
      simp [localFloor,show m ≠ 0 by omega,show m ≠ 1 by omega,show m ≠ 2 by omega])]
    exact le_rfl
  · apply sum_le_sum
    intro a _
    obtain ⟨h1,h2⟩ := projection_bounds h hg ab ac ad bc bd cd a
    exact lower_layer S i a g y h1 h2

set_option maxHeartbeats 5000000 in
theorem sweep0 : sweep (choices 5) [5,6] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep1 : sweep (choices 7) [7,8,9] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep2 : sweep (choices 10) [10,11,12] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep3 : sweep (choices 13) [13,14,15] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep4 : sweep (choices 16) [16,17,18] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep5 : sweep (choices 19) [19,20,21] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep6 : sweep (choices 22) [22,23,24] = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem sweep7 : sweep (choices 25) [25,26,27] = true := by decide +kernel

theorem largeTable : (testGroups.all fun t => sweep (choices (t.headD 0)) t) = true := by
  simp only [testGroups,List.all_cons,List.headD_cons,sweep0,sweep1,sweep2,sweep3,sweep4,sweep5,sweep6,sweep7,List.all_nil,Bool.and_self]

theorem large_ok (g : ℕ) (p q r s : Row) (h : 5 ≤ g) (hh : g ≤ 27)
    (hp : p ∈ choices g) (hq : q ∈ choices g) (hr : r ∈ choices g) (hs : s ∈ choices g)
    (u : key p ≤ key q) (v : key q ≤ key r) (w : key r ≤ key s) :
    largeTest g p q r s = true := by
  have hmem : ((List.range 28).all fun x => decide (5 ≤ x →
      ∃ t ∈ testGroups, x ∈ t ∧ choices (t.headD 0) = choices x)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hmem
  obtain ⟨t,ht,hg,hc⟩ := hmem g (by omega) h
  have h₀ := List.all_eq_true.mp largeTable t ht
  rw [hc] at h₀
  simp only [sweep,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h₀
  exact (((h₀ p hp q hq).resolve_left (not_lt.mpr u) r hr).resolve_left (not_lt.mpr v)
    s hs).resolve_left (not_lt.mpr w) g hg

theorem tax_bound (hg : 5 ≤ S.card) (hm : l ∈ F) (hn : k ∈ F) (hne : k ≠ l) :
    35884 * (min S.card 27 : ℕ) - (tax (min S.card 27)
      (decide (7 * width (row S l) * width (row S k) < min S.card 27)) : ℤ) ≤
    35884 * (S.card : ℤ) + debit F S := by
  have hi : 7 * width (row S l) * width (row S k) < min S.card 27 → Dense F S :=
    fun h => ⟨l,hm,k,hn,hne.symm,lt_of_lt_of_le h (min_le_left _ _)⟩
  rw [debit,ite_eq_right (show ¬ S.card ≤ 3 by omega)]
  unfold tax
  simp only [decide_eq_true_eq]
  by_cases hd : Dense F S
  · simp only [hd,↓reduceIte]
    split <;> omega
  · simp only [hd,mt hi hd,↓reduceIte]
    omega

theorem large_bound (hf : F.card = 4) (h : Inside F S) (hg : 5 ≤ S.card) :
    141321 ≤ 35884 * (S.card : ℤ) + debit F S + ∑ i ∈ F, score S i := by
  obtain ⟨i,j,k,l,a,b,c,d,e,f,rfl,u,v,w⟩ := ordered hf (fun i => key (row S i))
  have hi := axis_floor h hg a b c d e f
  have hj := axis_floor (show Inside {j,i,k,l} S by rw [insert_comm]; exact h) hg a.symm d e b c f
  have hk := axis_floor (show Inside {k,i,j,l} S by
    rw [insert_comm k,insert_comm k]; exact h) hg b.symm d.symm f a c e
  have hl := axis_floor (show Inside {l,i,j,k} S by
    rw [insert_comm l,insert_comm l,show ({l,k} : Finset I) = {k,l} by exact pair_comm _ _]
    exact h) hg c.symm e.symm f.symm a b d
  have ht := tax_bound (F := {i,j,k,l}) hg (by simp : l ∈ ({i,j,k,l} : Finset I)) (by simp) f
  have ht' := large_ok _ _ _ _ _ (by omega) (min_le_right _ _) (row_mem hg i) (row_mem hg j)
    (row_mem hg k) (row_mem hg l) u v w
  rw [largeTest,decide_eq_true_eq] at ht'
  rw [sum4 (score S) a b c d e f]
  omega

def idx (g : ℕ) := List.range g

def bit (x y : ℕ) := if x = y then 0 else 1

def digit (c r : ℕ) := (c / 3^r) % 3

def dist (p q r s x y : ℕ) :=
  bit (digit p x) (digit p y) + bit (digit q x) (digit q y) +
  bit (digit r x) (digit r y) + bit (digit s x) (digit s y)

def blocks (g c a : ℕ) := (idx g).filter fun r => digit c r == a

def line (g : ℕ) (d : ℕ → ℕ → ℕ) : List ℕ → ℤ
  | [] => 367 * (27 - 7 * (g : ℤ))
  | [x] => 5336 - 7 * (((idx g).map fun y =>
      if d y x = 4 then (277 : ℕ) else if d y x = 3 then 260 else 0).sum : ℕ)
  | [x,y] => if d x y = 3 then 690 - 7 * (((idx g).map fun z =>
      if d z x = 3 then (if d z y = 3 then (61 : ℕ) else if d z y = 4 then 54 else 0)
      else if d z x = 4 && d z y = 3 then 54 else 0).sum : ℕ)
    else 0
  | _ => 0

def col (g : ℕ) (d : ℕ → ℕ → ℕ) (c : ℕ) :=
  line g d (blocks g c 0) + line g d (blocks g c 1) + line g d (blocks g c 2)

def distinct (g : ℕ) (d : ℕ → ℕ → ℕ) : Bool :=
  (idx g).all fun x => (idx x).all fun y => d x y != 0

def diagonal (p q r s : ℕ) := p = 21 ∧ q = 21 ∧ r = 21 ∧ s = 21
instance (p q r s : ℕ) : Decidable (diagonal p q r s) := by unfold diagonal; infer_instance

def smallTest (g p q r s : ℕ) : Bool :=
  let d := dist p q r s
  let f : ℤ := if g = 3 ∧ diagonal p q r s then 2696 else 2683
  !distinct g d || decide (141321 ≤ 35884 * (g : ℤ) +
    (if g ≤ 3 then f * (33 - 9 * (g : ℤ)) else 0) +
    (col g d p + col g d q + col g d r + col g d s))

def cols : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0]
  | 2 => [0,3]
  | 3 => [0,3,9,12,21]
  | _ => [0,3,9,12,21,27,30,36,39,48,57,63,66,75]

def scan (L : List ℕ) (test : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  L.all fun p => L.all fun q => decide (p > q) ||
    L.all fun r => decide (q > r) || L.all fun s => decide (r > s) || test p q r s

/-! Small faces. Index the words by the integers below g. A column is a
base-three number, least significant digit first. The following two tiny
tables cover all symbol renamings and all prefixes of columns. -/

def ren : List Cube := [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]
def colour (t : Cube) (a : A) : A :=
  if a = 0 then t.1 else if a = 1 then t.2.1 else t.2.2

theorem colours (t : Cube) (h : t ∈ ren) : Function.Injective (colour t) := by
  have H : ∀ t ∈ ren, ∀ a b : A, colour t a = colour t b → a = b := by decide +kernel
  exact fun a b => H t h a b

set_option maxHeartbeats 2000000 in
theorem renameTable : ∀ a b c d : A, ∃ t ∈ ren, ∃ p ∈ cols 4,
    digit p 0 = (colour t a).val ∧ digit p 1 = (colour t b).val ∧
    digit p 2 = (colour t c).val ∧ digit p 3 = (colour t d).val := by
  decide +kernel

theorem norm_col (g : ℕ) (hg : g ≤ 4) (v : ℕ → A) :
    ∃ c ∈ cols g, ∃ e : A ≃ A, ∀ r < g, digit c r = (e (v r)).val := by
  obtain ⟨t,ht,p,hp,h0,h1,h2,h3⟩ := renameTable (v 0) (v 1) (v 2) (v 3)
  have sub : ∀ m ∈ List.range 5, ∀ u ∈ cols 4, u % 3^m ∈ cols m ∧
      ∀ x ∈ idx m, digit (u % 3^m) x = digit u x := by decide +kernel
  obtain ⟨hc,hd⟩ := sub g (List.mem_range.mpr (by omega)) p hp
  let e := Equiv.ofBijective (colour t) (Finite.injective_iff_bijective.mp (colours t ht))
  refine ⟨_,hc,e,fun r hr => ?_⟩
  rw [hd _ (List.mem_range.mpr hr)]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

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

variable {v₀ : ℕ → W} {D : ℕ → ℕ → ℕ}
def represents (S : Finset W) (v : ℕ → W) (D : ℕ → ℕ → ℕ) :=
  ∀ x < S.card, ∀ y < S.card, D x y = hammingDist (v x) (v y)

theorem distinct_of (hv : enumeration S v₀) (hd : represents S v₀ D) :
    distinct S.card D = true := by
  simp only [distinct,idx,List.all_eq_true,List.mem_range,bne_iff_ne]
  intro x hx y hy
  rw [hd _ hx _ (by omega)]
  intro he
  have hxy := hammingDist_eq_zero.mp he
  have := hv.1 (mem_range.mpr hx) (mem_range.mpr (show y < S.card by omega)) hxy
  omega

theorem update_dist (x z : W) (i : I) :
    hammingDist (Function.update z i (x i)) x =
      hammingDist z x - (if z i = x i then 0 else 1) := by
  have h : (univ.filter fun j => Function.update z i (x i) j ≠ x j) =
      (univ.filter fun j => z j ≠ x j).erase i := by
    ext j
    by_cases he : j = i
    · simp [he]
    simp [he]
  rw [hammingDist,h,hammingDist]
  split
  · rename_i he
    simp [erase_eq_of_notMem,he]
  · rename_i he
    rw [card_erase_of_mem (by simp [he])]

theorem debit_hit (S : Finset W) (i : I) (a : A) (p : W → Prop)
    [DecidablePred p] (b : ℕ) :
    hit (proj S i a) p b ≤ ∑ z ∈ S, if p (Function.update z i a) then (1:ℕ) else 0 := by
  rw [sum_boole,Nat.cast_id]
  refine (min_le_right _ _).trans (le_trans (card_le_card ?_) (proj_le _ i a))
  intro w hw
  obtain ⟨hu,hp⟩ := mem_filter.mp hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hp⟩,rfl⟩

theorem singleton_debit (hx : slice S i a = {x}) (hmax : ∀ z ∈ S, ∀ u ∈ S, hammingDist z u ≤ 4) :
    260 * hit (proj S i a) (lone {x} 2) 20 + 17 * hit (proj S i a) (lone {x} 3) 8 ≤
      ∑ z ∈ S, if hammingDist z x = 4 then 277 else if hammingDist z x = 3 then 260 else 0 := by
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (debit_hit S i a (lone {x} 2) 20))
    (Nat.mul_le_mul_left _ (debit_hit S i a (lone {x} 3) 8))) ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  obtain ⟨hxS,h⟩ := mem_slice.mp (show x ∈ slice S i a by simp [hx])
  have h1 := hmax z hz _ hxS
  by_cases he : z i = a
  · have he' := show z ∈ slice S i a from mem_slice.mpr ⟨hz,he⟩
    rw [hx, mem_singleton] at he'
    subst z
    simp [lone,← h]
  have hu := update_dist x z i
  rw [h,ite_eq_right he] at hu
  simp [lone,hu]
  split_ifs <;> omega

theorem pair_debit (hx : slice S i a = {x,y}) (hmax : ∀ z ∈ S, ∀ u ∈ S, hammingDist z u ≤ 4) :
    54 * hit (proj S i a) (either {x,y}) 12 + 7 * hit (proj S i a) (both {x,y}) 6 ≤
      ∑ z ∈ S, if hammingDist z x = 3 then
        (if hammingDist z y = 3 then 61 else if hammingDist z y = 4 then 54 else 0)
        else if hammingDist z x = 4 && hammingDist z y = 3 then 54 else 0 := by
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (debit_hit S i a (either {x,y}) 12))
    (Nat.mul_le_mul_left _ (debit_hit S i a (both {x,y}) 6))) ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  obtain ⟨hxS,h⟩ := mem_slice.mp (show x ∈ slice S i a by simp [hx])
  obtain ⟨hyS,h'⟩ := mem_slice.mp (show y ∈ slice S i a by simp [hx])
  have h1 := hmax z hz _ hxS
  have h2 := hmax z hz _ hyS
  by_cases he : z i = a
  · have he' := show z ∈ slice S i a from mem_slice.mpr ⟨hz,he⟩
    rw [hx, mem_insert,mem_singleton] at he'
    rw [← he, Function.update_eq_self]
    rcases he' with rfl|rfl <;> simp [either,lone,both]
  have hu := update_dist x z i
  have hv := update_dist y z i
  rw [h,ite_eq_right he] at hu
  rw [h',ite_eq_right he] at hv
  simp [either,lone,both,hu,hv]
  split_ifs <;> omega

theorem max_dist (h : Inside F S) (hf : F.card = 4) (x : W) (hx : x ∈ S) (y : W) (hy : y ∈ S) :
    hammingDist x y ≤ 4 := by
  apply le_trans _ hf.le
  exact card_le_card fun m hm => by by_contra hn; exact (mem_filter.mp hm).2 (h x hx y hy m hn)

theorem sum_rows (hv : enumeration S v₀) (f : W → ℕ) :
    (∑ z ∈ S, f z) = ((idx S.card).map fun r => f (v₀ r)).sum := by
  refine Eq.trans (b := ∑ z ∈ (range S.card).image v₀, f z) (by rw [hv.2]) ?_
  rw [sum_image hv.1,idx,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem is_good (hne : x ≠ y) : good {x,y} ↔ hammingDist x y = 3 := by
  simp [good,hne,hammingDist_comm y x]

theorem line_bound (hv : enumeration S v₀) (hd : represents S v₀ D)
    (hmax : ∀ z ∈ S, ∀ u ∈ S, hammingDist z u ≤ 4) (L : List ℕ)
    (sub : ∀ r ∈ L, r < S.card) (hc : (slice S i a).card = L.length)
    (hs : slice S i a = L.toFinset.image v₀) :
    line S.card D L ≤ charge S i a := by
  rw [charge]
  match L with
  | [] =>
    have h := proj_le S i a
    rw [line,layer, hc]
    simp only [List.length_nil,↓reduceIte]
    omega
  | [x] =>
    have hx := sub x (by simp)
    simp at hs
    have h := singleton_debit hs hmax
    rw [sum_rows hv] at h
    have e : ((idx S.card).map fun y =>
        if D y x = 4 then (277 : ℕ) else if D y x = 3 then 260 else 0) =
        ((idx S.card).map fun y => if hammingDist (v₀ y) (v₀ x) = 4 then 277
         else if hammingDist (v₀ y) (v₀ x) = 3 then 260 else 0) :=
      List.map_congr_left fun y hy => by rw [hd _ (List.mem_range.mp hy) _ hx]
    rw [line,e,layer,hc,hs]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_ne_zero,↓reduceIte]
    omega
  | [x,y] =>
    have hx := sub x (by simp)
    have hy := sub y (by simp)
    simp at hs
    have hne : v₀ x ≠ v₀ y := by
      intro he
      simp [hs,he] at hc
    have h := pair_debit hs hmax
    rw [sum_rows hv] at h
    rw [line,hd x hx y hy,layer,hc,hs]
    simp only [ite_eq_right (show [x,y].length ≠ 0 by simp),
      ite_eq_right (show [x,y].length ≠ 1 by simp),is_good hne]
    split_ifs
    · apply le_of_eq_of_le _ (show 690 - 7 * (((idx S.card).map fun z =>
          if hammingDist (v₀ z) (v₀ x) = 3 then
            (if hammingDist (v₀ z) (v₀ y) = 3 then (61:ℕ)
              else if hammingDist (v₀ z) (v₀ y) = 4 then 54 else 0)
          else if hammingDist (v₀ z) (v₀ x) = 4 && hammingDist (v₀ z) (v₀ y) = 3 then 54
          else 0).sum : ℕ) ≤ (_ : ℤ) from by omega)
      congr 4
      exact List.map_congr_left fun z hz => by
        rw [hd _ (List.mem_range.mp hz) _ hx,hd _ (List.mem_range.mp hz) _ hy]
    · exact le_rfl
  | x::y::z::xs =>
    have hl : 3 ≤ (slice S i a).card := by simp [hc]
    have hn : ¬ good (slice S i a) := fun h => by have := h.1; omega
    rw [line,layer,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right hn] <;> simp

theorem block_bound (hv : enumeration S v₀) (hd : represents S v₀ D)
    (hmax : ∀ z ∈ S, ∀ u ∈ S, hammingDist z u ≤ 4)
    (p : ℕ) (e : A ≃ A) (he : ∀ r < S.card, digit p r = (e (v₀ r i)).val) (b : A) :
    line S.card D (blocks S.card p b.val) ≤ charge S i (e.symm b) := by
  let L := blocks S.card p b.val
  have sub (r : ℕ) (hr : r ∈ L) : r < S.card :=
    List.mem_range.mp (List.mem_filter.mp hr).1
  have hs : slice S i (e.symm b) = L.toFinset.image v₀ := by
    ext x
    rw [mem_slice,show x ∈ S ↔ x ∈ (range S.card).image v₀ by rw [hv.2]]
    simp only [mem_image,mem_range,List.mem_toFinset,L,blocks,List.mem_filter,
      idx,List.mem_range,beq_iff_eq]
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,h⟩
      exact ⟨r,⟨hr,by rw [he r hr,h, e.apply_symm_apply]⟩,rfl⟩
    · rintro ⟨r,⟨hr,hd⟩,rfl⟩
      rw [he r hr] at hd
      exact ⟨⟨r,hr,rfl⟩,e.eq_symm_apply.mpr (Fin.ext hd)⟩
  apply line_bound hv hd hmax L sub _ hs
  rw [hs,card_image_of_injOn]
  · exact List.toFinset_card_of_nodup (List.nodup_range.filter _)
  exact hv.1.mono (fun r hr => mem_range.mpr (sub r (List.mem_toFinset.mp hr)))

theorem col_bound (hv : enumeration S v₀) (hd : represents S v₀ D)
    (hmax : ∀ z ∈ S, ∀ u ∈ S, hammingDist z u ≤ 4)
    (p : ℕ) (e : A ≃ A) (he : ∀ r < S.card, digit p r = (e (v₀ r i)).val) :
    col S.card D p ≤ score S i := by
  rw [score,← e.symm.sum_comp (charge S i),show (univ : Finset A) = {0,1,2} by decide,
    sum_insert (by decide),sum_pair (by decide),← add_assoc]
  have hh := block_bound hv hd hmax p e he
  exact add_le_add (add_le_add (hh 0) (hh 1)) (hh 2)

set_option maxHeartbeats 9000000 in
theorem allSmall : ([0,1,2,3,4].all fun g => scan (cols g) (smallTest g)) = true := by
  decide +kernel

theorem reads (hv : enumeration S v₀) (n : ℕ) (hn : n < S.card) : v₀ n ∈ S := by
  have hh := mem_image_of_mem v₀ (mem_range.mpr hn)
  rw [hv.2] at hh
  exact hh

theorem digit_bit (i : I) (c : ℕ) (e : A ≃ A)
    (h : ∀ r < S.card, digit c r = (e (v₀ r i)).val)
    {x y : ℕ} (hx : x < S.card) (hy : y < S.card) :
    bit (digit c x) (digit c y) = if v₀ x i = v₀ y i then 0 else 1 := by
  simp [bit,h _ hx,h _ hy,Fin.val_inj]

theorem full_col (hv : enumeration S v₀) (hg : S.card = 3)
    (e : A ≃ A) (he : ∀ r < S.card, digit 21 r = (e (v₀ r i)).val) :
    ∀ a : A, ∃ x ∈ S, x i = a := by
  intro a
  have hb : (e a).val < S.card := by rw [hg]; exact (e a).isLt
  refine ⟨_,reads hv _ hb,e.injective (Fin.ext ?_)⟩
  rw [← he _ hb]
  have H : ∀ b : A, digit 21 b.val = b.val := by decide +kernel
  exact H _

theorem small_bound (hf : F.card = 4) (h : Inside F S) (hg : S.card ≤ 4) :
    141321 ≤ 35884 * (S.card : ℤ) + debit F S + ∑ i ∈ F, score S i := by
  obtain ⟨v,hv⟩ := listing S
  choose c hc e he using fun i : I => norm_col S.card hg (fun n => v n i)
  obtain ⟨i,j,k,l,a,b,d,f,m,n,rfl,u,w,z⟩ := ordered hf c
  let D := dist (c i) (c j) (c k) (c l)
  have hd : represents S v D := by
    intro x hx y hy
    have eq : (univ.filter fun t => v x t ≠ v y t) =
        ({i,j,k,l} : Finset I).filter (fun t => v x t ≠ v y t) := by
      ext t
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun ht => ⟨by by_contra hn; exact ht (h _ (reads hv _ hx) _ (reads hv _ hy) t hn),
        ht⟩,And.right⟩
    unfold D dist
    rw [hammingDist, eq, card_filter,sum_insert (by simp [a,b,d]),sum_insert (by simp [f,m]),
      sum_pair n]
    simp only [digit_bit _ _ _ (he i) hx hy,digit_bit _ _ _ (he j) hx hy,
      digit_bit _ _ _ (he k) hx hy,digit_bit _ _ _ (he l) hx hy,ite_not,add_assoc]
  have hall := allSmall
  have hh : S.card ∈ [0,1,2,3,4] := by
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  have ht := List.all_eq_true.mp hall S.card hh
  simp only [scan,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  have ht' := (((ht _ (hc i) _ (hc j)).resolve_left (not_lt.mpr u) _ (hc k)).resolve_left
    (not_lt.mpr w) _ (hc l)).resolve_left (not_lt.mpr z)
  have hd' := distinct_of hv hd
  unfold D at hd'
  simp only [smallTest,hd',Bool.not_true,Bool.false_or,decide_eq_true_eq] at ht'
  have hmax := max_dist h hf
  have q (t : I) := col_bound hv hd hmax (c t) (e t) (he t)
  rw [sum4 (score S) a b d f m n]
  apply ht'.trans
  refine add_le_add (add_le_add le_rfl ?_) (add_le_add (add_le_add
    (add_le_add (q i) (q j)) (q k)) (q l))
  unfold debit
  split
  · rename_i hle
    have fc : (if S.card = 3 ∧ diagonal (c i) (c j) (c k) (c l) then (2696:ℤ) else 2683) ≤
        factor {i,j,k,l} S := by
      unfold factor
      split
      · rename_i hh'
        obtain ⟨h3,h1,h2,h4,h5⟩ := hh'
        have H : Diag {i,j,k,l} S := by
          refine ⟨h3,?_⟩
          intro t h₀
          have hh₀ (p : I) (hp : c p = 21) := full_col (i := p) hv h3 (e p) (hp ▸ he p)
          simp only [mem_insert,mem_singleton] at h₀
          rcases h₀ with rfl|rfl|rfl|rfl
          · exact hh₀ _ h1
          · exact hh₀ _ h2
          · exact hh₀ _ h4
          · exact hh₀ _ h5
        rw [ite_eq_left H]
      · split <;> decide
    exact mul_le_mul_of_nonneg_right fc (by omega)
  · rename_i h4
    have eq : S.card = 4 := by omega
    simp [tax,eq]

theorem face_bound (hf : F.card = 4) (h : Inside F S) :
    (0 : ℤ) ≤ (35884 * (S.card : ℤ) - 141321) + debit F S + ∑ i ∈ F, score S i := by
  have ht := (le_or_gt S.card 4).elim (small_bound hf h) (large_bound hf h)
  omega

public theorem lower_10_1 : LeapsInBounds.CoveringCode.LowerBound 3 10 1 2872 := by
  intro C cov
  have hh := sum_nonneg (s := directions 4) fun F hF =>
    sum_nonneg (s := (univ : Finset W)) fun x _ =>
      face_bound (mem_directions.mp hF) (section_inside C F x)
  have hb := scores_nonpos cov
  have hd := sum_nonpos (s := directions 4) fun _ hF => debit_nonpos cov (mem_directions.mp hF)
  simp only [sum_add_distrib] at hh
  have hu : 0 ≤ ∑ F ∈ directions 4, ∑ x : W,
      (35884 * ((sectionCode C F x).card : ℤ) - 141321) := by omega
  have hw : (univ : Finset W).card = 59049 := by
    rw [card_univ,Fintype.card_fun]
    simp [I,A]
  have hF : (directions 4).card = 210 := by
    rw [directions,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have e : (∑ F ∈ directions 4, ∑ x : W,
      (35884 * ((sectionCode C F x).card : ℤ) - 141321)) =
      ∑ _ ∈ directions 4, (35884 * ((C.card : ℤ) * 81) - 59049 * 141321) := by
    apply sum_congr rfl
    intro F h
    rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,section_sum,mem_directions.mp h,
      sum_const,hw,nsmul_eq_mul]
    simp
  rw [e,sum_const,hF,nsmul_eq_mul] at hu
  omega

end LeapsInBounds.Proofs.TernaryCoveringFourFace10
