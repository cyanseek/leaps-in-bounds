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
# A radius-one cover of the ternary nine-cube needs at least 1083 words

For the section S of the code on a four-dimensional face, we prove

  9696 |S| + (sum of the four axis scores) ≥ 43200.

Each score adds up three slice charges. A point of a slice at distance
at least two from all its codewords is a hole. Give all holes weight
192 in an empty slice. For one word use 260 or 288 according to distance.
For two words at distance two use 31 for distances (2,3) and 8 for (3,3).
For two words at distance three use 24 for (2,2) and 32 for (2,3).
All other weights vanish. Subtract six times the weight of each hole hit
by projection, counting distinct points. Every three-face has six outside
directions and each hole must be hit from at least one of them. Thus the
sum of the scores over all faces is nonpositive.

For sections of size at least eight, bounding projection sizes by deleting
rare symbols suffices. We check the remaining small sections directly after
sorting the columns, taking least representatives under row and symbol
permutations, and discarding prefixes improved by a transposition.
Bit masks track the first representative of each projected point.
All finite checks use kernel reduction.

Summing the inequality gives 9696 |C| ≥ 243 · 43200, hence |C| ≥ 1083.
-/

open Finset

namespace LeapsInBounds.Proofs.TernaryCoveringFourFace9

abbrev I := Fin 9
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

def mix (P : Finset W) (z : W) :=
  (∃ x ∈ P, hammingDist z x = 2) ∧ ∃ y ∈ P, hammingDist z y = 3

instance (P : Finset W) (r : ℕ) : DecidablePred (lone P r) :=
  fun z => by unfold lone; infer_instance
instance (P : Finset W) (d : ℕ) : Decidable (good P d) := by unfold good; infer_instance
instance (P : Finset W) : DecidablePred (mix P) := fun z => by unfold mix; infer_instance

def groupHit (P : Finset W) (t : ℕ) (z : W) :=
  mix P z ∨ ∀ x ∈ P, hammingDist z x = t
instance (P : Finset W) (t : ℕ) : DecidablePred (groupHit P t) :=
  fun z => by unfold groupHit; infer_instance

def layer (P T : Finset W) : ℤ :=
  if P.card = 0 then 5184 - 1152 * (T.card : ℤ)
  else if P.card = 1 then 5424 - 1560 * (hit T (lone P 2) 20 : ℤ) - 168 * hit T (lone P 3) 8
  else if good P 2 then 264 - 48 * (hit T (groupHit P 3) 10 : ℤ) - 138 * hit T (mix P) 8
  else if good P 3 then 336 - 144 * (hit T (groupHit P 2) 12 : ℤ) - 48 * hit T (mix P) 6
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

def mixed (u v : ℕ) := (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
instance (u v : ℕ) : Decidable (mixed u v) := by unfold mixed; infer_instance

theorem mix_two (z x y : W) : mix {x,y} z ↔ mixed (hammingDist z x) (hammingDist z y) := by
  simp [mix,mixed]
  omega

theorem pairCount (hj : J.card = 3) (hu : u ∈ tile J x) (hv : v ∈ tile J x)
    (hd : hammingDist u v = 2 ∨ hammingDist u v = 3) :
    (if hammingDist u v = 2 then 8 else 6) ≤ ((tile J x).filter (mix {u,v})).card := by
  obtain ⟨b,hb,f,inj,h⟩ := chart hj hu hv
  have H : ∀ q : Cube, dc orig q = 2 ∨ dc orig q = 3 →
      (if dc orig q = 2 then 8 else 6) ≤
      (univ.filter fun p : Cube => mixed (dc p orig) (dc p q)).card := by decide +kernel
  have hc := H b (by rwa [hb])
  rw [hb] at hc
  refine hc.trans (card_le_card_of_injOn f ?_ inj.injOn)
  intro p hp
  refine mem_filter.mpr ⟨(h p).1,?_⟩
  rw [mix_two,(h p).2.1,(h p).2.2]
  exact (mem_filter.mp hp).2

theorem mix_hole (hp : P.card = 2) (z : W) (hz : mix P z) : lone P 2 z := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp hp
  rw [mix_two,mixed] at hz
  simp [lone]
  omega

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

theorem groupCount (hj : J.card = 3) (hu : u ∈ tile J x) (hv : v ∈ tile J x)
    (hd : hammingDist u v = 2 ∨ hammingDist u v = 3) :
    (if hammingDist u v = 2 then 10 else 12) ≤
    ((tile J x).filter (groupHit {u,v} (if hammingDist u v = 2 then 3 else 2))).card := by
  obtain ⟨b,hb,f,inj,h⟩ := chart hj hu hv
  have H : ∀ q : Cube, dc orig q = 2 ∨ dc orig q = 3 →
      (if dc orig q = 2 then 10 else 12) ≤
      (univ.filter fun p : Cube => mixed (dc p orig) (dc p q) ∨
        (dc p orig = (if dc orig q = 2 then 3 else 2) ∧
        dc p q = (if dc orig q = 2 then 3 else 2))).card := by decide +kernel
  have hc := H b (by rwa [hb])
  rw [hb] at hc
  refine hc.trans (card_le_card_of_injOn f ?_ inj.injOn)
  intro p hp
  refine mem_filter.mpr ⟨(h p).1,?_⟩
  simp [groupHit,mix_two,(h p).2.1,(h p).2.2]
  exact (mem_filter.mp hp).2

theorem group_hole (hp : P.card = 2) {t : ℕ} (ht : 2 ≤ t) (z : W) (hz : groupHit P t z) :
    lone P 2 z := by
  rcases hz with hm|he
  · exact mix_hole hp z hm
  · exact fun _ hx => ht.trans (he _ hx).ge

theorem exists_pair {d : ℕ} (h : good P d) (hpos : 0 < d) : ∃ u v, P = {u,v} ∧ hammingDist u v = d := by
  obtain ⟨hc,u,hu,v,hv,hd⟩ := h
  have hn : u ≠ v := by rintro rfl; simp at hd; omega
  refine ⟨u,v,(eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv)) ?_).symm,hd⟩
  simp [hc,hn]

theorem fixed_directions (hj : J.card = 3) : (univ \ J).card = 6 := by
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
    rw [sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,← mul_sum,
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
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,
      ← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum]
    omega
  by_cases hp2 : good (sectionCode C J x) 2
  · obtain ⟨u,v,huv,hd⟩ := exists_pair hp2 (by decide)
    have hc := pairCount hj
      (show u ∈ tile J x from (mem_filter.mp (show u ∈ sectionCode C J x by simp [huv])).2)
      (show v ∈ tile J x from (mem_filter.mp (show v ∈ sectionCode C J x by simp [huv])).2)
      (.inl hd)
    rw [← huv,hd] at hc
    norm_num at hc
    have hd' := groupCount hj
      (show u ∈ tile J x from (mem_filter.mp (show u ∈ sectionCode C J x by simp [huv])).2)
      (show v ∈ tile J x from (mem_filter.mp (show v ∈ sectionCode C J x by simp [huv])).2)
      (.inl hd)
    rw [← huv,hd] at hd'
    norm_num at hd'
    have h₁ := need cov _ _ hc (mix_hole hp2.1)
    have h₂ := need cov (groupHit (sectionCode C J x) 3) 10 hd' (group_hole hp2.1 (by decide : 2 ≤ 3))
    simp only [layer,he,hs,hp2,↓reduceIte]
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,
      ← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum]
    omega
  by_cases hp3 : good (sectionCode C J x) 3
  · obtain ⟨u,v,huv,hd⟩ := exists_pair hp3 (by decide)
    have hc := pairCount hj
      (show u ∈ tile J x from (mem_filter.mp (show u ∈ sectionCode C J x by simp [huv])).2)
      (show v ∈ tile J x from (mem_filter.mp (show v ∈ sectionCode C J x by simp [huv])).2)
      (.inr hd)
    rw [← huv,hd] at hc
    norm_num at hc
    have hd' := groupCount hj
      (show u ∈ tile J x from (mem_filter.mp (show u ∈ sectionCode C J x by simp [huv])).2)
      (show v ∈ tile J x from (mem_filter.mp (show v ∈ sectionCode C J x by simp [huv])).2)
      (.inr hd)
    rw [← huv,hd] at hd'
    norm_num at hd'
    have h₁ := need cov _ _ hc (mix_hole hp3.1)
    have h₂ := need cov (groupHit (sectionCode C J x) 2) 12 hd' (group_hole hp3.1 (by decide : 2 ≤ 2))
    simp only [layer,he,hs,hp2,hp3,↓reduceIte]
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,fixed_directions hj,nsmul_eq_mul,
      ← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum]
    omega
  simp [layer,he,hs,hp2,hp3]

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

def baseCost (p : Row) := p.1 * 5184 + p.2.1 * 5424
def cost (g : ℕ) (p : Row) (y : ℕ) :=
  let v := min g y
  let h := min 20 (min (g-1) (y-2))
  let t := v-2
  p.1 * (1152 * v) + p.2.1 * (1560 * h + 168 * min h 8) +
    p.2.2 * max (48 * min t 10 + 138 * min t 8 - 264) (144 * min t 12 + 48 * min t 6 - 336)

def largeTest (g : ℕ) (p q r s : Row) : Bool :=
  decide (43200 +
    cost g p (room q r s) + cost g q (room p r s) +
    cost g r (room p q s) + cost g s (room p q r) ≤
    9696 * g + baseCost p + baseCost q + baseCost r + baseCost s)

def rows : List Row :=
  [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(1,0,0),(1,0,1),(1,1,0),(2,0,0)]

def choices (g : ℕ) : List Row :=
  if g ≤ 6 then (0,0,3) :: (0,1,2) :: rows else rows

def sweep (L : List Row) (G : List ℕ) : Bool :=
  L.all fun p => L.all fun q => decide (key p > key q) ||
    L.all fun r => decide (key q > key r) ||
      L.all fun s => decide (key r > key s) || G.all (fun g => largeTest g p q r s)

def testGroups : List (List ℕ) :=
  [[8,9],[10,11,12],[13,14,15],[16,17,18],[19,20,21],[22,23,24],[25,26,27]]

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

def localFloor (g y m : ℕ) : ℤ :=
  let h := min 20 (min (g-1) (y-2))
  let t := min g y-2
  if m = 0 then 5184 - 1152 * (min g y : ℕ)
  else if m = 1 then 5424 - (1560 * (h : ℤ) + 168 * min h 8)
  else if m = 2 then -((max (48 * min t 10 + 138 * min t 8 - 264) (144 * min t 12 + 48 * min t 6 - 336) : ℕ) : ℤ)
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
  by_cases hp : good (slice S i a) 2
  · have h3 := bound _ (mix_hole hp.1) 8
    have h5 := bound _ (group_hole hp.1 (by decide : 2 ≤ 3)) 10
    rw [ite_eq_left hp.1,ite_eq_left hp]
    have := hp.1
    omega
  rw [ite_eq_right hp]
  by_cases hq : good (slice S i a) 3
  · have h4 := bound _ (mix_hole hq.1) 6
    have h6 := bound _ (group_hole hq.1 (by decide : 2 ≤ 2)) 12
    rw [ite_eq_left hq.1,ite_eq_left hq]
    have := hq.1
    omega
  rw [ite_eq_right hq]
  split <;> omega

theorem sum_costs (a b c v h t : ℕ) :
    ((a*5184 + b*5424 : ℕ) : ℤ) -
    ((a*(1152*v)+b*(1560*h+168*min h 8)+c*(max (48 * min t 10 + 138 * min t 8 - 264) (144 * min t 12 + 48 * min t 6 - 336)) : ℕ) : ℤ) =
    a * (5184 - 1152 * (v : ℤ)) + b * (5424 - (1560 * (h : ℤ) + 168 * min h 8)) +
      c * (-((max (48 * min t 10 + 138 * min t 8 - 264) (144 * min t 12 + 48 * min t 6 - 336) : ℕ) : ℤ)) := by
  generalize min h 8 = x
  generalize max (48 * min t 10 + 138 * min t 8 - 264) (144 * min t 12 + 48 * min t 6 - 336) = z
  push_cast
  ring

theorem axis_eq (p : Row) (g y : ℕ) :
    (baseCost p : ℤ) - cost g p y =
      p.1 * localFloor g y 0 + p.2.1 * localFloor g y 1 + p.2.2 * localFloor g y 2 := by
  exact sum_costs p.1 p.2.1 p.2.2 (min g y) (min 20 (min (g-1) (y-2))) (min g y-2)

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

theorem from_large (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card)
    (a : i ≠ j) (b : i ≠ k) (c : i ≠ l) (d : j ≠ k) (e : j ≠ l) (f : k ≠ l)
    (ht : largeTest (min S.card 27) (row S i) (row S j) (row S k) (row S l) = true) :
    43200 ≤ 9696 * (S.card : ℤ) + ∑ m ∈ ({i,j,k,l} : Finset I), score S m := by
  have hi := axis_floor h hg a b c d e f
  have hj := axis_floor (show Inside {j,i,k,l} S by rw [insert_comm]; exact h) hg a.symm d e b c f
  have hk := axis_floor (show Inside {k,i,j,l} S by
    rw [insert_comm k,insert_comm k]; exact h) hg b.symm d.symm f a c e
  have hl := axis_floor (show Inside {l,i,j,k} S by
    rw [insert_comm l,insert_comm l,show ({l,k} : Finset I) = {k,l} by exact pair_comm _ _]
    exact h) hg c.symm e.symm f.symm a b d
  rw [largeTest,decide_eq_true_eq] at ht
  rw [sum4 (score S) a b c d e f]
  omega

set_option maxHeartbeats 5000000 in
theorem sweep0 : sweep (choices 8) [8,9] = true := by decide +kernel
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

theorem large_ok (g : ℕ) (p q r s : Row) (h : 8 ≤ g) (hh : g ≤ 27)
    (hp : p ∈ choices g) (hq : q ∈ choices g) (hr : r ∈ choices g) (hs : s ∈ choices g)
    (u : key p ≤ key q) (v : key q ≤ key r) (w : key r ≤ key s) :
    largeTest g p q r s = true := by
  have hmem : ((List.range 28).all fun x => decide (8 ≤ x →
      ∃ t ∈ testGroups, x ∈ t ∧ choices (t.headD 0) = choices x)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hmem
  obtain ⟨t,ht,hg,hc⟩ := hmem g (by omega) h
  have h₀ := List.all_eq_true.mp largeTable t ht
  rw [hc] at h₀
  simp only [sweep,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h₀
  exact (((h₀ p hp q hq).resolve_left (not_lt.mpr u) r hr).resolve_left (not_lt.mpr v)
    s hs).resolve_left (not_lt.mpr w) g hg

theorem large_bound (hf : F.card = 4) (h : Inside F S) (hg : 8 ≤ S.card) :
    43200 ≤ 9696 * (S.card : ℤ) + ∑ i ∈ F, score S i := by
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
  | 7, (2,0,0) => [(0,0,2097151)]
  | 7, (1,1,0) => [(1,0,2063284),(3,1,2029418),(9,6,1961689),(27,56,1826247),(81,960,1555519),(243,31744,1016831),(364,2064384,32767)]
  | 7, (1,0,1) => [(4,0,1995553),(10,4,1927826),(12,3,1893964),(28,48,1792396),(30,41,1758546),(36,30,1690849),(82,896,1521780),(84,833,1488042),(90,710,1420569),(108,504,1285639),(121,0,1049599),(244,63488,985012),(246,95233,953194),(252,158726,889561),(270,285752,762311),(283,507904,539711),(324,1589184,507967),(337,1810944,286151),(355,1937696,159449),(361,2001044,96106),(363,2032715,64436)]
  | 7, (0,2,0) => [(5,0,1995553),(11,4,1927826),(15,3,1893964),(29,48,1792396),(33,41,1758546),(45,30,1690849),(83,896,1521780),(87,833,1488042),(99,710,1420569),(135,504,1285639),(245,30720,985012),(249,29697,953194),(261,27654,889561),(297,23608,762311),(365,2031616,64436),(367,1998849,96106),(373,1933318,159449),(391,1802296,286151),(405,16320,507967),(445,1541056,539711),(485,1047552,1049599)]
  | 7, (1,0,0) => [(13,0,1860103),(31,32,1724697),(37,20,1657002),(39,11,1623156),(40,0,1589311),(85,768,1454305),(91,644,1386834),(93,579,1353100),(94,512,1319367),(109,432,1251916),(111,361,1218194),(112,288,1184473),(117,222,1150753),(118,148,1117034),(120,75,1083316),(247,126976,921377),(253,190468,857746),(255,222211,825932),(256,253952,794119),(271,317488,730508),(273,349225,698706),(274,380960,666905),(279,412702,635105),(280,444436,603306),(282,476171,571508),(325,1620864,476276),(327,1652545,444586),(328,1684224,412897),(333,1715910,381209),(334,1747588,349522),(336,1779267,317836),(351,1842680,254471),(352,1874352,222796),(354,1906025,191122),(360,1969374,127777)]
  | 7, (0,1,1) => [(14,0,1860100),(16,1,1860098),(17,6,1860097),(32,32,1724688),(34,33,1724680),(35,56,1724673),(38,20,1656992),(42,11,1623136),(46,22,1656968),(47,60,1656962),(48,15,1623120),(51,59,1623108),(86,768,1454240),(88,769,1454176),(89,960,1454113),(92,644,1386768),(96,579,1352968),(100,646,1386576),(101,964,1386514),(102,583,1352840),(105,963,1352716),(110,432,1251844),(114,361,1218050),(122,0,1049524),(124,1,1049450),(126,222,1150465),(130,6,1049305),(136,440,1251396),(137,1008,1251340),(138,377,1217666),(141,1001,1217554),(144,254,1150209),(148,56,1049031),(153,990,1149985),(161,960,1048639),(248,94208,920352),(250,61441,919328),(251,31744,918305),(254,157700,856720),(258,156675,823880),(262,59398,853648),(263,31748,852626),(264,91143,821832),(267,31747,819788),(272,284720,729476),(276,283689,696642),(284,475136,538676),(286,442369,537642),(288,281630,630977),(292,376838,535577),(298,55352,722308),(299,31792,721292),(300,87097,690498),(303,31785,688466),(306,150590,626881),(310,245816,531463),(315,31774,622817),(323,31744,524351),(326,1588096,475188),(330,1587009,442410),(338,1778176,285060),(340,1745409,283970),(342,1584838,376857),(346,1679878,281793),(356,1904928,158352),(358,1872161,157256),(362,1968276,95008),(366,1967179,62240),(368,2064384,29473),(370,1869974,91720),(372,1901647,60048),(374,2064388,27282),(376,2064387,26188),(378,1580536,245767),(382,1675576,150721),(388,1738940,87362),(390,1770619,55684),(392,2064432,22924),(394,2064425,21842),(400,2064414,19681),(404,2064384,16447),(406,48064,459828),(407,65408,458868),(408,79809,428074),(411,98113,426154),(414,143302,364569),(418,238528,269319),(423,163526,360729),(431,261632,262599),(432,1318904,237575),(436,1414112,142361),(442,1477588,78890),(444,1509323,47156),(446,2066304,14452),(448,2067265,13482),(454,2069190,11545),(458,2072064,8647),(459,818680,229895),(467,916768,131801),(472,2089464,7687),(476,2092320,4825),(479,982164,66410),(482,2094228,2922),(483,1014859,33716),(484,2095179,1972)]
  | 7, (0,1,0) => [(41,0,1589300),(43,1,1589290),(49,6,1589273),(53,56,1589255),(95,512,1319300),(97,513,1319234),(103,518,1319105),(107,960,1318919),(113,288,1184400),(115,289,1184328),(119,148,1116960),(123,75,1083168),(127,150,1116744),(129,79,1083024),(139,312,1183937),(143,992,1183769),(145,188,1116482),(147,123,1082756),(155,980,1116202),(159,971,1082420),(257,221184,793092),(259,188417,792066),(265,122886,790017),(269,31744,786951),(275,348192,665872),(277,315425,664840),(281,411668,602272),(285,410635,569440),(289,313366,599176),(291,345103,567376),(301,118840,658689),(305,31776,655641),(307,182332,595074),(309,214075,563268),(317,31764,589994),(321,31755,557172),(329,1651456,411808),(331,1618689,410720),(335,1714820,348432),(339,1713731,315656),(343,1616518,345168),(345,1648199,313480),(353,1841584,221700),(357,1840489,188930),(369,1838302,123393),(377,2064384,25095),(379,1612216,214084),(381,1643897,182402),(387,1707262,119041),(395,2064416,20761),(401,2064404,18602),(403,2064395,17524),(409,111552,396321),(413,130816,393441),(415,175044,332818),(417,206787,301068),(425,196228,328018),(429,228931,295308),(433,1350640,205836),(435,1382377,174098),(441,1445854,110625),(449,2068224,12513),(455,2070148,10578),(457,2071107,9612),(461,851376,197196),(465,884073,164498),(473,2090416,6732),(475,2091369,5778),(477,949470,99105),(481,2093278,3873)]
  | 7, (0,0,2) => [(44,0,1589281),(50,12,1589266),(52,51,1589260),(98,512,1319169),(104,580,1319042),(106,899,1318980),(116,288,1184257),(125,0,1049377),(128,148,1116674),(131,4,1049234),(132,75,1082884),(133,3,1049164),(134,0,1049095),(140,368,1183880),(142,937,1183824),(146,244,1116424),(149,112,1048972),(150,235,1082640),(151,169,1048914),(152,224,1048857),(154,926,1116256),(156,863,1082528),(157,798,1048801),(158,852,1048746),(160,907,1048692),(260,155648,791041),(266,91140,788994),(268,63491,787972),(278,282656,663809),(287,409600,536609),(290,280596,598146),(293,344068,534546),(294,279563,565316),(295,311299,533516),(296,278528,532487),(302,87088,657672),(304,63529,656656),(308,150580,594056),(311,214064,530444),(312,150571,561232),(313,182313,529426),(314,150560,528409),(316,63518,591008),(318,95263,559200),(319,127006,527393),(320,95252,526378),(322,63499,525364),(332,1585920,409633),(341,1712640,282881),(344,1583748,344082),(347,1647108,280706),(348,1582659,311308),(349,1614339,279620),(350,1581568,278535),(359,1839392,156161),(371,1869972,90626),(375,2032715,57860),(380,1612208,213004),(383,1675568,149640),(384,1643881,180242),(385,1675561,148560),(386,1675552,147481),(389,1738932,86280),(393,2032747,53520),(396,1969374,114721),(397,2001054,83040),(398,2001044,81962),(399,2032735,51360),(402,2032715,49204),(410,112512,395360),(412,129857,394400),(416,176004,331856),(419,239488,268356),(420,208707,299144),(421,240449,267394),(422,241408,266433),(424,195270,328976),(426,227015,297224),(427,258758,265473),(428,259716,264514),(430,260675,263556),(434,1351600,204868),(437,1415072,141392),(438,1384297,172162),(439,1416033,140424),(440,1416992,139457),(443,1478548,77920),(447,2035531,45216),(450,1973982,106753),(451,2005718,75016),(452,2006676,74050),(453,2037455,43280),(456,2039371,41348),(460,850424,198148),(462,882169,166402),(463,913912,134657),(464,914864,133704),(466,915817,132752),(468,1994238,102913),(469,2025980,71170),(470,2026932,70216),(471,2057723,39428),(474,2059627,37520),(478,981214,67360),(480,2061535,35616)]
  | _,_ => []

def valid (g p : ℕ) : Bool :=
  lower g p || (pool g (kind g p)).contains (makeE g p)

def batch (r : ℕ) := (List.range 81).all (fun u => valid 7 (r * 81 + u))
set_option maxHeartbeats 3500000 in
theorem batch0 : batch 0 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem batch1 : batch 1 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem batch2 : batch 2 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem batch3 : batch 3 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem batch4 : batch 4 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem batch5 : batch 5 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem batch6 : batch 6 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem batch7 : batch 7 = true := by decide +kernel
set_option maxHeartbeats 3500000 in
theorem batch8 : batch 8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem allValid : ((List.range 7).all fun g =>
    (List.range (3^(g-1))).all (valid g)) = true := by decide +kernel

theorem valid_all (g p : ℕ) (hg : g ≤ 7) (hp : p < 3^(g-1)) : valid g p = true := by
  rcases lt_or_eq_of_le hg with h|rfl
  · exact List.all_eq_true.mp (List.all_eq_true.mp allValid _ (List.mem_range.mpr h)) _
      (List.mem_range.mpr hp)
  have hs : ((List.range 9).all batch) = true := by
    rw [show List.range 9 = [0,1,2,3,4,5,6,7,8] by decide]
    simp only [List.all_cons,List.all_nil,batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,Bool.and_self]
  have ht := List.all_eq_true.mp hs (p/81) (List.mem_range.mpr (by norm_num at hp; omega))
  have hv := List.all_eq_true.mp ht (p%81) (List.mem_range.mpr (by omega))
  rwa [show p/81*81+p%81=p by omega] at hv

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

theorem in_pool (hg : S.card ≤ 7) (hv : enumeration S v₀) (i : I) (a : A ≃ A)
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

def billCell (g q r s m : ℕ) : List ℕ → ℕ
  | [] => 30000 + 5184 - 1152 * cnt m
  | [x] => 30000 + 5424 - (1560 * cnt (m &&& two g q r s x) + 1728 * cnt (m &&& three g q r s x))
  | [x,y] =>
    let z := (two g q r s x &&& three g q r s y) ||| (three g q r s x &&& two g q r s y)
    let t := cnt (m &&& z)
    if (two g q r s x).testBit y then
      30264 - (48 * cnt (m &&& (z ||| (three g q r s x &&& three g q r s y))) + 138*t)
    else if (three g q r s x).testBit y then
      30336 - (144 * cnt (m &&& (z ||| (two g q r s x &&& two g q r s y))) + 48*t)
    else 30000
  | _ => 30000

def valCol (g p q r s : ℕ) :=
  let f := billCell g q r s (reps g q r s)
  f (block g p 0) + f (block g p 1) + f (block g p 2)
def test4 (g p q r s : ℕ) : Bool :=
  decide (cnt (flags g fun x =>
    (same g q r s x &&& eqm g p x) &&& (2^x-1) == 0) ≠ g) ||
  decide (43200 + 360000 ≤ 9696*g +
    valCol g p q r s + valCol g q p r s + valCol g r p q s + valCol g s p q r)

def full (g : ℕ) (P Q R S : List E) (a b c : Bool) :=
  P.all fun p => p.2.1 != 0 ||
    Q.all fun q => (a && decide (p.1 > q.1)) || (q.2.1 &&& p.2.2 != 0) ||
      R.all fun r => (b && decide (q.1 > r.1)) || (r.2.1 &&& p.2.2 &&& q.2.2 != 0) ||
        S.all fun s => (c && decide (r.1 > s.1)) || (s.2.1 &&& p.2.2 &&& q.2.2 &&& r.2.2 != 0) ||
          test4 g p.1 q.1 r.1 s.1

/-! Try the columns with two singletons early to keep the stabilizer
large for as many steps as possible. Any priority order is sound. -/
def priority (g : ℕ) (p : Row) :=
  if g ≤ 5 then (500 - (pool g p).length) * 100 + key p
  else if g = 7 then 64 - key p
  else match p with
    | (2,0,0) => 0
    | (0,2,0) => 1
    | (1,1,0) => 2
    | (0,1,1) => 3
    | (1,0,1) => 4
    | (1,0,0) => 5
    | _ => 6

def types : ℕ → List Row
  | 0 => [(3,0,0)]
  | 1 => [(2,1,0)]
  | 2 => [(2,0,1),(1,2,0)]
  | 3 => [(2,0,0),(1,1,1),(0,3,0)]
  | 4 => [(2,0,0),(1,1,0),(1,0,2),(0,2,1)]
  | 5 => [(2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,1,2)]
  | 6 => [(2,0,0),(1,1,0),(1,0,1),(0,2,0),(1,0,0),(0,1,1),(0,0,3)]
  | _ => [(2,0,0),(1,1,0),(1,0,1),(0,2,0),(1,0,0),(0,1,1),(0,1,0),(0,0,2)]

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

theorem fullSplit (n : ℕ) {g : ℕ} {P Q R S : List E} {a b c : Bool}
    (l : full g P (Q.take n) R S a b c = true)
    (r : full g P (Q.drop n) R S a b c = true) :
    full g P Q R S a b c = true := by
  simp only [full,List.all_eq_true,Bool.or_eq_true] at *
  intro p hp
  by_cases h : (p.2.1 != 0) = true
  · exact Or.inl h
  right
  intro q hq
  have hm : q ∈ Q.take n ++ Q.drop n := by simpa
  rcases List.mem_append.mp hm with hl|hr
  · exact (l p hp |>.resolve_left h) q hl
  · exact (r p hp |>.resolve_left h) q hr

set_option maxHeartbeats 9500000 in
theorem check6_113_123_123_123_0 : full 6 (pool 6 (0,2,0)) ((pool 6 (0,1,1)).take 7)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check6_113_123_123_123_1 : full 6 (pool 6 (0,2,0)) (((pool 6 (0,1,1)).drop 7).take 6)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check6_113_123_123_123_2 : full 6 (pool 6 (0,2,0)) (((pool 6 (0,1,1)).drop 7).drop 6)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) false true true = true := by decide +kernel
theorem check6_113_123_123_123 : tupleCheck 6 (0,2,0) (0,1,1) (0,1,1) (0,1,1) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 7 ?_ ?_
  · exact check6_113_123_123_123_0
  refine fullSplit 6 ?_ ?_
  · exact check6_113_123_123_123_1
  exact check6_113_123_123_123_2

set_option maxHeartbeats 9500000 in
theorem check6_013_123_123_123_0 : full 6 (pool 6 (1,1,0)) ((pool 6 (0,1,1)).take 9)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check6_013_123_123_123_1 : full 6 (pool 6 (1,1,0)) ((pool 6 (0,1,1)).drop 9)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) false true true = true := by decide +kernel
theorem check6_013_123_123_123 : tupleCheck 6 (1,1,0) (0,1,1) (0,1,1) (0,1,1) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 9 ?_ ?_
  · exact check6_013_123_123_123_0
  exact check6_013_123_123_123_1

set_option maxHeartbeats 9500000 in
theorem check7_113_123_123_123_0 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,1)).take 8)
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check7_113_123_123_123_1 : full 7 (pool 7 (0,2,0)) (((pool 7 (0,1,1)).drop 8).take 15)
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check7_113_123_123_123_2 : full 7 (pool 7 (0,2,0)) ((((pool 7 (0,1,1)).drop 8).drop 15).take 3)
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check7_113_123_123_123_3 : full 7 (pool 7 (0,2,0)) ((((pool 7 (0,1,1)).drop 8).drop 15).drop 3)
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) false true true = true := by decide +kernel
theorem check7_113_123_123_123 : tupleCheck 7 (0,2,0) (0,1,1) (0,1,1) (0,1,1) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 8 ?_ ?_
  · exact check7_113_123_123_123_0
  refine fullSplit 15 ?_ ?_
  · exact check7_113_123_123_123_1
  refine fullSplit 3 ?_ ?_
  · exact check7_113_123_123_123_2
  exact check7_113_123_123_123_3

set_option maxHeartbeats 9500000 in
theorem check7_113_123_123_133_0 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,1)).take 8)
    (pool 7 (0,1,1)) (pool 7 (0,1,0)) false true false = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check7_113_123_123_133_1 : full 7 (pool 7 (0,2,0)) (((pool 7 (0,1,1)).drop 8).take 15)
    (pool 7 (0,1,1)) (pool 7 (0,1,0)) false true false = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check7_113_123_123_133_2 : full 7 (pool 7 (0,2,0)) ((((pool 7 (0,1,1)).drop 8).drop 15).take 3)
    (pool 7 (0,1,1)) (pool 7 (0,1,0)) false true false = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check7_113_123_123_133_3 : full 7 (pool 7 (0,2,0)) ((((pool 7 (0,1,1)).drop 8).drop 15).drop 3)
    (pool 7 (0,1,1)) (pool 7 (0,1,0)) false true false = true := by decide +kernel
theorem check7_113_123_123_133 : tupleCheck 7 (0,2,0) (0,1,1) (0,1,1) (0,1,0) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 8 ?_ ?_
  · exact check7_113_123_123_133_0
  refine fullSplit 15 ?_ ?_
  · exact check7_113_123_123_133_1
  refine fullSplit 3 ?_ ?_
  · exact check7_113_123_123_133_2
  exact check7_113_123_123_133_3

set_option maxHeartbeats 9500000 in
theorem check7_113_123_133_133_0 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,1)).take 9)
    (pool 7 (0,1,0)) (pool 7 (0,1,0)) false false true = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check7_113_123_133_133_1 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,1)).drop 9)
    (pool 7 (0,1,0)) (pool 7 (0,1,0)) false false true = true := by decide +kernel
theorem check7_113_123_133_133 : tupleCheck 7 (0,2,0) (0,1,1) (0,1,0) (0,1,0) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 9 ?_ ?_
  · exact check7_113_123_133_133_0
  exact check7_113_123_133_133_1

set_option maxHeartbeats 9500000 in
theorem check7_113_133_133_133_0 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,0)).take 11)
    (pool 7 (0,1,0)) (pool 7 (0,1,0)) false true true = true := by decide +kernel
set_option maxHeartbeats 9500000 in
theorem check7_113_133_133_133_1 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,0)).drop 11)
    (pool 7 (0,1,0)) (pool 7 (0,1,0)) false true true = true := by decide +kernel
theorem check7_113_133_133_133 : tupleCheck 7 (0,2,0) (0,1,0) (0,1,0) (0,1,0) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 11 ?_ ?_
  · exact check7_113_133_133_133_0
  exact check7_113_133_133_133_1

set_option maxHeartbeats 9500000 in
theorem check7_113_113_123_223_0 : full 7 (pool 7 (0,2,0)) (pool 7 (0,2,0))
    (pool 7 (0,1,1)) (pool 7 (0,0,2)) true false false = true := by decide +kernel
theorem check7_113_113_123_223 : tupleCheck 7 (0,2,0) (0,2,0) (0,1,1) (0,0,2) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  exact check7_113_113_123_223_0

set_option maxHeartbeats 9500000 in
theorem check7_113_113_123_123_0 : full 7 (pool 7 (0,2,0)) (pool 7 (0,2,0))
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) true false true = true := by decide +kernel
theorem check7_113_113_123_123 : tupleCheck 7 (0,2,0) (0,2,0) (0,1,1) (0,1,1) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  exact check7_113_113_123_123_0

set_option maxHeartbeats 9500000 in
theorem check7_113_113_123_133_0 : full 7 (pool 7 (0,2,0)) (pool 7 (0,2,0))
    (pool 7 (0,1,1)) (pool 7 (0,1,0)) true false false = true := by decide +kernel
theorem check7_113_113_123_133 : tupleCheck 7 (0,2,0) (0,2,0) (0,1,1) (0,1,0) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  exact check7_113_113_123_133_0

set_option maxHeartbeats 9500000 in
theorem check6_113_123_123_023_0 : full 6 (pool 6 (0,2,0)) (pool 6 (0,1,1))
    (pool 6 (0,1,1)) (pool 6 (1,0,1)) false true false = true := by decide +kernel
theorem check6_113_123_123_023 : tupleCheck 6 (0,2,0) (0,1,1) (0,1,1) (1,0,1) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  exact check6_113_123_123_023_0

set_option maxHeartbeats 9500000 in
theorem check6_113_123_123_222_0 : full 6 (pool 6 (0,2,0)) (pool 6 (0,1,1))
    (pool 6 (0,1,1)) (pool 6 (0,0,3)) false true false = true := by decide +kernel
theorem check6_113_123_123_222 : tupleCheck 6 (0,2,0) (0,1,1) (0,1,1) (0,0,3) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  exact check6_113_123_123_222_0

theorem short_check : ∀ g ∈ List.range 5, localCheck g = true := by decide +kernel

set_option maxHeartbeats 6800000 in
theorem five_0 : lastThree 5 (2,0,0) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem five_1 : lastThree 5 (1,1,0) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem five_2 : lastThree 5 (1,0,1) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem five_3 : lastThree 5 (0,2,0) = true := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem five_4_0 : (decide (priority 5 (0,1,2) > priority 5 (2,0,0)) ||
    lastTwo 5 (0,1,2) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem five_4_1 : (decide (priority 5 (0,1,2) > priority 5 (1,1,0)) ||
    lastTwo 5 (0,1,2) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem five_4_2 : (decide (priority 5 (0,1,2) > priority 5 (1,0,1)) ||
    lastTwo 5 (0,1,2) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 7000000 in
theorem five_4_3 : (decide (priority 5 (0,1,2) > priority 5 (0,2,0)) ||
    lastTwo 5 (0,1,2) (0,2,0)) = true := by decide +kernel
def five_4_4Last (r : Row) :=
  (types 5).all fun s => decide (priority 5 r > priority 5 s) ||
    tupleCheck 5 (0,1,2) (0,1,2) r s
set_option maxHeartbeats 6800000 in
theorem five_4_4_0 : (decide (priority 5 (0,1,2) > priority 5 (2,0,0)) ||
    five_4_4Last (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem five_4_4_1 : (decide (priority 5 (0,1,2) > priority 5 (1,1,0)) ||
    five_4_4Last (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem five_4_4_2 : (decide (priority 5 (0,1,2) > priority 5 (1,0,1)) ||
    five_4_4Last (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem five_4_4_3 : (decide (priority 5 (0,1,2) > priority 5 (0,2,0)) ||
    five_4_4Last (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem five_4_4_4 : (decide (priority 5 (0,1,2) > priority 5 (0,1,2)) ||
    five_4_4Last (0,1,2)) = true := by decide +kernel
theorem five_4_4 : lastTwo 5 (0,1,2) (0,1,2) = true := by
  change ((types 5).all fun r => decide (priority 5 (0,1,2) > priority 5 r) || five_4_4Last r) = true
  simp only [types,List.all_cons,List.all_nil,five_4_4_0,five_4_4_1,five_4_4_2,five_4_4_3,five_4_4_4,
    Bool.and_self]

theorem five_4 : lastThree 5 (0,1,2) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,five_4_0,five_4_1,five_4_2,five_4_3,five_4_4,
    Bool.or_true,Bool.and_self]
theorem five_check : localCheck 5 = true := by
  simp only [localCheck,types,List.all_cons,List.all_nil,five_0,five_1,five_2,five_3,five_4,Bool.and_self]

set_option maxHeartbeats 9000000 in
theorem six_0 : lastThree 6 (2,0,0) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_1_0 : (decide (priority 6 (1,1,0) > priority 6 (2,0,0)) ||
    lastTwo 6 (1,1,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_1_1 : (decide (priority 6 (1,1,0) > priority 6 (1,1,0)) ||
    lastTwo 6 (1,1,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_1_2 : (decide (priority 6 (1,1,0) > priority 6 (1,0,1)) ||
    lastTwo 6 (1,1,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_1_3 : (decide (priority 6 (1,1,0) > priority 6 (0,2,0)) ||
    lastTwo 6 (1,1,0) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_1_4 : (decide (priority 6 (1,1,0) > priority 6 (1,0,0)) ||
    lastTwo 6 (1,1,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_1_5 : lastTwo 6 (1,1,0) (0,1,1) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,check6_013_123_123_123,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_1_6 : (decide (priority 6 (1,1,0) > priority 6 (0,0,3)) ||
    lastTwo 6 (1,1,0) (0,0,3)) = true := by decide +kernel
theorem six_1 : lastThree 6 (1,1,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,six_1_0,six_1_1,six_1_2,six_1_3,six_1_4,six_1_5,six_1_6,
    Bool.or_true,Bool.and_self]

set_option maxHeartbeats 9000000 in
theorem six_2 : lastThree 6 (1,0,1) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_3_0 : (decide (priority 6 (0,2,0) > priority 6 (2,0,0)) ||
    lastTwo 6 (0,2,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_3_1 : (decide (priority 6 (0,2,0) > priority 6 (1,1,0)) ||
    lastTwo 6 (0,2,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_3_2 : (decide (priority 6 (0,2,0) > priority 6 (1,0,1)) ||
    lastTwo 6 (0,2,0) (1,0,1)) = true := by decide +kernel
def six_3_3Last (r : Row) :=
  (types 6).all fun s => decide (priority 6 r > priority 6 s) ||
    tupleCheck 6 (0,2,0) (0,2,0) r s
set_option maxHeartbeats 6800000 in
theorem six_3_3_0 : (decide (priority 6 (0,2,0) > priority 6 (2,0,0)) ||
    six_3_3Last (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem six_3_3_1 : (decide (priority 6 (0,2,0) > priority 6 (1,1,0)) ||
    six_3_3Last (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem six_3_3_2 : (decide (priority 6 (0,2,0) > priority 6 (1,0,1)) ||
    six_3_3Last (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem six_3_3_3 : (decide (priority 6 (0,2,0) > priority 6 (0,2,0)) ||
    six_3_3Last (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem six_3_3_4 : (decide (priority 6 (0,2,0) > priority 6 (1,0,0)) ||
    six_3_3Last (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem six_3_3_5 : (decide (priority 6 (0,2,0) > priority 6 (0,1,1)) ||
    six_3_3Last (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 6800000 in
theorem six_3_3_6 : (decide (priority 6 (0,2,0) > priority 6 (0,0,3)) ||
    six_3_3Last (0,0,3)) = true := by decide +kernel
theorem six_3_3 : lastTwo 6 (0,2,0) (0,2,0) = true := by
  change ((types 6).all fun r => decide (priority 6 (0,2,0) > priority 6 r) || six_3_3Last r) = true
  simp only [types,List.all_cons,List.all_nil,six_3_3_0,six_3_3_1,six_3_3_2,six_3_3_3,six_3_3_4,six_3_3_5,six_3_3_6,
    Bool.and_self]

set_option maxHeartbeats 9600000 in
theorem six_3_4 : (decide (priority 6 (0,2,0) > priority 6 (1,0,0)) ||
    lastTwo 6 (0,2,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_3_5 : lastTwo 6 (0,2,0) (0,1,1) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,check6_113_123_123_123,
    check6_113_123_123_023,
    check6_113_123_123_222,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9600000 in
theorem six_3_6 : (decide (priority 6 (0,2,0) > priority 6 (0,0,3)) ||
    lastTwo 6 (0,2,0) (0,0,3)) = true := by decide +kernel
theorem six_3 : lastThree 6 (0,2,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,six_3_0,six_3_1,six_3_2,six_3_3,six_3_4,six_3_5,six_3_6,
    Bool.or_true,Bool.and_self]

set_option maxHeartbeats 9000000 in
theorem six_4 : lastThree 6 (1,0,0) = true := by decide +kernel
set_option maxHeartbeats 9000000 in
theorem six_5 : lastThree 6 (0,1,1) = true := by decide +kernel
set_option maxHeartbeats 9000000 in
theorem six_6 : lastThree 6 (0,0,3) = true := by decide +kernel
theorem six_check : localCheck 6 = true := by
  simp only [localCheck,types,List.all_cons,List.all_nil,six_0,six_1,six_2,six_3,six_4,six_5,six_6,
    Bool.and_self]

set_option maxHeartbeats 9000000 in
theorem seven_0 : lastThree 7 (2,0,0) = true := by decide +kernel
set_option maxHeartbeats 9000000 in
theorem seven_1 : lastThree 7 (1,1,0) = true := by decide +kernel
set_option maxHeartbeats 9000000 in
theorem seven_2 : lastThree 7 (1,0,1) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem seven_3_0 : (decide (priority 7 (0,2,0) > priority 7 (2,0,0)) ||
    lastTwo 7 (0,2,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem seven_3_1 : (decide (priority 7 (0,2,0) > priority 7 (1,1,0)) ||
    lastTwo 7 (0,2,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem seven_3_2 : (decide (priority 7 (0,2,0) > priority 7 (1,0,1)) ||
    lastTwo 7 (0,2,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem seven_3_3 : lastTwo 7 (0,2,0) (0,2,0) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,check7_113_113_123_223,
    check7_113_113_123_123,
    check7_113_113_123_133,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9600000 in
theorem seven_3_4 : (decide (priority 7 (0,2,0) > priority 7 (1,0,0)) ||
    lastTwo 7 (0,2,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9600000 in
theorem seven_3_5 : lastTwo 7 (0,2,0) (0,1,1) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,check7_113_123_123_123,
    check7_113_123_123_133,
    check7_113_123_133_133,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9600000 in
theorem seven_3_6 : lastTwo 7 (0,2,0) (0,1,0) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,check7_113_133_133_133,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9600000 in
theorem seven_3_7 : (decide (priority 7 (0,2,0) > priority 7 (0,0,2)) ||
    lastTwo 7 (0,2,0) (0,0,2)) = true := by decide +kernel
theorem seven_3 : lastThree 7 (0,2,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,seven_3_0,seven_3_1,seven_3_2,seven_3_3,seven_3_4,seven_3_5,seven_3_6,seven_3_7,
    Bool.or_true,Bool.and_self]

set_option maxHeartbeats 9000000 in
theorem seven_4 : lastThree 7 (1,0,0) = true := by decide +kernel
set_option maxHeartbeats 9000000 in
theorem seven_5 : lastThree 7 (0,1,1) = true := by decide +kernel
set_option maxHeartbeats 9000000 in
theorem seven_6 : lastThree 7 (0,1,0) = true := by decide +kernel
set_option maxHeartbeats 9000000 in
theorem seven_7 : lastThree 7 (0,0,2) = true := by decide +kernel
theorem seven_check : localCheck 7 = true := by
  simp only [localCheck,types,List.all_cons,List.all_nil,seven_0,seven_1,seven_2,seven_3,seven_4,seven_5,seven_6,seven_7,
    Bool.and_self]

theorem tests (g : ℕ) (h : g ≤ 7) : localCheck g = true := by
  rcases (show g < 5 ∨ g = 5 ∨ g = 6 ∨ g = 7 by omega) with h|rfl|rfl|rfl
  · exact short_check _ (List.mem_range.mpr h)
  · exact five_check
  · exact six_check
  · exact seven_check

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

theorem type_mem {g : ℕ} (hg : g ≤ 7) (p : Row) (hp : p.1 ≤ 3 ∧ p.2.1 ≤ 3 ∧ p.2.2 ≤ 3) (h : pool g p ≠ []) :
    p ∈ types g := by
  have ht : ((List.range 8).all fun n => (List.range 4).all fun a =>
      (List.range 4).all fun b => (List.range 4).all fun c =>
        decide (pool n (a,b,c) = [] ∨ (a,b,c) ∈ types n)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  exact (ht g (by omega) p.1 (by omega) p.2.1 (by omega) p.2.2 (by omega)).resolve_left
    h

theorem chosen {p q r s : ℕ} (hg : S.card ≤ 7)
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
    (hg : g ≤ 7)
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

def mixBits (g q r s x y : ℕ) := (two g q r s x &&& three g q r s y) |||
    (three g q r s x &&& two g q r s y)

theorem bit_pair {q r s : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (h : Data3 S.card q r s (projectedRow v₀ i a))
    {x y : ℕ} (hx : x < S.card) (hy : y < S.card) (hs : slice S i a = {v₀ x,v₀ y}) :
    ((two S.card q r s x).testBit y = true ↔ hammingDist (v₀ x) (v₀ y) = 2) ∧
    ((three S.card q r s x).testBit y = true ↔ hammingDist (v₀ x) (v₀ y) = 3) ∧
    ((proj S i a).filter (mix {v₀ x,v₀ y})).card ≤
      cnt (reps S.card q r s &&& mixBits S.card q r s x y) ∧
    ((proj S i a).filter (groupHit {v₀ x,v₀ y} 3)).card ≤
      cnt (reps S.card q r s &&& (mixBits S.card q r s x y |||
        (three S.card q r s x &&& three S.card q r s y))) ∧
    ((proj S i a).filter (groupHit {v₀ x,v₀ y} 2)).card ≤
      cnt (reps S.card q r s &&& (mixBits S.card q r s x y |||
        (two S.card q r s x &&& two S.card q r s y))) := by
  have he (z : ℕ) (hz : v₀ z ∈ slice S i a) : projectedRow v₀ i a z = v₀ z := by
    simp [projectedRow,← (mem_slice.mp hz).2]
  have ex := he x (by simp [hs])
  have ey := he y (by simp [hs])
  have hr := (h x hx y hy).2
  rw [ex,ey,hammingDist_comm] at hr
  refine ⟨hr.1,hr.2,covered hv hg h _ _ ?_,covered hv hg h _ _ ?_,
    covered hv hg h _ _ ?_⟩
  · intro z hz
    rw [mix_two,mixed,mixBits,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Bool.or_eq_true,
      Bool.and_eq_true,Bool.and_eq_true,(h x hx z hz).2.1,(h x hx z hz).2.2,(h y hy z hz).2.2,
      (h y hy z hz).2.1,ex,ey]
    exact id
  all_goals
    intro z hz
    simp [groupHit,mix_two,mixed,mixBits,Nat.testBit_or,Nat.testBit_and,(h x hx z hz).2.1,
      (h x hx z hz).2.2,(h y hy z hz).2.1,(h y hy z hz).2.2,ex,ey]

theorem good_two (hne : x ≠ y) (m : ℕ) (hm : 0 < m) :
    good {x,y} m ↔ hammingDist x y = m := by
  simp [good,hne,hammingDist_comm y x,show (0:ℕ) ≠ m by omega]

theorem cell_bound {q r s : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (h : Data3 S.card q r s (projectedRow v₀ i a))
    (hm : ∀ z ∈ proj S i a, ∀ w ∈ proj S i a, hammingDist z w ≤ 3)
    (L : List ℕ) (hc : (slice S i a).card = L.length)
    (hs : slice S i a = L.toFinset.image v₀) (sub : ∀ r ∈ L, r < S.card) :
    (billCell S.card q r s (reps S.card q r s) L : ℤ) ≤ 30000 + charge S i a := by
  match L with
  | [] =>
    have hb := bit_empty hv hg h
    have ht := cnt_le (reps S.card q r s)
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
    obtain ⟨h₂,h₃,ht,hu,hv2⟩ := bit_pair hv hg h hx hy hs
    have hb := cnt_le (reps S.card q r s &&& mixBits S.card q r s x y)
    have h₄ := cnt_le (reps S.card q r s &&& (mixBits S.card q r s x y |||
        (three S.card q r s x &&& three S.card q r s y)))
    have h₅ := cnt_le (reps S.card q r s &&& (mixBits S.card q r s x y |||
        (two S.card q r s x &&& two S.card q r s y)))
    unfold mixBits at ht hb hu hv2 h₄ h₅
    rw [charge,layer,hc,hs,billCell]
    simp only [ite_eq_right (show [x,y].length ≠ 0 by simp),
      ite_eq_right (show [x,y].length ≠ 1 by simp),good_two hne 2 (by decide),
      good_two hne 3 (by decide),h₂,h₃,hit]
    split_ifs <;> omega
  | x::y::z::xs =>
    have hl : 3 ≤ (slice S i a).card := by simp [hc]
    have hn (d : ℕ) : ¬ good (slice S i a) d := fun h => by have := h.1; omega
    rw [billCell,charge,layer,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (hn 2),ite_eq_right (hn 3)] <;> simp

theorem col_bound (h : Inside {i,j,k,l} S) (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (a b c d : A ≃ A) :
    (valCol S.card (code S.card v₀ i a) (code S.card v₀ j b) (code S.card v₀ k c)
      (code S.card v₀ l d) : ℤ) ≤ 90000 + score S i := by
  have hh (t : A) := by
    obtain ⟨hc,hs,sub⟩ := block_card hv i a t
    have hm : ∀ z ∈ proj S i (a.symm t), ∀ w ∈ proj S i (a.symm t), hammingDist z w ≤ 3 := by
      intro z hz w hw
      rw [dist3 (inside_proj h _) jk jl kl hz hw]
      split_ifs <;> decide
    exact cell_bound hv hg (data3 h hv ij ik il jk jl kl (a.symm t) b c d) hm _ hc hs sub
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

theorem from_matrix (h : Inside {i,j,k,l} S) (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (a : i ≠ j) (b : i ≠ k) (c : i ≠ l) (d : j ≠ k) (e : j ≠ l) (f : k ≠ l)
    (A₁ A₂ A₃ A₄ : A ≃ A)
    (ht : test4 S.card (code S.card v₀ i A₁) (code S.card v₀ j A₂) (code S.card v₀ k A₃)
      (code S.card v₀ l A₄) = true) :
    43200 ≤ 9696 * (S.card : ℤ) + ∑ m ∈ ({i,j,k,l} : Finset I), score S m := by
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
  rw [sum4 (score S) a b c d e f]
  omega

theorem small_bound (hf : F.card = 4) (h : Inside F S) (hg : S.card ≤ 7) :
    43200 ≤ 9696 * (S.card : ℤ) + ∑ i ∈ F, score S i := by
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
  · exact from_matrix h hz hg ab ac ad bc bd cd a b c d ht

theorem face_bound (hf : F.card = 4) (h : Inside F S) :
    (0 : ℤ) ≤ (9696 * (S.card : ℤ) - 43200) + ∑ i ∈ F, score S i := by
  have ht := (le_or_gt S.card 7).elim (small_bound hf h) (large_bound hf h)
  omega

public theorem lower_9_1 : LeapsInBounds.CoveringCode.LowerBound 3 9 1 1083 := by
  intro C cov
  have hh := sum_nonneg (s := directions 4) fun F hF =>
    sum_nonneg (s := (univ : Finset W)) fun x _ =>
      face_bound (mem_directions.mp hF) (section_inside C F x)
  have hb := scores_nonpos cov
  simp only [sum_add_distrib] at hh
  have hu : 0 ≤ ∑ F ∈ directions 4, ∑ x : W,
      (9696 * ((sectionCode C F x).card : ℤ) - 43200) := by omega
  have hw : (univ : Finset W).card = 19683 := by
    rw [card_univ,Fintype.card_fun]
    simp [I,A]
  have hF : (directions 4).card = 126 := by
    rw [directions,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have e : (∑ F ∈ directions 4, ∑ x : W,
      (9696 * ((sectionCode C F x).card : ℤ) - 43200)) =
      ∑ _ ∈ directions 4, (9696 * ((C.card : ℤ) * 81) - 19683 * 43200) := by
    apply sum_congr rfl
    intro F h
    rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,section_sum,mem_directions.mp h,
      sum_const,hw,nsmul_eq_mul]
    simp
  rw [e,sum_const,hF,nsmul_eq_mul] at hu
  omega

end LeapsInBounds.Proofs.TernaryCoveringFourFace9
