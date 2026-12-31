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
# A radius-one cover of the ternary nine-cube needs at least 1085 words

This strengthens the four-face method of TernaryCoveringFourFace9. For a
section S of a four-face F, put g = |S|. Our local inequality is

  500024 g + (sum of the four axis scores) + 513 credit(F,S) ≥ 2230560.

An axis score charges for the holes of three-dimensional slices and
subtracts six times the weight of the distinct hits on these holes.
The new term couples two slices meeting in a plane containing a single
word x. Each of its four holes needs a centre differing from x in three
coordinates in one of the seven extensions of the plane. Truncate the
seven counts of such centres at two. A small integer table scores an
ordered pair of counts, with nonpositive sum over all ordered pairs.

For large sections we bound the projections from the sizes of the
symbol classes of each column. In the difficult profiles, split the
cost of a two-word slice between its endpoints. This only needs checks
on one word and on pairs of words with given class sizes.

For the remaining sections (at most seven words) we order the columns,
rename symbols and remove nonminimal prefixes by row transpositions.
First count projections with multiplicity. Only when needed do we count
distinct projections by first representatives and evaluate the plane
term. The finite checks all use kernel reduction. Summing gives

  500024 |C| ≥ 243 · 2230560 = 1084 · 500024 + 64.
-/

open Finset

namespace LeapsInBounds.Proofs.TernaryCoveringRefined9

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
  if P.card = 0 then 303534 - 67452 * (T.card : ℤ)
  else if P.card = 1 then 283736 - 82080 * (hit T (lone P 2) 20 : ℤ) - 7602 * hit T (lone P 3) 8
  else if good P 2 then 51860 - 7128 * (hit T (lone P 2) 15 : ℤ) - 20424 * hit T (groupHit P 3) 10
  else if good P 3 then 9048 - 2412 * (hit T (groupHit P 2) 12 : ℤ) - 4224 * hit T (mix P) 6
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

theorem bothCount (hj : J.card = 3) (hu : u ∈ tile J x) (hv : v ∈ tile J x)
    (hd : hammingDist u v = 2) :
    15 ≤ ((tile J x).filter (lone {u,v} 2)).card := by
  obtain ⟨b,hb,f,inj,h⟩ := chart hj hu hv
  have H : ∀ q : Cube, dc orig q = 2 →
      15 ≤ (univ.filter fun p : Cube => 2 ≤ dc p orig ∧ 2 ≤ dc p q).card := by decide +kernel
  refine (H b (hb.trans hd)).trans (card_le_card_of_injOn f ?_ inj.injOn)
  intro p hp
  refine mem_filter.mpr ⟨(h p).1,?_⟩
  simp [lone,(h p).2.1,(h p).2.2]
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
    have hc := bothCount hj
      (show u ∈ tile J x from (mem_filter.mp (show u ∈ sectionCode C J x by simp [huv])).2)
      (show v ∈ tile J x from (mem_filter.mp (show v ∈ sectionCode C J x by simp [huv])).2)
      hd
    rw [← huv] at hc
    have hd' := groupCount hj
      (show u ∈ tile J x from (mem_filter.mp (show u ∈ sectionCode C J x by simp [huv])).2)
      (show v ∈ tile J x from (mem_filter.mp (show v ∈ sectionCode C J x by simp [huv])).2)
      (.inl hd)
    rw [← huv,hd] at hd'
    norm_num at hd'
    have h₁ := need cov _ _ hc (fun _ hm => hm)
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

def baseCost (p : Row) := p.1 * 303534 + p.2.1 * 283736
def cost (g : ℕ) (p : Row) (y : ℕ) :=
  let v := min g y
  let h := min 20 (min (g-1) (y-2))
  let t := v-2
  p.1 * (67452 * v) + p.2.1 * (82080 * h + 7602 * min h 8) +
    p.2.2 * max (7128 * min t 15 + 20424 * min t 10 - 51860) (2412 * min t 12 + 4224 * min t 6 - 9048)

def largeTest (g : ℕ) (p q r s : Row) : Bool :=
  decide (2230560 +
    cost g p (room q r s) + cost g q (room p r s) +
    cost g r (room p q s) + cost g s (room p q r) ≤
    487712 * g + baseCost p + baseCost q + baseCost r + baseCost s)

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

set_option maxRecDepth 8192 in
def localFloor (g y m : ℕ) : ℤ :=
  let h := min 20 (min (g-1) (y-2))
  let t := min g y-2
  if m = 0 then 303534 - 67452 * (min g y : ℕ)
  else if m = 1 then 283736 - (82080 * (h : ℤ) + 7602 * min h 8)
  else if m = 2 then -((max (7128 * min t 15 + 20424 * min t 10 - 51860) (2412 * min t 12 + 4224 * min t 6 - 9048) : ℕ) : ℤ)
  else 0

set_option maxRecDepth 8192 in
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
  · have h3 := bound _ (fun _ h => h) 15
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
    ((a*303534 + b*283736 : ℕ) : ℤ) -
    ((a*(67452*v)+b*(82080*h+7602*min h 8)+c*(max (7128 * min t 15 + 20424 * min t 10 - 51860) (2412 * min t 12 + 4224 * min t 6 - 9048)) : ℕ) : ℤ) =
    a * (303534 - 67452 * (v : ℤ)) + b * (283736 - (82080 * (h : ℤ) + 7602 * min h 8)) +
      c * (-((max (7128 * min t 15 + 20424 * min t 10 - 51860) (2412 * min t 12 + 4224 * min t 6 - 9048) : ℕ) : ℤ)) := by
  generalize min h 8 = x
  generalize max (7128 * min t 15 + 20424 * min t 10 - 51860) (2412 * min t 12 + 4224 * min t 6 - 9048) = z
  push_cast
  ring

set_option maxRecDepth 8192 in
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
    2230560 ≤ 487712 * (S.card : ℤ) + ∑ m ∈ ({i,j,k,l} : Finset I), score S m := by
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

/-! A plane with just one word x has four holes. In an extension by a
single coordinate, any centre covering one of them differs from x in
all three coordinates. Record the number of such centres, truncated at
two. A four-face sees a pair of these seven extensions. -/

def farSet (P : Finset W) (x : W) := P.filter fun y => hammingDist y x = 3

def level (P : Finset W) (x : W) := min 2 (farSet P x).card

def toll (m n : ℕ) : ℤ :=
  if m = 0 then if n = 0 then 0 else if n = 1 then 1 else -2
  else if m = 1 then if n = 1 then -2 else 1
  else if n = 0 then -2 else if n = 1 then 1 else -1

def plane (S : Finset W) (x : W) (i j : I) : ℤ :=
  let P := slice S i (x i)
  if (slice P j (x j)).card = 1 then toll (level P x) (level (slice S j (x j)) x)
  else 0

def credit (F : Finset I) (S : Finset W) : ℤ :=
  ∑ x ∈ S, ∑ i ∈ F, ∑ j ∈ F.erase i, plane S x i j

theorem credit_floor (hf : F.card = 4) (S : Finset W) :
    -24 * (S.card : ℤ) ≤ credit F S := by
  have hx (x : W) (i j : I) : -2 ≤ plane S x i j := by
    unfold plane
    dsimp only
    split
    · unfold toll
      split_ifs <;> decide
    · decide
  have hi (x : W) (i : I) (hi : i ∈ F) :
      -6 ≤ ∑ j ∈ F.erase i, plane S x i j := by
    have h := sum_le_sum (s := F.erase i) fun j _ => hx x i j
    rw [sum_const,card_erase_of_mem hi,hf] at h
    exact h
  have h (x : W) : -24 ≤ ∑ i ∈ F, ∑ j ∈ F.erase i, plane S x i j := by
    have q := sum_le_sum (s := F) (hi x)
    rw [sum_const,hf] at q
    exact q
  have a := sum_le_sum (s := S) fun x _ => h x
  rw [sum_const,nsmul_eq_mul,mul_comm] at a
  exact a

def freq (U : Finset I) (f : I → ℕ) (m : ℕ) := (U.filter fun i => f i = m).card

theorem by_value {U : Finset I} {f : I → ℕ} (hf : ∀ i, f i ≤ 2) (p : ℕ → ℤ) :
    ∑ i ∈ U, p (f i) =
    freq U f 0 * p 0 + freq U f 1 * p 1 + freq U f 2 * p 2 := by
  simp only [freq,← nsmul_eq_mul,← sum_const, sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (show f i = 0 ∨ f i = 1 ∨ f i = 2 by have := hf i; omega) with h|h|h <;> simp [h]

def across (a b c : ℕ) (m : ℕ) : ℤ :=
  a * toll m 0 + b * toll m 1 + c * toll m 2 - toll m m

theorem seven (U : Finset I) (hu : U.card = 7) (t : I → ℕ)
    (ht : 4 ≤ ∑ i ∈ U, t i) :
    (∑ i ∈ U, ∑ j ∈ U.erase i, toll (min 2 (t i)) (min 2 (t j))) ≤ 0 := by
  let f := fun i => min 2 (t i)
  have hf : ∀ i, f i ≤ 2 := fun _ => min_le_left _ _
  let a := freq U f 0
  let b := freq U f 1
  let c := freq U f 2
  have eq : a + b + c = 7 := by
    have h := by_value (U := U) hf (fun _ => 1)
    simp only [sum_const,hu,nsmul_eq_mul,mul_one] at h
    unfold a b c
    omega
  have big : 4 ≤ b ∨ 1 ≤ c := by
    by_cases pos : 1 ≤ c
    · exact Or.inr pos
    left
    have tt : ∑ i ∈ U, t i = b := by
      have h : U.filter (fun i => f i = 2) = ∅ := card_eq_zero.mp
        (show c = 0 by omega)
      unfold b freq
      rw [card_filter]
      apply sum_congr rfl
      intro i hi
      have hne : f i ≠ 2 := fun he => notMem_empty i
        (h ▸ (show i ∈ U.filter (fun j => f j = 2) from mem_filter.mpr ⟨hi,he⟩))
      unfold f at hne ⊢
      split <;> omega
    omega
  have num : ∀ u v w : Fin 8, u.val + v.val + w.val = 7 →
      (4 ≤ v.val ∨ 1 ≤ w.val) →
      (u.val : ℤ) * across u v w 0 + v.val * across u v w 1 + w.val * across u v w 2 ≤ 0 := by
    decide +kernel
  have h (i : I) (hi : i ∈ U) :
      (∑ j ∈ U.erase i, toll (f i) (f j)) = across a b c (f i) := by
    rw [sum_erase_eq_sub hi, by_value hf (fun m => toll (f i) m)]
    rfl
  rw [show (∑ i ∈ U, ∑ j ∈ U.erase i, toll (min 2 (t i)) (min 2 (t j))) =
      ∑ i ∈ U, across a b c (f i) from sum_congr rfl h, by_value hf]
  exact num ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ eq big

theorem opposite_plane {J : Finset I} (hJ : J.card = 2) (x u : W) :
    4 ≤ (opposite J x u).card := by
  let D (i : I) := (univ : Finset A).erase (u i)
  have hd (i : I) : Fintype.card (↥(D i)) = 2 := by
    rw [Fintype.card_coe]
    dsimp [D]
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp [A]
  let e (i : I) := (Fintype.equivFinOfCardEq (hd i)).symm
  let p (v : ↥J → Fin 2) : W := fun i => if h : i ∈ J then e i (v ⟨i,h⟩) else x i
  have hc : (univ : Finset (↥J → Fin 2)).card = 4 := by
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

set_option maxRecDepth 4096 in
/-- Count incidences by either a three-face with one free direction marked,
or a two-face with one fixed direction marked. -/
theorem reindex_three (f : Finset I → I → ℤ) :
    (∑ F ∈ directions 3, ∑ i ∈ F, f F i) =
      ∑ J ∈ directions 2, ∑ i ∈ univ \ J, f (insert i J) i := by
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

theorem plane_demand {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hj : J.card = 2) (hx : x ∈ C) (one : (sectionCode C J x).card = 1) :
    4 ≤ ∑ i ∈ univ \ J, (farSet (sectionCode C (insert i J) x) x).card := by
  let D (i : I) := farSet (sectionCode C (insert i J) x) x
  have one' : sectionCode C J x = {x} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_section.mpr ⟨hx,fun _ _ => rfl⟩)) (by simp [one])).symm
  have sub : opposite J x x ⊆ (univ \ J).biUnion
      (fun i => (D i).image (fun z => Function.update z i (x i))) := by
    intro y hy
    obtain ⟨hy',hop⟩ := mem_filter.mp hy
    have dy : 2 ≤ hammingDist y x := hj.ge.trans
      (card_le_card fun j hj' => mem_filter.mpr ⟨mem_univ _,hop j hj'⟩)
    obtain ⟨i,hi,hu⟩ := coverOne cov hy' (by
      rw [one']
      simpa using (show ¬hammingDist y x ≤ 1 by omega))
    obtain ⟨z,hz,hzy⟩ := mem_image.mp hu
    have hiJ := (mem_sdiff.mp hi).2
    have hzi : z i ≠ x i := by
      intro he
      have hm : z ∈ sectionCode C J x := by
        rw [← section_slice C x hiJ]
        exact mem_slice.mpr ⟨hz,he⟩
      rw [one'] at hm
      subst y
      rw [mem_singleton.mp hm] at dy
      simp at dy
    have dist : (univ.filter fun j => z j ≠ x j) = insert i J := by
      ext j
      rw [mem_filter,mem_insert]
      refine ⟨fun he => by
        by_contra hn
        exact he.2 ((mem_section.mp hz).2 j (mt mem_insert.mp hn)),?_⟩
      rintro (rfl|ht)
      · exact ⟨mem_univ _,hzi⟩
      have hji : j ≠ i := by rintro rfl; contradiction
      have h := hop j ht
      rw [← hzy,Function.update_of_ne hji] at h
      exact ⟨mem_univ _,h⟩
    refine mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,?_⟩,hzy⟩⟩
    rw [hammingDist,dist,card_insert_of_notMem hiJ,hj]
  exact (opposite_plane hj x x).trans ((card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)))

theorem two_marks {C : Finset W} (cov : CoveringCode.IsCovering 1 C)
    (hx : x ∈ C) (hj : J.card = 2) :
    (∑ j ∈ univ \ J, ∑ i ∈ univ \ insert j J,
      plane (sectionCode C (insert i (insert j J)) x) x i j) ≤ 0 := by
  let t (i : I) := (farSet (sectionCode C (insert i J) x) x).card
  have e : (∑ j ∈ univ \ J, ∑ i ∈ univ \ insert j J,
      plane (sectionCode C (insert i (insert j J)) x) x i j) =
      ∑ j ∈ univ \ J, ∑ i ∈ (univ \ J).erase j,
        if (sectionCode C J x).card = 1 then toll (min 2 (t j)) (min 2 (t i)) else 0 := by
    refine sum_congr rfl fun j hJ => ?_
    have he : (univ \ insert j J : Finset I) = (univ \ J).erase j := by
      ext i
      simp
    refine sum_congr he fun i hi => ?_
    rw [← he] at hi
    have hi' := (mem_sdiff.mp hi).2
    have hj' := (mem_sdiff.mp hJ).2
    have hn : j ∉ insert i J := by
      simp only [mem_insert,not_or] at hi' ⊢
      exact ⟨Ne.symm hi'.1,hj'⟩
    have h : slice (sectionCode C (insert i (insert j J)) x) j (x j) =
        sectionCode C (insert i J) x := by rw [insert_comm,section_slice C x hn]
    simp only [plane,section_slice C x hi',section_slice C x hj',h,level,t]
  rw [e]
  by_cases h : (sectionCode C J x).card = 1
  · simp only [h,↓reduceIte]
    exact seven _ (by rw [card_sdiff_of_subset (subset_univ _),hj,card_univ]; rfl)
      t (plane_demand cov hj hx h)
  simp [h]

theorem credit_nonpos {C : Finset W} (cov : CoveringCode.IsCovering 1 C) :
    (∑ F ∈ directions 4, ∑ y : W, credit F (sectionCode C F y)) ≤ 0 := by
  let f (F : Finset I) (x : W) := ∑ i ∈ F, ∑ j ∈ F.erase i,
    plane (sectionCode C F x) x i j
  have by_word (F : Finset I) (hf : F ∈ directions 4) :
      ∑ y : W, credit F (sectionCode C F y) = 81 * ∑ x ∈ C, f F x := by
    have hm (x y : W) : x ∈ tile F y ↔ y ∈ tile F x := by
      rw [mem_tile,mem_tile]
      exact ⟨fun e j hj => (e j hj).symm, fun e j hj => (e j hj).symm⟩
    have ec (y : W) : credit F (sectionCode C F y) =
        ∑ x ∈ C, if y ∈ tile F x then f F x else 0 := by
      rw [credit,sectionCode,sum_filter]
      apply sum_congr rfl
      intro x _
      simp only [hm x y]
      split
      · rename_i hy
        have h : sectionCode C F y = sectionCode C F x := by
          ext z
          simp only [mem_section]
          exact and_congr_right fun _ => ⟨fun p j hj => (p j hj).trans (mem_tile.mp hy j hj),
            fun p j hj => (p j hj).trans (mem_tile.mp hy j hj).symm⟩
        unfold f
        rw [← h]
        rfl
      rfl
    simp only [ec]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,tile_card,
      mem_directions.mp hf,nsmul_eq_mul]
    norm_num
  rw [sum_congr rfl by_word,← mul_sum, sum_comm]
  refine mul_nonpos_of_nonneg_of_nonpos (by decide) (sum_nonpos fun x hx => ?_)
  unfold f
  rw [reindex]
  have h (J : Finset I) (_ : J ∈ directions 3) :
      (∑ i ∈ univ \ J, ∑ j ∈ (insert i J).erase i,
        plane (sectionCode C (insert i J) x) x i j) =
      ∑ j ∈ J, ∑ i ∈ univ \ J, plane (sectionCode C (insert i J) x) x i j := by
    rw [sum_comm (s := J)]
    exact sum_congr rfl fun i hi => by rw [erase_insert (mem_sdiff.mp hi).2]
  rw [sum_congr rfl h,reindex_three]
  exact sum_nonpos fun _ hj => two_marks cov hx (mem_directions.mp hj)

/-! Some sparse marginals need a joint bound. Label a point, in each
column, by the size of its layer capped at three. A plan assigns a
budget per occurrence of labels 1 and 2. It also assigns a share of
the cost of a two-point layer to each endpoint, indexed by the labels
in the other three columns. The two checks below are on one row and on
two endpoints at a time. All entries of the plans are natural numbers. -/

structure Budget where
  single : ℕ
  pairFee : ℕ
  shares : List ℕ

structure Plan where
  rebate : ℕ
  a : Budget
  b : Budget
  c : Budget
  d : Budget

def mult (p : Row) (m : ℕ) :=
  if m = 1 then p.2.1 else if m = 2 then p.2.2 else thick p

def labels (p : Row) := [1,2,3].filter fun m => decide (0 < mult p m)

def mass (g : ℕ) (p : Row) (m : ℕ) :=
  if m = 3 ∧ thick p = 1 then g - tail2 p else m

def share (P : Budget) (b c d : ℕ) :=
  P.shares[9*(b-1) + 3*(c-1) + (d-1)]?.getD 0

def budget (P : Budget) (a : ℕ) :=
  if a = 1 then P.single else if a = 2 then P.pairFee else 0

def singleLoss (g y b c d : ℕ) :=
  let u := 3*g - (b+c+d)
  let h := min (min (g-1) (y-2)) (u/2)
  let v := min (min h (g - max b (max c d))) (u-2*h)
  82080*h + 7602*v - 283736

def loss (g : ℕ) (q r s : Row) (P : Budget) (a b c d : ℕ) :=
  if a = 1 then
    singleLoss g (room q r s) (mass g q b) (mass g r c) (mass g s d)
  else if a = 2 then share P b c d else 0

def rowOK (g : ℕ) (p q r s : Row) (D : Plan) (a b c d : ℕ) : Bool :=
  decide (loss g q r s D.a a b c d + loss g p r s D.b b a c d +
    loss g p q s D.c c a b d + loss g p q r D.d d a b c +
    (if a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 then 0 else D.rebate) ≤
    budget D.a a + budget D.b b + budget D.c c + budget D.d d)

def apart (p : Row) (a b : ℕ) := decide (a ≠ b ∨ 2 ≤ mult p a)

/-- If the endpoints agree in the first column, a mixed or far hit
must avoid their common symbol and use the third symbol in at least
one of the other two columns. -/
def nearOK (g t z : ℕ) (q r s : Row) (b c d u v w : ℕ) : Bool :=
  !(decide (b = u ∧ 2 ≤ b) && apart r c v && apart s d w) ||
    (let cap₁ := g - mass g q b
     let cap₂ := 2*g - (mass g r c + mass g r v + mass g s d + mass g s w)
     decide (7128 * t + 20424 * min t (min cap₁ cap₂) ≤ 51860 + z))

def endsOK (g t z : ℕ) (q r s : Row) (b c d u v w : ℕ) :=
  (!(apart q b u && apart r c v && apart s d w) ||
    decide (2412*t + 4224*min t 6 ≤ 9048 + z)) &&
  nearOK g t z q r s b c d u v w &&
  nearOK g t z r q s c b d v u w &&
  nearOK g t z s q r d b c w u v

def eachTriple (q r s : Row) (f : ℕ → ℕ → ℕ → Bool) :=
  (labels q).all fun b => (labels r).all fun c => (labels s).all fun d => f b c d

def axisOK (g : ℕ) (p q r s : Row) (P : Budget) :=
  decide (p.2.2 = 0) ||
    eachTriple q r s fun b c d => eachTriple q r s fun u v w =>
      endsOK g (min g (room q r s) - 2) (share P b c d + share P u v w)
        q r s b c d u v w

def expense (g : ℕ) (p q r s : Row) (P : Budget) :=
  p.1 * (67452 * min g (room q r s)) + p.2.1 * P.single + 2 * p.2.2 * P.pairFee

def planOK (g : ℕ) (p q r s : Row) (D : Plan) :=
  axisOK g p q r s D.a && axisOK g q p r s D.b &&
  axisOK g r p q s D.c && axisOK g s p q r D.d &&
  ((labels p).all fun a => eachTriple q r s (rowOK g p q r s D a)) &&
  decide (2230560 + expense g p q r s D.a + expense g q p r s D.b +
    expense g r p q s D.c + expense g s p q r D.d +
    D.rebate * (thick p * thick q * thick r * thick s) ≤
    487712*g + (p.1 + q.1 + r.1 + s.1) * 303534 + D.rebate*g)

abbrev Shape := ℕ × Row × Row × Row × Row

def verifyShape (P : Shape) (D : Plan) := planOK P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2 D

def tricky : List Shape :=
  [(7,(1,1,0),(0,1,1),(0,1,1),(0,0,2)),
   (7,(1,1,0),(0,1,1),(0,1,0),(0,0,2)),
   (7,(1,0,1),(1,0,1),(0,1,1),(0,1,1)),
   (7,(1,0,1),(0,2,0),(0,2,0),(0,0,2)),
   (7,(1,0,1),(0,2,0),(0,1,1),(0,1,1)),
   (7,(1,0,1),(0,2,0),(0,1,1),(0,0,2)),
   (7,(1,0,1),(0,2,0),(0,1,0),(0,0,2)),
   (7,(1,0,1),(0,1,1),(0,1,1),(0,1,1)),
   (7,(1,0,1),(0,1,1),(0,1,1),(0,1,0)),
   (7,(1,0,0),(0,2,0),(0,2,0),(0,0,2)),
   (7,(1,0,0),(0,2,0),(0,1,1),(0,0,2)),
   (7,(1,0,0),(0,1,1),(0,1,1),(0,1,1)),
   (7,(0,2,0),(0,2,0),(0,2,0),(0,2,0)),
   (7,(0,2,0),(0,2,0),(0,2,0),(0,1,1)),
   (7,(0,2,0),(0,2,0),(0,1,0),(0,1,0)),
   (7,(0,2,0),(0,2,0),(0,1,0),(0,0,2)),
   (7,(0,2,0),(0,2,0),(0,0,2),(0,0,2)),
   (7,(0,2,0),(0,1,1),(0,1,1),(0,0,2)),
   (7,(0,2,0),(0,1,1),(0,1,0),(0,0,2)),
   (7,(0,2,0),(0,1,1),(0,0,2),(0,0,2)),
   (7,(0,2,0),(0,1,0),(0,1,0),(0,0,2)),
   (7,(0,1,1),(0,1,1),(0,1,1),(0,1,1)),
   (7,(0,1,1),(0,1,1),(0,1,1),(0,1,0)),
   (7,(0,1,1),(0,1,1),(0,1,1),(0,0,2)),
   (7,(0,1,1),(0,1,1),(0,1,0),(0,1,0)),
   (8,(0,1,1),(0,1,1),(0,1,1),(1,0,1)),
   (8,(0,0,2),(0,1,1),(0,2,0),(0,2,0)),
   (8,(0,0,1),(0,1,1),(0,2,0),(0,2,0)),
   (8,(0,0,2),(0,1,0),(0,2,0),(0,2,0)),
   (8,(0,0,2),(0,0,2),(0,2,0),(0,2,0)),
   (8,(0,1,1),(0,1,1),(0,1,1),(0,2,0)),
   (8,(0,1,0),(0,1,1),(0,1,1),(0,2,0)),
   (8,(0,0,2),(0,1,1),(0,1,1),(0,2,0)),
   (8,(0,0,1),(0,1,1),(0,1,1),(0,2,0)),
   (8,(0,0,2),(0,1,0),(0,1,1),(0,2,0)),
   (8,(0,1,1),(0,1,1),(0,1,1),(0,1,1)),
   (8,(0,1,0),(0,1,1),(0,1,1),(0,1,1)),
   (9,(0,1,1),(0,1,1),(0,1,1),(0,1,1)),
   (6,(0,1,1),(0,1,1),(0,1,1),(1,0,1)),
   (6,(0,1,1),(0,1,1),(0,1,1),(1,0,0)),
   (6,(0,1,1),(0,1,1),(1,0,1),(0,0,3)),
   (6,(0,1,1),(0,1,1),(1,0,1),(1,0,0)),
   (6,(0,1,1),(0,1,1),(1,0,0),(0,0,3)),
   (6,(0,1,1),(0,1,1),(1,0,1),(1,0,1)),
   (6,(0,1,1),(0,1,1),(0,0,3),(0,0,3)),
   (6,(1,1,0),(0,1,1),(0,1,1),(0,0,3)),
   (6,(0,1,1),(1,0,1),(1,0,1),(0,0,3)),
   (6,(0,1,1),(1,0,1),(0,0,3),(0,0,3)),
   (6,(0,2,0),(1,1,0),(0,1,1),(0,1,1))]

def plan0 : Plan :=
  ⟨0,
   ⟨346477,0,[]⟩,
   ⟨185492,1,[0,45548,65476,0,25124,45052,0,24628,4204,0,0,0,0,0,0,0,0,0,0,40352,20424,0,19928,0,0,20424]⟩,
   ⟨185492,1,[0,45548,65476,0,25124,6650,0,24628,4204,0,0,0,0,0,0,0,0,0,0,40352,58827,0,19928,0,0,20424]⟩,
   ⟨0,48611,[22030,56723,42950,56723,63374,42454,42950,42454,22030,0,0,0,0,0,0,0,0,0,2102,2102,2598,2102,8754,2102,2598,2102,2102]⟩⟩

def plan1 : Plan :=
  ⟨0,
   ⟨324101,0,[]⟩,
   ⟨201517,2103,[0,42950,42950,0,0,0,0,42950,22526,0,0,0,0,0,0,0,0,0,0,2102,22526,0,0,0,0,2102,2102]⟩,
   ⟨191841,0,[]⟩,
   ⟨0,24133,[0,0,41344,20920,0,61272,20920,0,45052,0,0,0,0,0,0,0,0,0,0,0,4204,0,0,24132,0,0,24132]⟩⟩

def plan2 : Plan :=
  ⟨0,
   ⟨0,48399,[0,0,0,0,0,0,0,0,0,53162,53162,32738,53162,53162,32738,32738,32738,12314,12314,12314,12314,12314,12314,12314,12314,12314,12314]⟩,
   ⟨0,139623,[0,0,0,0,0,0,0,0,0,53162,53162,32738,53162,53162,32738,32738,32738,12314,12314,12314,12314,12314,12314,12314,12314,12314,12314]⟩,
   ⟨197289,1,[0,0,0,0,0,0,0,0,0,0,0,0,47434,40848,24132,24628,18042,6090,0,0,0,24628,18042,6090,18538]⟩,
   ⟨199321,1,[0,0,0,0,0,0,0,0,0,0,0,0,47434,40848,24132,24628,18042,6090,0,0,0,24628,18042,6090,18538]⟩⟩

def plan3 : Plan :=
  ⟨43046,
   ⟨0,43047,[0,42950,44282,0,0,0,0,42950,21194,0,0,0,0,0,0,0,0,0,0,42950,21194,0,0,0,0,3434]⟩,
   ⟨237823,0,[]⟩,
   ⟨269561,0,[]⟩,
   ⟨0,43047,[0,0,0,0,0,0,0,0,0,29174,0,29174,0,0,0,29174,0,0,17500,0,17500]⟩⟩

def plan4 : Plan :=
  ⟨0,
   ⟨0,93539,[0,42950,20920,42950,42950,42950,20920,42950,32738,0,0,0,0,0,0,0,0,0,496,42950,12314,42950,42950,24132,12314,24132,24132]⟩,
   ⟨287181,0,[]⟩,
   ⟨121620,1,[0,0,0,0,0,0,0,0,0,65651,50657,35243,0,0,0,35243,20249,20249,24628,35243,24628,0,0,0,4379]⟩,
   ⟨131710,1,[0,0,0,0,0,0,0,0,0,55561,55561,30339,0,0,0,30339,30339,24628,24628,30339,24628]⟩⟩

def plan5 : Plan :=
  ⟨0,
   ⟨0,127309,[0,40848,63374,0,45052,42950,0,45052,22526,0,0,0,0,0,0,0,0,0,0,40848,22526,0,45052,2102,0,22526]⟩,
   ⟨278201,0,[]⟩,
   ⟨154493,1,[0,0,0,0,0,0,0,0,0,0,61272,24628,0,0,0,0,24628,24628,0,24628,40848]⟩,
   ⟨0,12315,[0,0,0,0,0,0,0,0,0,53162,73586,32738,0,0,0,12314,32738,12314,12314,12314,12314,0,0,0,12314,12314,12314]⟩⟩

def plan6 : Plan :=
  ⟨0,
   ⟨0,65477,[0,20424,31424,0,0,0,0,65476,34052,0,0,0,0,0,0,0,0,0,0,0,31424,0,0,0,0,45052,34052]⟩,
   ⟨264797,0,[]⟩,
   ⟨164253,0,[]⟩,
   ⟨0,24629,[0,0,0,0,0,0,0,0,0,20424,0,65476,0,0,0,0,0,45052,0,0,24628,0,0,0,0,0,24628]⟩⟩

def plan7 : Plan :=
  ⟨20650,
   ⟨0,88563,[1606,42950,22526,42950,42950,42950,22526,42950,22526,42950,42950,42950,42950,42950,42950,42950,42950,22526,22526,42950,22526,42950,42950,22526,22526,22526,22526]⟩,
   ⟨254587,68597,[0,0,0,0,0,0,0,0,0,53162,53162,32738,53162,53162,32738,32738,32738,12314,12314,12314,12314,12314,12314,12314,12314,12314,12314]⟩,
   ⟨218956,32966,[0,0,0,0,0,0,0,0,0,53162,53162,32738,53162,53162,32738,32738,32738,12314,12314,12314,12314,12314,12314,12314,12314,12314,12314]⟩,
   ⟨218956,32966,[0,0,0,0,0,0,0,0,0,53162,53162,32738,53162,53162,32738,32738,32738,12314,12314,12314,12314,12314,12314,12314,12314,12314,12314]⟩⟩

def plan8 : Plan :=
  ⟨0,
   ⟨0,99003,[0,0,12314,32738,0,73586,0,0,32738,32738,0,73586,12314,0,53162,12314,0,53162,0,0,32738,12314,0,53162,12314,0,53162]⟩,
   ⟨239381,22527,[0,0,0,0,0,0,0,0,0,42950,0,63374,22526,0,42950,22526,0,42950,2102,0,22526,2102,0,22526,2102,0,22526]⟩,
   ⟨239381,22527,[0,0,0,0,0,0,0,0,0,42950,0,63374,22526,0,42950,22526,0,42950,2102,0,22526,2102,0,22526,2102,0,22526]⟩,
   ⟨193085,0,[]⟩⟩

def plan9 : Plan :=
  ⟨0,
   ⟨0,0,[]⟩,
   ⟨352183,0,[]⟩,
   ⟨148333,0,[]⟩,
   ⟨0,3435,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,40848,0,17500,0,0,0,17500]⟩⟩

def plan10 : Plan :=
  ⟨0,
   ⟨0,0,[]⟩,
   ⟨249593,0,[]⟩,
   ⟨198305,2103,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42950,32738,0,0,0,0,22526,2102]⟩,
   ⟨0,58155,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42950,42950,22526,0,0,0,22526,22526,2102]⟩⟩

def plan11 : Plan :=
  ⟨0,
   ⟨0,0,[]⟩,
   ⟨229169,35577,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53162,53162,32738,53162,32738,12314,32738,12314,12314]⟩,
   ⟨205907,12315,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53162,53162,32738,53162,32738,12314,32738,12314,12314]⟩,
   ⟨282383,88791,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53162,53162,32738,53162,32738,12314,32738,12314,12314]⟩⟩

def plan12 : Plan :=
  ⟨33499,
   ⟨202685,0,[]⟩,
   ⟨202685,0,[]⟩,
   ⟨202685,0,[]⟩,
   ⟨84145,0,[]⟩⟩

def plan13 : Plan :=
  ⟨0,
   ⟨94703,0,[]⟩,
   ⟨216335,0,[]⟩,
   ⟨189035,0,[]⟩,
   ⟨158627,12315,[12066,0,12314,0,0,0,12314,0,12314,0,0,0,0,0,0,0,0,0,12314,0,12314,0,0,0,12314,0,12314]⟩⟩

def plan14 : Plan :=
  ⟨102562,
   ⟨284765,0,[]⟩,
   ⟨265695,0,[]⟩,
   ⟨202685,0,[]⟩,
   ⟨187481,0,[]⟩⟩

def plan15 : Plan :=
  ⟨12151,
   ⟨193682,0,[]⟩,
   ⟨284765,0,[]⟩,
   ⟨169084,0,[]⟩,
   ⟨0,29546,[6739,0,32738,0,0,0,7235,0,32738,0,0,0,0,0,0,0,0,0,7235,0,32738,0,0,0,0,0,17394]⟩⟩

def plan16 : Plan :=
  ⟨0,
   ⟨267152,0,[]⟩,
   ⟨306205,0,[]⟩,
   ⟨0,1,[0,42950,40848,0,0,0,0,42950,24628,0,0,0,0,0,0,0,0,0,0,42950,24628]⟩,
   ⟨0,9172,[0,61272,50019,0,0,0,0,24628,15457,0,0,0,0,0,0,0,0,0,0,24628,15457,0,0,0,0,9171]⟩⟩

def plan17 : Plan :=
  ⟨39415,
   ⟨295688,0,[]⟩,
   ⟨230594,41519,[0,63374,63374,0,42950,42950,0,42950,22526,0,0,0,0,0,0,0,0,0,0,42950,22526,0,22526,2102,0,22526,2102]⟩,
   ⟨230594,41519,[0,63374,63374,0,42950,42950,0,42950,22526,0,0,0,0,0,0,0,0,0,0,42950,22526,0,22526,2102,0,22526,2102]⟩,
   ⟨0,50316,[13233,37018,34153,37018,72172,48883,34153,48883,32738,0,0,0,0,0,0,0,0,0,13729,13729,12314,13729,48883,12314,12314,12314,10900]⟩⟩

def plan18 : Plan :=
  ⟨0,
   ⟨299969,0,[]⟩,
   ⟨198305,12315,[0,53162,53162,0,0,0,0,53162,32738,0,0,0,0,0,0,0,0,0,0,12314,32738,0,0,0,0,12314,12314]⟩,
   ⟨219185,0,[]⟩,
   ⟨0,32739,[0,0,32738,32738,0,53162,20424,0,32738,0,0,0,0,0,0,0,0,0,0,0,12314,12314,0,32738,12314,0,24628]⟩⟩

def plan19 : Plan :=
  ⟨0,
   ⟨268195,0,[]⟩,
   ⟨184695,2103,[0,0,0,0,42950,42950,0,42950,22526,0,0,0,0,0,0,0,0,0,0,0,0,0,22526,22526,0,22526,2102]⟩,
   ⟨0,55265,[0,40848,45052,0,61272,42950,0,45052,22526,0,0,0,0,0,0,0,0,0,0,24628,22526,0,45052,20424,0,22526]⟩,
   ⟨0,53557,[0,42556,43344,0,43344,42950,0,43344,22526,0,0,0,0,0,0,0,0,0,0,42556,22526,0,43344,22132,0,22526,1708]⟩⟩

def plan20 : Plan :=
  ⟨0,
   ⟨299969,0,[]⟩,
   ⟨269561,0,[]⟩,
   ⟨147929,0,[]⟩,
   ⟨0,40341,[0,0,25136,0,0,0,25136,0,53162,0,0,0,0,0,0,0,0,0,0,0,12314,0,0,0,12314,0,40340]⟩⟩

def plan21 : Plan :=
  ⟨55208,
   ⟨268073,55210,[24132,49095,45052,49095,49095,45052,45052,45052,28671,49095,49095,45052,49095,40848,36806,45052,36806,16382,45052,45052,28671,45052,36806,16382,28671,16382]⟩,
   ⟨268073,55210,[24132,49095,45052,49095,49095,45052,45052,45052,22526,49095,49095,45052,49095,40848,36806,45052,36806,22526,45052,45052,22526,45052,36806,22526,22526,22526]⟩,
   ⟨268418,55382,[23960,48922,44880,48922,48922,44880,44880,44880,28498,48922,48922,44880,48922,41021,36979,44880,36979,16555,44880,44880,28498,44880,36979,16555,28498,16555,173]⟩,
   ⟨268073,55210,[24132,49095,45052,49095,49095,45052,45052,45052,22526,49095,49095,45052,49095,40848,36806,45052,36806,22526,45052,45052,22526,45052,36806,22526,22526,22526]⟩⟩

def plan22 : Plan :=
  ⟨25155,
   ⟨260605,44762,[4527,0,45871,53718,0,49525,25447,0,32183,53718,0,49525,36376,0,36376,36376,0,32183,25447,0,33294,36376,0,32183,12870,0,19606]⟩,
   ⟨257523,43221,[6068,0,47412,55259,0,51066,26988,0,34835,55259,0,51066,34835,0,34835,34835,0,30642,26988,0,30642,34835,0,30642,14411,0,18065]⟩,
   ⟨261715,45317,[3972,0,45316,53162,0,48970,24892,0,32738,53162,0,48970,36931,0,36931,36931,0,32738,24892,0,32738,36931,0,32738,12314,0,20161]⟩,
   ⟨262743,0,[]⟩⟩

def plan23 : Plan :=
  ⟨0,
   ⟨190703,12315,[0,53162,53162,0,53162,32738,0,32738,32738,0,53162,32738,0,53162,32738,0,32738,32738,0,32738,32738,0,32738,32738,0,12314,12314]⟩,
   ⟨269207,80784,[0,43127,63197,0,43127,42773,0,42773,42773,0,43127,42773,0,43127,42773,0,42773,22703,0,42773,22703,0,42773,22703,0,22349,2279]⟩,
   ⟨257549,79161,[0,53162,53162,0,53162,32738,0,32738,32738,0,53162,32738,0,53162,32738,0,32738,32738,0,32738,32738,0,32738,32738,0,12314,12314]⟩,
   ⟨0,30357,[0,37958,17534,37958,53162,32738,17534,32738,22526,37958,53162,32738,53162,53162,47942,32738,47942,27518,17534,32738,22526,32738,47942,27518,22526,27518,27518]⟩⟩

def plan24 : Plan :=
  ⟨0,
   ⟨284765,42951,[0,0,22526,0,0,0,22526,0,42950,42950,0,63374,0,0,0,22526,0,42950,2102,0,22526,0,0,0,22526,0,42950]⟩,
   ⟨248527,40036,[0,0,25441,0,0,0,25441,0,40035,45865,0,55239,0,0,0,30661,0,40035,5017,0,25441,0,0,0,25441,0,40035]⟩,
   ⟨289985,0,[]⟩,
   ⟨194151,0,[]⟩⟩

def plan25 : Plan :=
  ⟨14853,
   ⟨275972,30732,[0,77150,15878,0,77150,15878,0,36302,15878,0,77150,15878,0,77150,15878,0,36302,15878,0,36302,15878,0,36302,15878,0,15878,15878]⟩,
   ⟨336086,30732,[0,77150,15878,0,77150,15878,0,36302,15878,0,77150,15878,0,77150,15878,0,36302,15878,0,36302,15878,0,36302,15878,0,15878,15878]⟩,
   ⟨320882,30732,[0,77150,15878,0,77150,15878,0,36302,15878,0,77150,15878,0,77150,15878,0,36302,15878,0,36302,15878,0,36302,15878,0,15878,15878]⟩,
   ⟨0,210837,[4678,56726,26090,56726,56726,56726,26090,56726,26090,56726,56726,56726,56726,56726,56726,56726,56726,26090,26090,56726,26090,56726,56726,26090,26090,26090,26090]⟩⟩

def plan26 : Plan :=
  ⟨0,
   ⟨0,40161,[1606,0,2102,0,0,0,2102,0,2102,50472,0,35428,0,0,0,35428,0,22526,22526,0,22526,0,0,0,22526,0,22526]⟩,
   ⟨88607,1,[0,0,0,0,0,0,0,0,0,42950,0,42950,0,0,0,42950,0,12314,53162,0,12314,0,0,0,12314]⟩,
   ⟨329043,0,[]⟩,
   ⟨381889,0,[]⟩⟩

def plan27 : Plan :=
  ⟨0,
   ⟨0,44370,[1606,0,2102,0,0,0,2102,0,2102,63374,0,22526,0,0,0,22526,0,22526,22526,0,22526,0,0,0,22526,0,22526]⟩,
   ⟨84398,1,[0,0,0,0,0,0,0,0,0,61272,0,24628,0,0,0,24628,0,0,61272,0,24628,0,0,0,24628]⟩,
   ⟨348296,0,[]⟩,
   ⟨389651,0,[]⟩⟩

def plan28 : Plan :=
  ⟨0,
   ⟨0,38011,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61272,0,24628,0,0,0,24628,0,24628]⟩,
   ⟨133811,0,[]⟩,
   ⟨268475,0,[]⟩,
   ⟨397253,0,[]⟩⟩

def plan29 : Plan :=
  ⟨0,
   ⟨0,1,[0,0,0,0,0,0,0,0,0,61272,0,24628,0,0,0,24628,0,12314,53162,0,12314,0,0,0,12314]⟩,
   ⟨0,55342,[0,0,0,0,0,0,0,0,0,61272,0,24628,0,0,0,24628,0,0,40848,0,24628,0,0,0,24628]⟩,
   ⟨284740,0,[]⟩,
   ⟨440133,0,[]⟩⟩

def plan30 : Plan :=
  ⟨24397,
   ⟨241393,55166,[0,0,988,75731,0,37721,21412,0,15878,75731,0,37721,75731,0,37721,37721,0,30768,21412,0,15878,37721,0,30768,36302,0,30768]⟩,
   ⟨228348,42121,[13045,0,14033,75731,0,37721,34457,0,15878,75731,0,37721,75731,0,37721,37721,0,17723,34457,0,15878,37721,0,17723,36302,0,17723]⟩,
   ⟨226503,40276,[14890,0,15878,75731,0,37721,36302,0,15878,75731,0,37721,75731,0,37721,37721,0,15878,36302,0,15878,37721,0,15878,36302,0,15878]⟩,
   ⟨435263,0,[]⟩⟩

def plan31 : Plan :=
  ⟨0,
   ⟨217021,0,[]⟩,
   ⟨254357,31757,[0,0,0,61272,0,15878,20424,0,15878,0,0,0,0,0,0,0,0,0,61272,0,15878,77150,0,31756,36302,0,31756]⟩,
   ⟨200469,31757,[0,0,0,61272,0,15878,20424,0,15878,0,0,0,0,0,0,0,0,0,61272,0,15878,77150,0,31756,36302,0,31756]⟩,
   ⟨435263,0,[]⟩⟩

def plan32 : Plan :=
  ⟨27078,
   ⟨0,73715,[0,0,0,50016,0,15878,20424,0,15878,50016,0,15878,97574,0,63437,63437,0,31756,20424,0,15878,63437,0,31756,36302,0,31756]⟩,
   ⟨275110,35128,[0,0,0,0,0,0,0,0,0,89744,0,44132,69320,0,23708,44132,0,26090,66938,0,26090,46514,0,5666,26090,0,8048]⟩,
   ⟨275110,32110,[0,0,0,0,0,0,0,0,0,86726,0,47151,66302,0,26727,47151,0,25454,66302,0,25454,47151,0,6303,26727,0,5030]⟩,
   ⟨440559,0,[]⟩⟩

def plan33 : Plan :=
  ⟨0,
   ⟨0,72985,[0,0,988,77150,0,15878,21412,0,15878,77150,0,15878,97574,0,36302,36302,0,30768,21412,0,15878,36302,0,30768,36302,0,30768]⟩,
   ⟨326909,63513,[0,0,0,0,0,0,0,0,0,61272,0,52180,61272,0,52180,52180,0,0,61272,0,31756,61272,0,31756,52180]⟩,
   ⟨254741,1,[0,0,0,0,0,0,0,0,0,69928,0,52180,61272,0,43524,52180,0,0,61272,0,36302,56726,0,31756,52180]⟩,
   ⟨404855,0,[]⟩⟩

def plan34 : Plan :=
  ⟨0,
   ⟨0,48107,[0,0,0,56726,0,15878,20424,0,15878,0,0,0,0,0,0,0,0,0,56726,0,15878,77150,0,36302,36302,0,31756]⟩,
   ⟨312613,0,[]⟩,
   ⟨236137,9978,[0,0,0,0,0,0,0,0,0,71249,0,21780,0,0,0,71249,0,21780,62628,0,9977,0,0,0,62628,0,9977]⟩,
   ⟨414951,0,[]⟩⟩

def plan35 : Plan :=
  ⟨43323,
   ⟨339770,69415,[4678,58480,26090,58480,58480,54973,26090,54973,26090,58480,58480,54973,58480,58480,54973,54973,54973,26090,26090,54973,26090,54973,54973,26090,26090,26090,26090]⟩,
   ⟨400172,69208,[4885,58687,26297,58687,58687,54766,26297,54766,26090,58687,58687,54766,58687,58687,54766,54766,54766,26090,26297,54766,26090,54766,54766,26090,26090,26090,25884]⟩,
   ⟨339770,69415,[4678,58480,26090,58480,58480,54973,26090,54973,26090,58480,58480,54973,58480,58480,54973,54973,54973,26090,26090,54973,26090,54973,54973,26090,26090,26090,26090]⟩,
   ⟨339770,69415,[4678,58480,26090,58480,58480,54973,26090,54973,26090,58480,58480,54973,58480,58480,54973,54973,54973,26090,26090,54973,26090,54973,54973,26090,26090,26090,26090]⟩⟩

def plan36 : Plan :=
  ⟨0,
   ⟨343829,0,[]⟩,
   ⟨350151,52181,[0,61272,0,61272,52075,52075,0,52075,11332,0,0,0,0,0,0,0,0,0,40848,61377,40848,61377,52180,52180,40848,52180,52180]⟩,
   ⟨338924,46568,[0,66886,5614,66886,46462,46462,5614,46462,5719,0,0,0,0,0,0,0,0,0,46462,66991,46462,66991,46567,46567,46462,46567,46567]⟩,
   ⟨343252,48732,[0,64722,3450,64722,48626,48626,3450,48626,7883,0,0,0,0,0,0,0,0,0,44298,64827,44298,64827,48731,48731,44298,48731,48731]⟩⟩

def plan37 : Plan :=
  ⟨30016,
   ⟨428523,80509,[3526,70502,29654,70502,70502,70502,29654,70502,29654,70502,70502,70502,70502,70502,70502,70502,70502,29654,29654,70502,29654,70502,70502,29654,29654,29654,29654]⟩,
   ⟨479333,75506,[3526,75505,29654,75505,75505,65500,29654,65500,29654,75505,75505,65500,75505,75505,65500,65500,65500,29654,29654,65500,29654,65500,65500,29654,29654,29654,29654]⟩,
   ⟨428523,80509,[3526,70502,29654,70502,70502,70502,29654,70502,29654,70502,70502,70502,70502,70502,70502,70502,70502,29654,29654,70502,29654,70502,70502,29654,29654,29654,29654]⟩,
   ⟨428523,80509,[3526,70502,29654,70502,70502,70502,29654,70502,29654,70502,70502,70502,70502,70502,70502,70502,70502,29654,29654,70502,29654,70502,70502,29654,29654,29654,29654]⟩⟩

def plan38 : Plan :=
  ⟨26026,
   ⟨152691,26251,[0,29250,17276,0,29250,17276,0,29250,8826,0,29098,17276,0,29098,17276,0,29098,8826,0,29250,8674,0,29250,8674,0,29098,224]⟩,
   ⟨149547,26027,[0,32170,17500,0,32170,17500,0,32170,11746,0,29322,17500,0,26178,17500,0,26178,11746,0,32170,8898,0,29026,5754,0,26178]⟩,
   ⟨149395,26027,[0,32322,17500,0,32322,17500,0,32322,11898,0,32322,17500,0,26026,17500,0,26026,5602,0,32322,11898,0,26026,11898,0,26026]⟩,
   ⟨0,58201,[0,29174,8750,29174,29174,29174,8750,29174,18962,29174,29174,29174,29174,29174,29174,29174,29174,29174,8750,29174,18962,29174,29174,29174,18962,29174,29174]⟩⟩

def plan39 : Plan :=
  ⟨0,
   ⟨149471,18963,[0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962]⟩,
   ⟨164675,18963,[0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962]⟩,
   ⟨134267,18963,[0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962]⟩,
   ⟨0,0,[]⟩⟩

def plan40 : Plan :=
  ⟨0,
   ⟨120325,1,[0,0,0,0,36748,0,0,16324,0,0,0,0,0,21600,0,0,16324,0,0,0,0,0,21600,0,0,1176]⟩,
   ⟨125517,1,[0,0,0,0,31556,0,0,11132,0,0,0,0,0,26792,0,0,6368,0,0,0,0,0,26792,0,0,11132]⟩,
   ⟨0,80007,[0,29174,0,0,29174,0,0,29174,0,0,29174,0,0,29174,0,0,29174,0,0,29174,0,0,29174,0,0,29174]⟩,
   ⟨0,31443,[0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750]⟩⟩

def plan41 : Plan :=
  ⟨0,
   ⟨126665,1,[0,0,0,0,0,20428,0,0,20428,0,0,0,0,0,17496,0,0,17496]⟩,
   ⟨157073,34993,[0,0,0,0,0,20428,0,0,20428,0,0,0,0,0,17496,0,0,17496]⟩,
   ⟨0,18963,[0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962]⟩,
   ⟨0,0,[]⟩⟩

def plan42 : Plan :=
  ⟨0,
   ⟨115305,1,[0,0,0,0,0,0,0,18962,0,0,0,0,0,0,0,0,18962,0,0,0,0,0,0,0,0,18962]⟩,
   ⟨130509,1,[0,0,0,0,0,0,0,18962,0,0,0,0,0,0,0,0,18962,0,0,0,0,0,0,0,0,18962]⟩,
   ⟨0,0,[]⟩,
   ⟨0,56887,[0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962,0,0,18962]⟩⟩

def plan43 : Plan :=
  ⟨0,
   ⟨96883,1,[0,0,0,0,29176,17500,0,17500,8752,0,0,0,0,20424,8748,0,8748,0,0,0,0,0,17496,8748,0,8748]⟩,
   ⟨124369,1,[0,0,0,0,29176,17500,0,17500,8752,0,0,0,0,20424,8748,0,8748,0,0,0,0,0,17496,8748,0,8748]⟩,
   ⟨0,80007,[0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750]⟩,
   ⟨0,56033,[0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750,0,29174,8750]⟩⟩

def plan44 : Plan :=
  ⟨0,
   ⟨177497,39387,[0,0,0,0,38779,0,0,0,0,0,0,0,0,29174,0,0,0,0,0,0,0,0,19569]⟩,
   ⟨176283,38780,[0,0,0,0,39386,0,0,0,0,0,0,0,0,29174,0,0,0,0,0,0,0,0,18962]⟩,
   ⟨0,1,[0,36473,0,0,36473,0,0,36473,0,0,36473,0,0,21876,0,0,21876,0,0,36473,0,0,21876,0,0,21876]⟩,
   ⟨0,30930,[0,49295,0,0,29478,0,0,29478,0,0,29478,0,0,28871,0,0,28871,0,0,29478,0,0,28871,0,0,9054]⟩⟩

def plan45 : Plan :=
  ⟨0,
   ⟨217889,0,[]⟩,
   ⟨116857,1,[0,37924,0,0,37924,0,0,17500]⟩,
   ⟨111816,1,[0,37924,0,0,17500,0,0,17500,0,0,0,0,0,0,0,0,0,0,0,20424]⟩,
   ⟨0,24659,[0,17496,20428,17496,37924,37920,20428,17500,17496,0,0,0,0,0,0,0,0,0,0,0,4,0,20428,17496,20424,17496,17496]⟩⟩

def plan46 : Plan :=
  ⟨0,
   ⟨133121,1,[0,0,0,0,0,0,0,0,0,0,0,0,0,8752,0,0,8748,0,0,0,0,0,8748,0,0,8752]⟩,
   ⟨0,52531,[0,0,0,0,29174,0,0,8750,0,0,0,0,0,29174,0,0,8750,0,0,0,0,0,29174,0,0,8750]⟩,
   ⟨0,1,[0,0,0,0,29174,0,0,8750,0,0,0,0,0,29174,0,0,8750,0,0,0,0,0,29174,0,0,8750]⟩,
   ⟨0,34995,[0,0,0,0,20428,17500,0,17500,17500,0,0,0,0,20424,17496,0,17496,0,0,0,0,0,17496]⟩⟩

def plan47 : Plan :=
  ⟨0,
   ⟨112695,1,[0,0,0,0,0,0,0,0,0,0,0,0,0,29174,0,0,0,0,0,0,0,0,8750]⟩,
   ⟨0,54593,[0,0,0,0,29174,0,0,0,0,0,0,0,0,29174,0,0,0,0,0,0,0,0,29174]⟩,
   ⟨0,62106,[0,0,0,0,29174,0,0,8750,0,0,0,0,0,29174,0,0,8750,0,0,0,0,0,29174,0,0,8750]⟩,
   ⟨0,1,[0,0,0,0,29174,0,0,8750,0,0,0,0,0,29174,0,0,8750,0,0,0,0,0,29174,0,0,8750]⟩⟩

def plan48 : Plan :=
  ⟨224,
   ⟨115173,0,[]⟩,
   ⟨237030,0,[]⟩,
   ⟨63679,226,[17496,17496,37924,0,0,0,0,40852,0,0,0,0,0,0,0,0,0,0,17500,17496,17496,0,0,0,4]⟩,
   ⟨63679,226,[17496,35990,17496,0,0,0,0,22359,20428,0,0,0,0,0,0,0,0,0,17500,17496,17496,0,0,0,4]⟩⟩

def plans : List Plan := [plan0,plan1,plan2,plan3,plan4,plan5,plan6,plan7,plan8,plan9,plan10,plan11,plan12,plan13,plan14,plan15,plan16,plan17,plan18,plan19,plan20,plan21,plan22,plan23,plan24,plan25,plan26,plan27,plan28,plan29,plan30,plan31,plan32,plan33,plan34,plan35,plan36,plan37,plan38,plan39,plan40,plan41,plan42,plan43,plan44,plan45,plan46,plan47,plan48]

set_option maxHeartbeats 14000000 in
theorem all_plans : ∀ P ∈ tricky, ∃ D, verifyShape P D = true := by
  have h : ((tricky.zip plans).all fun t => verifyShape t.1 t.2) = true := by
    decide +kernel
  have eq : (tricky.zip plans).map Prod.fst = tricky := by rfl
  intro P hp
  rw [← eq] at hp
  obtain ⟨⟨p,d⟩,ht,rfl⟩ := List.mem_map.mp hp
  exact ⟨d,List.all_eq_true.mp h _ ht⟩

def tag (S : Finset W) (i : I) (x : W) := min 3 (slice S i (x i)).card

def sizeAt (S : Finset W) (i : I) (x : W) := mass S.card (row S i) (tag S i x)

theorem tag_pos (hx : x ∈ S) (i : I) : 1 ≤ tag S i x ∧ tag S i x ≤ 3 := by
  have hm : x ∈ slice S i (x i) := mem_slice.mpr ⟨hx,rfl⟩
  have := card_pos.mpr ⟨_,hm⟩
  unfold tag
  omega

theorem mult_eq (hx : x ∈ S) (i : I) :
    mult (row S i) (tag S i x) =
    (univ.filter fun z => min 3 (slice S i z).card = tag S i x).card := by
  have hm := tag_pos hx i
  rcases (show tag S i x = 1 ∨ tag S i x = 2 ∨ tag S i x = 3 by omega) with e|e|e
  · rw [e]
    change number S i 1 = _
    unfold number
    exact congrArg card (filter_congr fun _ _ => by omega)
  · rw [e]
    change number S i 2 = _
    unfold number
    exact congrArg card (filter_congr fun _ _ => by omega)
  · rw [e]
    change thick (row S i) = _
    rw [← (dims S i).2.2]
    exact congrArg card (filter_congr fun _ _ => by omega)

theorem tag_mem (hx : x ∈ S) (i : I) : tag S i x ∈ labels (row S i) := by
  have h := tag_pos hx i
  simp only [labels,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq,
    mult_eq hx]
  exact ⟨by omega,card_pos.mpr ⟨x i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩

theorem apart_ok (hx : x ∈ S) (i : I) (he : x i ≠ y i) :
    apart (row S i) (tag S i x) (tag S i y) = true := by
  rw [apart,decide_eq_true_eq]
  by_cases h : tag S i x = tag S i y
  · right
    rw [mult_eq hx]
    have hc : ({x i,y i} : Finset A).card = 2 := by simp [he]
    rw [← hc]
    exact card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,h.symm⟩)))
  exact Or.inl h

theorem same_tag (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (i : I) (he : x i = y i) :
    tag S i x = tag S i y ∧ 2 ≤ tag S i x := by
  have hc : ({x,y} : Finset W).card = 2 := by simp [hne]
  have hu : {x,y} ⊆ slice S i (x i) := insert_subset (mem_slice.mpr ⟨hx,rfl⟩)
    (singleton_subset_iff.mpr (mem_slice.mpr ⟨hy,he.symm⟩))
  have h := card_le_card hu
  exact ⟨by simp [tag,he],by unfold tag; omega⟩

theorem size_le (S : Finset W) (i : I) (x : W) :
    sizeAt S i x ≤ (slice S i (x i)).card := by
  unfold sizeAt mass
  split
  · rename_i h
    have h1 := (dims S i).2.2.trans h.2
    have hm : x i ∈ kept S i 3 :=
      mem_filter.mpr ⟨mem_univ _,by have := h.1; unfold tag at this; omega⟩
    have he : kept S i 3 = {x i} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr hm) (by simp [h1])).symm
    have ha := (rare_sizes S i).2.2
    have hb := card_filter_add_card_filter_not (s := S) (fun y => y i = x i)
    rw [he] at ha
    simp only [rare,mem_singleton] at ha
    dsimp only [tail2,row,slice]
    omega
  exact min_le_right _ _

theorem agrees_le (S : Finset W) (j : I) (x : W) :
    (rare S j {x j}).card + sizeAt S j x ≤ S.card := by
  have h := card_filter_add_card_filter_not (s := S) (fun z => z j = x j)
  have u := size_le S j x
  simp only [rare,mem_singleton]
  unfold slice at u
  omega

theorem third_le (S : Finset W) (j : I) (h : x j ≠ y j) :
    (rare S j {x j,y j}).card + sizeAt S j x + sizeAt S j y ≤ S.card := by
  have h1 := card_filter_add_card_filter_not (s := S) (fun z => z j ∈ ({x j,y j} : Finset A))
  have h2 : (S.filter fun z => z j ∈ ({x j,y j} : Finset A)).card =
      (slice S j (x j)).card + (slice S j (y j)).card := by
    have t := sum_card_fiberwise_eq_card_filter S ({x j,y j} : Finset A) (fun z => z j)
    rw [sum_pair h] at t
    exact t.symm
  have u := size_le S j x
  have v := size_le S j y
  unfold rare
  omega

/-- A hole hit uses at least two mismatches with the singleton,
and an opposite hit uses a third one. -/
theorem single_mass (h : Inside {j,k,l} T) (hx : x ∈ T)
    (a : j ≠ k) (b : j ≠ l) (c : k ≠ l) :
    2 * hit T (lone {x} 2) 20 + hit T (lone {x} 3) 8 ≤
    (rare T j {x j}).card + (rare T k {x k}).card + (rare T l {x l}).card := by
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2
    (min_le_right _ ((T.filter (lone {x} 2)).card)))
    (min_le_right _ ((T.filter (lone {x} 3)).card))) ?_
  simp only [rare,card_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  simp only [lone,mem_singleton,forall_eq,dist3 h a b c hy hx]
  split_ifs <;> omega

theorem single_far (h : Inside {j,k,l} T) (hx : x ∈ T)
    (a : j ≠ k) (b : j ≠ l) (c : k ≠ l) :
    hit T (lone {x} 3) 8 ≤ (rare T j {x j}).card := by
  apply (min_le_right _ _).trans
  apply card_le_card
  intro y hy
  obtain ⟨ht,hh⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨ht,?_⟩
  have hd := hh x (mem_singleton_self _)
  rw [dist3 h a b c ht hx] at hd
  rw [mem_singleton]
  split_ifs at hd <;> omega

theorem single_arith (g y b c d w f : ℕ)
    (hw : w ≤ min (g-1) (y-2)) (hu : 2*w+f+b+c+d ≤ 3*g)
    (hf : f ≤ w) (hb : f+b ≤ g) (hc : f+c ≤ g) (hd : f+d ≤ g) :
    -(singleLoss g y b c d : ℤ) ≤ 283736 - 82080 * (w : ℤ) - 7602 * f := by
  have hh : f + max b (max c d) ≤ g := by
    rcases max_choice b (max c d) with e|e <;> rw [e]
    · exact hb
    rcases max_choice c d with k|k <;> rw [k] <;> assumption
  dsimp only [singleLoss]
  generalize max b (max c d) = t at hh ⊢
  have wl : w ≤ min (min (g-1) (y-2)) ((3*g-(b+c+d))/2) :=
    le_min hw ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by omega))
  generalize min (min (g-1) (y-2)) ((3*g-(b+c+d))/2) = m at wl ⊢
  have f' : f + 2*w ≤ min (min m (g-t)) (3*g-(b+c+d)-2*m) + 2*m := by omega
  omega

theorem single_bill (h : Inside {i,j,k,l} S)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (hs : slice S i a = {x}) {y : ℕ}
    (hf : (free S i a).card ≤ min (S.card-1) (y-2)) :
    -(singleLoss S.card y (sizeAt S j x) (sizeAt S k x) (sizeAt S l x) : ℤ) ≤
      charge S i a := by
  let T := proj S i a
  have ht := inside_proj h a
  have hx : x ∈ T := proj_mem (show x ∈ slice S i a by simp [hs])
  have hm (m : I) (ne : i ≠ m) :
      (rare T m {x m}).card + sizeAt S m x ≤ S.card :=
    le_trans (Nat.add_le_add (proj_rare S i m a {x m} ne) le_rfl)
      (agrees_le S m x)
  have h1 := hm j ij
  have h2 := hm k ik
  have h3 := hm l il
  have h4 := single_mass ht hx jk jl kl
  have h5 := single_far ht hx jk jl kl
  have h6 := single_far (show Inside {k,j,l} T by rw [insert_comm]; exact ht)
    hx jk.symm kl jl
  have h7 := single_far (show Inside {l,j,k} T by rw [insert_comm l, pair_comm l]; exact ht)
    hx jl.symm kl.symm jk
  have he : hit T (lone {x} 3) 8 ≤ hit T (lone {x} 2) 20 := by
    apply min_le_min (by decide)
    exact card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
      fun t hu => le_trans (by decide : 2 ≤ 3) ((mem_filter.mp hz).2 t hu)⟩)
  rw [charge,layer,hs]
  simp only [card_singleton,Nat.one_ne_zero,↓reduceIte]
  refine single_arith _ _ _ _ _ _ _ ?_ ?_ he ?_ ?_ ?_
  · unfold free at hf
    rw [hs] at hf
    exact (min_le_right _ _).trans hf
  all_goals subst T; omega

theorem good_two (hne : x ≠ y) (m : ℕ) (hm : 0 < m) :
    good {x,y} m ↔ hammingDist x y = m := by
  simp [good,hne,hammingDist_comm y x,show (0:ℕ) ≠ m by omega]

theorem near_hits (h : Inside {j,k,l} T) (hx : x ∈ T) (hy : y ∈ T)
    (a : j ≠ k) (b : j ≠ l) (c : k ≠ l) (e : x j = y j) :
    (T.filter (groupHit {x,y} 3)).card ≤ (rare T j {x j}).card ∧
    (T.filter (groupHit {x,y} 3)).card ≤ (rare T k {x k,y k}).card +
      (rare T l {x l,y l}).card := by
  have all (z : W) (hz : z ∈ T.filter (groupHit {x,y} 3)) :
      z j ≠ x j ∧ ((z k ≠ x k ∧ z k ≠ y k) ∨ (z l ≠ x l ∧ z l ≠ y l)) := by
    obtain ⟨ht,he⟩ := mem_filter.mp hz
    have hd : 5 ≤ hammingDist z x + hammingDist z y := by
      simp only [groupHit,mix_two,mixed,mem_insert,mem_singleton,forall_eq_or_imp,
        forall_eq] at he
      omega
    rw [dist3 h a b c ht hx,dist3 h a b c ht hy,← e] at hd
    split_ifs at hd <;> first | omega | tauto
  constructor
  · refine card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,?_⟩
    simpa only [mem_singleton] using (all z hz).1
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro z hz
  have ht := (mem_filter.mp hz).1
  rcases (all z hz).2 with he|he
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,by simp [he]⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨ht,by simp [he]⟩)

theorem cap_near (h : Inside {i,j,k,l} S) (hx : x ∈ slice S i a) (hy : y ∈ slice S i a)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (ej : x j = y j) (ek : x k ≠ y k) (el : x l ≠ y l) :
    hit (proj S i a) (groupHit {x,y} 3) 10 ≤
      min (S.card - sizeAt S j x) (2*S.card -
      (sizeAt S k x + sizeAt S k y + sizeAt S l x + sizeAt S l y)) := by
  obtain ⟨u,v⟩ := near_hits (inside_proj h a) (proj_mem hx) (proj_mem hy) jk jl kl ej
  have uj := proj_rare S i j a {x j} ij
  have uk := proj_rare S i k a {x k,y k} ik
  have ul := proj_rare S i l a {x l,y l} il
  have hj := agrees_le S j x
  have hk := third_le S k ek
  have hl := third_le S l el
  unfold hit
  omega

theorem paid_near (h : Inside {i,j,k,l} S) (hx : x ∈ slice S i a) (hy : y ∈ slice S i a)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    {t z : ℕ}
    (ok : nearOK S.card t z (row S j) (row S k) (row S l)
      (tag S j x) (tag S k x) (tag S l x) (tag S j y) (tag S k y) (tag S l y) = true)
    (ej : x j = y j) (ek : x k ≠ y k) (el : x l ≠ y l)
    (ht : hit (proj S i a) (groupHit {x,y} 3) 10 ≤ t) :
    7128*t + 20424*hit (proj S i a) (groupHit {x,y} 3) 10 ≤ 51860 + z := by
  have hxs := (mem_slice.mp hx).1
  have hys := (mem_slice.mp hy).1
  have hne : x ≠ y := fun he => ek (congrFun he k)
  have hh := same_tag hxs hys hne j ej
  have hh' := cap_near h hx hy ij ik il jk jl kl ej ek el
  simp only [nearOK,← hh.1,hh.2,apart_ok hxs k ek,apart_ok hxs l el,
    and_self,decide_true,Bool.true_and,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
  exact le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (le_min ht hh'))) ok

theorem paid_pair (h : Inside {i,j,k,l} S) (hxy : slice S i a = {x,y}) (hne : x ≠ y)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    {t z : ℕ} (ht : (free S i a).card ≤ t)
    (ok : endsOK S.card t z (row S j) (row S k) (row S l)
      (tag S j x) (tag S k x) (tag S l x) (tag S j y) (tag S k y) (tag S l y) = true) :
    -(z : ℤ) ≤ charge S i a := by
  have hx : x ∈ slice S i a := by simp [hxy]
  have hy : y ∈ slice S i a := by simp [hxy]
  have hxs := (mem_slice.mp hx).1
  have hp : ({x,y} : Finset W).card = 2 := by simp [hne]
  unfold free at ht
  rw [hxy] at ht
  have h0 (p : W → Prop) [DecidablePred p] (b : ℕ) (hh : ∀ u, p u → lone {x,y} 2 u) :
      hit (proj S i a) p b ≤ min b t :=
    min_le_min le_rfl (le_trans (card_le_card fun u hu =>
      mem_filter.mpr ⟨(mem_filter.mp hu).1,hh u (mem_filter.mp hu).2⟩) ht)
  have hd := dist3 (inside_proj h a) jk jl kl (proj_mem hx) (proj_mem hy)
  simp only [endsOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ht3,ha⟩,hb⟩,hc⟩ := ok
  rw [charge,layer,hxy]
  simp only [hp,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,↓reduceIte,
    good_two hne 2 (by decide),good_two hne 3 (by decide)]
  split
  · rename_i h2
    have hh : hit (proj S i a) (groupHit {x,y} 3) 10 ≤ t :=
      le_trans (h0 _ 10 (group_hole hp (by decide : 2 ≤ 3))) (min_le_right _ _)
    have hr : hit (proj S i a) (lone {x,y} 2) 15 ≤ t := (min_le_right _ _).trans ht
    have pay : 7128*t + 20424*hit (proj S i a) (groupHit {x,y} 3) 10 ≤ 51860 + z := by
      by_cases ej : x j = y j
      · exact paid_near h hx hy ij ik il jk jl kl ha ej
          (by split_ifs at hd <;> omega) (by split_ifs at hd <;> omega) hh
      by_cases ek : x k = y k
      · exact paid_near (show Inside {i,k,j,l} S by rw [insert_comm k]; exact h) hx hy
          ik ij il jk.symm kl jl hb ek ej (by split_ifs at hd <;> omega) hh
      exact paid_near (show Inside {i,l,j,k} S by rw [insert_comm l,pair_comm l]; exact h)
        hx hy il ij ik jl.symm kl.symm jk hc (by split_ifs at hd <;> omega) ej ek hh
    omega
  split
  · rename_i h3
    have ej : x j ≠ y j := by split_ifs at hd <;> omega
    have ek : x k ≠ y k := by split_ifs at hd <;> omega
    have el : x l ≠ y l := by split_ifs at hd <;> omega
    simp only [apart_ok hxs j ej,apart_ok hxs k ek,apart_ok hxs l el,Bool.true_and,
      Bool.not_true,Bool.false_or,decide_eq_true_eq] at ht3
    have h1 := h0 _ 6 (mix_hole hp)
    have h2 := h0 _ 12 (group_hole hp (by decide : 2 ≤ 2))
    omega
  omega

def due (S : Finset W) (i j k l : I) (P : Budget) (x : W) :=
  loss S.card (row S j) (row S k) (row S l) P (tag S i x)
    (tag S j x) (tag S k x) (tag S l x)

theorem on_rows {f : ℕ → ℕ → ℕ → Bool}
    (ok : eachTriple (row S j) (row S k) (row S l) f = true) (hx : x ∈ S) :
    f (tag S j x) (tag S k x) (tag S l x) = true := by
  simp only [eachTriple,List.all_eq_true] at ok
  exact ok _ (tag_mem hx _) _ (tag_mem hx _) _ (tag_mem hx _)

theorem due_layer (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card) (hh : S.card ≤ 27)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (P : Budget) (ok : axisOK S.card (row S i) (row S j) (row S k) (row S l) P = true)
    (a : A) :
    (if (slice S i a).card = 0 then (303534 : ℤ) -
      (67452 : ℤ) * (min S.card (room (row S j) (row S k) (row S l)) : ℕ) else (0 : ℤ)) ≤
      charge S i a + ∑ x ∈ slice S i a, (due S i j k l P x : ℤ) := by
  obtain ⟨hp,hf⟩ := projection_bounds h hg ij ik il jk jl kl a
  rw [min_eq_left hh] at hp hf
  by_cases he : (slice S i a).card = 0
  · rw [ite_eq_left he,charge,layer,ite_eq_left he,card_eq_zero.mp he,sum_empty]
    omega
  rw [ite_eq_right he]
  by_cases h1 : (slice S i a).card = 1
  · obtain ⟨x,hx⟩ := card_eq_one.mp h1
    have hs : x i = a := (mem_slice.mp (show x ∈ slice S i a by simp [hx])).2
    have hb := single_bill h ij ik il jk jl kl hx (hf h1)
    rw [hx,sum_singleton]
    have hd : due S i j k l P x =
        singleLoss S.card (room (row S j) (row S k) (row S l))
          (sizeAt S j x) (sizeAt S k x) (sizeAt S l x) := by
      simp [due,loss,tag,hs,h1,sizeAt]
    rw [hd]
    omega
  by_cases h2 : (slice S i a).card = 2
  · obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp h2
    have hx := mem_slice.mp (show x ∈ slice S i a by simp [hxy])
    have hy := mem_slice.mp (show y ∈ slice S i a by simp [hxy])
    have hz : 0 < (row S i).2.2 := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h2⟩⟩
    rw [axisOK,Bool.or_eq_true] at ok
    have hz' := ok.resolve_left (by simp [hz.ne'])
    have := free_le S i a
    have ht : (free S i a).card ≤ min S.card (room (row S j) (row S k) (row S l)) - 2 := by omega
    simp only [eachTriple,List.all_eq_true] at hz'
    have hz'' := hz' _ (tag_mem hx.1 j) _ (tag_mem hx.1 k) _ (tag_mem hx.1 l)
      _ (tag_mem hy.1 j) _ (tag_mem hy.1 k) _ (tag_mem hy.1 l)
    have hc := paid_pair h hxy hne ij ik il jk jl kl ht hz''
    rw [hxy,sum_pair hne]
    have hd (w : W) (hw : w i = a) :
        due S i j k l P w = share P (tag S j w) (tag S k w) (tag S l w) := by
      simp [due,loss,tag,hw,h2]
    rw [hd x hx.2,hd y hy.2]
    omega
  have hn (d : ℕ) : ¬ good (slice S i a) d := fun hp => h2 hp.1
  rw [charge,layer,ite_eq_right he,ite_eq_right h1,ite_eq_right (hn 2),ite_eq_right (hn 3),zero_add]
  exact sum_nonneg fun _ _ => Int.natCast_nonneg _

theorem over_slices (S : Finset W) (i : I) (f : W → ℤ) :
    (∑ a, ∑ x ∈ slice S i a, f x) = ∑ x ∈ S, f x := by
  simp only [slice,sum_filter]
  rw [sum_comm]
  simp

theorem budget_sum (S : Finset W) (i : I) (P : Budget) :
    ∑ x ∈ S, (budget P (tag S i x) : ℤ) =
      ((row S i).2.1 * P.single + 2 * (row S i).2.2 * P.pairFee : ℕ) := by
  rw [← over_slices S i]
  let f (m : ℕ) : ℤ := m * (budget P (min 3 m) : ℤ)
  have h (a : A) : ∑ x ∈ slice S i a, (budget P (tag S i x) : ℤ) = f (slice S i a).card := by
    unfold f
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ hx => by rw [tag,(mem_slice.mp hx).2]
  rw [sum_congr rfl (fun a _ => h a),agg S i f (by
    intro m hm
    simp [f,min_eq_left hm,budget])]
  norm_num [f,budget,row]
  ring

theorem col_due (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card) (hh : S.card ≤ 27)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (P : Budget) (ok : axisOK S.card (row S i) (row S j) (row S k) (row S l) P = true) :
    (row S i).1 * (303534 : ℤ) -
      expense S.card (row S i) (row S j) (row S k) (row S l) P ≤
    score S i + (∑ x ∈ S, (due S i j k l P x : ℤ)) -
      ∑ x ∈ S, (budget P (tag S i x) : ℤ) := by
  have hc := sum_le_sum (s := (univ : Finset A)) fun a _ =>
    due_layer h hg hh ij ik il jk jl kl P ok a
  rw [sum_add_distrib,over_slices,← sum_filter,sum_const,nsmul_eq_mul] at hc
  rw [budget_sum,score,expense]
  simp only [row,number,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hc ⊢
  rw [mul_sub] at hc
  omega

def dense (S : Finset W) (i j k l : I) (x : W) :=
  tag S i x = 3 ∧ tag S j x = 3 ∧ tag S k x = 3 ∧ tag S l x = 3

instance (S : Finset W) (i j k l : I) : DecidablePred (dense S i j k l) := by
  intro x
  unfold dense
  infer_instance

theorem dense_bound (h : Inside {i,j,k,l} S) :
    (S.filter (dense S i j k l)).card ≤
      thick (row S i) * thick (row S j) * thick (row S k) * thick (row S l) := by
  rw [← (dims S i).2.2,← (dims S j).2.2,← (dims S k).2.2,← (dims S l).2.2,
    ← card_product,← card_product,← card_product]
  apply card_le_card_of_injOn (fun x : W => (((x i,x j),x k),x l))
  · intro x hx
    obtain ⟨a,b,c,d⟩ := (mem_filter.mp hx).2
    simp only [tag] at a b c d
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,by dsimp only; omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp only; omega⟩⟩,
      mem_filter.mpr ⟨mem_univ _,by dsimp only; omega⟩⟩,mem_filter.mpr ⟨mem_univ _,by dsimp only; omega⟩⟩
  intro x hx y hy he
  simp only [Prod.mk.injEq] at he
  funext m
  by_cases hm : m ∈ ({i,j,k,l} : Finset I)
  · simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact he.1.1.1
    · exact he.1.1.2
    · exact he.1.2
    exact he.2
  exact h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 m hm

theorem total_due (S : Finset W) (i j k l : I) (D : Plan)
    (ho : ((labels (row S i)).all fun a =>
      eachTriple (row S j) (row S k) (row S l)
        (rowOK S.card (row S i) (row S j) (row S k) (row S l) D a)) = true) :
    (∑ x ∈ S, (due S i j k l D.a x : ℤ)) + (∑ x ∈ S, (due S j i k l D.b x : ℤ)) +
      (∑ x ∈ S, (due S k i j l D.c x : ℤ)) + (∑ x ∈ S, (due S l i j k D.d x : ℤ)) +
      (D.rebate : ℤ) * S.card - (D.rebate : ℤ) * (S.filter (dense S i j k l)).card ≤
    (∑ x ∈ S, (budget D.a (tag S i x) : ℤ)) + (∑ x ∈ S, (budget D.b (tag S j x) : ℤ)) +
      (∑ x ∈ S, (budget D.c (tag S k x) : ℤ)) + (∑ x ∈ S, (budget D.d (tag S l x) : ℤ)) := by
  rw [mul_comm (D.rebate : ℤ),mul_comm (D.rebate : ℤ),← nsmul_eq_mul,← nsmul_eq_mul,
    ← sum_const,← sum_const,sum_filter]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun x hx => ?_
  have he := on_rows (List.all_eq_true.mp ho _ (tag_mem hx _)) hx
  rw [rowOK,decide_eq_true_eq] at he
  unfold due dense
  split_ifs at he ⊢ <;> omega

theorem planned (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card) (hh : S.card ≤ 27)
    (a : i ≠ j) (b : i ≠ k) (c : i ≠ l) (d : j ≠ k) (e : j ≠ l) (f : k ≠ l)
    (D : Plan) (ok : planOK S.card (row S i) (row S j) (row S k) (row S l) D = true) :
    2230560 ≤ 487712 * (S.card : ℤ) + ∑ m ∈ ({i,j,k,l} : Finset I), score S m := by
  simp only [planOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨oi,oj⟩,ok⟩,ol⟩,oh⟩,money⟩ := ok
  have hi := col_due h hg hh a b c d e f D.a oi
  have hj := col_due (show Inside {j,i,k,l} S by rw [insert_comm]; exact h)
    hg hh a.symm d e b c f D.b oj
  have hk := col_due (show Inside {k,i,j,l} S by rw [insert_comm k,insert_comm k]; exact h)
    hg hh b.symm d.symm f a c e D.c ok
  have hl := col_due (show Inside {l,i,j,k} S by rw [insert_comm l,insert_comm l,pair_comm l]; exact h)
    hg hh c.symm e.symm f.symm a b d D.d ol
  have ht := total_due S i j k l D oh
  have he := Nat.mul_le_mul_left D.rebate (dense_bound h)
  rw [sum4 (score S) a b c d e f]
  have hm := Int.ofNat_le.mpr money
  have hd := Int.ofNat_le.mpr he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul] at hm hd
  omega

def fits (g : ℕ) (p q r s : Row) :=
  largeTest g p q r s || (decide (6 ≤ g ∧ g ≤ 9) && tricky.contains (g,p,q,r,s))

theorem from_profile (h : Inside {i,j,k,l} S) (hg : 5 ≤ S.card)
    (a : i ≠ j) (b : i ≠ k) (c : i ≠ l) (d : j ≠ k) (e : j ≠ l) (f : k ≠ l)
    (ht : fits (min S.card 27) (row S i) (row S j) (row S k) (row S l) = true) :
    2230560 ≤ 487712 * (S.card : ℤ) + ∑ m ∈ ({i,j,k,l} : Finset I), score S m := by
  simp only [fits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ht
  rcases ht with hc|⟨hh,hz⟩
  · exact from_large h hg a b c d e f hc
  have hn : S.card ≤ 27 := by omega
  rw [min_eq_left hn] at hz
  obtain ⟨D,hd⟩ := all_plans _ hz
  exact planned h hg hn a b c d e f D hd

def sweep (L : List Row) (G : List ℕ) : Bool :=
  L.all fun p => L.all fun q => decide (key p > key q) ||
    L.all fun r => decide (key q > key r) ||
      L.all fun s => decide (key r > key s) || G.all (fun g => fits g p q r s)

def testGroups : List (List ℕ) :=
  [[8,9],[10,11,12],[13,14,15],[16,17,18],[19,20,21],[22,23,24],[25,26,27]]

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
    fits g p q r s = true := by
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
    2230560 ≤ 487712 * (S.card : ℤ) + ∑ i ∈ F, score S i := by
  obtain ⟨i,j,k,l,a,b,c,d,e,f,rfl,u,v,w⟩ := ordered hf (fun i => key (row S i))
  apply from_profile h (by omega) a b c d e f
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
  | [] => 1000000 + 303534 - 67452 * cnt m
  | [x] => 1000000 + 283736 - (82080 * cnt (m &&& two g q r s x) + 89682 * cnt (m &&& three g q r s x))
  | [x,y] =>
    let z := (two g q r s x &&& three g q r s y) ||| (three g q r s x &&& two g q r s y)
    let t := cnt (m &&& z)
    if (two g q r s x).testBit y then
      let w := z ||| (three g q r s x &&& three g q r s y)
      1051860 - (7128 * cnt (m &&& (w ||| (two g q r s x &&& two g q r s y))) + 20424 * cnt (m &&& w))
    else if (three g q r s x).testBit y then
      1009048 - (2412 * cnt (m &&& (z ||| (two g q r s x &&& two g q r s y))) + 4224*t)
    else 1000000
  | _ => 1000000

def valCol (g p q r s : ℕ) :=
  let f := billCell g q r s (reps g q r s)
  f (block g p 0) + f (block g p 1) + f (block g p 2)

def band (g p q r s x : ℕ) :=
  min 2 (cnt (eqm g p x &&& three g q r s x))

def slot (g x p q a b : ℕ) : ℤ :=
  if cnt (eqm g p x &&& eqm g q x) = 1 then toll a b else 0

def allSlots (g p q r s : ℕ) : ℤ :=
  ∑ x ∈ range g,
    let a := band g p q r s x
    let b := band g q p r s x
    let c := band g r p q s x
    let d := band g s p q r x
    let t := slot g x
    t p q a b + (t p r a c + t p s a d) +
    (t q p b a + (t q r b c + t q s b d)) +
    (t r p c a + (t r q c b + t r s c d)) +
    (t s p d a + (t s q d b + t s r d c))

/-! Before computing representatives, charge for all projected words
with multiplicity. For a pair, use its distance and the number of
other words. Both changes give lower bounds. -/

def quickCell (g q r s : ℕ) : List ℕ → ℕ
  | [] => 1303534 - 67452 * g
  | [x] => 1283736 - (82080 * cnt (two g q r s x) + 89682 * cnt (three g q r s x))
  | [x,y] =>
    if (two g q r s x).testBit y then 1051860 - 27552 * (g-2)
    else if (three g q r s x).testBit y then 1009048 - 6636 * (g-2)
    else 1000000
  | _ => 1000000

def quickCol (g p q r s : ℕ) :=
  let f := quickCell g q r s
  f (block g p 0) + f (block g p 1) + f (block g p 2)

def quick (g p q r s : ℕ) := decide (14230560 ≤ 487712*g +
  quickCol g p q r s + quickCol g q p r s + quickCol g r p q s + quickCol g s p q r)

def test4 (g p q r s : ℕ) : Bool :=
  quick g p q r s ||
  decide (cnt (flags g fun x =>
    (same g q r s x &&& eqm g p x) &&& (2^x-1) == 0) ≠ g) ||
  (let fees := valCol g p q r s + valCol g q p r s + valCol g r p q s + valCol g s p q r
   decide (2230560 + 12000000 ≤ 487712*g + fees) ||
   decide ((2230560 + 12000000 : ℤ) ≤ 500024 * g + fees + 513 * allSlots g p q r s))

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
  (decide (5 ≤ g) && fits g p q r s) ||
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

set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_123_0 : full 6 (pool 6 (0,1,1)) ((pool 6 (0,1,1)).take 4)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) true true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_123_1 : full 6 (pool 6 (0,1,1)) (((pool 6 (0,1,1)).drop 4).take 3)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) true true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_123_2 : full 6 (pool 6 (0,1,1)) ((((pool 6 (0,1,1)).drop 4).drop 3).take 1)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) true true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_123_3 : full 6 (pool 6 (0,1,1)) (((((pool 6 (0,1,1)).drop 4).drop 3).drop 1).take 1)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) true true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_123_4 : full 6 (pool 6 (0,1,1)) ((((((pool 6 (0,1,1)).drop 4).drop 3).drop 1).drop 1).take 6)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) true true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_123_5 : full 6 (pool 6 (0,1,1)) (((((((pool 6 (0,1,1)).drop 4).drop 3).drop 1).drop 1).drop 6).take 3)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) true true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_123_6 : full 6 (pool 6 (0,1,1)) ((((((((pool 6 (0,1,1)).drop 4).drop 3).drop 1).drop 1).drop 6).drop 3).take 4)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) true true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_123_7 : full 6 (pool 6 (0,1,1)) ((((((((pool 6 (0,1,1)).drop 4).drop 3).drop 1).drop 1).drop 6).drop 3).drop 4)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) true true true = true := by decide +kernel
theorem test6_123_123_123_123 : tupleCheck 6 (0,1,1) (0,1,1) (0,1,1) (0,1,1) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 4 ?_ ?_
  · exact test6_123_123_123_123_0
  refine fullSplit 3 ?_ ?_
  · exact test6_123_123_123_123_1
  refine fullSplit 1 ?_ ?_
  · exact test6_123_123_123_123_2
  refine fullSplit 1 ?_ ?_
  · exact test6_123_123_123_123_3
  refine fullSplit 6 ?_ ?_
  · exact test6_123_123_123_123_4
  refine fullSplit 3 ?_ ?_
  · exact test6_123_123_123_123_5
  refine fullSplit 4 ?_ ?_
  · exact test6_123_123_123_123_6
  exact test6_123_123_123_123_7

set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_222_0 : full 6 (pool 6 (0,1,1)) ((pool 6 (0,1,1)).take 7)
    (pool 6 (0,1,1)) (pool 6 (0,0,3)) true true false = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_222_1 : full 6 (pool 6 (0,1,1)) (((pool 6 (0,1,1)).drop 7).take 8)
    (pool 6 (0,1,1)) (pool 6 (0,0,3)) true true false = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_222_2 : full 6 (pool 6 (0,1,1)) ((((pool 6 (0,1,1)).drop 7).drop 8).take 6)
    (pool 6 (0,1,1)) (pool 6 (0,0,3)) true true false = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_222_3 : full 6 (pool 6 (0,1,1)) (((((pool 6 (0,1,1)).drop 7).drop 8).drop 6).take 23)
    (pool 6 (0,1,1)) (pool 6 (0,0,3)) true true false = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_123_123_123_222_4 : full 6 (pool 6 (0,1,1)) (((((pool 6 (0,1,1)).drop 7).drop 8).drop 6).drop 23)
    (pool 6 (0,1,1)) (pool 6 (0,0,3)) true true false = true := by decide +kernel
theorem test6_123_123_123_222 : tupleCheck 6 (0,1,1) (0,1,1) (0,1,1) (0,0,3) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 7 ?_ ?_
  · exact test6_123_123_123_222_0
  refine fullSplit 8 ?_ ?_
  · exact test6_123_123_123_222_1
  refine fullSplit 6 ?_ ?_
  · exact test6_123_123_123_222_2
  refine fullSplit 23 ?_ ?_
  · exact test6_123_123_123_222_3
  exact test6_123_123_123_222_4

set_option maxHeartbeats 9800000 in
theorem test6_113_123_123_123_0 : full 6 (pool 6 (0,2,0)) ((pool 6 (0,1,1)).take 7)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_113_123_123_123_1 : full 6 (pool 6 (0,2,0)) ((pool 6 (0,1,1)).drop 7)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) false true true = true := by decide +kernel
theorem test6_113_123_123_123 : tupleCheck 6 (0,2,0) (0,1,1) (0,1,1) (0,1,1) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 7 ?_ ?_
  · exact test6_113_123_123_123_0
  exact test6_113_123_123_123_1

set_option maxHeartbeats 9800000 in
theorem test6_013_123_123_123_0 : full 6 (pool 6 (1,1,0)) ((pool 6 (0,1,1)).take 9)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test6_013_123_123_123_1 : full 6 (pool 6 (1,1,0)) ((pool 6 (0,1,1)).drop 9)
    (pool 6 (0,1,1)) (pool 6 (0,1,1)) false true true = true := by decide +kernel
theorem test6_013_123_123_123 : tupleCheck 6 (1,1,0) (0,1,1) (0,1,1) (0,1,1) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 9 ?_ ?_
  · exact test6_013_123_123_123_0
  exact test6_013_123_123_123_1

set_option maxHeartbeats 9800000 in
theorem test6_113_123_123_023 : tupleCheck 6 (0,2,0) (0,1,1) (0,1,1) (1,0,1) = true := by decide +kernel

set_option maxHeartbeats 9800000 in
theorem test6_113_123_123_222 : tupleCheck 6 (0,2,0) (0,1,1) (0,1,1) (0,0,3) = true := by decide +kernel

set_option maxHeartbeats 9800000 in
theorem test6_113_113_123_123 : tupleCheck 6 (0,2,0) (0,2,0) (0,1,1) (0,1,1) = true := by decide +kernel

set_option maxHeartbeats 9800000 in
theorem test6_113_123_123_033 : tupleCheck 6 (0,2,0) (0,1,1) (0,1,1) (1,0,0) = true := by decide +kernel

set_option maxHeartbeats 9800000 in
theorem six_0_0 : (decide (priority 6 (2,0,0) > priority 6 (2,0,0)) ||
    lastTwo 6 (2,0,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_0_1 : (decide (priority 6 (2,0,0) > priority 6 (1,1,0)) ||
    lastTwo 6 (2,0,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_0_2 : (decide (priority 6 (2,0,0) > priority 6 (1,0,1)) ||
    lastTwo 6 (2,0,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_0_3 : (decide (priority 6 (2,0,0) > priority 6 (0,2,0)) ||
    lastTwo 6 (2,0,0) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_0_4 : (decide (priority 6 (2,0,0) > priority 6 (1,0,0)) ||
    lastTwo 6 (2,0,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_0_5 : (decide (priority 6 (2,0,0) > priority 6 (0,1,1)) ||
    lastTwo 6 (2,0,0) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_0_6 : (decide (priority 6 (2,0,0) > priority 6 (0,0,3)) ||
    lastTwo 6 (2,0,0) (0,0,3)) = true := by decide +kernel
theorem six_0 : lastThree 6 (2,0,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,six_0_0,six_0_1,six_0_2,six_0_3,six_0_4,six_0_5,six_0_6,
    Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem six_1_0 : (decide (priority 6 (1,1,0) > priority 6 (2,0,0)) ||
    lastTwo 6 (1,1,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_1_1 : (decide (priority 6 (1,1,0) > priority 6 (1,1,0)) ||
    lastTwo 6 (1,1,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_1_2 : (decide (priority 6 (1,1,0) > priority 6 (1,0,1)) ||
    lastTwo 6 (1,1,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_1_3 : (decide (priority 6 (1,1,0) > priority 6 (0,2,0)) ||
    lastTwo 6 (1,1,0) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_1_4 : (decide (priority 6 (1,1,0) > priority 6 (1,0,0)) ||
    lastTwo 6 (1,1,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_1_5 : lastTwo 6 (1,1,0) (0,1,1) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,test6_013_123_123_123,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_1_6 : (decide (priority 6 (1,1,0) > priority 6 (0,0,3)) ||
    lastTwo 6 (1,1,0) (0,0,3)) = true := by decide +kernel
theorem six_1 : lastThree 6 (1,1,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,six_1_0,six_1_1,six_1_2,six_1_3,six_1_4,six_1_5,six_1_6,
    Bool.or_true,Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem six_2_0 : (decide (priority 6 (1,0,1) > priority 6 (2,0,0)) ||
    lastTwo 6 (1,0,1) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_2_1 : (decide (priority 6 (1,0,1) > priority 6 (1,1,0)) ||
    lastTwo 6 (1,0,1) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_2_2 : (decide (priority 6 (1,0,1) > priority 6 (1,0,1)) ||
    lastTwo 6 (1,0,1) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_2_3 : (decide (priority 6 (1,0,1) > priority 6 (0,2,0)) ||
    lastTwo 6 (1,0,1) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_2_4 : (decide (priority 6 (1,0,1) > priority 6 (1,0,0)) ||
    lastTwo 6 (1,0,1) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_2_5 : (decide (priority 6 (1,0,1) > priority 6 (0,1,1)) ||
    lastTwo 6 (1,0,1) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_2_6 : (decide (priority 6 (1,0,1) > priority 6 (0,0,3)) ||
    lastTwo 6 (1,0,1) (0,0,3)) = true := by decide +kernel
theorem six_2 : lastThree 6 (1,0,1) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,six_2_0,six_2_1,six_2_2,six_2_3,six_2_4,six_2_5,six_2_6,
    Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem six_3_0 : (decide (priority 6 (0,2,0) > priority 6 (2,0,0)) ||
    lastTwo 6 (0,2,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_3_1 : (decide (priority 6 (0,2,0) > priority 6 (1,1,0)) ||
    lastTwo 6 (0,2,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_3_2 : (decide (priority 6 (0,2,0) > priority 6 (1,0,1)) ||
    lastTwo 6 (0,2,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_3_3 : lastTwo 6 (0,2,0) (0,2,0) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,test6_113_113_123_123,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_3_4 : (decide (priority 6 (0,2,0) > priority 6 (1,0,0)) ||
    lastTwo 6 (0,2,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_3_5 : lastTwo 6 (0,2,0) (0,1,1) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,test6_113_123_123_123,
    test6_113_123_123_023,
    test6_113_123_123_222,
    test6_113_123_123_033,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_3_6 : (decide (priority 6 (0,2,0) > priority 6 (0,0,3)) ||
    lastTwo 6 (0,2,0) (0,0,3)) = true := by decide +kernel
theorem six_3 : lastThree 6 (0,2,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,six_3_0,six_3_1,six_3_2,six_3_3,six_3_4,six_3_5,six_3_6,
    Bool.or_true,Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem six_4_0 : (decide (priority 6 (1,0,0) > priority 6 (2,0,0)) ||
    lastTwo 6 (1,0,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_4_1 : (decide (priority 6 (1,0,0) > priority 6 (1,1,0)) ||
    lastTwo 6 (1,0,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_4_2 : (decide (priority 6 (1,0,0) > priority 6 (1,0,1)) ||
    lastTwo 6 (1,0,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_4_3 : (decide (priority 6 (1,0,0) > priority 6 (0,2,0)) ||
    lastTwo 6 (1,0,0) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_4_4 : (decide (priority 6 (1,0,0) > priority 6 (1,0,0)) ||
    lastTwo 6 (1,0,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_4_5 : (decide (priority 6 (1,0,0) > priority 6 (0,1,1)) ||
    lastTwo 6 (1,0,0) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_4_6 : (decide (priority 6 (1,0,0) > priority 6 (0,0,3)) ||
    lastTwo 6 (1,0,0) (0,0,3)) = true := by decide +kernel
theorem six_4 : lastThree 6 (1,0,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,six_4_0,six_4_1,six_4_2,six_4_3,six_4_4,six_4_5,six_4_6,
    Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem six_5_0 : (decide (priority 6 (0,1,1) > priority 6 (2,0,0)) ||
    lastTwo 6 (0,1,1) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_5_1 : (decide (priority 6 (0,1,1) > priority 6 (1,1,0)) ||
    lastTwo 6 (0,1,1) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_5_2 : (decide (priority 6 (0,1,1) > priority 6 (1,0,1)) ||
    lastTwo 6 (0,1,1) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_5_3 : (decide (priority 6 (0,1,1) > priority 6 (0,2,0)) ||
    lastTwo 6 (0,1,1) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_5_4 : (decide (priority 6 (0,1,1) > priority 6 (1,0,0)) ||
    lastTwo 6 (0,1,1) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_5_5 : lastTwo 6 (0,1,1) (0,1,1) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,test6_123_123_123_123,
    test6_123_123_123_222,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_5_6 : (decide (priority 6 (0,1,1) > priority 6 (0,0,3)) ||
    lastTwo 6 (0,1,1) (0,0,3)) = true := by decide +kernel
theorem six_5 : lastThree 6 (0,1,1) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,six_5_0,six_5_1,six_5_2,six_5_3,six_5_4,six_5_5,six_5_6,
    Bool.or_true,Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem six_6_0 : (decide (priority 6 (0,0,3) > priority 6 (2,0,0)) ||
    lastTwo 6 (0,0,3) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_6_1 : (decide (priority 6 (0,0,3) > priority 6 (1,1,0)) ||
    lastTwo 6 (0,0,3) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_6_2 : (decide (priority 6 (0,0,3) > priority 6 (1,0,1)) ||
    lastTwo 6 (0,0,3) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_6_3 : (decide (priority 6 (0,0,3) > priority 6 (0,2,0)) ||
    lastTwo 6 (0,0,3) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_6_4 : (decide (priority 6 (0,0,3) > priority 6 (1,0,0)) ||
    lastTwo 6 (0,0,3) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_6_5 : (decide (priority 6 (0,0,3) > priority 6 (0,1,1)) ||
    lastTwo 6 (0,0,3) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem six_6_6 : (decide (priority 6 (0,0,3) > priority 6 (0,0,3)) ||
    lastTwo 6 (0,0,3) (0,0,3)) = true := by decide +kernel
theorem six_6 : lastThree 6 (0,0,3) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,six_6_0,six_6_1,six_6_2,six_6_3,six_6_4,six_6_5,six_6_6,
    Bool.and_self]
theorem six_check : localCheck 6 = true := by
  simp only [localCheck,types,List.all_cons,List.all_nil,six_0,six_1,six_2,six_3,six_4,six_5,six_6,Bool.and_self]

set_option maxHeartbeats 9800000 in
theorem test7_113_123_123_133_0 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,1)).take 8)
    (pool 7 (0,1,1)) (pool 7 (0,1,0)) false true false = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test7_113_123_123_133_1 : full 7 (pool 7 (0,2,0)) (((pool 7 (0,1,1)).drop 8).take 15)
    (pool 7 (0,1,1)) (pool 7 (0,1,0)) false true false = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test7_113_123_123_133_2 : full 7 (pool 7 (0,2,0)) ((((pool 7 (0,1,1)).drop 8).drop 15).take 3)
    (pool 7 (0,1,1)) (pool 7 (0,1,0)) false true false = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test7_113_123_123_133_3 : full 7 (pool 7 (0,2,0)) ((((pool 7 (0,1,1)).drop 8).drop 15).drop 3)
    (pool 7 (0,1,1)) (pool 7 (0,1,0)) false true false = true := by decide +kernel
theorem test7_113_123_123_133 : tupleCheck 7 (0,2,0) (0,1,1) (0,1,1) (0,1,0) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 8 ?_ ?_
  · exact test7_113_123_123_133_0
  refine fullSplit 15 ?_ ?_
  · exact test7_113_123_123_133_1
  refine fullSplit 3 ?_ ?_
  · exact test7_113_123_123_133_2
  exact test7_113_123_123_133_3

set_option maxHeartbeats 9800000 in
theorem test7_113_123_123_123_0 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,1)).take 6)
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test7_113_123_123_123_1 : full 7 (pool 7 (0,2,0)) (((pool 7 (0,1,1)).drop 6).take 2)
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test7_113_123_123_123_2 : full 7 (pool 7 (0,2,0)) ((((pool 7 (0,1,1)).drop 6).drop 2).take 15)
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test7_113_123_123_123_3 : full 7 (pool 7 (0,2,0)) (((((pool 7 (0,1,1)).drop 6).drop 2).drop 15).take 3)
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) false true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test7_113_123_123_123_4 : full 7 (pool 7 (0,2,0)) (((((pool 7 (0,1,1)).drop 6).drop 2).drop 15).drop 3)
    (pool 7 (0,1,1)) (pool 7 (0,1,1)) false true true = true := by decide +kernel
theorem test7_113_123_123_123 : tupleCheck 7 (0,2,0) (0,1,1) (0,1,1) (0,1,1) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 6 ?_ ?_
  · exact test7_113_123_123_123_0
  refine fullSplit 2 ?_ ?_
  · exact test7_113_123_123_123_1
  refine fullSplit 15 ?_ ?_
  · exact test7_113_123_123_123_2
  refine fullSplit 3 ?_ ?_
  · exact test7_113_123_123_123_3
  exact test7_113_123_123_123_4

set_option maxHeartbeats 9800000 in
theorem test7_113_123_133_133_0 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,1)).take 23)
    (pool 7 (0,1,0)) (pool 7 (0,1,0)) false false true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test7_113_123_133_133_1 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,1)).drop 23)
    (pool 7 (0,1,0)) (pool 7 (0,1,0)) false false true = true := by decide +kernel
theorem test7_113_123_133_133 : tupleCheck 7 (0,2,0) (0,1,1) (0,1,0) (0,1,0) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 23 ?_ ?_
  · exact test7_113_123_133_133_0
  exact test7_113_123_133_133_1

set_option maxHeartbeats 9800000 in
theorem test7_113_133_133_133_0 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,0)).take 12)
    (pool 7 (0,1,0)) (pool 7 (0,1,0)) false true true = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem test7_113_133_133_133_1 : full 7 (pool 7 (0,2,0)) ((pool 7 (0,1,0)).drop 12)
    (pool 7 (0,1,0)) (pool 7 (0,1,0)) false true true = true := by decide +kernel
theorem test7_113_133_133_133 : tupleCheck 7 (0,2,0) (0,1,0) (0,1,0) (0,1,0) = true := by
  rw [tupleCheck,Bool.or_eq_true]
  right
  refine fullSplit 12 ?_ ?_
  · exact test7_113_133_133_133_0
  exact test7_113_133_133_133_1

set_option maxHeartbeats 9800000 in
theorem test7_113_113_123_223 : tupleCheck 7 (0,2,0) (0,2,0) (0,1,1) (0,0,2) = true := by decide +kernel

set_option maxHeartbeats 9800000 in
theorem test7_113_113_123_123 : tupleCheck 7 (0,2,0) (0,2,0) (0,1,1) (0,1,1) = true := by decide +kernel

set_option maxHeartbeats 9800000 in
theorem test7_113_113_123_133 : tupleCheck 7 (0,2,0) (0,2,0) (0,1,1) (0,1,0) = true := by decide +kernel

set_option maxHeartbeats 9800000 in
theorem seven_0_0 : (decide (priority 7 (2,0,0) > priority 7 (2,0,0)) ||
    lastTwo 7 (2,0,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_0_1 : (decide (priority 7 (2,0,0) > priority 7 (1,1,0)) ||
    lastTwo 7 (2,0,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_0_2 : (decide (priority 7 (2,0,0) > priority 7 (1,0,1)) ||
    lastTwo 7 (2,0,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_0_3 : (decide (priority 7 (2,0,0) > priority 7 (0,2,0)) ||
    lastTwo 7 (2,0,0) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_0_4 : (decide (priority 7 (2,0,0) > priority 7 (1,0,0)) ||
    lastTwo 7 (2,0,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_0_5 : (decide (priority 7 (2,0,0) > priority 7 (0,1,1)) ||
    lastTwo 7 (2,0,0) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_0_6 : (decide (priority 7 (2,0,0) > priority 7 (0,1,0)) ||
    lastTwo 7 (2,0,0) (0,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_0_7 : (decide (priority 7 (2,0,0) > priority 7 (0,0,2)) ||
    lastTwo 7 (2,0,0) (0,0,2)) = true := by decide +kernel
theorem seven_0 : lastThree 7 (2,0,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,seven_0_0,seven_0_1,seven_0_2,seven_0_3,seven_0_4,seven_0_5,seven_0_6,seven_0_7,
    Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem seven_1_0 : (decide (priority 7 (1,1,0) > priority 7 (2,0,0)) ||
    lastTwo 7 (1,1,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_1_1 : (decide (priority 7 (1,1,0) > priority 7 (1,1,0)) ||
    lastTwo 7 (1,1,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_1_2 : (decide (priority 7 (1,1,0) > priority 7 (1,0,1)) ||
    lastTwo 7 (1,1,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_1_3 : (decide (priority 7 (1,1,0) > priority 7 (0,2,0)) ||
    lastTwo 7 (1,1,0) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_1_4 : (decide (priority 7 (1,1,0) > priority 7 (1,0,0)) ||
    lastTwo 7 (1,1,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_1_5 : (decide (priority 7 (1,1,0) > priority 7 (0,1,1)) ||
    lastTwo 7 (1,1,0) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_1_6 : (decide (priority 7 (1,1,0) > priority 7 (0,1,0)) ||
    lastTwo 7 (1,1,0) (0,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_1_7 : (decide (priority 7 (1,1,0) > priority 7 (0,0,2)) ||
    lastTwo 7 (1,1,0) (0,0,2)) = true := by decide +kernel
theorem seven_1 : lastThree 7 (1,1,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,seven_1_0,seven_1_1,seven_1_2,seven_1_3,seven_1_4,seven_1_5,seven_1_6,seven_1_7,
    Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem seven_2_0 : (decide (priority 7 (1,0,1) > priority 7 (2,0,0)) ||
    lastTwo 7 (1,0,1) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_2_1 : (decide (priority 7 (1,0,1) > priority 7 (1,1,0)) ||
    lastTwo 7 (1,0,1) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_2_2 : (decide (priority 7 (1,0,1) > priority 7 (1,0,1)) ||
    lastTwo 7 (1,0,1) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_2_3 : (decide (priority 7 (1,0,1) > priority 7 (0,2,0)) ||
    lastTwo 7 (1,0,1) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_2_4 : (decide (priority 7 (1,0,1) > priority 7 (1,0,0)) ||
    lastTwo 7 (1,0,1) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_2_5 : (decide (priority 7 (1,0,1) > priority 7 (0,1,1)) ||
    lastTwo 7 (1,0,1) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_2_6 : (decide (priority 7 (1,0,1) > priority 7 (0,1,0)) ||
    lastTwo 7 (1,0,1) (0,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_2_7 : (decide (priority 7 (1,0,1) > priority 7 (0,0,2)) ||
    lastTwo 7 (1,0,1) (0,0,2)) = true := by decide +kernel
theorem seven_2 : lastThree 7 (1,0,1) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,seven_2_0,seven_2_1,seven_2_2,seven_2_3,seven_2_4,seven_2_5,seven_2_6,seven_2_7,
    Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem seven_3_0 : (decide (priority 7 (0,2,0) > priority 7 (2,0,0)) ||
    lastTwo 7 (0,2,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_3_1 : (decide (priority 7 (0,2,0) > priority 7 (1,1,0)) ||
    lastTwo 7 (0,2,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_3_2 : (decide (priority 7 (0,2,0) > priority 7 (1,0,1)) ||
    lastTwo 7 (0,2,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_3_3 : lastTwo 7 (0,2,0) (0,2,0) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,test7_113_113_123_223,
    test7_113_113_123_123,
    test7_113_113_123_133,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_3_4 : (decide (priority 7 (0,2,0) > priority 7 (1,0,0)) ||
    lastTwo 7 (0,2,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_3_5 : lastTwo 7 (0,2,0) (0,1,1) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,test7_113_123_123_133,
    test7_113_123_123_123,
    test7_113_123_133_133,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_3_6 : lastTwo 7 (0,2,0) (0,1,0) = true := by
  simp only [lastTwo,types,List.all_cons,List.all_nil,test7_113_133_133_133,Bool.or_true]
  decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_3_7 : (decide (priority 7 (0,2,0) > priority 7 (0,0,2)) ||
    lastTwo 7 (0,2,0) (0,0,2)) = true := by decide +kernel
theorem seven_3 : lastThree 7 (0,2,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,seven_3_0,seven_3_1,seven_3_2,seven_3_3,seven_3_4,seven_3_5,seven_3_6,seven_3_7,
    Bool.or_true,Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem seven_4_0 : (decide (priority 7 (1,0,0) > priority 7 (2,0,0)) ||
    lastTwo 7 (1,0,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_4_1 : (decide (priority 7 (1,0,0) > priority 7 (1,1,0)) ||
    lastTwo 7 (1,0,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_4_2 : (decide (priority 7 (1,0,0) > priority 7 (1,0,1)) ||
    lastTwo 7 (1,0,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_4_3 : (decide (priority 7 (1,0,0) > priority 7 (0,2,0)) ||
    lastTwo 7 (1,0,0) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_4_4 : (decide (priority 7 (1,0,0) > priority 7 (1,0,0)) ||
    lastTwo 7 (1,0,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_4_5 : (decide (priority 7 (1,0,0) > priority 7 (0,1,1)) ||
    lastTwo 7 (1,0,0) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_4_6 : (decide (priority 7 (1,0,0) > priority 7 (0,1,0)) ||
    lastTwo 7 (1,0,0) (0,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_4_7 : (decide (priority 7 (1,0,0) > priority 7 (0,0,2)) ||
    lastTwo 7 (1,0,0) (0,0,2)) = true := by decide +kernel
theorem seven_4 : lastThree 7 (1,0,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,seven_4_0,seven_4_1,seven_4_2,seven_4_3,seven_4_4,seven_4_5,seven_4_6,seven_4_7,
    Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem seven_5_0 : (decide (priority 7 (0,1,1) > priority 7 (2,0,0)) ||
    lastTwo 7 (0,1,1) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_5_1 : (decide (priority 7 (0,1,1) > priority 7 (1,1,0)) ||
    lastTwo 7 (0,1,1) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_5_2 : (decide (priority 7 (0,1,1) > priority 7 (1,0,1)) ||
    lastTwo 7 (0,1,1) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_5_3 : (decide (priority 7 (0,1,1) > priority 7 (0,2,0)) ||
    lastTwo 7 (0,1,1) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_5_4 : (decide (priority 7 (0,1,1) > priority 7 (1,0,0)) ||
    lastTwo 7 (0,1,1) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_5_5 : (decide (priority 7 (0,1,1) > priority 7 (0,1,1)) ||
    lastTwo 7 (0,1,1) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_5_6 : (decide (priority 7 (0,1,1) > priority 7 (0,1,0)) ||
    lastTwo 7 (0,1,1) (0,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_5_7 : (decide (priority 7 (0,1,1) > priority 7 (0,0,2)) ||
    lastTwo 7 (0,1,1) (0,0,2)) = true := by decide +kernel
theorem seven_5 : lastThree 7 (0,1,1) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,seven_5_0,seven_5_1,seven_5_2,seven_5_3,seven_5_4,seven_5_5,seven_5_6,seven_5_7,
    Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem seven_6_0 : (decide (priority 7 (0,1,0) > priority 7 (2,0,0)) ||
    lastTwo 7 (0,1,0) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_6_1 : (decide (priority 7 (0,1,0) > priority 7 (1,1,0)) ||
    lastTwo 7 (0,1,0) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_6_2 : (decide (priority 7 (0,1,0) > priority 7 (1,0,1)) ||
    lastTwo 7 (0,1,0) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_6_3 : (decide (priority 7 (0,1,0) > priority 7 (0,2,0)) ||
    lastTwo 7 (0,1,0) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_6_4 : (decide (priority 7 (0,1,0) > priority 7 (1,0,0)) ||
    lastTwo 7 (0,1,0) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_6_5 : (decide (priority 7 (0,1,0) > priority 7 (0,1,1)) ||
    lastTwo 7 (0,1,0) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_6_6 : (decide (priority 7 (0,1,0) > priority 7 (0,1,0)) ||
    lastTwo 7 (0,1,0) (0,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_6_7 : (decide (priority 7 (0,1,0) > priority 7 (0,0,2)) ||
    lastTwo 7 (0,1,0) (0,0,2)) = true := by decide +kernel
theorem seven_6 : lastThree 7 (0,1,0) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,seven_6_0,seven_6_1,seven_6_2,seven_6_3,seven_6_4,seven_6_5,seven_6_6,seven_6_7,
    Bool.and_self]
set_option maxHeartbeats 9800000 in
theorem seven_7_0 : (decide (priority 7 (0,0,2) > priority 7 (2,0,0)) ||
    lastTwo 7 (0,0,2) (2,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_7_1 : (decide (priority 7 (0,0,2) > priority 7 (1,1,0)) ||
    lastTwo 7 (0,0,2) (1,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_7_2 : (decide (priority 7 (0,0,2) > priority 7 (1,0,1)) ||
    lastTwo 7 (0,0,2) (1,0,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_7_3 : (decide (priority 7 (0,0,2) > priority 7 (0,2,0)) ||
    lastTwo 7 (0,0,2) (0,2,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_7_4 : (decide (priority 7 (0,0,2) > priority 7 (1,0,0)) ||
    lastTwo 7 (0,0,2) (1,0,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_7_5 : (decide (priority 7 (0,0,2) > priority 7 (0,1,1)) ||
    lastTwo 7 (0,0,2) (0,1,1)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_7_6 : (decide (priority 7 (0,0,2) > priority 7 (0,1,0)) ||
    lastTwo 7 (0,0,2) (0,1,0)) = true := by decide +kernel
set_option maxHeartbeats 9800000 in
theorem seven_7_7 : (decide (priority 7 (0,0,2) > priority 7 (0,0,2)) ||
    lastTwo 7 (0,0,2) (0,0,2)) = true := by decide +kernel
theorem seven_7 : lastThree 7 (0,0,2) = true := by
  simp only [lastThree,types,List.all_cons,List.all_nil,seven_7_0,seven_7_1,seven_7_2,seven_7_3,seven_7_4,seven_7_5,seven_7_6,seven_7_7,
    Bool.and_self]
theorem seven_check : localCheck 7 = true := by
  simp only [localCheck,types,List.all_cons,List.all_nil,seven_0,seven_1,seven_2,seven_3,seven_4,seven_5,seven_6,seven_7,Bool.and_self]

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
    (5 ≤ g ∧ fits g (row S i) (row S j) (row S k) (row S l) = true) ∨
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
    (hm : ∀ z ∈ proj S i a, ∀ w ∈ proj S i a, hammingDist z w ≤ 3)
    {x y : ℕ} (hx : x < S.card) (hy : y < S.card) (hs : slice S i a = {v₀ x,v₀ y}) :
    ((two S.card q r s x).testBit y = true ↔ hammingDist (v₀ x) (v₀ y) = 2) ∧
    ((three S.card q r s x).testBit y = true ↔ hammingDist (v₀ x) (v₀ y) = 3) ∧
    ((proj S i a).filter (lone {v₀ x,v₀ y} 2)).card ≤
      cnt (reps S.card q r s &&& ((mixBits S.card q r s x y |||
        (three S.card q r s x &&& three S.card q r s y)) |||
        (two S.card q r s x &&& two S.card q r s y))) ∧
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
    covered hv hg h _ _ ?_,covered hv hg h _ _ ?_⟩
  · intro z hz
    have hz' : projectedRow v₀ i a z ∈ proj S i a := mem_image.mpr ⟨_,reads hv _ hz,rfl⟩
    have h₁ := hm _ hz' _ (proj_mem (show v₀ x ∈ slice S i a by simp [hs]))
    have h₂ := hm _ hz' _ (proj_mem (show v₀ y ∈ slice S i a by simp [hs]))
    simp [lone,mixBits,Nat.testBit_or,Nat.testBit_and,(h x hx z hz).2.1,
      (h x hx z hz).2.2,(h y hy z hz).2.1,(h y hy z hz).2.2,ex,ey]
    omega
  · intro z hz
    rw [mix_two,mixed,mixBits,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Bool.or_eq_true,
      Bool.and_eq_true,Bool.and_eq_true,(h x hx z hz).2.1,(h x hx z hz).2.2,(h y hy z hz).2.2,
      (h y hy z hz).2.1,ex,ey]
    exact id
  all_goals
    intro z hz
    simp [groupHit,mix_two,mixed,mixBits,Nat.testBit_or,Nat.testBit_and,(h x hx z hz).2.1,
      (h x hx z hz).2.2,(h y hy z hz).2.1,(h y hy z hz).2.2,ex,ey]

theorem cell_bound {q r s : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (h : Data3 S.card q r s (projectedRow v₀ i a))
    (hm : ∀ z ∈ proj S i a, ∀ w ∈ proj S i a, hammingDist z w ≤ 3)
    (L : List ℕ) (hc : (slice S i a).card = L.length)
    (hs : slice S i a = L.toFinset.image v₀) (sub : ∀ r ∈ L, r < S.card) :
    (billCell S.card q r s (reps S.card q r s) L : ℤ) ≤ 1000000 + charge S i a := by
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
    obtain ⟨h₂,h₃,ha,ht,hu,hv2⟩ := bit_pair hv hg h hm hx hy hs
    have hb := cnt_le (reps S.card q r s &&& mixBits S.card q r s x y)
    have h₄ := cnt_le (reps S.card q r s &&& (mixBits S.card q r s x y |||
        (three S.card q r s x &&& three S.card q r s y)))
    have h₅ := cnt_le (reps S.card q r s &&& (mixBits S.card q r s x y |||
        (two S.card q r s x &&& two S.card q r s y)))
    have h₆ := cnt_le (reps S.card q r s &&& ((mixBits S.card q r s x y |||
        (three S.card q r s x &&& three S.card q r s y)) |||
        (two S.card q r s x &&& two S.card q r s y)))
    unfold mixBits at ha h₆ ht hb hu hv2 h₄ h₅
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
      (code S.card v₀ l d) : ℤ) ≤ 3000000 + score S i := by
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

theorem bit_count {p m x : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (t : W → Prop) [DecidablePred t]
    (h : ∀ y < S.card, (eqm S.card p x &&& m).testBit y = true ↔ t (v₀ y)) :
    cnt (eqm S.card p x &&& m) = (S.filter t).card := by
  have he : ((range 7).filter fun y => (eqm S.card p x &&& m).testBit y) =
      (range S.card).filter (fun y => t (v₀ y)) := by
    ext y
    simp only [mem_filter,mem_range]
    by_cases hy : y < S.card
    · simp only [h y hy,hy,show y < 7 by omega]
    simp [hy,Nat.testBit_and,eqm,flag_spec]
  rw [cnt_spec,he]
  have h1 : ((range S.card).filter fun y => t (v₀ y)).image v₀ = S.filter t := by
    rw [← filter_image,hv.2]
  exact (card_image_of_injOn (hv.1.mono (show
    (↑((range S.card).filter fun y => t (v₀ y)) : Set ℕ) ⊆ ↑(range S.card)
    from fun _ hy => (mem_filter.mp hy).1))).symm.trans (congrArg card h1)

theorem band_eq (h : Inside {i,j,k,l} S) (hv : enumeration S v₀)
    (hg : S.card ≤ 7) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (a b c d : A ≃ A) {x : ℕ} (hx : x < S.card) :
    band S.card (code S.card v₀ i a) (code S.card v₀ j b)
      (code S.card v₀ k c) (code S.card v₀ l d) x =
      level (slice S i (v₀ x i)) (v₀ x) := by
  unfold band level farSet slice
  rw [filter_filter]
  apply congrArg (min 2)
  apply bit_count hv hg
  intro y hy
  rw [Nat.testBit_and,Bool.and_eq_true,eqm_spec _ _ hx hy,decide_eq_true_eq]
  refine and_congr_right fun he => ?_
  rw [(data3 h hv ij ik il jk jl kl (v₀ x i) b c d x hx y hy).2.2]
  simp only [projectedRow,Function.update_eq_self]
  rw [← he,Function.update_eq_self]

theorem slot_eq (hv : enumeration S v₀) (hg : S.card ≤ 7) (i j : I) (a b : A ≃ A)
    {x : ℕ} (hx : x < S.card) :
    slot S.card x (code S.card v₀ i a) (code S.card v₀ j b)
      (level (slice S i (v₀ x i)) (v₀ x)) (level (slice S j (v₀ x j)) (v₀ x)) =
      plane S (v₀ x) i j := by
  have hc : cnt (eqm S.card (code S.card v₀ i a) x &&& eqm S.card (code S.card v₀ j b) x) =
      (slice (slice S i (v₀ x i)) j (v₀ x j)).card := by
    unfold slice
    rw [filter_filter]
    apply bit_count hv hg
    intro y hy
    simp only [Nat.testBit_and,Bool.and_eq_true,eqm_spec _ _ hx hy,decide_eq_true_eq]
  simp only [slot,hc,plane]

theorem slots_eq (h : Inside {i,j,k,l} S) (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (a : i ≠ j) (b : i ≠ k) (c : i ≠ l) (d : j ≠ k) (e : j ≠ l) (f : k ≠ l)
    (A₁ A₂ A₃ A₄ : A ≃ A) :
    allSlots S.card (code S.card v₀ i A₁) (code S.card v₀ j A₂) (code S.card v₀ k A₃)
      (code S.card v₀ l A₄) = credit {i,j,k,l} S := by
  have e₀ (p : W → ℤ) : ∑ u ∈ S, p u = ∑ x ∈ range S.card, p (v₀ x) := by
    conv_lhs => rw [← hv.2]
    exact sum_image hv.1
  rw [credit,e₀,allSlots]
  refine sum_congr rfl fun x hx => ?_
  have hy := mem_range.mp hx
  have hi := band_eq h hv hg a b c d e f A₁ A₂ A₃ A₄ hy
  have hj := band_eq (show Inside {j,i,k,l} S by rw [insert_comm]; exact h)
    hv hg a.symm d e b c f A₂ A₁ A₃ A₄ hy
  have hk := band_eq (show Inside {k,i,j,l} S by rw [insert_comm k,insert_comm k]; exact h)
    hv hg b.symm d.symm f a c e A₃ A₁ A₂ A₄ hy
  have hl := band_eq (show Inside {l,i,j,k} S by
    rw [insert_comm l,insert_comm l,show ({l,k} : Finset I) = {k,l} by exact pair_comm _ _]
    exact h) hv hg c.symm e.symm f.symm a b d A₄ A₁ A₂ A₃ hy
  simp only [hi,hj,hk,hl,slot_eq hv hg _ _ _ _ hy]
  rw [sum4 _ a b c d e f]
  simp [a,b,c,d,e,f,a.symm,b.symm,c.symm,d.symm,e.symm,f.symm,sum_insert]
  omega

theorem cnt_inter (m b : ℕ) : cnt (m &&& b) ≤ cnt b := by
  rw [cnt_spec,cnt_spec]
  apply card_le_card
  intro i hi
  simp only [mem_filter,Nat.testBit_and,Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1,hi.2.2⟩

theorem quick_cell_bound {q r s : ℕ} (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (h : Data3 S.card q r s (projectedRow v₀ i a))
    (hm : ∀ z ∈ proj S i a, ∀ w ∈ proj S i a, hammingDist z w ≤ 3)
    (L : List ℕ) (hc : (slice S i a).card = L.length)
    (hs : slice S i a = L.toFinset.image v₀) (sub : ∀ r ∈ L, r < S.card) :
    (quickCell S.card q r s L : ℤ) ≤ 1000000 + charge S i a := by
  match L with
  | [] =>
    have hb := proj_le S i a
    rw [charge,layer,hc,quickCell]
    simp only [List.length_nil,↓reduceIte]
    omega
  | [x] =>
    have hx := sub x (by simp)
    simp at hs
    obtain ⟨hb,ht⟩ := bit_single hv hg h hm hx hs
    have up₂ := cnt_inter (reps S.card q r s) (two S.card q r s x)
    have h₂ := cnt_le (two S.card q r s x)
    have up₃ := cnt_inter (reps S.card q r s) (three S.card q r s x)
    have h₃ := cnt_le (three S.card q r s x)
    rw [charge,layer,hc,hs,quickCell]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_ne_zero,↓reduceIte]
    omega
  | [x,y] =>
    have hx := sub x (by simp)
    have hy := sub y (by simp)
    simp at hs
    have hne : v₀ x ≠ v₀ y := by
      intro he
      simp [hs,he] at hc
    obtain ⟨h₂,h₃,_⟩ := bit_pair hv hg h hm hx hy hs
    have he : ({v₀ x,v₀ y} : Finset W).card = 2 := by simp [hne]
    have hF := (free_le S i a).trans (proj_le S i a)
    rw [free,hs,he] at hF
    have ub (p : W → Prop) [DecidablePred p] (b : ℕ)
        (hh : ∀ w, p w → lone {v₀ x,v₀ y} 2 w) :
        hit (proj S i a) p b ≤ S.card - 2 := by
      apply le_trans (min_le_right _ _)
      apply le_trans _ (show ((proj S i a).filter (lone {v₀ x,v₀ y} 2)).card ≤ S.card - 2 by omega)
      exact card_le_card fun u hu =>
        mem_filter.mpr ⟨(mem_filter.mp hu).1,hh u (mem_filter.mp hu).2⟩
    have u₁ := ub (lone {v₀ x,v₀ y} 2) 15 (fun _ h => h)
    have u₂ := ub _ 10 (group_hole he (by decide : 2 ≤ 3))
    have u₃ := ub _ 12 (group_hole he (by decide : 2 ≤ 2))
    have u₄ := ub _ 6 (mix_hole he)
    rw [charge,layer,hc,hs,quickCell]
    simp only [ite_eq_right (show [x,y].length ≠ 0 by simp),
      ite_eq_right (show [x,y].length ≠ 1 by simp),good_two hne 2 (by decide),
      good_two hne 3 (by decide),h₂,h₃]
    split_ifs <;> omega
  | x::y::z::xs =>
    have hl : 3 ≤ (slice S i a).card := by simp [hc]
    have hn (d : ℕ) : ¬ good (slice S i a) d := fun h => by have := h.1; omega
    rw [quickCell,charge,layer,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (hn 2),ite_eq_right (hn 3)] <;> simp

theorem quick_col_bound (h : Inside {i,j,k,l} S) (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (a b c d : A ≃ A) :
    (quickCol S.card (code S.card v₀ i a) (code S.card v₀ j b) (code S.card v₀ k c)
      (code S.card v₀ l d) : ℤ) ≤ 3000000 + score S i := by
  have hh (t : A) := by
    obtain ⟨hc,hs,sub⟩ := block_card hv i a t
    have hm : ∀ z ∈ proj S i (a.symm t), ∀ w ∈ proj S i (a.symm t), hammingDist z w ≤ 3 := by
      intro z hz w hw
      rw [dist3 (inside_proj h _) jk jl kl hz hw]
      split_ifs <;> decide
    exact quick_cell_bound hv hg (data3 h hv ij ik il jk jl kl (a.symm t) b c d) hm _ hc hs sub
  rw [score,← a.symm.sum_comp (charge S i),show (univ : Finset A) = {0,1,2} by decide,
    sum_insert (by decide),sum_pair (by decide),← add_assoc]
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  unfold quickCol
  simp only [show (0 : A).val = 0 by rfl,show (1 : A).val = 1 by rfl,
    show (2 : A).val = 2 by rfl] at h0 h1 h2
  dsimp only
  omega

theorem from_matrix (h : Inside {i,j,k,l} S) (hv : enumeration S v₀) (hg : S.card ≤ 7)
    (a : i ≠ j) (b : i ≠ k) (c : i ≠ l) (d : j ≠ k) (e : j ≠ l) (f : k ≠ l)
    (A₁ A₂ A₃ A₄ : A ≃ A)
    (ht : test4 S.card (code S.card v₀ i A₁) (code S.card v₀ j A₂) (code S.card v₀ k A₃)
      (code S.card v₀ l A₄) = true) :
    2230560 ≤ 500024 * (S.card : ℤ) + ∑ m ∈ ({i,j,k,l} : Finset I), score S m
      + 513 * credit {i,j,k,l} S := by
  have hi := col_bound h hv hg a b c d e f A₁ A₂ A₃ A₄
  have hj := col_bound (show Inside {j,i,k,l} S by rw [insert_comm]; exact h)
    hv hg a.symm d e b c f A₂ A₁ A₃ A₄
  have hk := col_bound (show Inside {k,i,j,l} S by rw [insert_comm k,insert_comm k]; exact h)
    hv hg b.symm d.symm f a c e A₃ A₁ A₂ A₄
  have hl := col_bound (show Inside {l,i,j,k} S by
    rw [insert_comm l,insert_comm l,show ({l,k} : Finset I) = {k,l} by exact pair_comm _ _]
    exact h) hv hg c.symm e.symm f.symm a b d A₄ A₁ A₂ A₃
  have qi := quick_col_bound h hv hg a b c d e f A₁ A₂ A₃ A₄
  have qj := quick_col_bound (show Inside {j,i,k,l} S by rw [insert_comm]; exact h)
    hv hg a.symm d e b c f A₂ A₁ A₃ A₄
  have qk := quick_col_bound (show Inside {k,i,j,l} S by rw [insert_comm k,insert_comm k]; exact h)
    hv hg b.symm d.symm f a c e A₃ A₁ A₂ A₄
  have ql := quick_col_bound (show Inside {l,i,j,k} S by
    rw [insert_comm l,insert_comm l,show ({l,k} : Finset I) = {k,l} by exact pair_comm _ _]
    exact h) hv hg c.symm e.symm f.symm a b d A₄ A₁ A₂ A₃
  rw [test4,all_distinct h hv hg A₁ A₂ A₃ A₄,slots_eq h hv hg a b c d e f A₁ A₂ A₃ A₄] at ht
  simp only [quick,ne_eq,not_true_eq_false,decide_false,Bool.or_eq_true,decide_eq_true_eq,
    Bool.or_false] at ht
  have hc := credit_floor (F := {i,j,k,l}) (by simp [a,b,c,d,e,f]) S
  rw [sum4 (score S) a b c d e f]
  omega

theorem small_bound (hf : F.card = 4) (h : Inside F S) (hg : S.card ≤ 7) :
    2230560 ≤ 500024 * (S.card : ℤ) + ∑ i ∈ F, score S i + 513 * credit F S := by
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
  · have he := from_profile h h5 ab ac ad bc bd cd
      (by rw [min_eq_left (by omega : S.card ≤ 27)]; exact ht)
    have hc := credit_floor hf S
    omega
  · exact from_matrix h hz hg ab ac ad bc bd cd a b c d ht

theorem face_bound (hf : F.card = 4) (h : Inside F S) :
    (0 : ℤ) ≤ (500024 * (S.card : ℤ) - 2230560) + ∑ i ∈ F, score S i + 513 * credit F S := by
  rcases le_or_gt S.card 7 with hs|hs
  · have ht := small_bound hf h hs
    omega
  · have ht := large_bound hf h hs
    have hc := credit_floor hf S
    omega

public theorem lower_9_1 : LeapsInBounds.CoveringCode.LowerBound 3 9 1 1085 := by
  intro C cov
  have hh := sum_nonneg (s := directions 4) fun F hF =>
    sum_nonneg (s := (univ : Finset W)) fun x _ =>
      face_bound (mem_directions.mp hF) (section_inside C F x)
  have hb := scores_nonpos cov
  have hp := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : ℤ) ≤ 513) (credit_nonpos cov)
  simp only [mul_sum] at hp
  simp only [sum_add_distrib] at hh
  have hu : 0 ≤ ∑ F ∈ directions 4, ∑ x : W,
      (500024 * ((sectionCode C F x).card : ℤ) - 2230560) := by omega
  have hw : (univ : Finset W).card = 19683 := by
    rw [card_univ,Fintype.card_fun]
    simp [I,A]
  have hF : (directions 4).card = 126 := by
    rw [directions,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have e : (∑ F ∈ directions 4, ∑ x : W,
      (500024 * ((sectionCode C F x).card : ℤ) - 2230560)) =
      ∑ _ ∈ directions 4, (500024 * ((C.card : ℤ) * 81) - 19683 * 2230560) := by
    apply sum_congr rfl
    intro F h
    rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,section_sum,mem_directions.mp h,
      sum_const,hw,nsmul_eq_mul]
    simp
  rw [e,sum_const,hF,nsmul_eq_mul] at hu
  omega

end LeapsInBounds.Proofs.TernaryCoveringRefined9
