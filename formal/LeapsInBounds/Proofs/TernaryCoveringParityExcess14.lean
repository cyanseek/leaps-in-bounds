module

public import LeapsInBounds.Statements.CoveringCode
import all LeapsInBounds.Proofs.TernaryCoveringExcess
import all LeapsInBounds.Proofs.TernaryCoveringNeighborCredit
import all LeapsInBounds.Proofs.TernaryCoveringLineCredit12
import Mathlib.Tactic

/-!
# Second-shell parity for ternary coverings of radius one

For n ≡ 2 (mod 3), n ≥ 14, we prove (4n² - 9)|C| ≥ (2n - 1)3^n.
The notation and summation argument are shared with TernaryCoveringLineCredit12.
All payments below are in quarters. H and T denote first and second shell sums.

The critical words y have excess one, H(y) = 0 and ∑ q = 1 over the neighbours.
One neighbour v has H(v) = 4. Reflect its other three positive neighbours in y.
At least two images have excess zero. Parity makes both endpoints of each
corresponding ordinary line usable. If the two lines coincide, a separate
count in their coordinate plane justifies a larger payment on both lines.
-/

namespace LeapsInBounds.Proofs.TernaryCoveringParityExcess14
open Finset TernaryCoveringShellCG CoveringCode TernaryCoveringExcess
open TernaryCoveringNeighborCredit TernaryCoveringLineCredit12

variable {n : ℕ} {C : Finset (W n)} {e : W n → ℤ} {x y z v u p a b : W n}

/-! ## Lines, squares and parity -/

private abbrev mirror (x y : W n) := x + x - y
private abbrev slide (y v z : W n) := y - v + z

private lemma sameStep (h : y ∈ N x) (eq : b - a = y - x) : b ∈ N a := by
  have aux (u v : W n) : hammingDist u v = hammingDist 0 (v-u) := by
    unfold hammingDist
    congr 1
    exact filter_congr fun i _ => by simp [sub_eq_zero,eq_comm]
  rw [memN,aux,eq,← aux,memN.mp h]

private lemma oppEq (h : y ∈ N x) : opp x y = mirror x y := by
  have first : mirror x y ∈ N x := sameStep (rev h) (by unfold mirror; abel)
  have other : mirror x y ∈ N y := by
    rw [memN,← memN.mp (rev h)]
    unfold hammingDist
    congr 1
    refine filter_congr fun i _ => ?_
    change (y i ≠ x i + x i - y i) ↔ (y i ≠ x i)
    exact (show ∀ a b : Fin 3, (a ≠ b + b - a) ↔ a ≠ b by decide) _ _
  exact eq_line h (ends h).1 (ends h).2 first other

private lemma mirrored (h : z ∈ N v) (y : W n) : mirror y z ∈ N (mirror y v) :=
  sameStep (rev h) (by unfold mirror; abel)

private lemma commonTwo (d : hammingDist x y = 2) : (N x ∩ N y).card = 2 := by
  have t := hammingDist_le_card_fintype (x := x) (y := y)
  rw [Fintype.card_fin] at t
  have r := (rows_all n ⟨hammingDist x y,by omega⟩).1
  rw [N,N,card_sphere3_inter]
  simpa [d] using r

private lemma far (h : v ∈ N x) (k : y ∈ N v) (ne : x ≠ y) (no : y ∉ N x) :
    hammingDist x y = 2 :=
  d_two (memN.mp h) (memN.mp k) ne (fun a => no (memN.mpr a))

private lemma pairOnly (d : hammingDist x y = 2)
    (ax : a ∈ N x) (ay : a ∈ N y) (bx : b ∈ N x) (by' : b ∈ N y) (ne : a ≠ b)
    (zx : z ∈ N x) (zy : z ∈ N y) : z = a ∨ z = b := by
  have eq : ({a,b} : Finset (W n)) = N x ∩ N y :=
    eq_of_subset_of_card_le (by simp [insert_subset_iff,ax,ay,bx,by'])
      (by rw [commonTwo d]; simp [ne])
  simpa [← eq] using (mem_inter.mpr ⟨zx,zy⟩ : z ∈ N x ∩ N y)

private lemma pairSum (pe : ∀ t, 0 ≤ e t) (a1 : a ∈ N x) (b1 : b ∈ N x) (ne : a ≠ b) :
    e a + e b ≤ sh 1 e x := by
  rw [← shell,← sum_pair ne]
  exact sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff,a1,b1]) (fun t _ _ => pe t)

private lemma neighboursFar (a1 : a ∈ N x) (b1 : b ∈ N x) (ne : a ≠ b)
    (u1 : u ∈ N a) (u2 : u ∈ N b) (ux : u ≠ x) : hammingDist a b = 2 :=
  far (rev a1) b1 ne (fun h => ux (eq_line h u1 u2 (rev a1) (rev b1)))

private lemma oddBound (D : Data C e 2) (h : y ∈ N x) (zero : e x = 0) :
    (∑ u ∈ N x, e u % 2) ≤ 2 * sh 2 e x := by
  refine (line_le (fun u => e u % 2) h zero D.pos ?_).2
  intro u hu
  have a := bound_one (rev (ends hu).2) D.pos
  obtain ⟨k,hk⟩ := D.even (opp x u)
  omega

private lemma otherHit (D : Data C e 2) (zero : e x = 0) (one : sh 2 e x = 1)
    (h : y ∈ N x) (ey : e y = 1) (d : hammingDist x z = 2) (pz : 0 < e z) :
    z ∈ N (opp x y) := by
  have le := D.atLeast ey (ends h).2
  rw [sh_decompose (memN.mp (ends h).1) e zero,
    line_sum (rows_all n) _ (memN.mp (ends h).1) (memN.mp h)
      (memN.mp (rev (ends h).2))] at le
  obtain ⟨u,hu,pu⟩ := shell_witness (show 0 < sh 1 (part x 2 e) (opp x y) by omega)
  unfold part at pu
  split at pu
  · rename_i du
    rw [one_hit D.pos one d du pz pu]
    exact memN.mpr hu
  · omega

private lemma forceHit (D : Data C e 2) (hx : single C e x) (one : sh 2 e x = 1)
    (a1 : a ∈ N x) (b1 : b ∈ N x) (ea : e a = 1) (eb : e b = 1)
    (ua : u ∈ N (opp x a)) (ub : u ∈ N (opp x b)) (ne : u ≠ x) (ab : a ≠ b) :
    0 < e u := by
  obtain ⟨z,d,pz⟩ := shell_witness (show 0 < sh 2 e x by omega)
  have aa := (ends a1).1
  have bb := (ends b1).1
  have sep : opp x a ≠ opp x b := by
    intro eq
    apply ab
    rw [← twice a1,eq,twice b1]
  have dist := neighboursFar aa bb sep ua ub ne
  have za := otherHit D hx.2 one a1 ea d pz
  have zb := otherHit D hx.2 one b1 eb d pz
  rcases pairOnly dist (rev aa) (rev bb) ua ub ne.symm za zb with rfl|rfl
  · simp at d
  · exact pz

/-- Transport a positive neighbour of v to the line through y parallel to vz. -/
private lemma square (h : v ∈ N y) (k : z ∈ N v) (d : hammingDist y z = 2) :
    slide y v z ∈ N y ∧ slide y v z ∈ N z ∧ slide y v z ≠ v ∧
    slide y v z ≠ opp y v := by
  have a : slide y v z ∈ N y := sameStep k (by unfold slide; abel)
  have b : slide y v z ∈ N z := sameStep (rev h) (by unfold slide; abel)
  refine ⟨a,b,?_,?_⟩
  · intro eq
    have c : z = opp v y := by
      rw [oppEq (rev h)]
      unfold slide at eq
      unfold mirror
      calc
        z = (y-v+z)+v-y := by abel
        _ = _ := by rw [eq]
    have := memN.mp (c.symm ▸ (ends (rev h)).2 : z ∈ N y)
    omega
  · intro eq
    have yz : y ≠ z := fun e' => by rw [e'] at d; simp at d
    rw [eq] at b
    exact yz (eq_line (ends h).2 (rev h) (rev (ends h).1) k (rev b))

private lemma negOpp (h : y ∈ N x) : opp x y = -x - y := by
  rw [oppEq h]
  have t : x+x = -x := by
    funext i
    exact (show ∀ a : Fin 3, a+a = -a by decide) (x i)
  unfold mirror
  rw [t]

private lemma ordinary (D : Data C e 2) (h : v ∈ N y) (k : z ∈ N v)
    (d : hammingDist y z = 2) (ey : e y = 1) (ez : e z = 1) (empty : e (mirror y z) = 0) :
    (single C e (slide y v z) → 4 ≤ sh 2 e (slide y v z)) ∧
    (single C e (opp y (slide y v z)) → 4 ≤ sh 2 e (opp y (slide y v z))) := by
  let u := slide y v z
  obtain ⟨uy,uz,uv,_⟩ := square h k d
  have ne : y ≠ z := fun e' => by rw [e'] at d; simp at d
  have wv : mirror y z ∈ N (opp y v) := by rw [oppEq h]; exact mirrored k y
  have neg : mirror y z = -y-z := by
    have t : y+y = -y := by funext i; exact (show ∀ a : Fin 3, a+a = -a by decide) (y i)
    unfold mirror
    rw [t]
  constructor
  · intro hx
    have m := D.modT hx
    have t := positive 2 _ D.pos u
    by_contra! bad
    have eq : sh 2 e u = 1 := by change sh 2 e u % 3 = 1 at m; change sh 2 e u < 4 at bad; omega
    have a : mirror y z ∈ N (opp u y) := by
      rw [negOpp (rev uy),neg]
      apply sameStep (rev h)
      unfold slide
      abel
    have b : mirror y z ∈ N (opp u z) := by
      rw [negOpp (rev uz),neg]
      apply sameStep k
      unfold slide
      abel
    have f := forceHit D hx eq (rev uy) (rev uz) ey ez a b (by
      intro e'
      rw [e'] at wv
      exact uv (eq_line (ends h).1 uy wv h (rev (ends h).2))) ne
    omega
  · intro hx
    have m := D.modT hx
    have t := positive 2 _ D.pos (opp y u)
    by_contra! bad
    have eq : sh 2 e (opp y u) = 1 := by
      change sh 2 e (opp y u) % 3 = 1 at m
      change sh 2 e (opp y u) < 4 at bad
      omega
    have za : opp v z ∈ N (opp y u) := by
      rw [oppEq k,oppEq uy]
      apply sameStep h
      unfold slide mirror
      abel
    have ef : opp (opp y u) (opp v z) = mirror y z := by
      rw [oppEq za,oppEq k,oppEq uy]
      unfold slide mirror
      abel
    have h1 := D.off za hx.2
    rw [ef,empty,eq] at h1
    have h2 := D.atLeast ez (ends k).2
    omega

/-! ## The distinguished line -/

private structure Star (C : Finset (W n)) (e : W n → ℤ) (y v : W n) : Prop where
  light : low 2 C e y
  near : v ∈ N y
  high : sh 1 e v = 4

private lemma starExists (D : Data C e 2) (l : low 2 C e y) :
    ∃ v, Star C e y v := by
  have ⟨_,ey,sy,ay⟩ := l
  rw [amount,ey,sy] at ay
  have sq := D.sumq ey
  have r : ∑ x ∈ N y, q e x = 1 := by omega
  have existsV : ∃ v ∈ N y, 0 < q e v := by
    by_contra! bad
    have := sum_nonpos bad
    omega
  obtain ⟨v,hv,pv⟩ := existsV
  have u := single_le_sum (f := q e) (fun _ h => D.qpos ey h) hv
  obtain ⟨m,hm⟩ := D.even v
  rw [r] at u
  unfold q at pv u
  exact ⟨v,l,hv,by omega⟩

private lemma Star.small (S : Star C e y v) (D : Data C e 2) (h : u ∈ N y) (ne : u ≠ v) :
    sh 1 e u = 2 := by
  have ⟨_,ey,sy,ay⟩ := S.light
  rw [amount,ey,sy] at ay
  have sq := D.sumq ey
  have sub : ({u,v} : Finset (W n)) ⊆ N y := by simp [insert_subset_iff,h,S.near]
  have le : ∑ t ∈ ({u,v} : Finset (W n)), q e t ≤ ∑ t ∈ N y, q e t :=
    sum_le_sum_of_subset_of_nonneg sub fun _ k _ => D.qpos ey k
  rw [sum_pair ne,q,q,S.high] at le
  obtain ⟨m,hm⟩ := D.even u
  have := D.atLeast ey h
  omega

private lemma Star.dist (S : Star C e y v) (D : Data C e 2)
    (k : z ∈ N v) (ne : z ≠ y) (pos : 0 < e z) : hammingDist y z = 2 :=
  far S.near k ne.symm (fun h => by have := D.isZero S.light.2.2.1 h; omega)

private lemma Star.unit (S : Star C e y v) (D : Data C e 2)
    (k : z ∈ N v) : e z ≤ 1 := by
  have ey := S.light.2.1
  by_cases ne : z = y
  · exact (ne ▸ ey.le : e z ≤ 1)
  by_cases pos : 0 < e z
  · obtain ⟨uy,uz,uv,_⟩ := square S.near k (S.dist D k ne pos)
    have := pairSum D.pos (rev uy) (rev uz) (Ne.symm ne)
    rw [S.small D uy uv] at this
    omega
  · omega

private lemma Star.usable (S : Star C e y v) (D : Data C e 2) (hx : single C e v) :
    4 ≤ sh 2 e v := by
  have eq : ∑ u ∈ N v, e u % 2 = sh 1 e v := by
    rw [← shell]
    exact sum_congr rfl fun u hu => by have := S.unit D hu; have := D.pos u; omega
  have h := oddBound D (rev S.near) hx.2
  rw [eq,S.high] at h
  have := D.modT hx
  omega

private lemma Star.opposite (S : Star C e y v) (D : Data C e 2)
    (hx : single C e (opp y v)) : 4 ≤ sh 2 e (opp y v) := by
  have h := D.off (rev (ends S.near).2) hx.2
  rw [flip (ends S.near).2,← flip S.near,twice (rev S.near),flip S.near,S.high,S.light.2.1] at h
  have := D.modT hx
  omega

private def loose (e : W n → ℤ) (y v : W n) :=
  (N v).filter fun z => z ≠ y ∧ e z = 1 ∧ e (mirror y z) = 0

private lemma Star.twoLoose (S : Star C e y v) (D : Data C e 2) :
    ∃ a ∈ loose e y v, ∃ b ∈ loose e y v, a ≠ b := by
  have hp := S.small D (ends S.near).1 (diff (ends S.near).2).symm
  rw [oppEq S.near] at hp
  have sum : (∑ z ∈ N v, e (mirror y z)) = sh 1 e (mirror y v) := by
    rw [← shell]
    apply sum_nbij' (mirror y) (mirror y)
    · exact fun _ h => mirrored h y
    · intro z hz
      have t := mirrored hz y
      rwa [show mirror y (mirror y v) = v by unfold mirror; abel] at t
    · intro z _; unfold mirror; abel
    · intro z _; unfold mirror; abel
    · intro z _; rfl
  have le (z : W n) (hz : z ∈ N v) :
      e z ≤ e (mirror y z) + if z ≠ y ∧ e z = 1 ∧ e (mirror y z) = 0 then (1:ℤ) else 0 := by
    have := S.unit D hz
    have := D.pos (mirror y z)
    by_cases zy : z = y
    · subst z; simp [mirror]
    · by_cases tight : e z = 1 ∧ e (mirror y z) = 0
      · rw [ite_eq_left ⟨zy,tight⟩]; omega
      · split <;> omega
  have h := sum_le_sum (s := N v) le
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,shell e,sum,hp,S.high] at h
  apply one_lt_card.mp
  change (4:ℤ) ≤ 2 + (loose e y v).card at h
  omega

/-- On a doubled ordinary line, the two reflected points have zero excess.
Each sees one of the adjacent positive words, hence needs another unit by
parity. These units are distinct and are not among v's three contributions. -/
private lemma five (D : Data C e 2) (S : Star C e y v)
    (ma : a ∈ loose e y v) (mb : b ∈ loose e y v) (ab : b ∈ N a) :
    5 ≤ sh 2 e (opp y v) := by
  obtain ⟨av,ay,ea,za⟩ := mem_filter.mp ma
  obtain ⟨bv,by',eb,zb⟩ := mem_filter.mp mb
  let p := mirror y v
  let r := mirror y a
  let s := mirror y b
  rw [oppEq S.near]
  have vp : v ∈ N p := by unfold p; rw [← oppEq S.near]; exact rev (ends S.near).2
  have yp : y ∈ N p := by unfold p; rw [← oppEq S.near]; exact rev (ends S.near).1
  have ep : e p = 0 := D.isZero S.light.2.2.1 (rev yp)
  have rp : r ∈ N p := mirrored av y
  have sp : s ∈ N p := mirrored bv y
  have sr : s ∈ N r := mirrored ab y
  have ba : b = mirror v a := (eq_line av bv ab (ends av).1 (ends av).2).trans (oppEq av)
  have br : b ∈ N r := by
    rw [ba]
    apply sameStep (rev S.near)
    have h : v + v = -v := by funext i; exact (show ∀ c : Fin 3, c+c = -c by decide) _
    have k : y + y = -y := by funext i; exact (show ∀ c : Fin 3, c+c = -c by decide) _
    unfold r mirror
    rw [h,k]
    abel
  have as' : a ∈ N s := by
    have h : a = mirror v b := (eq_line bv av (rev ab) (ends bv).1 (ends bv).2).trans (oppEq bv)
    rw [h]
    apply sameStep (rev S.near)
    have h : v + v = -v := by funext i; exact (show ∀ c : Fin 3, c+c = -c by decide) _
    have k : y + y = -y := by funext i; exact (show ∀ c : Fin 3, c+c = -c by decide) _
    unfold s mirror
    rw [h,k]
    abel
  have bp : b ≠ p := by intro h; rw [h,ep] at eb; omega
  have ap : a ≠ p := by intro h; rw [h,ep] at ea; omega
  have rv : r ≠ v := by
    intro h
    apply ap
    unfold r mirror at h
    unfold p mirror
    calc a = y+y-(y+y-a) := by abel
         _ = _ := by rw [h]
  have sv : s ≠ v := by
    intro h
    apply bp
    unfold s mirror at h
    unfold p mirror
    calc b = y+y-(y+y-b) := by abel
         _ = _ := by rw [h]
  have vr := neighboursFar vp rp rv.symm bv br bp
  have vs := neighboursFar vp sp sv.symm av as' ap
  have hr := D.atLeast eb (rev br)
  have hs := D.atLeast ea (rev as')
  have le (t : W n) :
      K 1 v t * e t + K 1 r t * e t + K 1 s t * e t ≤
        K 2 p t * e t + (if t = y then 1 else 0) + (if t = a then 1 else 0) +
        (if t = b then 1 else 0) := by
    have vr' (tv : t ∈ N v) (tr : t ∈ N r) := pairOnly vr (rev vp) (rev rp) bv br bp.symm tv tr
    have vs' (tv : t ∈ N v) (ts : t ∈ N s) := pairOnly vs (rev vp) (rev sp) av as' ap.symm tv ts
    have rs' (tr : t ∈ N r) (ts : t ∈ N s) := eq_line sr tr ts (rev rp) (rev sp)
    have ey := S.light.2.1
    have pt := D.pos t
    have vt (tv : t ∈ N v) (ht : t ≠ p) (ht' : t ≠ y) : hammingDist p t = 2 :=
      far vp tv ht.symm fun tp => ht' (eq_line vp tp tv yp (rev S.near))
    have rt (tr : t ∈ N r) (ht : t ≠ p) (ht' : t ≠ s) : hammingDist p t = 2 :=
      far rp tr ht.symm fun tp => ht' (eq_line rp tp tr sp sr)
    have st (ts : t ∈ N s) (ht : t ≠ p) (ht' : t ≠ r) : hammingDist p t = 2 :=
      far sp ts ht.symm fun tp => ht' (eq_line sp tp ts rp (rev sr))
    by_cases pos : e t = 0
    · simp [pos]; split_ifs <;> decide
    have nt : t ≠ p := fun h => pos (h ▸ ep)
    have nr : t ≠ r := fun h => pos (h ▸ za)
    have ns : t ≠ s := fun h => pos (h ▸ zb)
    simp only [K,← memN]
    by_cases tr : t ∈ N r
    · have ts : t ∉ N s := fun h => nt (rs' tr h)
      simp only [tr,ts,rt tr nt ns,↓reduceIte,zero_mul,one_mul]
      by_cases tv : t ∈ N v
      · have := (vr' tv tr).resolve_left nt
        subst t; simp [tv,eb]; split_ifs <;> decide
      · simp [tv]; split_ifs <;> omega
    by_cases ts : t ∈ N s
    · simp only [tr,ts,st ts nt nr,↓reduceIte,zero_mul,one_mul]
      by_cases tv : t ∈ N v
      · have := (vs' tv ts).resolve_left nt
        subst t; simp [tv,ea]; split_ifs <;> decide
      · simp [tv]; split_ifs <;> omega
    simp only [tr,ts,↓reduceIte,zero_mul,add_zero]
    by_cases tv : t ∈ N v
    · by_cases ty : t = y
      · subst t; simp [tv,ey]; split_ifs <;> decide
      · simp [tv,vt tv nt ty]; split_ifs <;> omega
    · simp [tv]; split_ifs <;> omega
  have u := sum_le_sum (s := univ) fun t _ => le t
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte] at u
  change sh 1 e v + sh 1 e r + sh 1 e s ≤ sh 2 e p + 1 + 1 + 1 at u
  rw [S.high] at u
  change 5 ≤ sh 2 e p
  omega

/-! ## Avoiding a second charge on an ordinary line -/

private def quiet (C : Finset (W n)) (e : W n → ℤ) (y : W n) : ℤ :=
  if y ∉ C ∧ e y = 1 ∧ sh 1 e y = 0 then 1 else 0

private def obstruct (C : Finset (W n)) (e : W n → ℤ) (x v : W n) : Prop :=
  x ≠ v ∧ sh 1 e v = 4 ∧ ∃ y ∈ N v, y ∈ N x ∧ low 2 C e y

private def blocked (C : Finset (W n)) (e : W n → ℤ) (x z : W n) : Prop :=
  ∃ v ∈ N z, obstruct C e x v

private instance (C : Finset (W n)) (e : W n → ℤ) (x v : W n) :
    Decidable (obstruct C e x v) := by unfold obstruct; infer_instance

private instance (C : Finset (W n)) (e : W n → ℤ) (x z : W n) :
    Decidable (blocked C e x z) := by unfold blocked; infer_instance

private def waived (C : Finset (W n)) (e : W n → ℤ) (x z : W n) : ℤ :=
  if z ∉ C ∧ e z = 1 ∧ 2 ≤ sh 1 e z ∧ blocked C e x z then 1 else 0

private lemma quiet_le (D : Data C e 2) (y : W n) : quiet C e y ≤ e y := by
  have := D.pos y
  unfold quiet
  split <;> omega

private lemma fewer (D : Data C e 2) (k : z ∈ N v) (ez : e z = 1)
    (sz : 2 ≤ sh 1 e z) (four : sh 1 e v = 4) : sh 1 (quiet C e) v ≤ 3 := by
  have h (y : W n) (_ : y ∈ N v) :
      quiet C e y + (if y = z then 1 else 0) ≤ e y := by
    split
    · subst y
      have nz : sh 1 e z ≠ 0 := by omega
      simp [quiet,nz,ez]
    · simpa using quiet_le D y
  have h' := sum_le_sum (s := N v) h
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left k,shell,shell,four] at h'
  omega

private lemma obstruction (D : Data C e 2) (ez : e z = 1) (sz : 2 ≤ sh 1 e z)
    (vz : v ∈ N z) :
    (∑ x ∈ N z, if obstruct C e x v then (1:ℤ) else 0) ≤ 3*q e v := by
  by_cases sv : sh 1 e v = 4
  swap
  · have h := D.qpos ez vz
    simp [obstruct,sv,h]
  let f (x y : W n) : ℤ := if x ≠ v ∧ y ∈ N x ∧ low 2 C e y then 1 else 0
  have first (x : W n) (_ : x ∈ N z) :
      (if obstruct C e x v then (1:ℤ) else 0) ≤ ∑ y ∈ N v, f x y := by
    have pos (y : W n) (_ : y ∈ N v) : 0 ≤ f x y := by unfold f; split <;> decide
    split
    · rename_i h
      obtain ⟨xv,_,y,yv,yx,l⟩ := h
      simpa [f,xv,yx,l] using single_le_sum (f := f x) pos yv
    · exact sum_nonneg pos
  have last (y : W n) (yv : y ∈ N v) : ∑ x ∈ N z, f x y ≤ quiet C e y := by
    by_cases l : low 2 C e y
    · have qy : quiet C e y = 1 := by simp [quiet,l.1,l.2.1,l.2.2.1]
      by_cases ex : ∃ x ∈ N z, x ≠ v ∧ y ∈ N x
      · obtain ⟨u,uz,uv,yu⟩ := ex
        have zy : z ≠ y := by intro e'; subst z; have := l.2.2.1; omega
        have dist := neighboursFar (rev vz) yv zy uz (rev yu) uv
        rw [sum_eq_single_of_mem u uz,qy]
        · simp [f,uv,yu,l]
        intro x xz xu
        unfold f
        rw [ite_eq_right]
        rintro ⟨xv,yx,_⟩
        exact xu ((pairOnly dist vz (rev yv) uz (rev yu) uv.symm xz (rev yx)).resolve_left xv)
      · rw [sum_eq_zero,qy]
        · decide
        intro x xz
        unfold f
        rw [ite_eq_right]
        exact fun h => ex ⟨x,xz,h.1,h.2.1⟩
    · have pos : 0 ≤ quiet C e y := by unfold quiet; split <;> decide
      simpa [f,l] using pos
  have h := sum_le_sum (s := N z) first
  rw [sum_comm] at h
  have t := (h.trans (sum_le_sum last))
  rw [shell (quiet C e)] at t
  have := fewer D (rev vz) ez sz sv
  rw [q,sv]
  omega

private lemma blockedCount (D : Data C e 2) (ez : e z = 1) (sz : 2 ≤ sh 1 e z) :
    (∑ x ∈ N z, if blocked C e x z then (1:ℤ) else 0) ≤ 3 * ∑ v ∈ N z, q e v := by
  have h (x : W n) (_ : x ∈ N z) : (if blocked C e x z then (1:ℤ) else 0) ≤
      ∑ v ∈ N z, if obstruct C e x v then (1:ℤ) else 0 := by
    have pos (v : W n) (_ : v ∈ N z) : 0 ≤ (if obstruct C e x v then (1:ℤ) else 0) := by
      split <;> decide
    split
    · rename_i b
      obtain ⟨v,hv,t⟩ := b
      simpa [t] using single_le_sum (f := fun v => if obstruct C e x v then (1:ℤ) else 0) pos hv
    · exact sum_nonneg pos
  have a := sum_le_sum (s := N z) h
  rw [sum_comm] at a
  rw [mul_sum]
  exact a.trans (sum_le_sum fun _ hv => obstruction D ez sz hv)

/-! ## The payment function -/

private def second (C : Finset (W n)) (e : W n → ℤ) (y : W n) : Prop :=
  y ∉ C ∧ e y = 1 ∧ sh 1 e y = 0 ∧ sh 2 e y = n+4

private instance (C : Finset (W n)) (e : W n → ℤ) (y : W n) :
    Decidable (second C e y) := by unfold second; infer_instance

private def bump (C : Finset (W n)) (e : W n → ℤ) (x : W n) : ℤ :=
  if (sh 1 e x = 2 ∧ 0 < sh 1 (waived C e x) x) ∨
     (sh 1 e x = 4 ∧ sh 1 (quiet C e) x ≤ 2 ∧ sh 1 (kept C e) x = sh 1 (rich C e) x) then 4 else 0

private def job (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : Prop :=
  eligible C e x ∧ y ∉ C ∧ e y = 1 ∧ 2 ≤ sh 1 e y ∧ ¬ blocked C e x y

private instance (C : Finset (W n)) (e : W n → ℤ) (x y : W n) :
    Decidable (job C e x y) := by unfold job; infer_instance

private noncomputable def fee (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  if single C e x then
    if y ∈ C then 4 * rich C e y else
    if low 2 C e y then
      if sh 2 e x < 4 then 0 else
      if sh 1 e x = 2 ∧ 7 ≤ sh 2 e x then 12 else
      4 + 4 * ind C (opp x y) + bump C e x
    else if second C e y then
      3*q e (opp x y) + 3*q e x * ind C (opp x y)
    else if job C e x y then 2 else 0
  else 0

private lemma posFee (D : Data C e 2) (h : y ∈ N x) : 0 ≤ fee C e x y := by
  rw [fee]
  split
  · split
    · exact mul_nonneg (by decide) (richPos _ _ _)
    split
    · unfold bump ind
      split_ifs <;> decide
    split
    · rename_i l
      have a := D.qpos l.2.1 (rev h)
      have b := D.qpos l.2.1 (ends h).2
      unfold ind
      split <;> simp only [mul_one,mul_zero] <;> omega
    · split <;> decide
  · decide

private lemma nextQ (D : Data C e 2) (l : second C e y) :
    (∑ v ∈ N y, q e v) = 4 := by
  obtain ⟨_,ey,sy,ty⟩ := l
  have := D.sumq ey
  omega

private lemma nextInc (D : Data C e 2) (l : second C e y) :
    12 ≤ income (fee C e) y := by
  let f (x : W n) := q e x * ind C (opp y x)
  let g (x : W n) := q e x - f x
  have h (x : W n) (hx : x ∈ N y) : 3 * (g (opp y x) + f x) ≤ fee C e x y := by
    have sy := l.2.2.1
    have z := D.isZero sy hx
    have nlow : ¬low 2 C e y := by
      intro u
      have h := u.2.2.2
      rw [amount,l.2.1,sy,l.2.2.2] at h
      omega
    by_cases cx : x ∈ C
    · have nc : opp y x ∉ C := fun c => D.noPair sy hx c cx
      simp [g,f,ind,twice hx,fee,single,cx,nc]
    · have sx : single C e x := ⟨cx,z⟩
      simp only [g,f,twice hx,fee,sx,flip hx,l.1,nlow,l,↓reduceIte]
      rw [show ind C x = 0 by simp [ind,cx]]
      exact le_of_eq (by ring)
  have u := sum_le_sum (s := N y) h
  have eq (x : W n) (_ : x ∈ N y) : g x + f x = q e x := sub_add_cancel _ _
  rw [← mul_sum,sum_add_distrib,turn,← sum_add_distrib,sum_congr rfl eq,nextQ D l] at u
  exact u

/-! ## Income of the critical words -/

private noncomputable def both (C : Finset (W n)) (e : W n → ℤ) (y x : W n) : ℤ :=
  fee C e x y + fee C e (opp y x) y

private lemma takeLine {s : Finset (W n)} (sub : s ⊆ N y)
    (h : x ∈ s) (k : opp y x ∈ s) :
    both C e y x + (∑ z ∈ (s.erase x).erase (opp y x), fee C e z y) =
      ∑ z ∈ s, fee C e z y := by
  have hh := (diff (ends (sub h)).2).symm
  have m := mem_erase.mpr ⟨hh,k⟩
  rw [both,add_assoc,add_sum_erase _ (fun z => fee C e z y) m,
    add_sum_erase _ (fun z => fee C e z y) h]

private lemma fromLine (D : Data C e 2) {s : Finset (W n)} (sub : s ⊆ N y)
    (h : x ∈ s) (k : opp y x ∈ s) :
    both C e y x ≤ ∑ z ∈ s, fee C e z y := by
  rw [← takeLine sub h k]
  exact le_add_of_nonneg_right (sum_nonneg fun _ hz =>
    posFee D (rev (sub (mem_of_mem_erase (mem_of_mem_erase hz)))))

private lemma otherLine (h : x ∈ N y) (k : u ∈ N y) (ne : u ≠ x) (no : u ∉ N x)
    {s : Finset (W n)} (a : u ∈ s) (b : opp y u ∈ s) :
    u ∈ (s.erase x).erase (opp y x) ∧ opp y u ∈ (s.erase x).erase (opp y x) := by
  have p : u ≠ opp y x := fun t => no (t ▸ (ends h).2)
  have r : opp y u ≠ x := fun t => no (t ▸ rev (ends k).2)
  have q' : opp y u ≠ opp y x := fun t => ne (by rw [← twice k,t,twice h])
  exact ⟨mem_erase.mpr ⟨p,mem_erase.mpr ⟨ne,a⟩⟩,mem_erase.mpr ⟨q',mem_erase.mpr ⟨r,b⟩⟩⟩

private lemma feeLow (l : low 2 C e y) (h : x ∈ N y)
    (ok : single C e x) (t : 4 ≤ sh 2 e x) :
    4 + 4 * ind C (opp y x) + bump C e x ≤ fee C e x y := by
  simp only [fee,ok,l.1,l,not_lt.mpr t,↓reduceIte,flip h]
  split
  · unfold bump ind
    split_ifs <;> decide
  · exact le_rfl

private lemma lineEight (D : Data C e 2) (l : low 2 C e y) (h : x ∈ N y)
    (a : single C e x → 4 ≤ sh 2 e x)
    (b : single C e (opp y x) → 4 ≤ sh 2 e (opp y x)) :
    8 ≤ both C e y x := by
  have z := D.isZero l.2.2.1 h
  have t := D.isZero l.2.2.1 (ends h).1
  have hx := posFee D (rev h)
  have hp := posFee D (rev (ends h).1)
  have bp (w : W n) : 0 ≤ bump C e w := by unfold bump; split <;> decide
  have := bp x
  have := bp (opp y x)
  unfold both
  by_cases cx : x ∈ C
  · have nc : opp y x ∉ C := fun c => D.noPair l.2.2.1 h c cx
    have ok : single C e (opp y x) := ⟨nc,t⟩
    have f := feeLow l (ends h).1 ok (b ok)
    rw [twice h,show ind C x = 1 by simp [ind,cx]] at f
    omega
  have ok : single C e x := ⟨cx,z⟩
  have f := feeLow l h ok (a ok)
  by_cases cp : opp y x ∈ C
  · rw [show ind C (opp y x) = 1 by simp [ind,cp]] at f
    omega
  have ok' : single C e (opp y x) := ⟨cp,t⟩
  have g := feeLow l (ends h).1 ok' (b ok')
  have := ipos C (opp y x)
  have := ipos C (opp y (opp y x))
  omega

private lemma slideLine (D : Data C e 2) (S : Star C e y v) (m : a ∈ loose e y v) :
    slide y v a ∈ N y ∧ slide y v a ≠ v ∧ slide y v a ∉ N v ∧
    8 ≤ both C e y (slide y v a) := by
  obtain ⟨av,ay,ea,za⟩ := mem_filter.mp m
  have d := S.dist D av ay (by omega)
  obtain ⟨uy,_,uv,up⟩ := square S.near av d
  have o := ordinary D S.near av d S.light.2.1 ea za
  exact ⟨uy,uv,(fun h => up (eq_line S.near uy h (ends S.near).1 (ends S.near).2)),
    lineEight D S.light uy o.1 o.2⟩

private lemma starBump (D : Data C e 2) (S : Star C e y v)
    (ma : a ∈ loose e y v) (mb : b ∈ loose e y v) (ab : b ∈ N a) :
    bump C e v = 4 := by
  obtain ⟨av,_,ea,_⟩ := mem_filter.mp ma
  obtain ⟨bv,_,eb,_⟩ := mem_filter.mp mb
  have sa := D.atLeast eb (rev ab)
  have sb := D.atLeast ea ab
  have h (x : W n) (_ : x ∈ N v) :
      quiet C e x + (if x = a then 1 else 0) + (if x = b then 1 else 0) ≤ e x := by
    have ne := diff ab
    by_cases xa : x = a
    · subst x; simp [quiet,ea,ne,show sh 1 e a ≠ 0 by omega]
    by_cases xb : x = b
    · subst x; simp [quiet,eb,ne.symm,show sh 1 e b ≠ 0 by omega]
    simpa [xa,xb] using quiet_le D x
  have le := sum_le_sum (s := N v) h
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left av,
    ite_eq_left bv,shell,shell,S.high] at le
  have eq : sh 1 (kept C e) v = sh 1 (rich C e) v := by
    rw [← shell,← shell]
    refine sum_congr rfl fun z hz => ?_
    have := S.unit D hz
    have := D.pos z
    by_cases cz : z ∈ C
    · simp only [kept,rich,cz,↓reduceIte,true_and]
      split <;> omega
    · simp [kept,rich,cz]; omega
  exact ite_eq_left (.inr ⟨S.high,by omega,eq⟩)

private lemma slideBump (D : Data C e 2) (S : Star C e y v)
    (ma : a ∈ loose e y v) (mb : b ∈ loose e y v) (ab : b ∈ N a) (ca : a ∉ C) :
    bump C e (slide y v a) = 4 := by
  obtain ⟨av,ay,ea,_⟩ := mem_filter.mp ma
  have eb := (mem_filter.mp mb).2.2.1
  obtain ⟨uy,ua,uv,_⟩ := square S.near av (S.dist D av ay (by omega))
  have h : blocked C e (slide y v a) a := ⟨v,rev av,uv,S.high,y,rev S.near,rev uy,S.light⟩
  have le := bound_one (rev ua) (show ∀ z, 0 ≤ waived C e (slide y v a) z by
    intro z; unfold waived; split <;> decide)
  rw [waived,ite_eq_left ⟨ca,ea,D.atLeast eb (rev ab),h⟩] at le
  exact ite_eq_left (.inl ⟨S.small D uy uv,le⟩)

private lemma twelve (D : Data C e 2) (l : low 2 C e y) (h : x ∈ N y)
    (cx : x ∉ C) (extra : bump C e x = 4)
    (a : single C e x → 4 ≤ sh 2 e x)
    (b : single C e (opp y x) → 4 ≤ sh 2 e (opp y x)) :
    12 ≤ both C e y x := by
  have ok : single C e x := ⟨cx,D.isZero l.2.2.1 h⟩
  have f := feeLow l h ok (a ok)
  have hp := posFee D (rev (ends h).1)
  unfold both
  by_cases c : opp y x ∈ C
  · rw [show ind C (opp y x) = 1 by simp [ind,c]] at f
    omega
  have s : single C e (opp y x) := ⟨c,D.isZero l.2.2.1 (ends h).1⟩
  have g := feeLow l (ends h).1 s (b s)
  have := ipos C (opp y x)
  have := ipos C (opp y (opp y x))
  have : 0 ≤ bump C e (opp y x) := by unfold bump; split <;> decide
  omega

private lemma distinguished (D : Data C e 2) (S : Star C e y v)
    (ma : a ∈ loose e y v) (mb : b ∈ loose e y v) (ab : b ∈ N a) :
    12 ≤ both C e y v := by
  by_cases cv : v ∈ C
  · have k := (ends S.near).1
    have nc : opp y v ∉ C := fun c => D.noPair S.light.2.2.1 S.near c cv
    have ok : single C e (opp y v) := ⟨nc,D.isZero S.light.2.2.1 k⟩
    have le := five D S ma mb ab
    have m := D.modT ok
    have t : 7 ≤ sh 2 e (opp y v) := by omega
    have small := S.small D k (diff (ends S.near).2).symm
    have g : fee C e (opp y v) y = 12 := by
      simp [fee,ok,S.light.1,S.light,small,t,show ¬ sh 2 e (opp y v) < 4 by omega]
    rw [both,g]
    have := posFee D (rev S.near)
    omega
  exact twelve D S.light S.near cv (starBump D S ma mb ab) (S.usable D) (S.opposite D)

private lemma slideTwelve (D : Data C e 2) (S : Star C e y v)
    (ma : a ∈ loose e y v) (mb : b ∈ loose e y v) (ab : b ∈ N a)
    (cx : slide y v a ∉ C) (ca : a ∉ C) : 12 ≤ both C e y (slide y v a) := by
  have bumpA := slideBump D S ma mb ab ca
  obtain ⟨av,ay,ea,za⟩ := mem_filter.mp ma
  have d := S.dist D av ay (by omega)
  have o := ordinary D S.near av d S.light.2.1 ea za
  exact twelve D S.light (square S.near av d).1 cx bumpA o.1 o.2

private lemma doubled (D : Data C e 2) (S : Star C e y v)
    (ma : a ∈ loose e y v) (mb : b ∈ loose e y v) (ab : b ∈ N a) :
    12 ≤ both C e y (slide y v a) := by
  obtain ⟨av,ay,ea,_⟩ := mem_filter.mp ma
  obtain ⟨bv,by',eb,_⟩ := mem_filter.mp mb
  obtain ⟨uy,ua,_,_⟩ := square S.near av (S.dist D av ay (by omega))
  obtain ⟨ty,tb,_,_⟩ := square S.near bv (S.dist D bv by' (by omega))
  have tu : slide y v b ∈ N (slide y v a) := sameStep ab (by unfold slide; abel)
  have eq : opp y (slide y v a) = slide y v b :=
    eq_line uy (ends uy).1 (ends uy).2 ty tu
  have same : both C e y (slide y v b) = both C e y (slide y v a) := by
    rw [← eq,both,both,twice uy,add_comm]
  have notBoth {c d f : W n} (h : f ∈ N y) (cf : c ∈ N f) (df : d ∈ N f)
      (ne : c ≠ d) (mc : c ∈ C) : d ∉ C := by
    intro md
    have high := double_hit mc md ne (memN.mp cf) (memN.mp df)
    rw [← D.eq,D.isZero S.light.2.2.1 h] at high
    omega
  by_cases cu : slide y v a ∈ C
  · have nt := D.noPair S.light.2.2.1 ty (by rw [← eq,twice uy]; exact cu)
    have ne : slide y v a ≠ b := by
      intro h
      have := D.isZero S.light.2.2.1 uy
      rw [h] at this; omega
    rw [← same]
    exact slideTwelve D S mb ma (rev ab) nt (notBoth ty (rev tu) (rev tb) ne cu)
  by_cases ca : a ∈ C
  · have ne : a ≠ slide y v b := by
      intro h
      have := D.isZero S.light.2.2.1 ty
      rw [← h] at this; omega
    rw [← same]
    exact slideTwelve D S mb ma (rev ab) (notBoth uy (rev ua) tu ne ca)
      (notBoth S.near av bv (diff ab) ca)
  exact slideTwelve D S ma mb ab cu ca

private lemma lowInc (D : Data C e 2) (l : low 2 C e y) :
    24 ≤ income (fee C e) y := by
  obtain ⟨v,S⟩ := starExists D l
  obtain ⟨a,ma,b,mb,ne⟩ := S.twoLoose D
  obtain ⟨uy,uv,un,eight⟩ := slideLine D S ma
  obtain ⟨ty,tv,tn,eight'⟩ := slideLine D S mb
  let s := ((N y).erase v).erase (opp y v)
  have sub : s ⊆ N y := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
  have ⟨us,us'⟩ := otherLine S.near uy uv un uy (ends uy).1
  have ⟨ts,ts'⟩ := otherLine S.near ty tv tn ty (ends ty).1
  rw [income,← takeLine (C := C) (e := e) (Subset.refl _) S.near (ends S.near).1]
  by_cases ab : b ∈ N a
  · exact (show (24:ℤ) = 12+12 by decide).le.trans (add_le_add
      (distinguished D S ma mb ab) ((doubled D S ma mb ab).trans (fromLine D sub us us')))
  have distinct : slide y v b ≠ slide y v a := by
    intro h
    exact ne (add_left_cancel h.symm)
  have no : slide y v b ∉ N (slide y v a) := fun h =>
    ab (sameStep h (by unfold slide; abel))
  obtain ⟨t,t'⟩ := otherLine uy ty distinct no ts ts'
  have sub' : (s.erase (slide y v a)).erase (opp y (slide y v a)) ⊆ N y :=
    fun _ h => sub (mem_of_mem_erase (mem_of_mem_erase h))
  have more := eight'.trans (fromLine D sub' t t')
  have eq := takeLine (C := C) (e := e) sub us us'
  have a' := lineEight D l S.near (S.usable D) (S.opposite D)
  exact (show (24:ℤ) = 8+(8+8) by decide).le.trans
    (add_le_add a' ((add_le_add eight more).trans_eq eq))

private lemma need14 (D : Data C e 2) (hn : 14 ≤ n) (cy : y ∉ C) (ey : e y = 1) :
    4*(n:ℤ)+36-4*2-4*sh 1 e y-4*sh 2 e y ≤ income (fee C e) y := by
  obtain ⟨k,hk⟩ := D.congr cy
  obtain ⟨s,hs⟩ := D.even y
  obtain ⟨m,⟨bad,_⟩|⟨_,hm⟩⟩ := D.rate
  · omega
  have sq := D.sumq ey
  have r : 0 ≤ ∑ x ∈ N y, q e x := sum_nonneg fun _ h => D.qpos ey h
  have sy := positive 1 _ D.pos y
  have pos : 0 ≤ income (fee C e) y := sum_nonneg fun _ h => posFee D (rev h)
  rw [amount,ey] at hk
  by_cases z : sh 1 e y = 0
  · by_cases a : sh 2 e y = n+1
    · have l : low 2 C e y := ⟨cy,ey,z,by rw [amount,ey,z,a]; ring⟩
      have := lowInc D l
      omega
    by_cases b : sh 2 e y = n+4
    · have := nextInc D ⟨cy,ey,z,b⟩
      omega
    omega
  have big : 2 ≤ sh 1 e y := by omega
  have many := D.many cy ey big
  have lost := blockedCount D ey big
  have le (x : W n) (h : x ∈ N y) :
      2*(if eligible C e x then (1:ℤ) else 0) ≤
        fee C e x y + 2*(if blocked C e x y then (1:ℤ) else 0) := by
    have nn := posFee D (rev h)
    by_cases ok : eligible C e x
    · by_cases b : blocked C e x y
      · rw [ite_eq_left b,ite_eq_left ok]; omega
      · simp [fee,ok.1,low,second,job,ok,cy,ey,z,big,b]
    · rw [ite_eq_right ok]; split <;> omega
  have bill := sum_le_sum (s := N y) le
  rw [← mul_sum,sum_add_distrib,← mul_sum] at bill
  unfold income at *
  omega

/-! ## Checking the budget at each source

A centre with positive excess and a direct request compete for the same
centre line. An opposite request of size 3q can cost more than four.
The extra part is bounded by counting paths to the second shell.
-/

private def spare (C : Finset (W n)) (e : W n → ℤ) (z : W n) : ℤ :=
  if z ∈ C ∧ e z = 0 then 1 else 0

private def gate (e : W n → ℤ) (x : W n) : ℤ := max 4 (3*q e x)

private noncomputable def toll (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  4 * rich C e y + gate e x * spare C e (opp x y)

private noncomputable def extraFee (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  if second C e y then max 0 (3*q e (opp x y)-4) else 0

private noncomputable def cost (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  4 * kept C e y + fee C e x y

private lemma gatePos (e : W n → ℤ) (x : W n) : 4 ≤ gate e x := le_max_left _ _

private lemma tollPos (C : Finset (W n)) (e : W n → ℤ) (x y : W n) :
    0 ≤ gate e x * spare C e (opp x y) :=
  mul_nonneg (le_trans (by decide) (gatePos _ _)) (by unfold spare; split <;> decide)

private lemma tollSum (D : Data C e 2) (hx : single C e x) :
    ∑ y ∈ N x, toll C e x y ≤ gate e x ∧ sh 1 (rich C e) x ≤ 1 := by
  have le (y : W n) (_ : y ∈ N x) : rich C e y + spare C e y ≤ ind C y := by
    by_cases cy : y ∈ C
    · simp only [rich,spare,ind,cy,true_and,↓reduceIte]
      split_ifs <;> omega
    · simp [rich,spare,ind,cy]
  have t := sum_le_sum (s := N x) le
  rw [sum_add_distrib,shell (ind C),single_center D.eq hx] at t
  have a : 0 ≤ ∑ y ∈ N x, rich C e y := sum_nonneg fun _ _ => richPos _ _ _
  have b : 0 ≤ ∑ y ∈ N x, spare C e y := sum_nonneg fun _ _ => by unfold spare; split <;> decide
  have h := gatePos e x
  constructor
  · simp only [toll,sum_add_distrib,← mul_sum,turn x (spare C e)]
    calc
      _ ≤ gate e x * (∑ y ∈ N x, rich C e y) + gate e x * (∑ y ∈ N x, spare C e y) :=
        add_le_add_left (mul_le_mul_of_nonneg_right h a) _
      _ ≤ _ := by rw [← mul_add]; exact mul_le_of_le_one_right (by omega) t
  · rw [← shell]; omega

private lemma capQ (D : Data C e 2) (l : second C e y) (h : y ∈ N x) :
    0 ≤ q e (opp x y) ∧ q e (opp x y) ≤ 4 := by
  have u := single_le_sum (f := q e) (fun _ hz => D.qpos l.2.1 hz) (ends h).2
  exact ⟨D.qpos l.2.1 (ends h).2,u.trans_eq (nextQ D l)⟩

private lemma smallQ (D : Data C e 2) (hx : single C e x) (h : y ∈ N x)
    (l : second C e y) : 2*q e (opp x y) + 1 ≤ sh 2 e x := by
  have u := D.off (ends h).1 hx.2
  rw [twice h,l.2.1] at u
  unfold q
  omega

private lemma overSum (D : Data C e 2) (hx : single C e x) :
    9 * (∑ y ∈ N x, extraFee C e x y) ≤ 16 * sh 2 e x ∧
    (sh 2 e x = 4 → (∑ y ∈ N x, extraFee C e x y) = 0) := by
  let f (y : W n) := sh 1 e (opp x y) - e y
  have each (y : W n) (h : y ∈ N x) : 9 * extraFee C e x y ≤ 8 * f y := by
    have u := bound_one (rev (ends h).2) D.pos
    unfold f extraFee
    split
    · rename_i l
      obtain ⟨z0,z⟩ := capQ D l h
      rw [l.2.1]
      unfold q at *
      omega
    · omega
  have hn := D.hn
  have hd := degree hn x
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N x).card by omega)
  have t := (line_le f hy hx.2 D.pos (fun _ _ => le_rfl)).2
  have r := sum_le_sum (s := N x) each
  rw [← mul_sum,← mul_sum] at r
  refine ⟨by omega,?_⟩
  intro four
  apply sum_eq_zero
  intro z hz
  unfold extraFee
  split
  · rename_i l
    have := smallQ D hx hz l
    omega
  · rfl

private lemma gateLine (D : Data C e 2) (h : y ∈ N x) (sy : sh 1 e y = 0) :
    4*ind C (opp x y) ≤ toll C e x y ∧ 3*q e x * ind C (opp x y) ≤ toll C e x y := by
  have z := D.isZero sy (ends h).2
  have a := richPos C e y
  have b := gatePos e x
  have c : 3*q e x ≤ gate e x := le_max_right _ _
  by_cases cy : opp x y ∈ C <;>
    simp only [toll,spare,ind,z,cy,↓reduceIte,and_true,mul_one,mul_zero] <;> omega

private lemma tinyCost (D : Data C e 2) (hx : single C e x) (t : sh 2 e x = 1)
    (h : y ∈ N x) : fee C e x y ≤ 3 * q e x * ind C (opp x y) := by
  have co := D.crowd hx t
  have kp : 0 ≤ sh 1 (kept C e) x := by
    apply positive
    intro v
    have := D.pos v
    unfold kept
    split <;> omega
  have s := co.2
  have nz : 0 ≤ q e x := by unfold q; omega
  have nn := mul_nonneg (mul_nonneg (by decide : (0:ℤ) ≤ 3) nz) (ipos C (opp x y))
  have zero : rich C e y = 0 := by
    have le := single_le_sum (f := rich C e) (fun _ _ => richPos _ _ _) h
    exact le_antisymm (le.trans_eq co.1) (richPos _ _ _)
  have no : ¬ job C e x y := fun j => by have := j.1.2.2; omega
  rw [fee,ite_eq_left hx,zero]
  split
  · simpa using nn
  split
  · simpa [t] using nn
  split
  · rename_i l
    have := smallQ D hx h l
    omega
  · exact nn

private lemma basicCost (D : Data C e 2) (hx : single C e x)
    (s : sh 1 e x ≤ 2) (h : y ∈ N x) : cost C e x y ≤ 12*e y := by
  have a := D.pos y
  have b : q e x ≤ 0 := by unfold q; omega
  have k := kept_le (C := C) e y
  rw [cost,fee,ite_eq_left hx]
  split
  · unfold rich
    split <;> omega
  split
  · rename_i l
    have ey := l.2.1
    rw [kept,ite_eq_right l.1,ey]
    unfold ind bump
    split_ifs <;> decide
  split
  · rename_i l
    have r := (capQ D l h).2
    rw [kept,ite_eq_right l.1,l.2.1]
    unfold ind
    split <;> simp only [mul_one,mul_zero] <;> omega
  split
  · rename_i j
    have := j.2.2.1
    omega
  · omega

private lemma quietWaived (D : Data C e 2) (x y : W n) :
    quiet C e y + waived C e x y ≤ e y := by
  have := D.pos y
  unfold quiet waived
  split_ifs <;> omega

private lemma twoCost (D : Data C e 2) (hx : single C e x) (h : y ∈ N x)
    (t : sh 2 e x = 4) :
    cost C e x y + 4*waived C e x y ≤
      4*e y + bump C e x * quiet C e y + toll C e x y := by
  have tp := tollPos C e x y
  have nn : 0 ≤ toll C e x y := by unfold toll; have := richPos C e y; omega
  have ep := D.pos y
  have bp : 0 ≤ bump C e x := by unfold bump; split <;> decide
  have qp : 0 ≤ quiet C e y := by unfold quiet; split <;> decide
  have prod := mul_nonneg bp qp
  have k := kept_le (C := C) e y
  rw [cost,fee,ite_eq_left hx]
  by_cases cy : y ∈ C
  · rw [ite_eq_left cy,show waived C e x y = 0 by simp [waived,cy],toll]
    omega
  rw [ite_eq_right cy]
  by_cases zy : e y = 1
  swap
  · have l : ¬ low 2 C e y := fun u => zy u.2.1
    have b : ¬ second C e y := fun u => zy u.2.1
    have j : ¬ job C e x y := fun u => zy u.2.2.1
    rw [ite_eq_right l,ite_eq_right b,ite_eq_right j,
      show waived C e x y = 0 by simp [waived,zy]]
    omega
  rw [show kept C e y = 0 by simp [kept,cy,zy]]
  by_cases sy : sh 1 e y = 0
  · have gl := gateLine D h sy
    rw [show quiet C e y = 1 by simp [quiet,cy,zy,sy],
      show waived C e x y = 0 by simp [waived,sy],mul_one]
    split
    · simp only [t,show ¬(4:ℤ) < 4 by decide,show ¬(7:ℤ) ≤ 4 by decide,
        and_false,↓reduceIte]
      omega
    split
    · rename_i l
      have u := smallQ D hx h l
      omega
    · split <;> omega
  have l : ¬low 2 C e y := fun u => sy u.2.2.1
  have b : ¬second C e y := fun u => sy u.2.2.1
  rw [ite_eq_right l,ite_eq_right b]
  split
  · rename_i j
    rw [show waived C e x y = 0 by simp [waived,j.2.2.2.2]]
    omega
  · unfold waived; split <;> omega

private lemma highCost (D : Data C e 2) (hx : single C e x) (h : y ∈ N x)
    (s : 4 ≤ sh 1 e x) :
    cost C e x y ≤ 4*kept C e y + (4+bump C e x)*quiet C e y +
      toll C e x y + extraFee C e x y := by
  have a := tollPos C e x y
  have b := richPos C e y
  have nn : 0 ≤ toll C e x y := by unfold toll; omega
  have bp : 0 ≤ bump C e x := by unfold bump; split <;> decide
  have qp : 0 ≤ quiet C e y := by unfold quiet; split <;> decide
  have prod := mul_nonneg (show 0 ≤ 4+bump C e x by omega) qp
  have xp : 0 ≤ extraFee C e x y := by unfold extraFee; split <;> omega
  rw [cost,fee,ite_eq_left hx]
  split
  · unfold toll
    omega
  split
  · rename_i l
    have g := (gateLine D h l.2.2.1).1
    rw [show quiet C e y = 1 by simp [quiet,l.1,l.2.1,l.2.2.1],mul_one]
    split_ifs <;> omega
  split
  · rename_i l
    have g := (gateLine D h l.2.2.1).2
    rw [show quiet C e y = 1 by simp [quiet,l.1,l.2.1,l.2.2.1],mul_one,extraFee,ite_eq_left l]
    omega
  · have no : ¬ job C e x y := fun j => by have := j.1.2.1; omega
    rw [ite_eq_right no]
    omega

private lemma twoSum (D : Data C e 2) (hx : single C e x)
    (s : sh 1 e x = 2) (t : sh 2 e x = 4) :
    (∑ y ∈ N x, cost C e x y) ≤ 12 := by
  have le := sum_le_sum (s := N x) fun _ h => twoCost D hx h t
  have h := sum_le_sum (s := N x) fun y _ => quietWaived D x y
  have a := (tollSum D hx).1
  rw [gate,q,s] at a
  rw [sum_add_distrib,shell,shell,shell,s] at h
  simp only [sum_add_distrib,← mul_sum,shell (waived C e x),shell (quiet C e),shell e,s] at le
  have wp : 0 ≤ sh 1 (waived C e x) x :=
    positive _ _ (fun _ => by unfold waived; split <;> decide) _
  unfold bump at le
  split at le <;> omega

private lemma highSum (D : Data C e 2) (hx : single C e x)
    (s : 4 ≤ sh 1 e x) (t : 4 ≤ sh 2 e x) :
    (∑ y ∈ N x, cost C e x y) ≤ 6*sh 1 e x + 4*sh 2 e x - 16 := by
  have le := sum_le_sum (s := N x) fun _ h => highCost D hx h s
  simp only [sum_add_distrib,← mul_sum,shell (kept C e),shell (quiet C e)] at le
  have h := sum_le_sum (s := N x) (fun y _ => show kept C e y + quiet C e y ≤ e y by
    have := D.pos y
    by_cases cy : y ∈ C
    · simp [kept,quiet,cy]
    simp only [kept,quiet,cy,not_false_eq_true,↓reduceIte,true_and]
    split <;> omega)
  rw [sum_add_distrib,shell,shell,shell] at h
  obtain ⟨a,b⟩ := tollSum D hx
  obtain ⟨u,v⟩ := overSum D hx
  have m := D.modT hx
  have gateLe : gate e x ≤ 2*sh 1 e x - 4 := by unfold gate q; omega
  by_cases four : sh 2 e x = 4
  · specialize v four
    unfold bump at le
    split at le <;> omega
  · unfold bump at le
    split at le <;> omega

private lemma budget14 (D : Data C e 2) (hx : single C e x) :
    sh 1 (reserve 2 C e) x + (∑ y ∈ N x, fee C e x y) ≤
      6*sh 1 e x + 4*sh 2 e x - 16 := by
  have eq (y : W n) : reserve 2 C e y = 4*kept C e y := by
    by_cases cy : y ∈ C <;> simp [reserve,kept,cy]
  have s := positive 1 _ D.pos x
  have t := positive 2 _ D.pos x
  have m := D.modT hx
  obtain ⟨a,ha⟩ := D.even x
  rw [← shell]
  simp only [eq,← mul_sum,shell (kept C e)]
  by_cases one : sh 2 e x = 1
  · have h := sum_le_sum (s := N x) fun _ h => tinyCost D hx one h
    rw [← mul_sum,turn,shell (ind C),single_center D.eq hx,mul_one,q] at h
    have := (D.crowd hx one).2
    have nn : 0 ≤ ∑ y ∈ N x, fee C e x y := sum_nonneg fun _ h => posFee D h
    omega
  have big : 4 ≤ sh 2 e x := by omega
  have total : (∑ y ∈ N x, cost C e x y) =
      4*sh 1 (kept C e) x + ∑ y ∈ N x, fee C e x y := by
    simp only [cost,sum_add_distrib,← mul_sum,shell (kept C e)]
  rw [← total]
  by_cases high : 4 ≤ sh 1 e x
  · exact highSum D hx high big
  have b := sum_le_sum (s := N x) fun _ h => basicCost D hx (by omega) h
  rw [← mul_sum,shell e] at b
  by_cases two : sh 1 e x = 2 ∧ sh 2 e x = 4
  · have := twoSum D hx two.1 two.2
    omega
  · omega

/-- The parity bound for all lengths congruent to two modulo three from fourteen. -/
public theorem parity_excess {n : ℕ} (hn : 14 ≤ n) (hm : n % 3 = 2)
    (C : Finset (Fin n → Fin 3)) (hc : IsCovering 1 C) :
    (2*(n:ℤ)-1)*3^n ≤ (4*(n:ℤ)^2-9)*C.card := by
  have hw : Rates n 2 := ⟨(n/3 : ℕ),.inr ⟨rfl,by
    exact_mod_cast (show n = 3*(n/3)+2 by omega)⟩⟩
  have D := makeData (by omega) hw hc
  have h := D.total (fee C (excess (ind C))) (D.localBound (.inr ⟨rfl,by omega⟩)
    _ (fun _ _ h => posFee D h) (fun _ _ h => by simp [fee,h])
    (by
      intro x y _ hx cy py
      simp [fee,hx,rich,cy,py])
    (fun _ h => budget14 D h) (fun _ cy ey => need14 D hn cy ey))
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < n by omega)
  linarith only [h]

/-- Every ternary radius-one covering of length fourteen has at least 166633 words. -/
public theorem lower_14_1 : LowerBound 3 14 1 166633 := by
  intro C hc
  have h := parity_excess (n := 14) (by decide) (by decide) C hc
  norm_num at h
  omega

end LeapsInBounds.Proofs.TernaryCoveringParityExcess14
