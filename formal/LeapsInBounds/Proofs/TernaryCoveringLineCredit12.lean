module

public import LeapsInBounds.Statements.CoveringCode
import all LeapsInBounds.Proofs.TernaryCoveringExcess
import all LeapsInBounds.Proofs.TernaryCoveringNeighborCredit
import Mathlib.Tactic

/-!
# Line transfers for ternary coverings of radius one

We use the excess identities and the parity argument of TernaryCoveringNeighborCredit.
Write H and T for the first and second shell sums of the excess e. At a word y of
excess one, the neighbours v have even H(v) ≥ 2. When H(y) = 0 and the second
moment is small, we collect credit proportional to H(v) - 2 from the third word
on the line yv, or from v itself if that word is a centre.

All transfers use integer units of a quarter. Summing the local bounds gives
(2n² - n - 2) ∑ e ≥ 4 (3^n - |C|) for multiples of three starting at twelve.
-/

namespace LeapsInBounds.Proofs.TernaryCoveringLineCredit12
open Finset TernaryCoveringShellCG CoveringCode TernaryCoveringExcess
open TernaryCoveringNeighborCredit

variable {n : ℕ} {C : Finset (W n)} {e : W n → ℤ} {w : ℤ} {x y z : W n}

private abbrev N (x : W n) := sphere3 x 1

private lemma memN : y ∈ N x ↔ hammingDist x y = 1 := by
  simp [N,sphere3,hammingDist_comm x y]

private lemma rev (h : y ∈ N x) : x ∈ N y :=
  memN.mpr ((hammingDist_comm _ _).trans (memN.mp h))

private lemma diff (h : y ∈ N x) : x ≠ y := by
  have := memN.mp h
  rintro rfl
  simp at this

private lemma shell (f : W n → ℤ) (x : W n) :
    ∑ y ∈ N x, f y = sh 1 f x := by
  simp [N,sphere3,sh,K,sum_filter,ite_mul,hammingDist_comm x]

private lemma degree (hn : 1 ≤ n) (x : W n) : (↑(N x).card : ℤ) = 2*n := by
  rw [N,card_sphere3,(volumes hn).1]

private lemma bound_one (h : y ∈ N x) (pos : ∀ z, 0 ≤ e z) : e y ≤ sh 1 e x :=
  at_most_shell pos (memN.mp h)

private lemma eq_line (h : y ∈ N x) (a : z ∈ N x) (b : z ∈ N y)
    {u : W n} (c : u ∈ N x) (d : u ∈ N y) : z = u :=
  unique_common (rows_all n) (memN.mp h) (memN.mp a) (memN.mp b) (memN.mp c) (memN.mp d)

private noncomputable def opp (x y : W n) : W n :=
  if h : y ∈ N x then (third (rows_all n) (memN.mp h)).choose else y

private lemma ends (h : y ∈ N x) : opp x y ∈ N x ∧ opp x y ∈ N y := by
  rw [opp,dite_eq_left h,memN,memN]
  exact (third (rows_all n) (memN.mp h)).choose_spec

private lemma flip (h : y ∈ N x) : opp y x = opp x y :=
  eq_line h (ends (rev h)).2 (ends (rev h)).1 (ends h).1 (ends h).2

private lemma twice (h : y ∈ N x) : opp x (opp x y) = y :=
  eq_line (ends h).1 (ends (ends h).1).1 (ends (ends h).1).2 h (rev (ends h).2)

private lemma turn (x : W n) (f : W n → ℤ) :
    ∑ y ∈ N x, f (opp x y) = ∑ y ∈ N x, f y :=
  sum_nbij' (opp x) (opp x) (fun _ h => (ends h).1) (fun _ h => (ends h).1)
    (fun _ h => twice h) (fun _ h => twice h) (fun _ _ => rfl)

private lemma line_le (f : W n → ℤ)
    (h : y ∈ N x) (zero : e x = 0) (pe : ∀ v, 0 ≤ e v)
    (hf : ∀ v, v ∈ N x → sh 1 e (opp x v) - e v ≥ f v) :
    f y ≤ sh 2 e x ∧ ∑ v ∈ N x, f v ≤ 2 * sh 2 e x := by
  have partEq (v : W n) (hv : v ∈ N x) :
      sh 1 e (opp x v) - e v = sh 1 (part x 2 e) (opp x v) := by
    rw [sh_decompose (memN.mp (ends hv).1) e zero,
      line_sum (rows_all n) _ (memN.mp (ends hv).1) (memN.mp hv)
        (memN.mp (rev (ends hv).2))]
    ring
  constructor
  · exact (hf y h).trans ((partEq y h).le.trans (sh_part_le _ _ _ _ pe))
  · have le := sum_le_sum (s := N x) (fun v hv => (hf v hv).trans (partEq v hv).le)
    have hn := hammingDist_le_card_fintype (x := x) (y := y)
    rw [Fintype.card_fin,memN.mp h] at hn
    rw [turn x (sh 1 (part x 2 e)),shell (sh 1 _),(expand hn (rows_all n) _ _).1,
      sh_parts,sh_parts] at le
    simpa [part] using le

private structure Data (C : Finset (W n)) (e : W n → ℤ) (w : ℤ) : Prop where
  hn : 1 ≤ n
  rate : Rates n w
  eq : e = excess (ind C)
  pos : ∀ x, 0 ≤ e x
  even : ∀ x, Even (sh 1 e x)
  count : ∀ x, sh 1 e x = 2*((n:ℤ)*ind C x + sh 1 (ind C) x + sh 2 (ind C) x - n)

private lemma Data.congr (D : Data C e w) (hx : x ∉ C) :
    ∃ t : ℤ, amount w e x = 6*t+2 :=
  amount_congr D.hn (rows_all n) D.rate D.eq hx

private lemma Data.modT (D : Data C e w) (hx : single C e x) : sh 2 e x % 3 = 1 := by
  obtain ⟨k,h⟩ := D.congr hx.1
  obtain ⟨a,ha⟩ := D.even x
  rw [amount,hx.2,mul_zero] at h
  omega

private lemma Data.a1 (D : Data C e w) (x : W n) :
    ind C x + sh 1 (ind C) x = e x + 1 := by
  rw [D.eq,excess]
  omega

private lemma ipos (C : Finset (W n)) (x : W n) : 0 ≤ ind C x := by
  unfold ind
  split <;> decide

private lemma Data.off (D : Data C e w) (h : y ∈ N x) (zero : e x = 0) :
    sh 1 e y ≤ e (opp x y) + sh 2 e x := by
  rw [sh_decompose (memN.mp h) e zero,
    line_sum (rows_all n) _ (memN.mp h) (memN.mp (ends h).1) (memN.mp (ends h).2)]
  exact add_le_add_right (sh_part_le x y 2 _ D.pos) _

private lemma Data.atLeast (D : Data C e w) (ey : e y = 1) (h : x ∈ N y) :
    2 ≤ sh 1 e x := by
  have := bound_one (rev h) D.pos
  obtain ⟨k,hk⟩ := D.even x
  omega

private def q (e : W n → ℤ) (x : W n) : ℤ := (sh 1 e x - 2) / 2

private lemma Data.sumq (D : Data C e w) (ey : e y = 1) :
    2 * ∑ x ∈ N y, q e x = sh 1 e y + 2 * sh 2 e y - 2*n := by
  rw [mul_sum]
  have h (x : W n) (_ : x ∈ N y) : 2 * q e x = sh 1 e x - 2 := by
    obtain ⟨k,hk⟩ := D.even x
    unfold q
    omega
  rw [sum_congr rfl h,sum_sub_distrib,shell,(expand D.hn (rows_all n) _ _).1,
    ey,sum_const,nsmul_eq_mul,degree D.hn]
  ring

private lemma Data.qpos (D : Data C e w) (ey : e y = 1) (h : x ∈ N y) :
    0 ≤ q e x := by
  have := D.atLeast ey h
  unfold q
  omega

private lemma Data.isZero (D : Data C e w) (sy : sh 1 e y = 0) (h : x ∈ N y) :
    e x = 0 := le_antisymm ((bound_one h D.pos).trans_eq sy) (D.pos x)

private lemma Data.noPair (D : Data C e w) (sy : sh 1 e y = 0)
    (h : x ∈ N y) (c : opp y x ∈ C) : x ∉ C := by
  intro cx
  have pos := center_positive cx c (memN.mp (ends h).2)
  rw [← D.eq,D.isZero sy h] at pos
  omega

private def rich (C : Finset (W n)) (e : W n → ℤ) (y : W n) : ℤ :=
  if y ∈ C ∧ 0 < e y then 1 else 0

private def eligible (C : Finset (W n)) (e : W n → ℤ) (x : W n) : Prop :=
  single C e x ∧ sh 1 e x = 2 ∧ 4 ≤ sh 2 e x

private instance (C : Finset (W n)) (e : W n → ℤ) (x : W n) :
    Decidable (eligible C e x) := by unfold eligible; infer_instance

/-- Discard lines meeting a positive neighbour, centres and large first shells. -/
private lemma Data.many (D : Data C e w) (cy : y ∉ C) (ey : e y = 1)
    (sy : 2 ≤ sh 1 e y) :
    2*(n:ℤ) ≤ 2 * sh 1 e y + 2 + (∑ x ∈ N y, q e x) +
      ∑ x ∈ N y, if eligible C e x then (1:ℤ) else 0 := by
  have aux (x : W n) (h : x ∈ N y) :
      1 ≤ e x + e (opp y x) + ind C x + q e x +
        (if eligible C e x then (1:ℤ) else 0) := by
    have a := D.pos x
    have b := D.pos (opp y x)
    have c := D.qpos ey h
    have d := D.atLeast ey h
    by_cases cx : x ∈ C
    · simp only [ind,cx,↓reduceIte]; split <;> omega
    rw [show ind C x = 0 by simp [ind,cx]]
    split
    · omega
    · rename_i bad
      by_cases z : e x = 0
      · have t := D.off (rev h) z
        rw [flip h] at t
        obtain ⟨k,hk⟩ := D.even x
        have m := D.modT ⟨cx,z⟩
        have miss : sh 1 e x = 2 → ¬4 ≤ sh 2 e x := fun sx tx => bad ⟨⟨cx,z⟩,sx,tx⟩
        unfold q at *
        omega
      · omega
  have u := sum_le_sum (s := N y) aux
  simp only [sum_add_distrib,turn y e,shell e,shell (ind C),sum_const,nsmul_eq_mul,
    degree D.hn,mul_one] at u
  have z := D.a1 y
  rw [show ind C y = 0 by simp [ind,cy]] at z
  omega

/-! ## Common summation argument for the two residue classes -/

private def reserve (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x : W n) : ℤ :=
  if x ∈ C then 4*e x else (if w = 4 then 3 else 4) * kept C e x

private def value (w : ℤ) (C : Finset (W n)) (e : W n → ℤ) (x : W n) : ℤ :=
  2 * e x * amount w (ind C) x + reserve w C e x * (2*n - sh 1 (ind C) x) +
    (1 - ind C x) * (2 * amount w e x - 16 - sh 1 (reserve w C e) x)

private lemma Data.limit (D : Data C e w) (x : W n) :
    sh 1 (reserve w C e) x ≤ 4 * sh 1 e x := by
  rw [← shell,← shell,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have := D.pos y
  unfold reserve kept
  split_ifs <;> omega

private lemma large_aux {m d a b s t p w : ℤ} (hd : 2 ≤ d)
    (cases : (w = 4 ∧ 12 ≤ m) ∨ (w = 2 ∧ 14 ≤ m))
    (ad : a = d+1) (bp : 0 ≤ b) (ab : m ≤ a+b)
    (sp : 0 ≤ s) (tp : 0 ≤ t) (odd : d % 2 = 1 → 2*m ≤ s+2*t)
    (pay : p ≤ 4*s) :
    (8*m+24-2*w)*d ≤ 2*d*(3*a+2*b) +
      ((if w = 4 then 3 else 4)*(d-d%2))*(2*m-a) + (2*(w*d+3*s+2*t)-16-p) := by
  have h : 2*m-a ≤ a+2*b := by omega
  rcases cases with ⟨rfl,hm⟩|⟨rfl,hm⟩
  · simp only [↓reduceIte]
    by_cases he : d % 2 = 0
    · rw [he]
      have ha : 12 ≤ a + 2*b := by omega
      have hd' : d = 2 ∨ 4 ≤ d := by omega
      rcases hd' with rfl|hd'
      · linarith
      · linarith only [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr ha),
          mul_le_mul_of_nonneg_left h (by omega : 0 ≤ d),ha,hd',sp,tp,pay]
    · have ho : d % 2 = 1 := by omega
      rw [ho]
      have hd' : 3 ≤ d := by omega
      have ha : 12 ≤ a + 2*b := by omega
      linarith only [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr ha),
        mul_le_mul_of_nonneg_left h (by omega : 0 ≤ d+3),hd',hm,odd ho,pay]
  · simp only [show (2:ℤ) ≠ 4 by decide,↓reduceIte]
    have ha : 14 ≤ a + 2*b := by omega
    by_cases he : d % 2 = 0
    · rw [he]
      linarith only [mul_le_mul_of_nonneg_left ha (by omega : 0 ≤ d),hd,sp,tp,pay]
    · have ho : d % 2 = 1 := by omega
      rw [ho]
      have hd' : 3 ≤ d := by omega
      linarith only [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr ha),
        ha,h,hd',hm,odd ho,pay]

private lemma center_aux {m d b u w : ℤ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (cases : (w = 4 ∧ 12 ≤ m) ∨ (w = 2 ∧ 14 ≤ m))
    (inc : 0 < d → (if w = 4 then 1 else 4) * (2*m-d-2*(d+b)) ≤ u) :
    (8*m+24-2*w)*d ≤ 2*d*(w+3*d+2*b) + 4*d*(2*m-d) + u := by
  by_cases z : d = 0
  · simp [z,hu]
  specialize inc (by omega)
  rcases cases with ⟨rfl,hm⟩|⟨rfl,hm⟩
  · simp only [↓reduceIte] at inc
    by_cases h : 4 ≤ d+2*b
    · linarith only [mul_le_mul_of_nonneg_left h hd,hu]
    · nlinarith [sq_nonneg (d-2)]
  · simp only [show (2:ℤ) ≠ 4 by decide,↓reduceIte] at inc
    by_cases h : 8 ≤ d+2*b
    · linarith only [mul_le_mul_of_nonneg_left h hd,hu]
    · nlinarith [sq_nonneg (d-5)]

private abbrev income (p : W n → W n → ℤ) (y : W n) := ∑ x ∈ N y, p x y

private lemma Data.localBound (D : Data C e w)
    (cases : (w = 4 ∧ (12:ℤ) ≤ n) ∨ (w = 2 ∧ (14:ℤ) ≤ n))
    (p : W n → W n → ℤ) (nn : ∀ x y, y ∈ N x → 0 ≤ p x y)
    (src : ∀ x y, ¬ single C e x → p x y = 0)
    (cent : ∀ x y, x ∈ N y → single C e x → y ∈ C → 0 < e y →
      (if w = 4 then 1 else 4) ≤ p x y)
    (budget : ∀ x, single C e x →
      sh 1 (reserve w C e) x + (∑ y ∈ N x, p x y) ≤ 6*sh 1 e x + 4*sh 2 e x - 16)
    (need : ∀ y, y ∉ C → e y = 1 →
      4*(n:ℤ)+36-4*w-4*sh 1 e y-4*sh 2 e y ≤ income p y) (x : W n) :
    (8*(n:ℤ)+24-2*w)*e x + (∑ y ∈ N x, p x y) ≤ value w C e x + income p x := by
  have ep := D.pos x
  have s := positive 1 _ D.pos x
  have t := positive 2 _ D.pos x
  have b := positive 2 _ (ipos C) x
  have a := D.a1 x
  have cnt := D.count x
  have nonneg : 0 ≤ income p x := sum_nonneg fun y h => nn y x (rev h)
  by_cases hx : single C e x
  · have l := budget x hx
    simp only [value,reserve,kept,ind,hx.1,hx.2,amount,↓reduceIte,
      zero_mul,mul_zero,zero_add,add_zero,sub_zero,Int.zero_emod,one_mul]
    linarith only [l,nonneg]
  rw [sum_eq_zero (fun y _ => src x y hx),add_zero]
  by_cases cx : x ∈ C
  · have ix : ind C x = 1 := by simp [ind,cx]
    rw [ix] at cnt a
    have eq : sh 1 (ind C) x = e x := by omega
    have inc (pos : 0 < e x) :
        (if w = 4 then 1 else 4) * (2*(n:ℤ)-e x-2*(e x+sh 2 (ind C) x)) ≤ income p x := by
      have each (y : W n) (h : y ∈ N x) :
          (if w = 4 then 1 else 4) * (1 - ind C y - e y) ≤ p y x := by
        by_cases u : single C e y
        · simpa [ind,u.1,u.2] using cent y x h u cx pos
        have v := nn y x (rev h)
        have := D.pos y
        have uz : y ∉ C → e y ≠ 0 := fun cy ey => u ⟨cy,ey⟩
        by_cases cy : y ∈ C
        · rw [ind,ite_eq_left cy]; split <;> omega
        · specialize uz cy
          rw [ind,ite_eq_right cy]; split <;> omega
      have g := sum_le_sum (s := N x) each
      rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,degree D.hn,
        shell,shell,eq] at g
      rw [eq,mul_one] at cnt
      unfold income
      split_ifs at g ⊢ <;> omega
    rw [value,reserve,ite_eq_left cx,amount,ix,eq,mul_one,sub_self,zero_mul,add_zero]
    exact center_aux ep b nonneg cases inc
  have ix : ind C x = 0 := by simp [ind,cx]
  rw [ix,mul_zero] at cnt
  rw [ix] at a
  have lim := D.limit x
  rw [value,reserve,ite_eq_right cx,kept,ite_eq_right cx,amount,ix,mul_zero,zero_add,sub_zero,one_mul]
  by_cases one : e x = 1
  · have ask := need x cx one
    rw [amount,one]
    norm_num
    linarith
  have hi : 2 ≤ e x := by have nz : e x ≠ 0 := fun ex => hx ⟨cx,ex⟩; omega
  have odd (ho : e x % 2 = 1) : 2*(n:ℤ) ≤ sh 1 e x + 2*sh 2 e x :=
    second_moment D.hn (rows_all n) e D.pos ⟨(e x+1)/2,by omega⟩ D.even
  rw [amount]
  exact le_add_of_le_of_nonneg (large_aux hi cases (by omega) b (by omega) s t odd lim) nonneg

private lemma makeData (hn : 1 ≤ n) (hw : Rates n w) (hc : IsCovering 1 C) :
    Data C (excess (ind C)) w := by
  obtain ⟨v₁,v₂⟩ := volumes hn
  have cnt (x : W n) := (ex_eqs hn (rows_all n) v₁ v₂ (ind C) x).1
  exact ⟨hn,hw,rfl,ex_nonneg C hc,fun x => ⟨_,(cnt x).trans (two_mul _)⟩,cnt⟩

private lemma Data.total (D : Data C e w) (p : W n → W n → ℤ)
    (h : ∀ x, (8*(n:ℤ)+24-2*w)*e x + (∑ y ∈ N x, p x y) ≤ value w C e x + income p x) :
    4*((3:ℤ)^n - C.card) ≤ (2*(n:ℤ)^2-n+w-6)*((2*n+1:ℤ)*C.card-3^n) := by
  let a := ind C
  let b := reserve w C e
  obtain ⟨v₁,v₂⟩ := volumes D.hn
  have bal : (∑ x, ∑ y ∈ N x, p x y) = ∑ x, income p x := by
    simp only [income,shell,sh]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ksym]
  have weighted : (∑ x, a x * amount w e x) = ∑ x, e x * amount w a x := by
    have same : (∑ x, a x * e x) = ∑ x, e x * a x := sum_congr rfl fun x _ => mul_comm _ _
    unfold amount
    simp only [mul_add,mul_left_comm (a _) w,mul_left_comm (a _) (3:ℤ),
      mul_left_comm (a _) (2:ℤ),mul_left_comm (e _) w,mul_left_comm (e _) (3:ℤ),
      mul_left_comm (e _) (2:ℤ),sum_add_distrib,← mul_sum,adjoint 1 a e,adjoint 2 a e,same]
  have pop : ∑ _x : W n, (1:ℤ) = 3^n := by simp [W,Word3]
  have mass : ∑ x, a x = (C.card:ℤ) := by simp [a,ind]
  have tot : ∑ x, e x = (2*n+1:ℤ)*C.card - 3^n := by
    have eq : e = excess a := D.eq
    simp only [eq,excess,sum_sub_distrib,sum_add_distrib,sum_sh,v₁,mass,pop]
    ring
  have allP : ∑ x, amount w e x = (4*(n:ℤ)^2+2*n+w)*∑ x, e x := by
    simp only [amount,sum_add_distrib,← mul_sum,sum_sh,v₁,v₂]
    ring
  have eq (x : W n) : value w C e x =
      2*(e x * amount w a x) + 2*n*b x - b x * sh 1 a x +
      (2*amount w e x - 16*1 - sh 1 b x) -
      (2*(a x * amount w e x) - 16*a x - a x * sh 1 b x) := by
    unfold value
    change 2 * e x * amount w a x + b x * (2*n-sh 1 a x) +
      (1-a x)*(2*amount w e x-16-sh 1 b x) = _
    ring
  have u := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib,sum_add_distrib,bal,← mul_sum] at u
  have v := le_of_add_le_add_right u
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,weighted,adjoint 1 a b,
    sum_sh,v₁,mass,allP,pop] at v
  rw [← tot]
  linarith only [v]

/-! ## Transfers at a multiple of three -/

private def light (C : Finset (W n)) (e : W n → ℤ) (y : W n) : ℤ :=
  if low 4 C e y then 1 else 0

private def ask (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  if eligible C e x ∧ y ∉ C ∧ e y = 1 ∧ 2 ≤ sh 1 e y then 1 else 0

private noncomputable def across (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  if low 4 C e y then q e (opp x y) else 0

private noncomputable def direct (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  if low 4 C e y ∧ opp x y ∈ C then 1 else 0

private noncomputable def transfer (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  if single C e x then rich C e y + ask C e x y +
    6*(across C e x y + q e x * direct C e x y) else 0

private lemma Data.two (D : Data C e 4) (l : low 4 C e y) :
    ∑ x ∈ N y, q e x = 2 := by
  obtain ⟨_,ey,sy,ay⟩ := l
  have h := D.sumq ey
  rw [amount,ey,sy] at ay
  omega

private lemma Data.splitQ (D : Data C e 4) (l : low 4 C e y) (h : y ∈ N x) :
    q e x + q e (opp x y) ≤ 2 := by
  have le : ∑ z ∈ ({x,opp x y} : Finset (W n)), q e z ≤ ∑ z ∈ N y, q e z :=
    sum_le_sum_of_subset_of_nonneg (by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact rev h
      · exact (ends h).2)
      (fun _ hz _ => D.qpos l.2.1 hz)
  rwa [sum_pair (diff (ends h).1),D.two l] at le

private lemma Data.nonneg12 (D : Data C e 4) (h : y ∈ N x) :
    0 ≤ transfer C e x y := by
  have a : 0 ≤ rich C e y := by unfold rich; split <;> decide
  have b : 0 ≤ ask C e x y := by unfold ask; split <;> decide
  rw [transfer]
  split
  · by_cases l : low 4 C e y
    · have := D.qpos l.2.1 (rev h)
      have := D.qpos l.2.1 (ends h).2
      rw [across,ite_eq_left l,direct]
      split <;> simp only [mul_one,mul_zero] <;> omega
    · simpa [across,direct,l] using add_nonneg a b
  · exact le_rfl

private lemma Data.low12 (D : Data C e 4) (l : low 4 C e y) :
    12 ≤ income (transfer C e) y := by
  let f (x : W n) : ℤ := if opp y x ∈ C then q e x else 0
  let g (x : W n) : ℤ := if opp y x ∈ C then 0 else q e x
  have each (x : W n) (h : x ∈ N y) :
      6 * (g (opp y x) + f x) ≤ transfer C e x y := by
    have z := D.isZero l.2.2.1 h
    have eq := flip h
    have no := D.noPair l.2.2.1 h
    have a : 0 ≤ rich C e y + ask C e x y := by unfold rich ask; split_ifs <;> decide
    by_cases cx : x ∈ C
    · have nc : opp y x ∉ C := fun c => no c cx
      simp [g,f,twice h,transfer,single,cx,nc]
    · have sx : single C e x := ⟨cx,z⟩
      simp only [g,f,twice h,cx,↓reduceIte,transfer,sx,across,l,direct,true_and,eq]
      split <;> simp only [mul_one,mul_zero] <;> omega
  have le := sum_le_sum (s := N y) each
  have eq (x : W n) (_ : x ∈ N y) : g x + f x = q e x := by unfold g f; split <;> simp
  rw [← mul_sum,sum_add_distrib,turn,← sum_add_distrib,sum_congr rfl eq,D.two l] at le
  exact le

private lemma Data.need12 (D : Data C e 4) (hn : 12 ≤ n) (cy : y ∉ C)
    (ey : e y = 1) :
    4*(n:ℤ)+36-4*4-4*sh 1 e y-4*sh 2 e y ≤ income (transfer C e) y := by
  obtain ⟨k,hk⟩ := D.congr cy
  obtain ⟨s,hs⟩ := D.even y
  obtain ⟨m,⟨_,hm⟩|⟨bad,_⟩⟩ := D.rate
  · have sq := D.sumq ey
    have r : 0 ≤ ∑ x ∈ N y, q e x := sum_nonneg fun _ h => D.qpos ey h
    have sy := positive 1 _ D.pos y
    have pos : 0 ≤ income (transfer C e) y := sum_nonneg fun _ h => D.nonneg12 (rev h)
    by_cases z : sh 1 e y = 0
    · by_cases a : amount 4 e y = 2*n+2*4
      · have := D.low12 ⟨cy,ey,z,a⟩
        rw [amount,ey] at a
        omega
      · unfold amount at a hk
        omega
    have big : 2 ≤ sh 1 e y := by omega
    have many := D.many cy ey big
    have le : (∑ x ∈ N y, if eligible C e x then (1:ℤ) else 0) ≤ income (transfer C e) y := by
      refine sum_le_sum fun x h => ?_
      split
      · rename_i ok
        have nl : ¬ low 4 C e y := fun l => z l.2.2.1
        simp [transfer,ok.1,ask,ok,cy,ey,big,direct,across,nl,rich]
      · exact D.nonneg12 (rev h)
    rw [amount,ey] at hk
    omega
  · omega

/-- The arithmetic at a uniquely covered noncentre. Here l counts light
neighbours, r counts positive opposite requests, u is their total in q units
and d is the direct request. A second-shell word is counted at most twice. -/
private lemma balance12 {s t h j l r u d b k : ℤ}
    (sp : 0 ≤ s) (ev : s % 2 = 0) (tp : 0 ≤ t) (mt : t % 3 = 1)
    (hp : 0 ≤ h) (jp : 0 ≤ j) (lp : 0 ≤ l) (rp : 0 ≤ r)
    (dp : 0 ≤ d) (kp : 0 ≤ k) (lim : k + l + j ≤ s) (richLe : h ≤ k)
    (cap : b ≤ 4*k) (plain : h = 0 → b = 3*k ∧ k % 2 = 0)
    (tiny : t = 1 → h = 0 ∧ k+2 ≤ s)
    (job : 0 < j → s = 2 ∧ 4 ≤ t)
    (one : h ≤ 1) (dir : 0 < d → h = 0 ∧ 2*d = s-2)
    (parts : r ≤ u ∧ u ≤ 2*r ∧ r ≤ l ∧ u+d ≤ 2*l)
    (pair : 2*u+r ≤ 2*t) (small : t ≤ 4 → u ≤ r) :
    b + (h + j + 6*(u+d)) ≤ 6*s+4*t-16 := by
  by_cases ht : t = 1
  · obtain ⟨hz,_⟩ := tiny ht
    specialize plain hz
    omega
  by_cases hz : h = 0
  · specialize plain hz
    by_cases sj : s = 2
    · omega
    have jz : j = 0 := by omega
    by_cases dd : 0 < d
    · specialize dir dd
      by_cases four : t = 4
      · omega
      · omega
    · omega
  · by_cases four : t = 4
    · omega
    · omega

private lemma richPos (C : Finset (W n)) (e : W n → ℤ) (x : W n) : 0 ≤ rich C e x := by
  unfold rich
  split <;> decide

private lemma Data.crowd (D : Data C e w) (hx : single C e x) (ht : sh 2 e x = 1) :
    (∑ y ∈ N x, rich C e y) = 0 ∧ sh 1 (kept C e) x + 2 ≤ sh 1 e x := by
  refine ⟨sum_eq_zero fun y h => ?_,exceptional D.hn (rows_all n) hx.1 e D.eq
    D.pos hx.2 ht D.even⟩
  rw [rich,ite_eq_right]
  rintro ⟨cy,py⟩
  exact crowded (rows_all n) (D.eq ▸ D.pos) hx.1 cy (memN.mp h) (D.eq ▸ hx.2)
    (D.eq ▸ py) (D.eq ▸ ht)

private lemma Data.plain (D : Data C e 4) (h : (∑ y ∈ N x, rich C e y) = 0) :
    sh 1 (reserve 4 C e) x = 3 * sh 1 (kept C e) x ∧ sh 1 (kept C e) x % 2 = 0 := by
  have zero (y : W n) (hy : y ∈ N x) (c : y ∈ C) : e y = 0 := by
    have u := single_le_sum (f := rich C e) (fun z _ => richPos C e z) hy
    rw [h,rich] at u
    have := D.pos y
    simp only [c,true_and] at u
    split at u <;> omega
  rw [← shell,← shell,mul_sum]
  constructor
  · exact sum_congr rfl fun y hy => by
      by_cases cy : y ∈ C
      · simp [reserve,kept,cy,zero y hy cy]
      · simp [reserve,cy,kept]
  · apply Int.emod_eq_zero_of_dvd
    refine dvd_sum fun y hy => ?_
    by_cases cy : y ∈ C
    · simp [kept,cy,zero y hy cy]
    · rw [kept,ite_eq_right cy]
      omega

private noncomputable def active (C : Finset (W n)) (e : W n → ℤ) (x y : W n) : ℤ :=
  if 0 < across C e x y then 1 else 0

private lemma Data.pieces (D : Data C e 4) (hx : single C e x) (h : y ∈ N x) :
    0 ≤ active C e x y ∧ active C e x y ≤ across C e x y ∧
    across C e x y ≤ 2*active C e x y ∧ active C e x y ≤ light C e y ∧
    across C e x y + q e x * direct C e x y ≤ 2*light C e y ∧
    2*across C e x y + active C e x y ≤ sh 1 e (opp x y) - e y ∧
    (sh 2 e x ≤ 4 → across C e x y ≤ active C e x y) := by
  have a := bound_one (rev (ends h).2) D.pos
  by_cases l : low 4 C e y
  · have b := D.splitQ l h
    have c := D.qpos l.2.1 (rev h)
    have d := D.qpos l.2.1 (ends h).2
    have t := D.off (ends h).1 hx.2
    rw [twice h] at t
    have one := l.2.1
    simp only [active,across,light,direct,l,↓reduceIte,true_and]
    unfold q at *
    split_ifs <;> simp only [mul_one,mul_zero] <;> omega
  · simp [active,across,light,direct,l,a]

private lemma Data.budget12 (D : Data C e 4) (hx : single C e x) :
    sh 1 (reserve 4 C e) x + (∑ y ∈ N x, transfer C e x y) ≤
      6*sh 1 e x + 4*sh 2 e x - 16 := by
  have step (y : W n) (h : y ∈ N x) := D.pieces hx h
  have k (y : W n) (_h : y ∈ N x) :
      0 ≤ kept C e y ∧ rich C e y ≤ kept C e y ∧
      kept C e y + light C e y + ask C e x y ≤ e y ∧
      reserve 4 C e y ≤ 4 * kept C e y := by
    have := D.pos y
    by_cases cy : y ∈ C
    · simp [kept,reserve,rich,light,low,ask,cy]
      split <;> omega
    simp only [kept,reserve,rich,light,low,ask,cy,↓reduceIte,not_false_eq_true,
      true_and,false_and]
    split_ifs <;> omega
  have a := sum_le_sum (s := N x) fun y hy => (k y hy).2.2.1
  have b := sum_le_sum (s := N x) fun y hy => (k y hy).2.2.2
  have c := sum_le_sum (s := N x) fun y hy => (k y hy).2.1
  have u := sum_le_sum (s := N x) fun y hy => (step y hy).2.2.2.2.1
  have db (y : W n) (h : y ∈ N x) :
      rich C e (opp x y) + direct C e x y ≤ ind C (opp x y) := by
    by_cases l : low 4 C e y
    · have z := D.isZero l.2.2.1 (ends h).2
      simp [rich,z,direct,l,ind]
    by_cases c : opp x y ∈ C <;> simp [rich,direct,l,ind,c]
    split <;> decide
  have v := sum_le_sum (s := N x) db
  rw [sum_add_distrib,turn,turn,shell (ind C),single_center D.eq hx] at v
  have pd : 0 ≤ ∑ y ∈ N x, direct C e x y := sum_nonneg fun _ _ => by
    unfold direct; split <;> decide
  have pr : 0 ≤ ∑ y ∈ N x, rich C e y := sum_nonneg fun _ _ => richPos _ _ _
  have dp : 0 ≤ q e x * ∑ y ∈ N x, direct C e x y := by
    rw [mul_sum]
    apply sum_nonneg
    intro y hy
    rw [direct]
    split
    · rename_i t
      rw [mul_one]
      exact D.qpos t.1.2.1 (rev hy)
    · simp
  have er : ∃ y, y ∈ N x := by
    have := degree D.hn x
    have := D.hn
    exact card_pos.mp (by omega)
  obtain ⟨y,hy⟩ := er
  have cnt := (line_le (fun z => 2*across C e x z + active C e x z) hy hx.2 D.pos
    (fun z hz => (step z hz).2.2.2.2.2.1)).2
  simp only [transfer,hx,↓reduceIte,sum_add_distrib,← mul_sum,shell (kept C e),
    shell (reserve 4 C e),shell e] at a b c u cnt ⊢
  obtain ⟨m,hm⟩ := D.even x
  refine balance12 (k := sh 1 (kept C e) x) (l := ∑ y ∈ N x, light C e y)
    (r := ∑ y ∈ N x, active C e x y) (positive 1 _ D.pos x) (by omega)
    (positive 2 _ D.pos x) (D.modT hx) pr
    (sum_nonneg fun _ _ => by unfold ask; split <;> decide)
    (sum_nonneg fun _ _ => by unfold light; split <;> decide)
    (sum_nonneg fun z hz => (step z hz).1) dp ?_ a c b (fun h => D.plain h)
    (fun h => D.crowd hx h) ?_ (by omega) ?_ ⟨?_,?_,?_,u⟩ cnt ?_
  · rw [← shell]
    exact sum_nonneg fun z hz => (k z hz).1
  · intro j
    by_cases ok : eligible C e x
    · exact ok.2
    · simp [ask,ok] at j
  · intro d
    have p : (∑ y ∈ N x, direct C e x y) = 1 := by
      by_contra ne
      rw [show (∑ y ∈ N x, direct C e x y) = 0 by omega,mul_zero] at d
      omega
    rw [p,mul_one]
    unfold q
    omega
  · exact sum_le_sum fun z hz => (step z hz).2.1
  · rw [mul_sum]
    exact sum_le_sum fun z hz => (step z hz).2.2.1
  · exact sum_le_sum fun z hz => (step z hz).2.2.2.1
  · exact fun t => sum_le_sum fun z hz => (step z hz).2.2.2.2.2.2 t

/-- A lower bound for every multiple of three starting at twelve. -/
public theorem line_credit {n : ℕ} (hn : 12 ≤ n) (hm : 3 ∣ n)
    (C : Finset (Fin n → Fin 3)) (hc : IsCovering 1 C) :
    (2*(n:ℤ)^2-n+2)*3^n ≤ (4*(n:ℤ)^3-5*n+2)*C.card := by
  obtain ⟨k,hk⟩ := hm
  have hw : Rates n 4 := ⟨k,.inl ⟨rfl,by exact_mod_cast hk⟩⟩
  have D := makeData (by omega) hw hc
  have h := D.total (transfer C (excess (ind C))) (D.localBound (.inl ⟨rfl,by omega⟩)
    _ (fun _ _ h => D.nonneg12 h) (fun _ _ h => by simp [transfer,h])
    (by
      intro x y _ hx cy py
      simp [transfer,hx,rich,cy,py,ask,across,direct,low])
    (fun _ h => D.budget12 h) (fun _ cy ey => D.need12 hn cy ey))
  linarith only [h]

/-- Every ternary radius-one covering of length twelve has at least 21556 words. -/
public theorem lower_12_1 : LowerBound 3 12 1 21556 := by
  intro C hc
  have h := line_credit (n := 12) (by decide) (by decide) C hc
  norm_num at h
  omega

end LeapsInBounds.Proofs.TernaryCoveringLineCredit12
