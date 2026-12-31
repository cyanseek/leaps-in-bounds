module

public import LeapsInBounds.Statements.CoveringCode
import all LeapsInBounds.Proofs.TernaryCoveringExcess
import all LeapsInBounds.Proofs.TernaryCoveringThirteenTwo
import Mathlib.Tactic

/-!
# A signed incidence bound for ternary coverings of length thirteen

We refine the length-thirteen argument of TernaryCoveringThirteenTwo.
The 26 neighbours of an isolated centre form thirteen pairs. Every edge
between distinct pairs represents a second-shell word. If its endpoints
have labels a and b, its residue is (2 - a - b) modulo four.

An edge with zero mark and multiple coverage is exempt. At such a word
the residues from its two covering centres are linked by a congruence.
This allows a signed charge on exempt edges. We bound the resulting sum
at each isolated centre using four integer price vectors. A vertex with
label f supports at most 12 exempt edges and at most 3f of them.

Globally the charge is bounded by 105 times the first-neighbour slack.
The local lower bound of 288 per centre then rules out 5063 centres.
-/

namespace LeapsInBounds.Proofs.TernaryCoveringThirteenPairs
open Finset TernaryCoveringShellCG CoveringCode TernaryCoveringExcess
open TernaryCoveringThirteenTwo

/-! ## Counting the four vertex labels -/

/- Four elementary quadratic inequalities on the label counts. -/
private def bulk (a b c d : ℤ) := 40*(a*a+c*c) + 40*(a+c)*(b+d)
private def qa (a b c d : ℤ) :=
  bulk a b c d + 8*(a*d+b*c) - 616*a - 12*b - 436*c - 36*d
private def qb (a b c d : ℤ) :=
  bulk a b c d + 80*(a+b)*d - 608*a + 12*b - 428*c - 914*d
private def qc (a b c d : ℤ) :=
  bulk a b c d + 80*b*(c+d) - 608*a - 1094*b - 428*c + 36*d
private def qd (a b c d : ℤ) :=
  -4*a*a + 26*c*c + 40*a*b - 4*a*d + 120*b*c + 80*b*d + 26*c*d +
    8*a - 1108*b - 232*c + 36*d + (if 14 ≤ a then 44 * max 2 (a-13) * (a-2) else 0)

private lemma small_even (a b c d : ℤ) (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (pd : 0 ≤ d) (cnt : a+b+c+d = 26) (mod4 : (b+2*c+3*d)%4 = 0) (few : a+c ≤ 4) :
    1152 ≤ qb a b c d ∨ 1152 ≤ qc a b c d := by
  unfold qb qc bulk
  by_cases zero : a+c = 0
  · have ea : a = 0 := by omega
    have ec : c = 0 := by omega
    subst a c
    by_cases big : 12 ≤ b
    · left
      have h := mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ 13-d by omega)
      nlinarith only [h,cnt,big]
    · right
      have h := mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ 11-b by omega)
      nlinarith only [h,cnt,big]
  have base : 1152 ≤ 40*(a*a+c*c) + 40*(a+c)*(b+d) - 608*a - 428*c + 12*(b+d) := by
    have eq := congrArg (fun z : ℤ => (a+c)*z) cnt
    rcases (show a+c = 2 ∨ a+c = 4 by omega) with e | e
    · have p := congrArg (fun z : ℤ => c*z) e
      nlinarith only [cnt,eq,e,p,sq_nonneg c,pc]
    · have p := congrArg (fun z : ℤ => c*z) e
      nlinarith only [cnt,eq,e,p,sq_nonneg (8*c-7)]
  by_cases big : 12 ≤ a+b
  · exact .inl (by linarith only [base,mul_nonneg (show 0 ≤ 80*(a+b)-926 by omega) pd])
  · exact .inr (by linarith only [base,pd,pb,mul_nonneg pb (show 0 ≤ 80*(c+d)-1130 by omega)])

private lemma mid_even (a b c d : ℤ) (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (pd : 0 ≤ d) (cnt : a+b+c+d = 26) (lo : 6 ≤ a+c) (hi : a+c ≤ 22) :
    1152 ≤ qa a b c d := by
  unfold qa bulk
  have eq := congrArg (fun z : ℤ => (a+c)*z) cnt
  linarith only [cnt,eq,hi,pb,mul_nonneg pa pd,mul_nonneg pb pc,
    sq_nonneg (4*(a-c)-9),mul_nonneg (show 0 ≤ a+c-6 by omega) (show 0 ≤ 22-(a+c) by omega)]

private lemma large_end (a b c d : ℤ) (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (pd : 0 ≤ d) (cnt : a+b+c+d = 26) (extreme : a ≤ 9 ∨ 19 ≤ a)
    (many : a+c = 24 ∨ a+c = 26) : 1152 ≤ qa a b c d := by
  unfold qa bulk
  have aux := mul_nonneg pa pd
  have aux' := mul_nonneg pb pc
  rcases many with e|e
  · have eq := congrArg (fun z : ℤ => (a+c)*z) cnt
    rcases extreme with u|u <;>
      nlinarith only [cnt,eq,e,pb,aux,aux',u,sq_nonneg (a-9),sq_nonneg (a-19)]
  · have eq := congrArg (fun z : ℤ => (a+c)*z) cnt
    rcases extreme with u|u <;>
      nlinarith only [cnt,eq,e,pb,aux,aux',u,sq_nonneg (a-9),sq_nonneg (a-19)]

set_option maxHeartbeats 1200000 in
private lemma large_even (a b c d : ℤ) (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (pd : 0 ≤ d) (cnt : a+b+c+d = 26) (mod4 : (b+2*c+3*d)%4 = 0) (many : 24 ≤ a+c) :
    1152 ≤ qa a b c d ∨ 1152 ≤ qb a b c d ∨ 1152 ≤ qc a b c d ∨ 1152 ≤ qd a b c d := by
  have alt : a+c = 24 ∨ a+c = 26 := by omega
  by_cases extreme : a ≤ 9 ∨ 19 ≤ a
  · exact .inl (large_end a b c d pa pb pc pd cnt extreme alt)
  have lo : 10 ≤ a := by omega
  have hi : a ≤ 18 := by omega
  have hd : d ≤ 2 := by omega
  rcases alt with e|e
  · have ec : c = 24-a := by omega
    have eb : b = 2-d := by omega
    subst c b
    interval_cases a <;> interval_cases d <;>
      first | omega | decide
  · have ec : c = 26-a := by omega
    have eb : b = 0 := by omega
    have ed : d = 0 := by omega
    subst c b d
    interval_cases a <;> first | omega | decide

/-! ## Four price vectors and their quadratic forms -/

private abbrev R4 := Fin 4
private abbrev Pt := I × Bool
private def tag (f : ℤ) : R4 := ⟨(f%4).toNat,by omega⟩
private def cnt (f : Pt → ℤ) (i : R4) : ℤ :=
  ∑ u, if tag (f u) = i then 1 else 0

private def residue (a b : ℤ) : ℤ := (2-a-b)%4
private def signed (r : ℤ) : ℤ := if r = 0 then 1 else if r = 2 then -1 else 0
private def price (k i : R4) : ℤ :=
  ![![22,2,22,2],![22,-2,22,46],![22,46,22,-2],![0,46,15,-2]] k i
private def sibling (k i : R4) : ℤ :=
  ![![24,0,24,0],![20,0,20,40],![20,40,20,0],![-2,47,13,0]] k i
private def reserve (k i : R4) : ℤ :=
  max (3*(i.val:ℤ)*price k i) (12*price k i - 45*i.val)
private def entry (k i j : R4) : ℤ :=
  let r := residue i.val j.val
  min (20*r) (4*signed r + price k i + price k j)
private def diagonal (k i : R4) : ℤ := entry k i i + 2*sibling k i + 2*reserve k i
private def form (k : R4) (n : R4 → ℤ) : ℤ :=
  (∑ i, n i * (∑ j, n j * entry k i j)) - ∑ i, n i * diagonal k i

private lemma siblingBound : ∀ k i j, entry k i j ≤ sibling k i + sibling k j := by
  decide +kernel

private lemma rowBound (k : R4) {f e : ℤ} (pf : 0 ≤ f)
    (few : e ≤ 12) (val : e ≤ 3*f) :
    price k (tag f)*e - 15*(3*f-e) ≤ reserve k (tag f) := by
  have i : ((tag f).val:ℤ) = f%4 := by unfold tag; simp only; omega
  have d : -2 ≤ price k (tag f) :=
    (by decide : ∀ a b : R4, -2 ≤ price a b) k (tag f)
  unfold reserve
  rcases (show f = ((tag f).val:ℤ) ∨ ((tag f).val:ℤ) + 4 ≤ f by omega) with u|u
  · apply le_max_of_le_left
    have p := mul_nonneg (show 0 ≤ price k (tag f) + 15 by omega) (show 0 ≤ 3*f-e by omega)
    have eq := congrArg (fun z : ℤ => z*price k (tag f)) u
    linarith only [p,eq]
  · apply le_max_of_le_right
    have p := mul_nonneg (show 0 ≤ price k (tag f) + 15 by omega) (show 0 ≤ 12-e by omega)
    linarith only [p,u]

private lemma tag_residue (x y : ℤ) :
    residue (tag x).val (tag y).val = residue x y := by
  unfold tag residue
  simp only
  omega

private lemma hist (f : Pt → ℤ) (g : R4 → ℤ) :
    ∑ i, cnt f i * g i = ∑ u, g (tag (f u)) := by
  simp only [cnt,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private lemma hist_nonneg (f : Pt → ℤ) (i : R4) : 0 ≤ cnt f i :=
  sum_nonneg fun _ _ => by split <;> omega

private lemma hist_sum (f : Pt → ℤ) :
    cnt f 0 + cnt f 1 + cnt f 2 + cnt f 3 = 26 := by
  have h := hist f (fun _ => 1)
  simpa [Fin.sum_univ_four,Pt,I] using h

private lemma hist_mod (f : Pt → ℤ) (hd : (∑ u, f u)%4 = 0) :
    (cnt f 1 + 2*cnt f 2 + 3*cnt f 3)%4 = 0 := by
  have eq (u : Pt) : f u = ((tag (f u)).val:ℤ) + 4*(f u/4) := by
    unfold tag
    simp only
    omega
  have s : ∑ u, f u = ∑ u, (((tag (f u)).val:ℤ) + 4*(f u/4)) :=
    sum_congr rfl fun u _ => eq u
  rw [sum_add_distrib,← mul_sum,← hist f (fun i => i.val),Fin.sum_univ_four] at s
  norm_num at s
  omega

private def extras (a : ℤ) : ℤ := if 14 ≤ a then 44 * max 2 (a-13) * (a-2) else 0

private lemma q0_eval (n : R4 → ℤ) :
    form 0 n = qa (n 0) (n 1) (n 2) (n 3) := by
  simp only [form,Fin.sum_univ_four]
  change n 0 * (n 0*40 + n 1*20 + n 2*0 + n 3*24) +
    n 1 * (n 0*20 + n 1*0 + n 2*24 + n 3*0) +
    n 2 * (n 0*0 + n 1*24 + n 2*40 + n 3*20) +
    n 3 * (n 0*24 + n 1*0 + n 2*20 + n 3*0) -
    (n 0*616 + n 1*12 + n 2*436 + n 3*36) = _
  unfold qa bulk
  ring

private lemma q1_eval (n : R4 → ℤ) :
    form 1 n = qb (n 0) (n 1) (n 2) (n 3) := by
  simp only [form,Fin.sum_univ_four]
  change n 0 * (n 0*40 + n 1*20 + n 2*0 + n 3*60) +
    n 1 * (n 0*20 + n 1*0 + n 2*20 + n 3*40) +
    n 2 * (n 0*0 + n 1*20 + n 2*40 + n 3*20) +
    n 3 * (n 0*60 + n 1*40 + n 2*20 + n 3*0) -
    (n 0*608 + n 1*(-12) + n 2*428 + n 3*914) = _
  unfold qb bulk
  ring

private lemma q2_eval (n : R4 → ℤ) :
    form 2 n = qc (n 0) (n 1) (n 2) (n 3) := by
  simp only [form,Fin.sum_univ_four]
  change n 0 * (n 0*40 + n 1*20 + n 2*0 + n 3*20) +
    n 1 * (n 0*20 + n 1*0 + n 2*60 + n 3*40) +
    n 2 * (n 0*0 + n 1*60 + n 2*40 + n 3*20) +
    n 3 * (n 0*20 + n 1*40 + n 2*20 + n 3*0) -
    (n 0*608 + n 1*1094 + n 2*428 + n 3*(-36)) = _
  unfold qc bulk
  ring

private lemma q3_eval (n : R4 → ℤ) :
    form 3 n + extras (n 0) = qd (n 0) (n 1) (n 2) (n 3) := by
  simp only [form,Fin.sum_univ_four]
  change n 0 * (n 0*(-4) + n 1*20 + n 2*0 + n 3*(-2)) +
    n 1 * (n 0*20 + n 1*0 + n 2*60 + n 3*40) +
    n 2 * (n 0*0 + n 1*60 + n 2*26 + n 3*13) +
    n 3 * (n 0*(-2) + n 1*40 + n 2*13 + n 3*0) -
    (n 0*(-8) + n 1*1108 + n 2*232 + n 3*(-36)) + extras (n 0) = _
  unfold qd extras
  ring

private lemma forms (f : Pt → ℤ) (hd : (∑ u, f u)%4 = 0) :
    ∃ k : R4, 1152 ≤ form k (cnt f) + (if k = 3 then extras (cnt f 0) else 0) := by
  have pa := hist_nonneg f 0
  have pb := hist_nonneg f 1
  have pc := hist_nonneg f 2
  have pd := hist_nonneg f 3
  have h := hist_sum f
  have div := hist_mod f hd
  have choices : 1152 ≤ qa (cnt f 0) (cnt f 1) (cnt f 2) (cnt f 3) ∨
      1152 ≤ qb (cnt f 0) (cnt f 1) (cnt f 2) (cnt f 3) ∨
      1152 ≤ qc (cnt f 0) (cnt f 1) (cnt f 2) (cnt f 3) ∨
      1152 ≤ qd (cnt f 0) (cnt f 1) (cnt f 2) (cnt f 3) := by
    by_cases few : cnt f 0 + cnt f 2 ≤ 4
    · rcases small_even _ _ _ _ pa pb pc pd h div few with x|x
      · exact .inr (.inl x)
      · exact .inr (.inr (.inl x))
    by_cases many : 24 ≤ cnt f 0 + cnt f 2
    · exact large_even _ _ _ _ pa pb pc pd h div many
    exact .inl (mid_even _ _ _ _ pa pb pc pd h (by omega) (by omega))
  rcases choices with x|x|x|x
  · exact ⟨0,by simpa [q0_eval] using x⟩
  · exact ⟨1,by simpa [q1_eval] using x⟩
  · exact ⟨2,by simpa [q2_eval] using x⟩
  · exact ⟨3,by rw [ite_eq_left rfl,q3_eval]; exact x⟩

/-! ## The extra contribution from blocks with two zero labels -/

private def plus (f : Pt → ℤ) (e : Pt → Pt → ℤ) (u v : Pt) : ℤ :=
  if u.1 ≠ v.1 ∧ tag (f u) = 0 ∧ tag (f v) = 0 ∧ e u v = 0 then 44 else 0

private def both (f : Pt → ℤ) (i : I) : ℤ :=
  if tag (f (i,true)) = 0 ∧ tag (f (i,false)) = 0 then 1 else 0

private lemma zeros (f : Pt → ℤ) : cnt f 0 - 13 ≤ ∑ i, both f i := by
  have bound (i : I) : (∑ s : Bool, if tag (f (i,s)) = 0 then (1:ℤ) else 0) ≤
      both f i + 1 := by
    rw [Fintype.sum_bool]
    by_cases a : tag (f (i,true)) = 0 <;> by_cases b : tag (f (i,false)) = 0 <;>
      norm_num [both,a,b]
  have r := sum_le_sum (s:=univ) fun i _ => bound i
  rw [sum_add_distrib] at r
  rw [cnt,Fintype.sum_prod_type]
  simpa [I,sub_le_iff_le_add] using r

private lemma plus_pos (f : Pt → ℤ) (e : Pt → Pt → ℤ) (u v : Pt) :
    0 ≤ plus f e u v := by unfold plus; split <;> omega

private lemma plus_row (f : Pt → ℤ) (e : Pt → Pt → ℤ)
    (matching : ∀ (i : I) (v : Pt), i ≠ v.1 → e (i,true) v = 0 ∨ e (i,false) v = 0)
    {i : I} (h : both f i = 1) :
    44 * (cnt f 0 - 2) ≤ ∑ s : Bool, ∑ v, plus f e (i,s) v := by
  have bothz : tag (f (i,true)) = 0 ∧ tag (f (i,false)) = 0 := by
    unfold both at h
    split at h <;> omega
  have per (v : Pt) :
      44 * ((if tag (f v) = 0 then (1:ℤ) else 0) - (if i = v.1 then 1 else 0)) ≤
        ∑ s : Bool, plus f e (i,s) v := by
    rw [Fintype.sum_bool]
    by_cases d : i = v.1
    · have := plus_pos f e (i,true) v
      have := plus_pos f e (i,false) v
      split_ifs <;> omega
    · have := matching i v d
      simp only [plus,ne_eq,bothz.1,bothz.2,d,not_false_eq_true,true_and]
      split_ifs <;> grind
  have n : (∑ v : Pt, if i = v.1 then (1:ℤ) else 0) = 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    decide
  have z := sum_le_sum (s:=univ) fun v _ => per v
  rw [← mul_sum,sum_sub_distrib,n,sum_comm] at z
  exact z

private lemma extras_bound (f : Pt → ℤ) (e : Pt → Pt → ℤ)
    (sym : ∀ u v, e u v = e v u)
    (matching : ∀ (i : I) (v : Pt), i ≠ v.1 → e (i,true) v = 0 ∨ e (i,false) v = 0) :
    extras (cnt f 0) ≤ ∑ u, ∑ v, plus f e u v := by
  have pos (u : Pt) : 0 ≤ ∑ v, plus f e u v :=
    sum_nonneg fun v _ => plus_pos f e u v
  unfold extras
  split
  · rename_i big
    have num := zeros f
    have each (i : I) :
        44 * both f i * (cnt f 0 - 2) ≤ ∑ s : Bool, ∑ v, plus f e (i,s) v := by
      by_cases h : both f i = 1
      · rw [h,mul_one]
        exact plus_row f e matching h
      · have zero : both f i = 0 := by unfold both at h ⊢; split <;> grind
        rw [zero,mul_zero,zero_mul]
        exact sum_nonneg fun _ _ => pos _
    have summed := sum_le_sum (s:=univ) fun i _ => each i
    rw [← sum_mul,← mul_sum] at summed
    have one : ∃ i, both f i = 1 := by
      by_contra! no
      have zero : (∑ i, both f i) = 0 := by
        apply sum_eq_zero
        intro i _
        have h := no i
        unfold both at h ⊢
        split <;> grind
      omega
    obtain ⟨i,hi⟩ := one
    let a (u v : Pt) := if i = u.1 then plus f e u v else 0
    have row : 44 * (cnt f 0 - 2) ≤ ∑ u, ∑ v, a u v := by
      have eq : ∑ u, ∑ v, a u v = ∑ s : Bool, ∑ v, plus f e (i,s) v := by
        rw [Fintype.sum_prod_type]
        simp [a]
      rw [eq]
      exact plus_row f e matching hi
    have split (u v : Pt) : a u v + a v u ≤ plus f e u v := by
      have rev : plus f e v u = plus f e u v := by
        unfold plus
        rw [sym v u]
        split_ifs <;> grind
      have := plus_pos f e u v
      unfold a
      rw [rev]
      by_cases both : i = u.1 ∧ i = v.1
      · have eq : u.1 = v.1 := both.1.symm.trans both.2
        simp [plus,eq]
      · split_ifs <;> grind
    have twice := sum_le_sum (s:=univ) (fun u _ =>
      sum_le_sum (s:=univ) (fun v _ => split u v))
    simp only [sum_add_distrib] at twice
    have symm : ∑ u, ∑ v, a v u = ∑ u, ∑ v, a u v := sum_comm
    rw [symm] at twice
    rcases max_choice (2:ℤ) (cnt f 0 - 13) with h|h
    · rw [h]
      linarith only [twice,row]
    · rw [h,Fintype.sum_prod_type]
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left num (by decide)) (by omega)) summed
  · exact sum_nonneg fun _ _ => pos _

/-! ## A bound on the sum over ordered edges -/

/-- A block gives at most one exempt neighbour of a fixed vertex. -/
private lemma match_degree (e : Pt → Pt → ℤ)
    (sym : ∀ u v, e u v = e v u) (diag : ∀ u v : Pt, u.1 = v.1 → e u v = 0)
    (val : ∀ u v, e u v = 0 ∨ e u v = 1)
    (matching : ∀ (i : I) (v : Pt), i ≠ v.1 → e (i,true) v = 0 ∨ e (i,false) v = 0)
    (u : Pt) : ∑ v, e u v ≤ 12 := by
  have per (i : I) : (∑ s : Bool, e u (i,s)) ≤ 1 - (if i = u.1 then (1:ℤ) else 0) := by
    rw [Fintype.sum_bool,sym u _,sym u _]
    by_cases eq : i = u.1
    · rw [diag _ _ eq,diag _ _ eq,ite_eq_left eq]
      decide
    · have := matching i u eq
      have := val (i,true) u
      have := val (i,false) u
      rw [ite_eq_right eq]
      omega
  have r := sum_le_sum (s:=univ) fun i _ => per i
  rw [sum_sub_distrib,sum_ite_eq'] at r
  rw [Fintype.sum_prod_type]
  simpa [I] using r

private def node (k : R4) (f : Pt → ℤ) (u v : Pt) :=
  entry k (tag (f u)) (tag (f v))
private def sib (k : R4) (f : Pt → ℤ) (u v : Pt) :=
  if u.1 = v.1 then node k f u v else 0

private lemma sibling_sum (k : R4) (f : Pt → ℤ) :
    ∑ u, ∑ v, sib k f u v ≤
      ∑ u, (entry k (tag (f u)) (tag (f u)) + 2*sibling k (tag (f u))) := by
  have val (u : Pt) : ∑ v, sib k f u v = node k f u (u.1,true) + node k f u (u.1,false) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,sib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  simp only [Fintype.sum_bool,val,node]
  have a := siblingBound k (tag (f (i,true))) (tag (f (i,false)))
  have b := siblingBound k (tag (f (i,false))) (tag (f (i,true)))
  omega

private lemma quadratic (k : R4) (f : Pt → ℤ) :
    form k (cnt f) = (∑ u, ∑ v, node k f u v) -
      ∑ u, (entry k (tag (f u)) (tag (f u)) + 2*sibling k (tag (f u)) +
        2*reserve k (tag (f u))) := by
  unfold form
  rw [hist,hist]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [hist]
  rfl

private def rate (x y e p : ℤ) : ℤ :=
  if e = 1 then 2*signed (residue x y) else 10*residue x y + 15*p

private lemma edge_lower (k : R4) (f : Pt → ℤ) (e p w : Pt → Pt → ℤ) (u v : Pt)
    (diag : u.1 = v.1 → e u v = 0 ∧ p u v = 0 ∧ w u v = 0)
    (val : e u v = 0 ∨ e u v = 1)
    (free : e u v = 1 → p u v = 1)
    (charge : u.1 ≠ v.1 → w u v = rate (f u) (f v) (e u v) (p u v)) :
    node k f u v + (if k = 3 then plus f e u v else 0) ≤
      sib k f u v + 2*w u v + price k (tag (f u))*e u v + price k (tag (f v))*e u v
      - 30*(p u v - e u v) := by
  by_cases same : u.1 = v.1
  · obtain ⟨a,b,c⟩ := diag same
    simp [plus,sib,same,a,b,c]
  rw [sib,ite_eq_right same,charge same]
  rcases val with h|h
  · by_cases special : k = 3 ∧ tag (f u) = 0 ∧ tag (f v) = 0
    · have r : residue (f u) (f v) = 2 := by
        rw [← tag_residue,special.2.1,special.2.2]
        decide
      have b : entry 3 0 0 = -4 := by decide
      simp only [node,special.1,special.2.1,special.2.2,b,rate,h,r,plus,
        true_and,ite_true]
      norm_num
      omega
    · have zero : (if k = 3 then plus f e u v else 0) = 0 := by
        unfold plus; split_ifs <;> grind
      rw [zero,node,entry,rate,h]
      simp only [tag_residue]
      norm_num
      omega
  · have b := free h
    simp only [node,entry,tag_residue,rate,h,b,plus]
    norm_num
    omega

private lemma price_graph (f : Pt → ℤ) (e p w : Pt → Pt → ℤ)
    (pf : ∀ u, 0 ≤ f u) (hd : (∑ u, f u)%4 = 0)
    (sym : ∀ u v, e u v = e v u)
    (diag : ∀ u v : Pt, u.1 = v.1 → e u v = 0 ∧ p u v = 0 ∧ w u v = 0)
    (val : ∀ u v, e u v = 0 ∨ e u v = 1)
    (ep : ∀ u v, e u v ≤ p u v)
    (free : ∀ u v, e u v = 1 → p u v = 1)
    (matching : ∀ (i : I) (v : Pt), i ≠ v.1 → e (i,true) v = 0 ∨ e (i,false) v = 0)
    (row : ∀ u, ∑ v, p u v = 3*f u)
    (charge : ∀ u v : Pt, u.1 ≠ v.1 → w u v = rate (f u) (f v) (e u v) (p u v)) :
    576 ≤ ∑ u, ∑ v, w u v := by
  obtain ⟨k,cost⟩ := forms f hd
  have degree := match_degree e sym (fun u v eq => (diag u v eq).1) val matching
  have per (u : Pt) :
      price k (tag (f u))*(∑ v, e u v) - 15*((∑ v, p u v)-(∑ v, e u v)) ≤
        reserve k (tag (f u)) := by
    rw [row]
    exact rowBound k (pf u) (degree u)
      (by rw [← row]; exact sum_le_sum fun v _ => ep u v)
  have pp := sum_le_sum (s:=univ) (fun u _ => per u)
  simp only [sum_sub_distrib,← mul_sum] at pp
  have edges := sum_le_sum (s:=univ) (fun u _ => sum_le_sum (s:=univ)
    (fun v _ => edge_lower k f e p w u v (diag u v) (val u v) (free u v) (charge u v)))
  have bonus : (if k = 3 then extras (cnt f 0) else 0) ≤
      ∑ u, ∑ v, (if k = 3 then plus f e u v else 0) := by
    by_cases eq : k = 3
    · simp only [eq,ite_true]
      exact extras_bound f e sym matching
    · simp [eq]
  have rev : (∑ u, ∑ v, price k (tag (f v))*e u v) =
      ∑ u, price k (tag (f u))*(∑ v, e u v) := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [sym u v]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at edges
  rw [rev] at edges
  have sibs := sibling_sum k f
  rw [quadratic] at cost
  simp only [sum_add_distrib,← mul_sum] at cost sibs
  linarith only [bonus,edges,pp,cost,sibs]

/-! ## Applying the graph bound to an isolated centre -/

private def vertex (c : X) (u : Pt) : X := pin c u.1 u.2
private def face (c : X) (u v : Pt) : X := pin (vertex c u) v.1 v.2
private def across (c : X) (g : X → ℤ) (u v : Pt) : ℤ :=
  if u.1 = v.1 then 0 else g (face c u v)
private def expt (C : Code) (y : X) : ℤ := if bill C y = 1 then 1 else 0
private def inSum (C : Code) (c y : X) : ℤ := ∑ u ∈ twins y c, mark C u
private def residueAt (C : Code) (c y : X) : ℤ := (2 - inSum C c y)%4
open scoped Classical in
private noncomputable def charge (C : Code) (c y : X) : ℤ :=
  if bill C y = 1 then 2 * signed (residueAt C c y)
  else if isolated C c then 10 * residueAt C c y + 15 * surplus C y else 0

private lemma cheap {C : Code} (cov : IsCovering 2 C) {x : X} (h1 : bill C x = 1) :
    close C x = 0 ∧ h C 2 x = 2 ∧ mark C x = 0 ∧ surplus C x = 1 ∧
      sh 1 (surplus C) x = 0 := by
  have q := (cheap_edge cov h1).2
  unfold bill at h1
  split at h1
  · rename_i deep
    have eq := (deep_counts cov deep).2.1
    have alt : surplus C x = close C x + h C 2 x - 1 := rfl
    split_ifs at h1 <;> omega
  · omega

private lemma cross_sum (c : X) (g : X → ℤ) :
    ∑ u, ∑ v, across c g u v = 2 * sh 2 g c := by
  rw [← charge_count,total,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : i = j
  · simp [across,eq]
  · simp [across,face,vertex,entries,eq,add_assoc]

private lemma across_symm (c : X) (g : X → ℤ) (u v : Pt) :
    across c g u v = across c g v u := by
  by_cases eq : u.1 = v.1
  · simp [across,eq]
  · simp only [across,ite_eq_right eq,ite_eq_right (Ne.symm eq),face,vertex,pin_swap c eq]

private lemma cross_binary (C : Code) (c : X) (u v : Pt) :
    across c (expt C) u v = 0 ∨ across c (expt C) u v = 1 := by
  unfold across expt
  split_ifs <;> omega

private lemma cross_matching {C : Code} (cov : IsCovering 2 C) (c : X)
    (i : I) (v : Pt) (d : i ≠ v.1) :
    across c (expt C) (i,true) v = 0 ∨ across c (expt C) (i,false) v = 0 := by
  have sep := separate cov (pin_other (vertex c v) i)
  simp only [across,ite_eq_right d,face,vertex,pin_swap c d,expt]
  unfold vertex at sep
  split_ifs <;> omega

private lemma cheap_count {C : Code} (cov : IsCovering 2 C) (c : X) :
    sh 2 (expt C) c ≤ 156 := by
  have b := match_degree (across c (expt C)) (across_symm _ _)
    (fun u v eq => by simp [across,eq]) (cross_binary C c) (cross_matching cov c)
  have k := sum_le_sum (s:=univ) (fun u _ => b u)
  rw [cross_sum] at k
  have sz : (∑ _u : Pt, (12:ℤ)) = 312 := by simp [Pt,I]
  omega

private lemma good_clear {C : Code} {c z : X} (cc : c ∈ C) (iso : isolated C c)
    (zc : hammingDist z c ≤ 1) :
    surplus C z = 0 ∧ close C z = 1 ∧ h C 2 z = 0 := by
  have uniq (d : X) (md : d ∈ C) (zd : hammingDist z d ≤ 2) : d = c := by
    have tr := hammingDist_triangle c z d
    rw [hammingDist_comm c z] at tr
    exact iso d md (by omega)
  have h₂ : h C 2 z = 0 := by
    have := hpos C 2 z
    by_contra hn
    obtain ⟨d,md,zd⟩ := center_of_hit (show 0 < h C 2 z by omega)
    have := uniq d md zd.le
    subst d
    omega
  have h₁ : close C z = 1 := by
    have pos := nearby cc zc
    by_contra hn
    by_cases m : z ∈ C
    · have ez := uniq z m (by simp)
      have id : ind C z = 1 := by simp [ind,m]
      unfold close at *
      obtain ⟨d,md,zd⟩ := center_of_hit (show 0 < h C 1 z by omega)
      have := uniq d md (by omega)
      subst d
      rw [ez] at zd
      simp at zd
    · have id : ind C z = 0 := by simp [ind,m]
      unfold close at *
      have ub : h C 1 z ≤ 1 := by
        have cap : ∀ d ∈ sphere3 z 1, ind C d ≤ if d = c then 1 else 0 := by
          intro d hd
          have zd := (mem_sphere3 _ _ _).mp hd
          rw [hammingDist_comm] at zd
          unfold ind
          split_ifs with md eq
          · omega
          · exact (eq (uniq d md (by omega))).elim
          · omega
          · omega
        have t := sum_le_sum cap
        rw [h,as_sphere]
        rw [sum_ite_eq'] at t
        split at t <;> omega
      omega
  rw [surplus,h₁,h₂]
  norm_num

private lemma good_row {C : Code} {c : X} (cc : c ∈ C) (iso : isolated C c)
    (u : Pt) : ∑ v, across c (surplus C) u v = 3 * mark C (vertex c u) := by
  have uv : hammingDist (vertex c u) c = 1 := pin_dist _ _ _
  obtain ⟨_,near,zero⟩ := good_clear cc iso uv.le
  have sh1 := (first_counts C (vertex c u)).2.1
  have eq : sh 1 (surplus C) (vertex c u) = 3 * mark C (vertex c u) := by
    unfold mark
    unfold close at near ⊢
    omega
  rw [← eq,pin_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases same : u.1 = i
  · subst i
    have zeroed (s : Bool) : surplus C (pin (vertex c u) u.1 s) = 0 := by
      have tt := hammingDist_triangle (pin (vertex c u) u.1 s) (vertex c u) c
      have p := pin_dist (vertex c u) u.1 s
      have ban : hammingDist (pin (vertex c u) u.1 s) c ≠ 2 := pin_diag _ _ _ _
      exact (good_clear cc iso (by omega)).1
    simp [across,zeroed]
  · simp [across,face,same]

private lemma good_charge {C : Code} {c : X} (iso : isolated C c) (u v : Pt) (ne : u.1 ≠ v.1) :
    across c (charge C c) u v = rate (mark C (vertex c u)) (mark C (vertex c v))
      (across c (expt C) u v) (across c (surplus C) u v) := by
  have hu : vertex c u ∈ twins (face c u v) c := by
    rw [mem_twins,hammingDist_comm c]
    exact ⟨pin_dist _ _ _,pin_dist _ _ _⟩
  have hv : vertex c v ∈ twins (face c u v) c := by
    rw [mem_twins,hammingDist_comm c]
    unfold face vertex
    rw [pin_swap c ne]
    exact ⟨pin_dist _ _ _,pin_dist _ _ _⟩
  have diff : vertex c u ≠ vertex c v := fun e => ne (pin_inj c e).1
  have size : hammingDist (face c u v) c = 2 := pin_two c ne _ _
  have pair : twins (face c u v) c = {vertex c u,vertex c v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
    rw [size_twins,size]
    simp [diff]
  have res : residueAt C c (face c u v) =
      residue (mark C (vertex c u)) (mark C (vertex c v)) := by
    rw [residueAt,inSum,pair,sum_pair diff,residue,sub_add_eq_sub_sub]
  simp only [across,ite_eq_right ne,charge,ite_eq_left iso,expt,rate,res]
  split_ifs <;> simp_all

private lemma good_graph {C : Code} (cov : IsCovering 2 C) {c : X} (cc : c ∈ C)
    (iso : isolated C c) : 288 ≤ sh 2 (charge C c) c := by
  let f := fun u => mark C (vertex c u)
  let e := across c (expt C)
  let p := across c (surplus C)
  let w := across c (charge C c)
  have pf (u : Pt) : 0 ≤ f u := by
    have uv : hammingDist (vertex c u) c = 1 := pin_dist c _ _
    have z := good_clear cc iso uv.le
    have := hpos C 3 (vertex c u)
    unfold f mark
    omega
  have hd : (∑ u, f u)%4 = 0 := by
    have := isolated_sum cc iso
    rw [pin_sum] at this
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    exact this
  have diag (u v : Pt) (same : u.1 = v.1) : e u v = 0 ∧ p u v = 0 ∧ w u v = 0 := by
    simp [e,p,w,across,same]
  have ep (u v : Pt) : e u v ≤ p u v := by
    have ge := covered cov (face c u v)
    unfold e p across expt
    by_cases free : bill C (face c u v) = 1
    · have := (cheap cov free).2.2.2.1
      split_ifs <;> omega
    · split_ifs <;> omega
  have free (u v : Pt) (a : e u v = 1) : p u v = 1 := by
    by_cases same : u.1 = v.1
    · have := (diag u v same).1
      omega
    simp only [e,across,ite_eq_right same,expt] at a
    simp only [p,across,ite_eq_right same]
    split at a
    · next eq => exact (cheap cov eq).2.2.2.1
    · omega
  have b := price_graph f e p w pf hd (across_symm _ _) diag (cross_binary C c)
    ep free (cross_matching cov c) (good_row cc iso) (good_charge iso)
  rw [show w = across c (charge C c) from rfl,cross_sum] at b
  omega

/-! ## Separating the isolated centres -/

private def seen (C : Code) (x : X) (r : ℕ) :=
  (sphere3 x r).filter fun c => c ∈ C

private lemma mem_seen (C : Code) (x c : X) (r : ℕ) :
    c ∈ seen C x r ↔ c ∈ C ∧ hammingDist x c = r := by
  simp [seen,mem_sphere3,hammingDist_comm c x,and_comm]

private lemma count_seen (C : Code) (r : ℕ) (x : X) :
    h C r x = ((seen C x r).card : ℤ) := by
  rw [h,as_sphere]
  have e : seen C x r = sphere3 x r ∩ C := by ext; simp [seen]
  simp [ind,e]

private lemma isolated_two {C : Code} {c : X} (cc : c ∈ C)
    (far : ∀ d ∈ C, hammingDist c d ≤ 2 → d = c) {x : X}
    (xc : hammingDist x c ≤ 1) : close C x = 1 := by
  have e (d : X) (md : d ∈ C) (xd : hammingDist x d ≤ 1) : d = c := by
    have tr := hammingDist_triangle c x d
    rw [hammingDist_comm c x] at tr
    exact far d md (by omega)
  have pos := nearby cc xc
  by_cases centre : x ∈ C
  · have eq := e x centre (by simp)
    have zero : h C 1 x = 0 := by
      have := hpos C 1 x
      by_contra ne
      obtain ⟨d,md,xd⟩ := center_of_hit (show 0 < h C 1 x by omega)
      have eqd := e d md xd.le
      rw [eq,eqd] at xd
      simp at xd
    simp [close,ind,centre,zero]
  · have le : seen C x 1 ⊆ {c} := by
      intro d md
      obtain ⟨mem,xd⟩ := (mem_seen _ _ _ _).mp md
      exact mem_singleton.mpr (e d mem xd.le)
    have b := card_le_card le
    rw [card_singleton] at b
    have u : ind C x = 0 := by simp [ind,centre]
    unfold close at *
    rw [count_seen] at *
    omega

open scoped Classical in
private noncomputable def Gd (C : Code) := C.filter (isolated C)
private noncomputable def Bd (C : Code) := C \ Gd C

open scoped Classical in
private lemma memGd (C : Code) (c : X) : c ∈ Gd C ↔ c ∈ C ∧ isolated C c :=
  mem_filter

private lemma memBd (C : Code) (c : X) : c ∈ Bd C ↔ c ∈ C ∧ c ∉ Gd C :=
  mem_sdiff

private lemma part_ind (C : Code) (x : X) : ind C x = ind (Gd C) x + ind (Bd C) x := by
  have := memGd C x
  have := memBd C x
  unfold ind
  split_ifs <;> grind

private lemma part_h (C : Code) (r : ℕ) (x : X) :
    h C r x = h (Gd C) r x + h (Bd C) r x := by
  simp only [h,sh,part_ind C,mul_add,sum_add_distrib]

private lemma part_close (C : Code) (x : X) :
    close C x = close (Gd C) x + close (Bd C) x := by
  unfold close
  rw [part_ind C,part_h C]
  ring

private lemma part_one (C : Code) (x : X) :
    one C x = close (Gd C) x + one (Bd C) x := by
  have p := close_pos (Gd C) x
  have q := close_pos (Bd C) x
  have e := part_close C x
  by_cases good : 0 < close (Gd C) x
  · obtain ⟨c,mg,xc⟩ := close_center good
    obtain ⟨mc,iso⟩ := (memGd _ _).mp mg
    have := isolated_two mc (fun d md cd => iso d md (by omega)) xc
    unfold one
    split_ifs <;> omega
  · unfold one
    split_ifs <;> omega

private lemma one_lower {C : Code} {x : X}
    (a : 1 ≤ h C 2 x) : 2 ≤ sh 1 (one C) x := by
  obtain ⟨c,mc,xc⟩ := center_of_hit (show 0 < h C 2 x by omega)
  have := card_le_card (twins_in mc x)
  rw [size_twins,xc] at this
  norm_num at this
  rw [size_ring1]
  omega

private lemma split_t {C : Code} {x : X} (hx : close C x = 0) :
    sh 1 (one C) x = 2 * h (Gd C) 2 x + sh 1 (one (Bd C)) x := by
  have pc := part_close C x
  have p := close_pos (Bd C) x
  have q := center_nonneg (Gd C) x
  have u := hpos (Gd C) 1 x
  have eq : sh 1 (close (Gd C)) x = 2 * h (Gd C) 2 x := by
    have := (first_counts (Gd C) x).1
    have cg : close (Gd C) x ≤ 0 := by omega
    unfold close at cg
    omega
  rw [← eq]
  simp only [sh,part_one C,mul_add,sum_add_distrib]

private lemma good_degree {C : Code} {x : X} (hx : close C x = 0)
    (a : 2 ≤ h C 2 x) : 2 * h (Gd C) 2 x ≤ sh 1 (one C) x ∧
      (sh 1 (one C) x = 3 → h (Gd C) 2 x = 0) ∧
      (sh 1 (one C) x = 4 → 0 < h (Gd C) 2 x → h C 2 x = 2) := by
  have eq := split_t hx
  have p := hpos (Gd C) 2 x
  have q := hpos (Bd C) 2 x
  have u := part_h C 2 x
  have tpos := positive 1 (one (Bd C))
    (fun z => by unfold one; split <;> omega) x
  by_cases b : 1 ≤ h (Bd C) 2 x
  · have two := one_lower b
    have three : 2 ≤ h (Bd C) 2 x → 3 ≤ sh 1 (one (Bd C)) x := center_two
    omega
  · omega

/-! ## The cost of nonisolated centres -/

private def home (C : Code) (x : X) : ℤ := if 1 ≤ surplus C x then 6 else 0
private def firstPay (C : Code) (x : X) : ℤ :=
  if x ∉ C ∧ h C 1 x = 1 ∧ 2 ≤ gap C x then 2 else 0

private lemma firstPay_pos (C : Code) (x : X) : 0 ≤ firstPay C x := by
  unfold firstPay
  split <;> omega

private lemma home_pos (C : Code) (x : X) : 0 ≤ home C x := by
  unfold home
  split <;> omega

private lemma active_gap {C : Code} {x c d : X} (cc : c ∈ C) (cd : d ∈ C)
    (xc : hammingDist x c = 1) (xd : hammingDist x d = 2)
    (far : hammingDist c d = 3) : 2 ≤ gap C x := by
  have near := nearby cc xc.le
  have u := double_cover cc cd (hammingDist_pos.mp (by omega)) xc xd.le
  have first : insert c (twins x c) ⊆ ring1 C x :=
    insert_subset ((mem_ring1 _ _ _).mpr ⟨xc,nearby cc (by simp)⟩) (twins_in cc x)
  have disj : Disjoint (insert c (twins x c)) (twins x d) := by
    rw [disjoint_left]
    intro z hz zd
    obtain ⟨_,dz⟩ := (mem_twins _ _ _).mp zd
    rw [hammingDist_comm] at dz
    rcases mem_insert.mp hz with eq | mem
    · subst z; omega
    have cz := ((mem_twins _ _ _).mp mem).2
    have := hammingDist_triangle c z d
    omega
  have card := card_le_card (union_subset first (twins_in cd x))
  have ne : c ∉ twins x c := by simp [mem_twins]
  rw [card_union_of_disjoint disj,card_insert_of_notMem ne,size_twins,size_twins,xc,xd] at card
  norm_num at card
  have four : 4 ≤ sh 1 (one C) x := by rw [size_ring1]; omega
  rw [gap,one,ite_eq_left near]
  have prod := mul_nonneg (show 0 ≤ sh 1 (one C) x - 4 by omega) u.le
  linarith only [prod,u,near]

private lemma bad_neighbours {C : Code} {c d : X} (cc : c ∈ C) (cd : d ∈ C)
    (far : hammingDist c d = 3)
    (alone : ∀ y ∈ C, hammingDist c y ≤ 2 → y = c) :
    6 ≤ sh 1 (firstPay C) c := by
  have size : (sphere3 c 1 ∩ sphere3 d 2).card = 3 := by
    rw [card_sphere3_inter,far]
    decide
  have sub : sphere3 c 1 ∩ sphere3 d 2 ⊆ sphere3 c 1 := inter_subset_left
  have per (x : X) (mx : x ∈ sphere3 c 1 ∩ sphere3 d 2) : (2:ℤ) ≤ firstPay C x := by
    obtain ⟨xc,xd⟩ := mem_inter.mp mx
    rw [mem_sphere3] at xc xd
    have gap2 := active_gap cc cd xc xd far
    have notc : x ∉ C := by
      intro mx
      have cx : hammingDist c x = 1 := by rwa [hammingDist_comm]
      have eq := alone x mx (by omega)
      rw [eq] at xc
      simp at xc
    have one := isolated_two cc alone xc.le
    have h1 : h C 1 x = 1 := by simpa [close,ind,notc] using one
    exact le_of_eq (ite_eq_left ⟨notc,h1,gap2⟩).symm
  have b := sum_le_sum_of_subset_of_nonneg (f:=firstPay C) sub
    (fun x _ _ => firstPay_pos C x)
  rw [as_sphere]
  simpa [size] using (sum_le_sum per).trans b

private lemma nonisolated {C : Code} {c : X} (cc : c ∈ C) (bad : ¬ isolated C c) :
    6 ≤ home C c + sh 1 (firstPay C) c := by
  by_cases al : ∀ y ∈ C, hammingDist c y ≤ 2 → y = c
  · unfold isolated at bad
    push Not at bad
    obtain ⟨d,md,cd,ne⟩ := bad
    have lo : ¬ hammingDist c d ≤ 2 := fun p => ne (al d md p)
    have far : hammingDist c d = 3 := by omega
    have := bad_neighbours cc md far al
    have := home_pos C c
    omega
  · push Not at al
    obtain ⟨d,md,cd,ne⟩ := al
    have u := hammingDist_pos.mpr ne.symm
    have seenD := physical md c
    have p := hpos C 1 c
    have q := hpos C 2 c
    have pos : 1 ≤ surplus C c := by
      simp only [surplus,close,ind,ite_eq_left cc]
      rcases (show hammingDist c d = 1 ∨ hammingDist c d = 2 by omega) with h|h <;>
        rw [h] at seenD <;> omega
    rw [home,ite_eq_left pos]
    have := positive 1 _ (firstPay_pos C) c
    omega

private lemma centre_lower {C : Code} (cov : IsCovering 2 C) {c : X} (cc : c ∈ C) :
    288 ≤ 105 * (home C c + sh 1 (firstPay C) c) + sh 2 (charge C c) c := by
  by_cases iso : isolated C c
  · have := good_graph cov cc iso
    have := positive 1 _ (firstPay_pos C) c
    have := home_pos C c
    omega
  have bound (y : X) : (-2) * expt C y ≤ charge C c y := by
    unfold expt charge signed
    split_ifs <;> omega
  have k := sh_le bound 2 c
  have val : sh 2 (fun y => (-2)*expt C y) c = (-2) * sh 2 (expt C) c := by
    rw [as_sphere,as_sphere,mul_sum]
  rw [val] at k
  have := cheap_count cov c
  have := nonisolated cc iso
  omega

private lemma near_balance {C : Code} {x : X} (near : 0 < close C x) :
    ind C x * home C x + h C 1 x * firstPay C x ≤ gap C x := by
  have pos := (gap_near near).1
  by_cases mc : x ∈ C
  · have off : firstPay C x = 0 := ite_eq_right (by simp [mc])
    rw [off,show ind C x = 1 by simp [ind,mc],home]
    split
    · rw [gap,one,ite_eq_left near,center_ring mc]
      linarith
    · omega
  · rw [show ind C x = 0 by simp [ind,mc],firstPay]
    split <;> omega

/-! ## The two residues at an exempt word -/

private noncomputable def debit (C : Code) (x : X) : ℤ :=
  ∑ c ∈ seen C x 2, charge C c x

private noncomputable def target (C : Code) (x : X) : ℤ :=
  if bill C x = 1 ∨ (close C x = 0 ∧ h C 2 x = 1 ∧ h (Gd C) 2 x = 1) then 1 else 0

private lemma inward_pair {c y : X} (yc : hammingDist y c = 2) :
    ∃ u ∈ twins y c, ∃ v ∈ twins y c, u ≠ v ∧ twins y c = {u,v} := by
  have size : (twins y c).card = 2 := by rw [size_twins,yc]; decide
  obtain ⟨u,v,ne,e⟩ := card_eq_two.mp size
  exact ⟨u,by simp [e],v,by simp [e],ne,e⟩

private lemma deep_mod {C : Code} {x : X} (hx : close C x = 0) :
    (sh 1 (mark C) x - mark C x)%4 = 2 := by
  have eq := (first_counts C x).2.2
  have p := center_nonneg C x
  have q := hpos C 1 x
  unfold close at hx
  omega

private lemma marked_pair {C : Code} {x c d : X} (mc : c ∈ C) (md : d ∈ C)
    (xc : hammingDist x c = 2) (xd : hammingDist x d = 2) (cd : c ≠ d)
    (hx : close C x = 0) (two : h C 2 x = 2)
    (q : sh 1 (surplus C) x = 0) (cov : IsCovering 2 C) :
    sh 1 (mark C) x = sh 1 (remote C) x + (inSum C c x + inSum C d x) := by
  have dis : Disjoint (twins x c) (twins x d) := by
    refine disjoint_left.mpr fun z cz dz => ?_
    obtain ⟨xz,cz⟩ := (mem_twins _ _ _).mp cz
    have dz := ((mem_twins _ _ _).mp dz).2
    rw [hammingDist_comm] at cz dz
    have := double_cover mc md cd cz (by omega)
    have := at_shell (covered cov) xz
    omega
  have max4 : sh 1 (one C) x ≤ 4 := by
    have e := (first_counts C x).1
    have p := center_nonneg C x
    have b := hpos C 1 x
    have le := sh_le (fun y => show one C y ≤ close C y by
      have := close_pos C y
      unfold one
      split <;> omega) 1 x
    unfold close at hx
    omega
  have union : twins x c ∪ twins x d = ring1 C x := by
    apply eq_of_subset_of_card_le (union_subset (twins_in mc x) (twins_in md x))
    rw [card_union_of_disjoint dis,size_twins,size_twins,xc,xd]
    rw [size_ring1] at max4
    norm_num
    omega
  have dec (w : X) :
      mark C w = remote C w + (if 0 < close C w then mark C w else 0) := by
    have := close_pos C w
    unfold remote
    split_ifs <;> omega
  rw [as_sphere,as_sphere]
  have eq : ∑ w ∈ sphere3 x 1, mark C w =
      ∑ w ∈ sphere3 x 1, (remote C w + if 0 < close C w then mark C w else 0) :=
    sum_congr rfl fun w _ => dec w
  rw [eq,sum_add_distrib,← sum_filter]
  change _ + ∑ w ∈ ring1 C x, mark C w = _
  rw [← union,sum_union dis,inSum,inSum]

private lemma signed_bound (r s j : ℤ) (u : 0 ≤ r) (v : r < 4)
    (w : 0 ≤ s) (z : s < 4) (pj : 0 ≤ j) (eq : (r+s-2)%4 = j%4) :
    signed r + signed s ≤ j := by
  unfold signed
  split_ifs <;> omega

private lemma debit_exempt {C : Code} (cov : IsCovering 2 C) {x : X}
    (ex : bill C x = 1) : debit C x ≤ 10 * sh 1 (remote C) x := by
  obtain ⟨hx,two,zero,_,q⟩ := cheap cov ex
  have size : (seen C x 2).card = 2 := by
    rw [count_seen] at two
    omega
  obtain ⟨c,d,ne,pair⟩ := card_eq_two.mp size
  have mc : c ∈ seen C x 2 := by simp [pair]
  have md : d ∈ seen C x 2 := by simp [pair]
  obtain ⟨mc,xc⟩ := (mem_seen _ _ _ _).mp mc
  obtain ⟨md,xd⟩ := (mem_seen _ _ _ _).mp md
  have eq := marked_pair mc md xc xd ne hx two q cov
  have mod4 := deep_mod hx
  have sign := positive 1 _ (remote_nonneg cov) x
  have b := signed_bound (residueAt C c x) (residueAt C d x) (sh 1 (remote C) x)
    (by unfold residueAt; omega) (by unfold residueAt; omega)
    (by unfold residueAt; omega) (by unfold residueAt; omega) sign (by unfold residueAt; omega)
  rw [debit,pair,sum_pair ne]
  simp only [charge,ex,ite_true]
  omega

private lemma debit_single {C : Code} (cov : IsCovering 2 C) {x : X}
    (hx : close C x = 0) (one : h C 2 x = 1) :
    debit C x ≤ 10 * (target C x * sh 1 (remote C) x) + 30 * mark C x := by
  have size : (seen C x 2).card = 1 := by rw [count_seen] at one; omega
  obtain ⟨c,pair⟩ := card_eq_one.mp size
  have mc : c ∈ seen C x 2 := by simp [pair]
  obtain ⟨mc,xc⟩ := (mem_seen _ _ _ _).mp mc
  have off : bill C x ≠ 1 := by intro e; have := (cheap cov e).2.1; omega
  have pn := positive 1 _ (remote_nonneg cov) x
  have pm := (deep_counts cov hx).2.2.2.1
  rw [debit,pair,sum_singleton,charge,ite_eq_right off]
  by_cases iso : isolated C c
  · have g : 1 ≤ h (Gd C) 2 x := by
      have t := physical ((memGd _ _).mpr ⟨mc,iso⟩) x
      rwa [xc] at t
    have := part_h C 2 x
    have := hpos (Bd C) 2 x
    have eq : target C x = 1 := ite_eq_left (.inr ⟨hx,one,by omega⟩)
    obtain ⟨u,hu,v,hv,ne,p⟩ := inward_pair xc
    have lhs := inward_sum mc xc hx one hu hv ne
    have rhs := deep_mod hx
    rw [ite_eq_left iso,eq,one_mul,residueAt,inSum,p,sum_pair ne,surplus,hx,one]
    omega
  · rw [ite_eq_right iso]
    unfold target
    split <;> omega

private lemma debit_near {C : Code} (cov : IsCovering 2 C) {x : X} (hi : 0 < close C x) :
    debit C x = 0 := by
  have off : bill C x ≠ 1 := by intro e; have := (cheap cov e).1; omega
  apply sum_eq_zero
  intro c mem
  obtain ⟨_,xc⟩ := (mem_seen _ _ _ _).mp mem
  have n : ¬ isolated C c := by
    intro iso
    have := isolated_deep iso xc
    omega
  rw [charge,ite_eq_right off,ite_eq_right n]

private lemma debit_many {C : Code} {x : X} (hx : close C x = 0)
    (off : bill C x ≠ 1) : debit C x ≤ 15 * h (Gd C) 2 x * (h C 2 x + 1) := by
  have e : surplus C x = h C 2 x - 1 := by rw [surplus,hx,zero_add]
  have per (c : X) (_ : c ∈ sphere3 x 2) :
      (if c ∈ C then charge C c x else 0) ≤ ind (Gd C) c * (15 * (h C 2 x + 1)) := by
    have rel := memGd C c
    have r : residueAt C c x ≤ 3 := by unfold residueAt; omega
    by_cases mc : c ∈ C
    · rw [ite_eq_left mc,charge,ite_eq_right off]
      by_cases iso : isolated C c
      · rw [ite_eq_left iso,ind,ite_eq_left (rel.mpr ⟨mc,iso⟩)]
        omega
      · have n : c ∉ Gd C := fun m => iso (rel.mp m).2
        rw [ite_eq_right iso,ind,ite_eq_right n,zero_mul]
    · have n : c ∉ Gd C := fun m => mc (rel.mp m).1
      rw [ite_eq_right mc,ind,ite_eq_right n,zero_mul]
  have s := sum_le_sum per
  rw [← sum_filter,← sum_mul] at s
  rw [h,as_sphere]
  exact s.trans (le_of_eq (by ring))

private lemma sum_debit (C : Code) : ∑ x, debit C x = ∑ c, ind C c * sh 2 (charge C c) c := by
  simp only [debit,seen,sphere3,sum_filter,sh,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
  unfold ind K
  split_ifs <;> simp_all

/-! ## Neighbour counts and the total charge -/

private lemma target_far {C : Code} (cov : IsCovering 2 C) (x : X) :
    sh 1 (target C) x ≤ 26 - sh 1 (one C) x := by
  have per (y : X) : target C y + one C y ≤ 1 := by
    by_cases free : bill C y = 1
    · have := (cheap cov free).1
      unfold target one
      split_ifs <;> omega
    · unfold target one
      split_ifs <;> omega
  have h := sh_le per 1 x
  have v : (sphereVol3 13 1 : ℤ) = 26 := by decide
  simp only [sh,mul_add,sum_add_distrib,mul_one,row,v] at h
  unfold sh
  omega

/-- When none of the covering centres is isolated, every eligible
neighbour is accounted for separately from their four hits each. -/
private lemma target_few {C : Code} (cov : IsCovering 2 C) {x : X}
    (hx : close C x = 0) (a : 2 ≤ h C 2 x) (bad : h (Gd C) 2 x = 0) :
    sh 1 (target C) x ≤ 26 - 4*h C 2 x + sh 1 (surplus C) x := by
  have per (y : X) (my : y ∈ sphere3 x 1) :
      target C y + surplus (Bd C) y ≤ surplus C y := by
    have off : bill C y ≠ 1 := by
      intro cheapY
      have zero := (cheap cov cheapY).2.2.2.2
      have yx : hammingDist y x = 1 := (mem_sphere3 y x 1).mp my
      have h := at_shell (covered cov) yx
      have : 1 ≤ surplus C x := by rw [surplus,hx]; omega
      omega
    have h := part_close C y
    have k := part_h C 2 y
    have hp := hpos (Gd C) 2 y
    have pc := close_pos (Gd C) y
    simp only [target,off,false_or,surplus]
    split <;> omega
  have le := sum_le_sum per
  rw [sum_add_distrib,← as_sphere,← as_sphere,← as_sphere] at le
  have count := (first_counts (Bd C) x).2.1
  have := part_h C 2 x
  have := center_nonneg (Bd C) x
  have := hpos (Bd C) 1 x
  have := hpos (Bd C) 3 x
  omega

private lemma many_arith (a g f t j q : ℤ) (a2 : 2 ≤ a) (g0 : 0 ≤ g)
    (ga : g ≤ a) (pos : 1 ≤ f) (degree : 3 ≤ t) (rel : 3*f = q + 2*a - 4)
    (count : 2*a ≤ t+q) (degreeG : 2*g ≤ t) (few : t = 3 → g = 0)
    (four : t = 4 → 0 < g → a = 2) (cap : j ≤ 26-t)
    (cap' : g = 0 → j ≤ 26-4*a+q) :
    10*j*f + 15*g*(a+1) ≤ 105*(3*f + (t-4)*(a-1)) := by
  rcases (show t = 3 ∨ t = 4 ∨ 5 ≤ t by omega) with u|u|u
  · have zero := few u
    have upper := cap' zero
    rw [zero,u]
    by_cases hj : j ≤ 21
    · have h := mul_le_mul_of_nonneg_right hj (show 0 ≤ f by omega)
      have e : a - 1 ≤ f := by omega
      linarith only [h,e]
    · have h := mul_le_mul_of_nonneg_right (show j ≤ 23 by omega) (show 0 ≤ f by omega)
      have e : 2*(a-1) ≤ f := by omega
      linarith only [h,e,pos]
  · have h := mul_le_mul_of_nonneg_right (show j ≤ 22 by omega) (show 0 ≤ f by omega)
    rw [u]
    by_cases zero : g = 0
    · rw [zero]
      linarith only [h,pos]
    · have e := four u (by omega)
      rw [e]
      linarith only [h,pos,ga,e]
  · have h := mul_le_mul_of_nonneg_right cap (show 0 ≤ f by omega)
    have b := mul_le_mul_of_nonneg_right degreeG (show 0 ≤ a+1 by omega)
    have m := mul_nonneg (show 0 ≤ t-5 by omega) (show 0 ≤ a-2 by omega)
    have n := mul_nonneg (show 0 ≤ t-5 by omega) (show 0 ≤ f-1 by omega)
    linarith only [u,a2,pos,h,b,m,n]

private lemma at_deep {C : Code} (cov : IsCovering 2 C) {x : X} (hx : close C x = 0) :
    debit C x + 10 * (sh 1 (target C) x * mark C x) ≤
      105 * gap C x + 10 * (target C x * sh 1 (remote C) x) := by
  obtain ⟨a,rel,eq,pos,t⟩ := deep_counts cov hx
  have cap := target_far cov x
  have adj := positive 1 _ (remote_nonneg cov) x
  by_cases sing : h C 2 x = 1
  · have b := debit_single cov hx sing
    have s : 2 ≤ sh 1 (one C) x := one_lower a
    have le := mul_le_mul_of_nonneg_right (show sh 1 (target C) x ≤ 24 by omega) pos
    rw [sing,sub_self,mul_zero] at eq
    linarith only [b,le,pos,eq]
  have many : 2 ≤ h C 2 x := by omega
  by_cases free : bill C x = 1
  · have price := debit_exempt cov free
    obtain ⟨_,two,zero,_,q⟩ := cheap cov free
    have t1 : target C x = 1 := ite_eq_left (.inl free)
    rw [zero,mul_zero,mul_zero,add_zero,t1,one_mul]
    rw [zero,two] at eq
    omega
  have pm : 1 ≤ mark C x := by
    have nz : mark C x ≠ 0 := by
      intro zero
      apply free
      simp only [bill,ite_eq_left hx,ite_eq_right sing,ite_eq_left zero]
    omega
  have g := hpos (Gd C) 2 x
  have b := hpos (Bd C) 2 x
  have e := part_h C 2 x
  obtain ⟨count,few,four⟩ := good_degree hx many
  have ar := many_arith _ _ _ _ _ _ many g (by omega) pm (center_two many) rel t count
    few four cap (target_few cov hx many)
  have price := debit_many hx free
  have pay := mul_nonneg (show 0 ≤ target C x by unfold target; split <;> omega) adj
  linarith only [ar,eq,price,pay]

private lemma at_word {C : Code} (cov : IsCovering 2 C) (x : X) :
    105 * (ind C x * home C x + h C 1 x * firstPay C x) + debit C x +
      10 * (sh 1 (target C) x * remote C x) ≤
      105 * gap C x + 10 * (target C x * sh 1 (remote C) x) := by
  by_cases hx : close C x = 0
  · have p := center_nonneg C x
    have q := hpos C 1 x
    have zero : ind C x = 0 ∧ h C 1 x = 0 := by unfold close at hx; omega
    rw [zero.1,zero.2,zero_mul,zero_mul,zero_add,mul_zero,zero_add,remote,ite_eq_left hx]
    exact at_deep cov hx
  · have near : 0 < close C x := by have := close_pos C x; omega
    have b := near_balance near
    have t0 : target C x = 0 := by
      have off : bill C x ≠ 1 := by intro e; have := (cheap cov e).1; omega
      simp [target,off,hx]
    rw [remote,ite_eq_right hx,t0,debit_near cov near]
    linarith only [b]

private lemma aggregate {C : Code} (cov : IsCovering 2 C) :
    288 * C.card ≤ 105 * (∑ x, gap C x) := by
  have lower (c : X) : 288 * ind C c ≤
      105 * (ind C c * home C c + ind C c * sh 1 (firstPay C) c) +
        ind C c * sh 2 (charge C c) c := by
    by_cases cc : c ∈ C
    · rw [show ind C c = 1 by simp [ind,cc],mul_one,one_mul,one_mul,one_mul]
      exact centre_lower cov cc
    · simp [ind,cc]
  have low := sum_le_sum (s:=univ) (fun c _ => lower c)
  have high := sum_le_sum (s:=univ) (fun x _ => at_word cov x)
  simp only [sum_add_distrib,← mul_sum] at low high
  rw [mass,adjoint 1 (ind C),← sum_debit] at low
  have rev : ∑ x, firstPay C x * sh 1 (ind C) x = ∑ x, h C 1 x * firstPay C x :=
    sum_congr rfl fun x _ => mul_comm _ _
  have swap : ∑ x, sh 1 (target C) x * remote C x = ∑ x, target C x * sh 1 (remote C) x := by
    rw [adjoint]
    exact sum_congr rfl fun x _ => mul_comm _ _
  rw [rev] at low
  rw [swap] at high
  linarith only [low,high]

/-- Every ternary covering of length thirteen and radius two has at least 5064 words. -/
public theorem lower_13_2 : LowerBound 3 13 2 5064 := by
  intro C cov
  have cost := aggregate cov
  obtain ⟨e,s⟩ := total_slack C
  omega

end LeapsInBounds.Proofs.TernaryCoveringThirteenPairs
