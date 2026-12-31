module

public import LeapsInBounds.Proofs.TernaryCoveringVanWee
import all LeapsInBounds.Proofs.TernaryCoveringTwelveTwo
import Mathlib.Tactic

/-!
# Distance-sensitive transfers for ternary radius-two coverings

We reuse the first-neighbour accounting of TernaryCoveringTwelveTwo.
Contributions from ordered centre pairs are now distinguished by distance.
A second kind of deep point can pay for a tight three-coordinate configuration.
-/

namespace LeapsInBounds.Proofs.TernaryCoveringTwelvePairs
open Finset TernaryCoveringShellCG CoveringCode TernaryCoveringSphere
open TernaryCoveringTwelveTwo

/-- The two eligible classes of near points. -/
private def P (C : Finset W) (x : W) : ℤ :=
  if H C x = 1 ∧ t C x = 3 ∧ 1 ≤ outer C x then 1 else 0
private def Q (C : Finset W) (x : W) : ℤ :=
  if 0 < H C x ∧ t C x = 4 then outer C x else 0

/-- Deep points with low neighbour excess receive a second-shell transfer. -/
private def L (C : Finset W) (x : W) : ℤ :=
  if H C x = 0 ∧ t C x = 3 ∧ 2 ≤ hits C 2 x ∧ A (excess C) x < 4
  then excess C x else 0
private def Z (C : Finset W) (x : W) : ℤ :=
  if H C x = 0 ∧ hits C 2 x = 1 ∧ 4 ≤ A (excess C) x then 1 else 0
private def U (C : Finset W) (x : W) : ℤ :=
  if H C x = 0 ∧ hits C 2 x = 2 ∧ t C x = 4 ∧ A (excess C) x = 2 ∧ 1 ≤ A (Z C) x
  then 1 else 0
private def V (C : Finset W) (x : W) : ℤ :=
  if H C x = 0 ∧ 2 ≤ hits C 2 x ∧ 4 ≤ A (excess C) x then 1 else 0
private def F (C : Finset W) (x : W) : ℤ :=
  if H C x = 0 ∧ 2 ≤ hits C 2 x ∧ 4 ≤ t C x ∧
    (hits C 2 x ≠ 2 ∨ t C x ≠ 4 ∨ A (excess C) x ≠ 2 ∨ U C x = 1)
  then 1 else 0

/-- A centre c pays its neighbours separately for every other covering centre d. -/
private def price (c d : W) : ℤ :=
  if hammingDist c d = 1 then 17 else if hammingDist c d = 2 then 32 else 0
private def bill (C : Finset W) (c x : W) : ℤ :=
  if c ∈ C then ∑ d ∈ C.erase c, price c d * hit 2 x d else 0
private def credit (C : Finset W) (x : W) : ℤ := ∑ c ∈ N x, bill C c x
private def debit (C : Finset W) (c : W) : ℤ := ∑ x ∈ N c, bill C c x

private def net (C : Finset W) (x : W) : ℤ :=
  credit C x - debit C x
  + 6 * (L C x * A2 (chi C) x - chi C x * A2 (L C) x)
  + 15 * (P C x * A (V C) x - V C x * A (P C) x)
  + 6 * (Q C x * A (F C) x - F C x * A (Q C) x)
  + 4 * (U C x * A (Z C) x - Z C x * A (U C) x)

private lemma total_net (C : Finset W) : ∑ x, net C x = 0 := by
  have eq : ∑ x, credit C x = ∑ x, debit C x := by
    simp only [credit,debit,N,sphere3,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
    rw [hammingDist_comm x c]
  simp only [net,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [eq,symm_sum2 (L C) (chi C),symm_sum (P C) (V C),symm_sum (Q C) (F C),
    symm_sum (U C) (Z C)]
  ring

private lemma bill_pos (C : Finset W) (c x : W) : 0 ≤ bill C c x := by
  unfold bill
  split
  · exact sum_nonneg fun d _ => mul_nonneg (by unfold price; split_ifs <;> omega)
      (hit_pos _ _ _)
  · exact le_rfl

private lemma credit_pos (C : Finset W) (x : W) : 0 ≤ credit C x :=
  sum_nonneg fun c _ => bill_pos C c x

private lemma V_pos (C : Finset W) (x : W) : 0 ≤ V C x := by unfold V; split <;> omega
private lemma F_pos (C : Finset W) (x : W) : 0 ≤ F C x := by unfold F; split <;> omega
private lemma Z_pos (C : Finset W) (x : W) : 0 ≤ Z C x := by unfold Z; split <;> omega

private lemma deep_three {C : Finset W} {x : W} (hx : H C x = 0) (three : t C x = 3) :
    hits C 2 x ≤ 3 := by
  let s := C.filter (fun c => hammingDist x c ≤ 2)
  have count : hits C 2 x = (s.card : ℤ) := by simp [hits,hit,s]
  have dist (c : W) (hc : c ∈ s) : hammingDist x c = 2 :=
    le_antisymm (mem_filter.mp hc).2 (deep hx (mem_filter.mp hc).1)
  have b : s.card ≤ (powersetCard 2 (nearby C x)).card := by
    refine card_le_card_of_injOn (G x) (fun c hc => ?_) (fun c hc d hd h => ?_)
    · exact mem_powersetCard.mpr ⟨G_near (mem_filter.mp hc).1,cardG (.inr (dist c hc))⟩
    · exact by_contra (fun ne => outer_distinct (dist c hc) (dist d hd) ne h)
  rw [t_card] at three
  rw [card_powersetCard,show (nearby C x).card = 3 by omega] at b
  norm_num [Nat.choose] at b
  omega

/-- A square inequality used to locate the extra deep point.
It is enough to check contributions from a single ternary coordinate. -/
private lemma square_bound (u v z w c : W) :
    hammingDist u c + hammingDist v c + hammingDist u v + hammingDist z w ≤
    hammingDist u z + hammingDist u w + hammingDist v z + hammingDist v w +
    hammingDist z c + hammingDist w c := by
  let f (i j : Fin 3) : ℕ := if i ≠ j then 1 else 0
  have per : ∀ a b s t d : Fin 3,
      f a d + f b d + f a b + f s t ≤ f a s + f a t + f b s + f b t + f s d + f t d := by
    decide
  have dist (a b : W) : hammingDist a b = ∑ i, f (a i) (b i) := by
    rw [hammingDist,card_filter]
  simp only [dist,← sum_add_distrib]
  exact sum_le_sum fun i _ => per _ _ _ _ _

private lemma mate {s : Finset W} (sz : s.card = 2) (x : W) :
    ∃ y ∈ s, y ≠ x := by
  obtain ⟨a,b,diff,pair⟩ := card_eq_two.mp sz
  by_cases ax : a = x
  · exact ⟨b,by simp [pair],by rw [← ax]; exact diff.symm⟩
  · exact ⟨a,by simp [pair],ax⟩

private lemma covered_twice {C : Finset W} {c d x : W} (mc : c ∈ C) (md : d ∈ C)
    (cd : c ≠ d) (xc : hammingDist x c ≤ 2) (xd : hammingDist x d ≤ 2) :
    1 ≤ excess C x := by
  unfold excess
  have := pair_hits mc md cd xc xd
  omega

/-- If two adjacent centres cover a deep point, at least four of its
neighbours have positive excess. -/
private lemma adj_excess {C : Finset W} (cover : IsCovering 2 C) {u c d : W}
    (mc : c ∈ C) (md : d ∈ C) (uc : hammingDist u c = 2) (ud : hammingDist u d = 2)
    (cd : hammingDist c d = 1) : 4 ≤ A (excess C) u := by
  let s := G u c ∪ G u d
  have sub : s ⊆ N u := union_subset (filter_subset _ _) (filter_subset _ _)
  have per (y : W) (my : y ∈ s) : 1 ≤ excess C y := by
    simp only [s,mem_union,memG] at my
    have := hammingDist_triangle y c d
    have := hammingDist_triangle y d c
    have := flip cd
    exact covered_twice mc md (adj_ne cd) (by omega) (by omega)
  have bound (b : Finset W) (subb : b ⊆ N u) (pos : ∀ y ∈ b, 1 ≤ excess C y) :
      (b.card : ℤ) ≤ A (excess C) u := by
    have h := sum_le_sum pos
    have k := sum_le_sum_of_subset_of_nonneg (f:=excess C) subb (fun y _ _ => E_pos cover y)
    simpa [A] using h.trans k
  have cg := cardG (.inr uc)
  have dg := cardG (.inr ud)
  have union := card_union_add_card_inter (G u c) (G u d)
  change s.card + _ = _ at union
  by_cases big : 4 ≤ s.card
  · have := bound s sub per
    omega
  obtain ⟨p,mp⟩ := card_pos.mp (show 0 < (G u c ∩ G u d).card by omega)
  obtain ⟨pc,pd⟩ := mem_inter.mp mp
  have pu := ((memG _ _ _).mp pc).1
  obtain ⟨z,zu,zp,_⟩ := third (flip pu)
  have fresh : z ∉ s := by
    intro mz
    rcases mem_union.mp mz with k|k
    · have := pair_outer uc k pc (adj_ne zp)
      omega
    · have := pair_outer ud k pd (adj_ne zp)
      omega
  have small : 3 ≤ s.card := by
    by_contra! h
    have e : G u c = s := eq_of_subset_of_card_le subset_union_left (by omega)
    have f : G u d = s := eq_of_subset_of_card_le subset_union_right (by omega)
    exact outer_distinct uc ud (adj_ne cd) (e.trans f.symm)
  have extra : 1 ≤ excess C z := by
    have := ((memG _ _ _).mp pc).2
    have := ((memG _ _ _).mp pd).2
    have := hammingDist_triangle z p c
    have := hammingDist_triangle z p d
    exact covered_twice mc md (adj_ne cd) (by omega) (by omega)
  have k := bound (insert z s) (insert_subset_iff.mpr
    ⟨by simp [N,mem_sphere3,zu],sub⟩) (by
      intro y my
      rcases mem_insert.mp my with rfl|m
      · exact extra
      · exact per y m)
  rw [card_insert_of_notMem fresh] at k
  omega

private lemma A_triple {f : W → ℤ} (h : ∀ z, 0 ≤ f z) {u x w z : W}
    (hx : hammingDist x u = 1) (hw : hammingDist w u = 1) (hz : hammingDist z u = 1)
    (xw : x ≠ w) (zx : z ≠ x) (zw : z ≠ w) :
    f z + (f x + f w) ≤ A f u := by
  have sub : insert z ({x,w} : Finset W) ⊆ N u := by
    simp [insert_subset_iff,N,mem_sphere3,hx,hw,hz]
  have hsum : ∑ y ∈ insert z ({x,w} : Finset W), f y ≤ A f u :=
    sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => h y)
  simpa [xw,zx,zw] using hsum

/-- In the exceptional distance-three configuration, a second square gives
a neighbour covered once, with at least four units of neighbour excess. -/
private lemma square_receipt {C : Finset W} (cover : IsCovering 2 C) {x w u c d : W}
    (mc : c ∈ C) (md : d ∈ C) (cd : hammingDist c d = 3)
    (xc : hammingDist x c = 1) (wd : hammingDist w d = 1)
    (xw : hammingDist x w = 1) (xu : hammingDist x u = 1) (wu : hammingDist w u = 1)
    (uc : hammingDist u c = 2) (q : A (excess C) u = 2) : 1 ≤ A (Z C) u := by
  obtain ⟨y,my,yx⟩ := mate (cardG (.inr uc)) x
  obtain ⟨yu,yc⟩ := (memG _ _ _).mp my
  have xy : hammingDist x y = 2 :=
    pair_outer uc ((memG _ _ _).mpr ⟨xu,xc.le⟩) my yx.symm
  obtain ⟨z,zu,zy,_⟩ := third (flip yu)
  have zx : z ≠ x := by rintro rfl; omega
  have zw : z ≠ w := by
    rintro rfl
    exact yx (unique_third zu (flip zy) yu xw xu)
  have zw2 : hammingDist z w = 2 := by
    have := hammingDist_pos.mpr zw
    have := hammingDist_triangle z u w
    have := flip wu
    by_contra h
    exact zx (unique_third wu (by omega) zu xw xu)
  have zc : hammingDist z c = 2 := by
    have := hammingDist_triangle z y c
    by_contra h
    have mz : z ∈ G u c := (memG _ _ _).mpr ⟨zu,by omega⟩
    have := pair_outer uc mz my (adj_ne zy)
    omega
  have diff : c ≠ d := hammingDist_pos.mp (by omega)
  have wc2 : hammingDist w c ≤ 2 := by
    have := hammingDist_triangle w x c
    have := flip xw
    omega
  have px := covered_twice mc md diff (x:=x) (by omega) (by have := hammingDist_triangle x w d; omega)
  have pw := covered_twice mc md diff wc2 (by omega)
  have ez : excess C z = 0 := by
    have := A_triple (E_pos cover) xu wu zu (adj_ne xw) zx zw
    have := E_pos cover z
    omega
  have deepz : H C z = 0 := by
    have := hits_pos C 1 z
    change 0 ≤ H C z at this
    by_contra h
    obtain ⟨b,mb,zb⟩ := H_witness (show 0 < H C z by omega)
    have bc : b ≠ c := by rintro rfl; omega
    have := covered_twice mb mc bc (by omega) zc.le
    omega
  obtain ⟨v,mv,vu⟩ := mate (cardG (.inr zw2)) u
  have mu : u ∈ G z w := (memG _ _ _).mpr ⟨flip zu,(flip wu).le⟩
  have uv := pair_outer zw2 mu mv vu.symm
  obtain ⟨vz,vw⟩ := (memG _ _ _).mp mv
  have vc : hammingDist v c ≤ 2 := by
    have h := square_bound u v z w c
    have := flip zu
    have := flip wu
    omega
  have pv := covered_twice mc md diff vc (by have := hammingDist_triangle v w d; omega)
  have up : 1 ≤ excess C u := covered_twice mc md diff uc.le
    (by have := hammingDist_triangle u w d; have := flip wu; omega)
  have qz := A_pair (E_pos cover) (flip zu) vz vu.symm
  obtain ⟨k,modq⟩ := deep_q deepz
  have az : hits C 2 z = 1 := by unfold excess at ez; omega
  have good : Z C z = 1 := ite_eq_left ⟨deepz,az,by omega⟩
  have mem : z ∈ N u := by simp [N,mem_sphere3,zu]
  have recpt : Z C z ≤ A (Z C) u :=
    single_le_sum (f:=Z C) (fun y _ => Z_pos C y) mem
  rwa [good] at recpt

/-- The point on the other side of an outer move must be deep if
the near neighbours are exhausted by the two given pairs. -/
private lemma third_deep {C : Finset W} {x c d w : W}
    (hc : c ∈ C) (hd : d ∈ C) (xc : hammingDist x c = 1) (xd : hammingDist x d = 2)
    (tt : t C x ≤ 4) (far : t C x ≤ 3 ∨ 3 ≤ hammingDist c d)
    (mw : w ∈ G x d) (wout : w ∉ G x c) :
    ∃ u, hammingDist u x = 1 ∧ hammingDist u w = 1 ∧
      H C u = 0 ∧ hammingDist u c = 2 ∧ hammingDist u d = 2 := by
  have cg := cardG (.inl xc)
  have dg := cardG (.inr xd)
  obtain ⟨wx,wd0⟩ := (memG _ _ _).mp mw
  have wd : hammingDist w d = 1 := by
    have := hammingDist_triangle x w d
    have := flip wx
    omega
  have wc : hammingDist w c = 2 := by
    have := hammingDist_triangle w x c
    rw [memG] at wout
    omega
  have union : G x c ∪ G x d = nearby C x := by
    apply eq_of_subset_of_card_le (union_subset (G_near hc) (G_near hd))
    rw [t_card] at tt
    rcases far with narrow | sep
    · have sub : insert w (G x c) ⊆ G x c ∪ G x d :=
        insert_subset_iff.mpr ⟨mem_union_right _ mw,subset_union_left⟩
      have b := card_le_card sub
      rw [card_insert_of_notMem wout,cg] at b
      rw [t_card] at narrow
      omega
    · have empty : G x c ∩ G x d = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        simp only [mem_inter,memG] at hz
        have h := hammingDist_triangle c z d
        rw [hammingDist_comm c z] at h
        omega
      have count := card_union_add_card_inter (G x c) (G x d)
      rw [empty,card_empty,cg,dg] at count
      omega
  obtain ⟨u,ux,uw,_⟩ := third (flip wx)
  have deepu : H C u = 0 := by
    have nonneg : 0 ≤ H C u := hits_pos _ _ _
    by_contra hn
    have elem : u ∈ nearby C x := by
      simp only [nearby,N,mem_filter,mem_sphere3]
      exact ⟨ux,by omega⟩
    rw [← union,mem_union] at elem
    have nod : u ∉ G x d := by
      intro m
      have := pair_outer xd m mw (adj_ne uw)
      omega
    have uc := ((memG u x c).mp (elem.resolve_right nod)).2
    have ucn : u ≠ c := by rintro rfl; have := flip uw; omega
    have up := hammingDist_pos.mpr ucn
    have eq := unique_third ux (flip uw) wx
      (flip (show hammingDist u c = 1 by omega)) (flip xc)
    exact (hammingDist_pos.mp (show 0 < hammingDist w c by omega)) eq
  have uc := deep deepu hc
  have ud := deep deepu hd
  have := hammingDist_triangle u x c
  have := hammingDist_triangle u w d
  exact ⟨u,ux,uw,deepu,by omega,by omega⟩

private lemma one_receipt {C : Finset W} (cover : IsCovering 2 C) {x c d : W}
    (hc : c ∈ C) (hd : d ∈ C) (xc : hammingDist x c = 1) (xd : hammingDist x d = 2)
    (narrow : t C x ≤ 3) (cd : hammingDist c d = 1) : 1 ≤ A (V C) x := by
  have cg := cardG (.inl xc)
  have dg := cardG (.inr xd)
  have diff : G x c ≠ G x d := by
    obtain ⟨z,zx,zc,_⟩ := third xc
    intro e
    have mc : c ∈ G x d := e ▸ (show c ∈ G x c from (memG _ _ _).mpr
      ⟨flip xc, by simp⟩)
    have mz : z ∈ G x d := e ▸ (show z ∈ G x c from (memG _ _ _).mpr ⟨zx,zc.le⟩)
    have := pair_outer xd mz mc (adj_ne zc)
    omega
  obtain ⟨w,mw,wout⟩ : ∃ w ∈ G x d, w ∉ G x c := by
    by_contra! fail
    exact diff (eq_of_subset_of_card_le (show G x d ⊆ G x c from fail) (by omega)).symm
  obtain ⟨u,ux,_,deepu,uc,ud⟩ :=
    third_deep hc hd xc xd (by omega) (.inl narrow) mw wout
  have a := pair_hits hc hd (adj_ne cd) uc.le ud.le
  have ok : V C u = 1 := ite_eq_left ⟨deepu,a,adj_excess cover hc hd uc ud cd⟩
  have mem : u ∈ N x := by simp [N,mem_sphere3,ux]
  have recpt : V C u ≤ A (V C) x :=
    single_le_sum (f:=V C) (fun y _ => V_pos C y) mem
  rwa [ok] at recpt

/-- At centre distance three the two inward moves give distinct deposits. -/
private lemma two_receipts {C : Finset W} (cover : IsCovering 2 C) {x c d : W}
    (hc : c ∈ C) (hd : d ∈ C) (xc : hammingDist x c = 1) (xd : hammingDist x d = 2)
    (four : t C x = 4) (cd : hammingDist c d = 3) : 2 ≤ A (F C) x := by
  have per (w : W) (mw : w ∈ G x d) : ∃ u, hammingDist u x = 1 ∧
      hammingDist u w = 1 ∧ F C u = 1 := by
    obtain ⟨wx,wd0⟩ := (memG _ _ _).mp mw
    have wd : hammingDist w d = 1 := by
      have := hammingDist_triangle x w d
      have := flip wx
      omega
    have wout : w ∉ G x c := by
      intro m
      have := ((memG _ _ _).mp m).2
      have h := hammingDist_triangle c w d
      rw [hammingDist_comm c w] at h
      omega
    obtain ⟨u,ux,uw,deepu,uc,ud⟩ :=
      third_deep hc hd xc xd four.le (.inr cd.ge) mw wout
    refine ⟨u,ux,uw,?_⟩
    have a := pair_hits hc hd (hammingDist_pos.mp (by omega)) uc.le ud.le
    have mu : u ∉ C := fun m => by have := deep deepu m; simp at this
    have wide : 4 ≤ t C u := by
      by_contra! low
      have := close_pair mu hc hd uc.le ud.le (by omega)
      omega
    refine ite_eq_left ⟨deepu,a,wide,?_⟩
    by_cases hn : hits C 2 u = 2 ∧ t C u = 4 ∧ A (excess C) u = 2
    · have z := square_receipt cover hc hd cd xc wd (flip wx) (flip ux) (flip uw) uc hn.2.2
      exact .inr (.inr (.inr (ite_eq_left ⟨deepu,hn.1,hn.2.1,hn.2.2,z⟩)))
    · omega
  obtain ⟨w,z,wz,pair⟩ := card_eq_two.mp (cardG (.inr xd))
  have mw : w ∈ G x d := by simp [pair]
  have mz : z ∈ G x d := by simp [pair]
  obtain ⟨u,ux,uw,fu⟩ := per w mw
  obtain ⟨v,vx,vz,fv⟩ := per z mz
  have uv : u ≠ v := by
    rintro rfl
    exact wz (unique_third ux (flip uw) ((memG _ _ _).mp mw).1
      (flip vz) ((memG _ _ _).mp mz).1)
  have bound := A_pair (F_pos C) ux vx uv
  omega

private lemma centre_bill {C : Finset W} {c : W} (mc : c ∈ C) :
    debit C c ≤ 408 * (H C c - 1) + 128 * outer C c := by
  have per (d : W) (md : d ∈ C.erase c) :
      (∑ y ∈ N c, price c d * hit 2 y d) ≤
        408 * hit 1 c d + 128 * (hit 2 c d - hit 1 c d) := by
    have pos := hammingDist_pos.mpr (mem_erase.mp md).1.symm
    rw [← mul_sum]
    change price c d * A (fun y => hit 2 y d) c ≤ _
    rw [hit_sum]
    unfold price hit
    split_ifs <;> omega
  have e1 : ∑ d ∈ C.erase c, hit 1 c d = H C c - 1 := by
    have := sum_erase_add _ (hit 1 c) mc
    have one : hit 1 c c = 1 := by simp [hit]
    unfold H hits
    omega
  have e2 : ∑ d ∈ C.erase c, hit 2 c d = hits C 2 c - 1 := by
    have := sum_erase_add _ (hit 2 c) mc
    have one : hit 2 c c = 1 := by simp [hit]
    unfold hits
    omega
  have s := sum_le_sum per
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,e1,e2] at s
  simp only [debit,bill,ite_eq_left mc]
  rw [sum_comm]
  unfold outer
  omega

private lemma shell_pair {c d : W} (cd : hammingDist c d = 2) :
    A2 (fun y => hit 2 y d - hit 1 y d) c = 41 := by
  have eq : sphere3 c 2 ∩ sphere3 d 2 =
      (sphere3 c 2).filter (fun y => hammingDist y d = 2) := by
    ext y
    simp [mem_sphere3]
  have size := card_sphere3_inter c d 2 2
  rw [eq,cd,card_filter] at size
  have val : shellInterVol3 12 2 2 2 = 41 := by decide
  rw [val] at size
  have per (y : W) : hit 2 y d - hit 1 y d =
      if hammingDist y d = 2 then (1:ℤ) else 0 := by
    unfold hit
    split_ifs <;> omega
  unfold A2
  simp_rw [per]
  exact_mod_cast size

/-- Low deep points can charge only distance-two centre pairs. -/
private lemma centre_L {C : Finset W} (cover : IsCovering 2 C) {c : W} (mc : c ∈ C) :
    A2 (L C) c ≤ 41 * outer C c := by
  have bound (y : W) (my : y ∈ sphere3 c 2) :
      L C y ≤ ∑ d ∈ C, (hit 2 c d - hit 1 c d) * (hit 2 y d - hit 1 y d) := by
    have yc := (mem_sphere3 _ _ _).mp my
    let f (d : W) := (hit 2 c d - hit 1 c d) * (hit 2 y d - hit 1 y d)
    have pos (d : W) : 0 ≤ f d := by
      unfold f hit
      split_ifs <;> omega
    unfold L
    split
    · next al =>
        have ny : y ∉ C := fun m => by have := deep al.1 m; simp at this
        have eq (d : W) (md : d ∈ C.erase c) : f d = hit 2 y d := by
          obtain ⟨diff,mem⟩ := mem_erase.mp md
          have yd := deep al.1 mem
          by_cases h : hammingDist y d = 2
          · have cd := close_pair ny mc mem yc.le h.le al.2.1.le
            have cp := hammingDist_pos.mpr diff.symm
            have far : hammingDist c d ≠ 1 := by
              intro one
              have := adj_excess cover mc mem yc h one
              omega
            unfold f hit
            split_ifs <;> omega
          · unfold f hit
            split_ifs <;> omega
        have id := sum_erase_add _ (hit 2 y) mc
        have unit : hit 2 y c = 1 := by simp [hit,yc]
        have eqs : ∑ d ∈ C.erase c, f d = excess C y := by
          rw [sum_congr rfl eq]
          unfold excess hits
          rw [← id,unit,add_sub_cancel_right]
        rw [← eqs]
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun d _ _ => pos d)
    · exact sum_nonneg fun d _ => pos d
  apply le_trans (sum_le_sum bound)
  unfold outer H hits
  rw [sum_comm,← sum_sub_distrib,mul_sum]
  refine le_of_eq (sum_congr rfl fun d _ => ?_)
  rw [← mul_sum]
  change _ * A2 (fun y => hit 2 y d - hit 1 y d) c = _
  by_cases cd : hammingDist c d = 2
  · rw [shell_pair cd,mul_comm]
  · have zero : hit 2 c d - hit 1 c d = 0 := by unfold hit; split_ifs <;> omega
    rw [zero,zero_mul,mul_zero]

private lemma centre_case {C : Finset W} (cover : IsCovering 2 C) {x : W} (hx : x ∈ C) :
    32 * excess C x - 20 * slack C x ≤ net C x := by
  have high : 0 < H C x :=
    lt_of_lt_of_le (by decide) (hits_le hx (show hammingDist x x ≤ 1 by simp))
  have e : excess C x = H C x + outer C x - 1 := by unfold excess outer; omega
  have lp : L C x = 0 := ite_eq_right (by omega)
  have pp : P C x = 0 := ite_eq_right (by have := tc hx; omega)
  have qp : Q C x = 0 := ite_eq_right (by have := tc hx; omega)
  have vp : V C x = 0 := ite_eq_right (by omega)
  have fp : F C x = 0 := ite_eq_right (by omega)
  have zp : Z C x = 0 := ite_eq_right (by omega)
  have up : U C x = 0 := ite_eq_right (by omega)
  have ind : chi C x = 1 := ite_eq_left hx
  have t1 : T C x = 1 := ite_eq_left high
  simp only [slack,net,ind,lp,pp,qp,vp,fp,zp,up,t1,tc hx]
  linarith only [credit_pos C x,centre_L cover hx,centre_bill hx,e,outer_pos C x]

private lemma near_credit {C : Finset W} {x c : W} (xc : hammingDist x c = 1) :
    bill C c x ≤ credit C x := by
  have mem : c ∈ N x := by simp [N,mem_sphere3,flip xc]
  exact single_le_sum (f:=fun y => bill C y x) (fun y _ => bill_pos C y x) mem

private lemma credit_pair {C : Finset W} {x c d : W}
    (xc : hammingDist x c = 1) (xd : hammingDist x d = 1) (cd : c ≠ d) :
    bill C c x + bill C d x ≤ credit C x :=
  A_pair (f:=fun y => bill C y x) (fun y => bill_pos C y x) (flip xc) (flip xd) cd

private lemma erase_excess {C : Finset W} {x c : W} (mc : c ∈ C)
    (xc : hammingDist x c = 1) :
    ∑ d ∈ C.erase c, hit 2 x d = excess C x := by
  have id := sum_erase_add _ (hit 2 x) mc
  have unit : hit 2 x c = 1 := by simp [hit,xc]
  unfold excess hits
  rw [← id,unit,add_sub_cancel_right]

private lemma close_credit {C : Finset W} {x c : W} (mc : c ∈ C)
    (xc : hammingDist x c = 1)
    (all : ∀ d ∈ C, hammingDist x d ≤ 2 → hammingDist c d ≤ 2) :
    17 * excess C x ≤ bill C c x := by
  rw [← erase_excess mc xc,mul_sum,bill,ite_eq_left mc]
  refine sum_le_sum fun d md => ?_
  have pos := hammingDist_pos.mpr (mem_erase.mp md).1.symm
  have := all d (mem_erase.mp md).2
  unfold price hit
  split_ifs <;> omega

private lemma distinct_inner {C : Finset W} {x c d : W} (mc : c ∈ C) (md : d ∈ C)
    (xc : hammingDist x c = 1) (cd : c ≠ d) (one : H C x = 1) :
    2 ≤ hammingDist x d := by
  have sub : ({c,d} : Finset W) ⊆ C := by simp [mc,md,insert_subset_iff]
  have h : ∑ z ∈ ({c,d} : Finset W), hit 1 x z ≤ H C x :=
    sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hit_pos _ _ _)
  rw [sum_pair cd,one] at h
  unfold hit at h
  split_ifs at h <;> omega

/-- Two outer centres adjacent to the same inner centre would have the
same pair of inward moves on a three-neighbour configuration. -/
private lemma unique_outer {C : Finset W} {x c d e : W}
    (mc : c ∈ C) (md : d ∈ C) (me : e ∈ C)
    (xc : hammingDist x c = 1) (xd : hammingDist x d = 2) (xe : hammingDist x e = 2)
    (cd : hammingDist c d = 1) (ce : hammingDist c e = 1) (thin : t C x ≤ 3) : d = e := by
  obtain ⟨z,zx,zc,_⟩ := third xc
  have mz : z ∈ nearby C x := G_near mc ((memG _ _ _).mpr ⟨zx,zc.le⟩)
  have ex (y : W) (xy : hammingDist x y = 2) (cy : hammingDist c y = 1) :
      z ∉ G x y := by
    intro m
    have m' : c ∈ G x y := (memG _ _ _).mpr ⟨flip xc,cy.le⟩
    have := pair_outer xy m m' (adj_ne zc)
    omega
  have p (y : W) (my : y ∈ C) (xy : hammingDist x y = 2) (cy : hammingDist c y = 1) :
      G x y = (nearby C x).erase z := by
    apply eq_of_subset_of_card_le
    · intro v mv
      exact mem_erase.mpr ⟨fun eq => ex y xy cy (eq ▸ mv),G_near my mv⟩
    · rw [card_erase_of_mem mz,cardG (.inr xy)]
      rw [t_card] at thin
      omega
  by_contra ne
  exact outer_distinct xd xe ne ((p d md xd cd).trans (p e me xe ce).symm)

/-- The discount from the full price is at most one payment of 15,
and a point in V pays that amount. -/
private lemma single_near {C : Finset W} (cover : IsCovering 2 C) {x c : W}
    (hx : x ∉ C) (mc : c ∈ C) (xc : hammingDist x c = 1)
    (one : H C x = 1) (thin : t C x ≤ 3) :
    32 * excess C x ≤ credit C x + 15 * (P C x * A (V C) x) := by
  let s := C.erase c
  let bad := fun d => hammingDist x d ≤ 2 ∧ hammingDist c d = 1
  have per (d : W) (md : d ∈ s) : 32 * hit 2 x d ≤
      price c d * hit 2 x d + 15 * (if bad d then (1:ℤ) else 0) := by
    obtain ⟨diff,mem⟩ := mem_erase.mp md
    have pos := hammingDist_pos.mpr diff.symm
    have lim : hammingDist x d ≤ 2 → hammingDist c d ≤ 2 :=
      fun xd => close_pair hx mc mem (by omega) xd thin
    unfold price hit bad
    split_ifs <;> omega
  have h := sum_le_sum per
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  have val : ∑ d ∈ s, hit 2 x d = excess C x := erase_excess mc xc
  have b : ∑ d ∈ s, price c d * hit 2 x d = bill C c x := (ite_eq_left mc).symm
  rw [val,b] at h
  have recpt : (∑ d ∈ s, if bad d then (1:ℤ) else 0) ≤ P C x * A (V C) x := by
    by_cases any : ∃ d ∈ s, bad d
    · obtain ⟨d,md,bd⟩ := any
      obtain ⟨diff,mem⟩ := mem_erase.mp md
      have xd := le_antisymm bd.1 (distinct_inner mc mem xc diff.symm one)
      have single : s.filter bad = {d} := by
        ext e
        rw [mem_filter,mem_singleton]
        constructor
        · rintro ⟨me,be⟩
          obtain ⟨diff',mem'⟩ := mem_erase.mp me
          have xe := le_antisymm be.1 (distinct_inner mc mem' xc diff'.symm one)
          exact unique_outer mc mem' mem xc xe xd be.2 bd.2 thin
        · rintro rfl
          exact ⟨md,bd⟩
      have vv := one_receipt cover mc mem xc xd thin bd.2
      have three := (deep_receipt cover mc mem xc xd (by omega) (.inl thin)).1
      have o : 1 ≤ outer C x := by
        have := pair_hits mc mem diff.symm (x:=x) (by omega) xd.le
        unfold outer
        omega
      have px : P C x = 1 := ite_eq_left ⟨one,le_antisymm thin three,o⟩
      simpa [single,px] using vv
    · push Not at any
      have zero : (∑ d ∈ s, if bad d then (1:ℤ) else 0) = 0 :=
        sum_eq_zero fun d md => ite_eq_right (any d md)
      rw [zero]
      exact mul_nonneg (by unfold P; split <;> omega) (A_nonneg (V_pos C) x)
  have := near_credit (C:=C) xc
  omega

private lemma near_case {C : Finset W} (cover : IsCovering 2 C) {x : W}
    (hx : x ∉ C) (high : 0 < H C x) :
    32 * excess C x - 20 * slack C x ≤ net C x := by
  obtain ⟨c,mc,dc⟩ := H_witness high
  have xc := nonc hx mc dc
  have db : debit C x = 0 := by simp [debit,bill,hx]
  have lp : L C x = 0 := ite_eq_right (by omega)
  have vp : V C x = 0 := ite_eq_right (by omega)
  have fp : F C x = 0 := ite_eq_right (by omega)
  have zp : Z C x = 0 := ite_eq_right (by omega)
  have up : U C x = 0 := ite_eq_right (by omega)
  have ind : chi C x = 0 := ite_eq_right hx
  have t1 : T C x = 1 := ite_eq_left high
  have op := outer_pos C x
  have paid := credit_pos C x
  have last := mul_nonneg (show 0 ≤ P C x by unfold P; split <;> omega)
    (A_nonneg (V_pos C) x)
  have more := mul_nonneg (show 0 ≤ Q C x by unfold Q; split <;> omega)
    (A_nonneg (F_pos C) x)
  have ex : excess C x = H C x + outer C x - 1 := by unfold excess outer; omega
  simp only [net,ind,db,lp,vp,fp,zp,up,zero_mul,sub_zero,add_zero,mul_zero]
  rcases (show t C x ≤ 3 ∨ t C x = 4 ∨ 5 ≤ t C x by omega) with thin | four | wide
  · have sl : 0 ≤ slack C x := by
      have b := card_le_card (G_near (x:=x) mc)
      rw [cardG (.inl xc)] at b
      have low : 2 ≤ t C x := by rw [t_card]; omega
      simp only [slack,t1]
      by_cases eq : t C x = 3
      · rw [eq]
        linarith only [high]
      have o : outer C x = 0 := by
        by_contra ne
        obtain ⟨d,md,xd⟩ := outer_witness (show 0 < outer C x by omega)
        have := (deep_receipt cover mc md xc xd (by omega) (.inl thin)).1
        omega
      rw [show t C x = 2 by omega]
      linarith only [ex,o]
    by_cases one : H C x = 1
    · have := single_near cover hx mc xc one thin
      omega
    have e : H C x = ((C.filter fun y => hammingDist x y ≤ 1).card : ℤ) := by
      simp [H,hits,hit]
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (C.filter fun y =>
        hammingDist x y ≤ 1).card by omega)
    obtain ⟨mu,du⟩ := mem_filter.mp hu
    obtain ⟨mv,dv⟩ := mem_filter.mp hv
    have xu := nonc hx mu du
    have xv := nonc hx mv dv
    have total := credit_pair (C:=C) xu xv uv
    have bu := close_credit mu xu (fun d md xd => close_pair hx mu md (by omega) xd thin)
    have bv := close_credit mv xv (fun d md xd => close_pair hx mv md (by omega) xd thin)
    omega
  · have sl : slack C x = excess C x + H C x - 1 := by
      rw [slack,t1,four]
      ring
    by_cases all : ∀ d ∈ C, hammingDist x d ≤ 2 → hammingDist c d ≤ 2
    · have := (close_credit mc xc all).trans (near_credit xc)
      omega
    push Not at all
    obtain ⟨d,md,xd0,far⟩ := all
    have := hammingDist_triangle c x d
    have := flip xc
    have xd : hammingDist x d = 2 := by omega
    have cd : hammingDist c d = 3 := by omega
    have ok := two_receipts cover mc md xc xd four cd
    have rq := mul_le_mul_of_nonneg_left ok op
    rw [show Q C x = outer C x from ite_eq_left ⟨high,four⟩]
    omega
  · have e := E_pos cover x
    have prod := mul_nonneg (show 0 ≤ t C x - 5 by omega) e
    rw [slack,t1]
    linarith only [paid,last,more,e,prod,high]

private lemma deep_numbers (a k m q p r l j : ℤ)
    (many : 2 ≤ a) (modq : q = 4*a + 3*k - 24)
    (degree : 3 ≤ m) (degmax : m ≤ 2*a)
    (pp : 0 ≤ p) (pr : 0 ≤ r) (pl : 0 ≤ l) (pj : 0 ≤ j)
    (sum : p+r ≤ q-2*a+m) (pt : p ≤ m)
    (thin : m = 3 → a ≤ 3 ∧ p ≤ 2 ∧ r = 0)
    (low : m = 3 → q < 4 → l = (a-1)*a)
    (small : q < 4 → p = 0)
    (exc : a = 2 → m = 4 → q = 2 → 6*r ≤ 8 + 4*j) :
    32*(a-1) - 20*(q + (m-3)*(a-1) - 1) ≤ 6*l - 15*p - 6*r + 4*j := by
  rcases (show m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with h|h|h
  · obtain ⟨ha,hp,hr⟩ := thin h
    by_cases bad : q < 4
    · have eq := low h bad
      have z := small bad
      rcases (show a = 2 ∨ a = 3 by omega) with e|e <;>
        rw [e] at eq <;> rw [h] <;> omega
    · rcases (show a = 2 ∨ a = 3 by omega) with e|e <;> rw [h] <;> omega
  · rw [h]
    by_cases two : a = 2
    · have al : q = 2 ∨ q = 5 ∨ 8 ≤ q := by omega
      rcases al with e|e|e
      · have := exc two h e
        have := small (by omega)
        omega
      · omega
      · omega
    · have qa : a ≤ q := by
        by_cases three : a = 3 <;> omega
      omega
  · by_cases e : m = 5
    · rw [e]
      omega
    · have strong := mul_nonneg (show 0 ≤ m-6 by omega) (show 0 ≤ a-1 by omega)
      have b : 15*p + 6*r ≤ 15*q := by omega
      have pos : 0 ≤ q := by omega
      linarith only [b,pl,pj,strong,many,pos]

private lemma P_bound (C : Finset W) (y : W) : P C y ≤ T C y := by
  unfold P T
  split_ifs <;> omega

private lemma PQ_bound {C : Finset W} (cover : IsCovering 2 C) (y : W) :
    P C y + Q C y ≤ residue C y := by
  have op := outer_pos C y
  have pos := residue_pos cover y
  by_cases high : 0 < H C y
  · have e : residue C y = outer C y := by
      unfold residue excess outer T
      rw [ite_eq_left high]
      omega
    unfold P Q
    split_ifs <;> omega
  · unfold P Q
    split_ifs <;> omega

private lemma thin_P {C : Finset W} {x : W} (hx : H C x = 0)
    (thin : t C x = 3) : A (P C) x ≤ 2 := by
  have bound := A_mono (P_bound C) x
  change A (P C) x ≤ t C x at bound
  by_contra! high
  have eq : ∑ y ∈ N x, P C y = ∑ y ∈ N x, T C y :=
    show A (P C) x = t C x by omega
  have same := (sum_eq_sum_iff_of_le (fun y (_ : y ∈ N x) => P_bound C y)).mp eq
  have un : A (H C) x = t C x := by
    refine sum_congr rfl fun y my => ?_
    have v := same y my
    have ih : 0 ≤ H C y := hits_pos _ _ _
    unfold P T at v
    unfold T
    split_ifs at * <;> omega
  rw [deep_H hx] at un
  omega

private lemma deep_case {C : Finset W} (cover : IsCovering 2 C) {x : W}
    (hx : H C x = 0) : 32 * excess C x - 20 * slack C x ≤ net C x := by
  have out : x ∉ C := fun m => by have := deep hx m; simp at this
  have db : debit C x = 0 := by simp [debit,bill,out]
  have px : P C x = 0 := ite_eq_right (by omega)
  have qx : Q C x = 0 := ite_eq_right (by omega)
  have ind : chi C x = 0 := ite_eq_right out
  have t0 : T C x = 0 := ite_eq_right (by omega)
  have paid := credit_pos C x
  have a1 : 1 ≤ hits C 2 x := by have := E_pos cover x; unfold excess at this; omega
  obtain ⟨k,modq⟩ := deep_q hx
  have q0 := A_nonneg (E_pos cover) x
  simp only [net,ind,db,px,qx,t0,zero_mul,sub_zero,add_zero,slack,one_mul,hx,deep_shell hx]
  by_cases one : hits C 2 x = 1
  · have l0 : L C x = 0 := ite_eq_right (by omega)
    have v0 : V C x = 0 := ite_eq_right (by omega)
    have f0 : F C x = 0 := ite_eq_right (by omega)
    have u0 : U C x = 0 := ite_eq_right (by omega)
    have e0 : excess C x = 0 := by unfold excess; omega
    have au : A (U C) x ≤ A (excess C) x := by
      exact A_mono (fun y => by
        have := E_pos cover y
        unfold U excess
        unfold excess at this
        split <;> omega) x
    rw [l0,v0,f0,u0,e0]
    unfold Z
    split <;> omega
  have many : 2 ≤ hits C 2 x := by omega
  have z0 : Z C x = 0 := ite_eq_right (by omega)
  have pq := A_mono (PQ_bound cover) x
  have s : A (P C) x + A (Q C) x ≤
      A (excess C) x - 2 * hits C 2 x + t C x := by
    rw [← deep_residue hx]
    simpa only [A,sum_add_distrib] using pq
  have ap := A_nonneg (f:=P C) (fun y => by unfold P; split <;> omega) x
  have aq := A_nonneg (f:=Q C) (fun y => by
    have := outer_pos C y
    unfold Q
    split <;> omega) x
  have pp := mul_nonneg (V_pos C x) ap
  have pr := mul_nonneg (F_pos C x) aq
  have pl := mul_nonneg (show 0 ≤ L C x by
    have := E_pos cover x
    unfold L
    split <;> omega) (show 0 ≤ hits C 2 x by omega)
  have pj := mul_nonneg (show 0 ≤ U C x by unfold U; split <;> omega)
    (A_nonneg (Z_pos C) x)
  have vp : V C x * A (P C) x ≤ A (P C) x := by
    unfold V
    split <;> omega
  have fr : F C x * A (Q C) x ≤ A (Q C) x := by
    unfold F
    split <;> omega
  have tm : t C x ≤ 2 * hits C 2 x := by
    rw [← deep_H hx]
    exact A_mono (T_le_H C) x
  have pt : A (P C) x ≤ t C x := A_mono (P_bound C) x
  have arith := deep_numbers (hits C 2 x) k (t C x) (A (excess C) x)
    (V C x * A (P C) x) (F C x * A (Q C) x) (L C x * hits C 2 x)
    (U C x * A (Z C) x) many modq (deep_pair hx many) tm pp pr pl pj
    (by omega) (vp.trans pt)
    (fun thin => ⟨deep_three hx thin,vp.trans (thin_P hx thin),
      by have off : F C x = 0 := ite_eq_right (by omega)
         rw [off,zero_mul]⟩)
    (fun thin small => by
      have on : L C x = excess C x := ite_eq_left ⟨hx,thin,many,small⟩
      rw [on,excess])
    (fun small => by
      have off : V C x = 0 := ite_eq_right (by omega)
      rw [off,zero_mul])
    (fun a m q => by
      by_cases u : U C x = 1
      · have good : 1 ≤ A (Z C) x := by unfold U at u; split at u <;> omega
        rw [u,one_mul]
        omega
      · have off : F C x = 0 := ite_eq_right (by omega)
        rw [off,zero_mul]
        omega)
  rw [z0]
  unfold excess at *
  linarith only [arith,paid]

private lemma compare_pairs {C : Finset W} (cover : IsCovering 2 C) :
    8 * (∑ x, excess C x) ≤ 5 * (∑ x, slack C x) := by
  have each (x : W) : 32 * excess C x - 20 * slack C x ≤ net C x := by
    by_cases mc : x ∈ C
    · exact centre_case cover mc
    by_cases hi : 0 < H C x
    · exact near_case cover mc hi
    · exact deep_case cover (le_antisymm (le_of_not_gt hi) (hits_pos _ _ _))
  have comp := sum_le_sum (s:=univ) (fun x _ => each x)
  rw [total_net,sum_sub_distrib,← mul_sum,← mul_sum] at comp
  omega

/-- Every ternary radius-two covering of length twelve has at least 1,926 words. -/
public theorem lower_12_2 : LowerBound 3 12 2 1926 := by
  intro C cover
  have h := compare_pairs cover
  rw [total_slack,total_excess] at h
  omega

end LeapsInBounds.Proofs.TernaryCoveringTwelvePairs
