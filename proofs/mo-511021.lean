import OMAStatements.S_mo_511021
import Mathlib

/-!
# The sharp convergence rate of the iterated harmonic constants

For the constants in the registered question, r²(1-C_r) tends to 1/2.
The first nonconstant increment gives the leading term. The second
entry of each row equals (r+2)H_(r+2) and controls all remaining terms.

Source: https://mathoverflow.net/questions/511021
The qualitative convergence was previously proved in project PR #141584.
-/

namespace OMA.HarmonicDepth
open OMA.S_mo_511021 Filter Finset
open scoped Topology

theorem increment (r n : ℕ) :
    partialSum r (n+1) = partialSum r n + (M r n)⁻¹ := by
  simp [partialSum, sum_range_succ]

theorem nextRow (r n : ℕ) : M (r+1) n = M r n * partialSum r (n+1) := rfl

@[simp] theorem entryZero (r : ℕ) : M r 0 = 1 := by
  induction r with
  | zero => simp [M]
  | succ r ih => simp [M, ih]

@[simp] theorem sumOne (r : ℕ) : partialSum r 1 = 1 := by simp [partialSum]

theorem entryPos (r n : ℕ) : 0 < M r n := by
  induction r generalizing n with
  | zero => simp [M]; positivity
  | succ r ih =>
    rw [nextRow]
    apply mul_pos (ih _)
    unfold partialSum
    exact sum_pos (fun i _ => inv_pos.mpr (ih i)) ⟨0, mem_range.mpr (by omega)⟩

theorem sumMono (r : ℕ) : Monotone (partialSum r) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [increment]
  exact le_add_of_nonneg_right (inv_nonneg.mpr (entryPos r n).le)

theorem entryOne (r : ℕ) : M r 1 = (r:ℝ)+2 := by
  induction r with
  | zero => norm_num [M]
  | succ r ih =>
    rw [nextRow,increment,sumOne,ih]
    push_cast
    field_simp
    <;> ring

theorem entries_compare (r n k : ℕ) (hk : k ≤ n) :
    ((k:ℝ)+1) * M r n ≥ ((n:ℝ)+1) * M r k := by
  induction r with
  | zero => simp [M, mul_comm]
  | succ r ih =>
    rw [nextRow, nextRow r k, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul ih (sumMono r (Nat.succ_le_succ hk))
      (by simpa [partialSum] using (sum_nonneg (s := range (k+1))
        (fun i _ => (inv_pos.mpr (entryPos r i)).le)))
      (mul_nonneg (by positivity) (entryPos r n).le)

theorem entryTwo (r : ℕ) : M r 2 = ((r:ℝ)+2) * (harmonic (r+2) : ℝ) := by
  induction r with
  | zero => norm_num [M, harmonic_succ, harmonic_zero]
  | succ r ih =>
    have hi := entryPos r 2
    rw [nextRow, increment r 2, increment r 1, sumOne, entryOne]
    rw [show r+1+2=r+2+1 by omega,harmonic_succ]
    push_cast
    have hR : (r:ℝ)+2 ≠ 0 := by positivity
    have hS : (r:ℝ)+2+1 ≠ 0 := by positivity
    field_simp [hi.ne',hR,hS]
    nlinarith [ih, congrArg (fun z : ℝ => z * ((r:ℝ)+2)) ih]

end OMA.HarmonicDepth

namespace OMA.HarmonicDepth
open OMA.S_mo_511021 Filter Finset
open scoped Topology

noncomputable def defect (x : ℝ) := Real.log (1+x) - x/(1+x)

theorem defect_prime {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt defect (x/(1+x)^2) x := by
  have hn : 1+x ≠ 0 := by positivity
  have hA := (hasDerivAt_id x).const_add 1
  convert (hA.log hn).sub ((hasDerivAt_id x).div hA hn) using 1 <;> try rfl
  simp only [id_eq, Pi.div_apply] at *
  field_simp [hn] <;> ring

/-- Integrating the bounds on the derivative of the logarithmic quadrature error. -/
theorem defect_sandwich {x : ℝ} (hx : 0 ≤ x) :
    (x/(1+x))^2/2 ≤ defect x ∧ defect x ≤ x^2/2 := by
  have derivLo (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt (fun z => defect z - (z/(1+z))^2/2) (y^2/(1+y)^3) y := by
    have hn : 1+y ≠ 0 := by positivity
    have hA := (hasDerivAt_id y).const_add 1
    convert (defect_prime hy).sub ((((hasDerivAt_id y).div hA hn).pow 2).div_const 2) using 1 <;> try rfl
    simp only [id_eq, Pi.div_apply] at *
    field_simp [hn] <;> ring_nf <;> field_simp [hn] <;> ring
  have derivHi (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt (fun z => z^2/2 - defect z) (y^2*(2+y)/(1+y)^2) y := by
    have hn : 1+y ≠ 0 := by positivity
    convert (((hasDerivAt_id y).pow 2).div_const 2).sub (defect_prime hy) using 1 <;> try rfl
    simp only [id_eq, Pi.div_apply] at *
    field_simp [hn] <;> ring
  have mono {f g : ℝ → ℝ} (hd : ∀ y, 0 ≤ y → HasDerivAt f (g y) y)
      (hn : ∀ y, 0 ≤ y → 0 ≤ g y) : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt
    · exact fun y hy => hn y (interior_subset hy)
  have l := mono derivLo (fun y hy => by positivity) (Set.mem_Ici.mpr (le_refl 0))
    (Set.mem_Ici.mpr hx) hx
  have u := mono derivHi (fun y hy => by positivity) (Set.mem_Ici.mpr (le_refl 0))
    (Set.mem_Ici.mpr hx) hx
  simp [defect] at l u ⊢
  exact ⟨by linarith, by linarith⟩

theorem defect_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ defect x :=
  le_trans (by positivity) (defect_sandwich hx).1

noncomputable def relativeStep (r n : ℕ) := (M r n)⁻¹ / partialSum r n

theorem sum_one_le (r n : ℕ) (hn : 1 ≤ n) : 1 ≤ partialSum r n := by
  simpa using sumMono r hn

theorem relativeStep_le (r n : ℕ) (hn : 1 ≤ n) :
    0 ≤ relativeStep r n ∧ relativeStep r n ≤ (M r n)⁻¹ := by
  have hS := sum_one_le r n hn
  have hM := entryPos r n
  constructor
  · exact div_nonneg (inv_pos.mpr hM).le (by linarith)
  · exact div_le_self (inv_pos.mpr hM).le hS

noncomputable def sumDefect (r N : ℕ) :=
    1 + Real.log (partialSum r (N+1)) - partialSum (r+1) (N+1)

@[simp] theorem sumDefect_zero (r : ℕ) : sumDefect r 0 = 0 := by simp [sumDefect]

theorem sumDefect_succ (r N : ℕ) :
    sumDefect r (N+1) = sumDefect r N + defect (relativeStep r (N+1)) := by
  let n := N+1
  let s := partialSum r n
  let a := (M r n)⁻¹
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (sum_one_le r n hn)
  have ha : 0 < a := inv_pos.mpr (entryPos r n)
  have hs' : 0 < s+a := add_pos hs ha
  have hr : 0 < 1+a/s := by positivity
  have hlog : Real.log (s+a) = Real.log s + Real.log (1+a/s) := by
    rw [← Real.log_mul hs.ne' hr.ne']; congr 1; field_simp
  change 1 + Real.log (partialSum r (n+1)) - partialSum (r+1) (n+1) =
    1 + Real.log s - partialSum (r+1) n + (Real.log (1+a/s) - (a/s)/(1+a/s))
  rw [increment (r+1) n, nextRow, mul_inv_rev, increment r n]
  change 1+Real.log (s+a)-(partialSum (r+1) n+(s+a)⁻¹*a) = _
  rw [hlog]
  have hrat : (s+a)⁻¹*a = (a/s)/(1+a/s) := by field_simp
  rw [hrat]; ring

end OMA.HarmonicDepth

namespace OMA.HarmonicDepth
open OMA.S_mo_511021 Filter Finset
open scoped Topology

noncomputable def firstLoss (r : ℕ) := defect (((r:ℝ)+2)⁻¹)
noncomputable def tailBound (r : ℕ) := 9/(M r 2)^2

@[simp] theorem sumDefect_one (r : ℕ) : sumDefect r 1 = firstLoss r := by
  rw [show 1=0+1 by rfl, sumDefect_succ]; simp [firstLoss, relativeStep, entryOne]

theorem tail_nonneg (r : ℕ) : 0 ≤ tailBound r := by unfold tailBound; positivity

theorem tail_increment (r k : ℕ) :
    defect (relativeStep r (k+2)) ≤ tailBound r * (1/((k:ℝ)+1) - 1/((k:ℝ)+2)) := by
  let x := relativeStep r (k+2)
  have hM := entryPos r (k+2)
  have hD := entryPos r 2
  obtain ⟨hx0,hx⟩ := relativeStep_le r (k+2) (by omega)
  have hc := entries_compare r (k+2) 2 (by omega)
  push_cast at hc
  norm_num at hc
  have hfac : 0 < ((k:ℝ)+2)*M r 2 := by positivity
  have hx' : x ≤ 3/(((k:ℝ)+2)*M r 2) := by
    apply hx.trans
    rw [le_div_iff₀ hfac]
    rw [inv_mul_eq_div,div_le_iff₀ hM]
    nlinarith
  have hf' : 0 ≤ 3 / (((k:ℝ)+2)*M r 2) := by positivity
  have hsq := pow_le_pow_left₀ hx0 hx' 2
  calc
    _ ≤ x^2/2 := (defect_sandwich hx0).2
    _ ≤ (3/(((k:ℝ)+2)*M r 2))^2 := by nlinarith [sq_nonneg x]
    _ ≤ tailBound r * (1/((k:ℝ)+1) - 1/((k:ℝ)+2)) := by
      unfold tailBound
      have h1 : 0 < (k:ℝ)+1 := by positivity
      have h2 : 0 < (k:ℝ)+2 := by positivity
      field_simp
      nlinarith [sq_pos_of_pos hD]

theorem finite_window (r k : ℕ) :
    firstLoss r ≤ sumDefect r (k+1) ∧
    sumDefect r (k+1) ≤ firstLoss r + tailBound r*(1-1/((k:ℝ)+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlo := defect_nonneg (relativeStep_le r (k+2) (by omega)).1
    have hup := tail_increment r k
    rw [sumDefect_succ r (k+1)]
    push_cast
    constructor
    · linarith [ih.1]
    · have hk : (k:ℝ)+1+1 = (k:ℝ)+2 := by ring
      rw [hk]
      linarith [ih.2]

noncomputable def lossLimit (r : ℕ) := ⨆ k : ℕ, sumDefect r (k+1)

theorem defect_bounded (r k : ℕ) : sumDefect r (k+1) ≤ firstLoss r+tailBound r := by
  apply (finite_window r k).2.trans
  have hh : 0 ≤ 1/((k:ℝ)+1) := by positivity
  nlinarith [mul_nonneg (tail_nonneg r) hh]

theorem bounded_range (r : ℕ) : BddAbove (Set.range (fun k => sumDefect r (k+1))) := by
  refine ⟨firstLoss r+tailBound r, ?_⟩
  rintro y ⟨k,hk⟩
  rw [← hk]
  exact defect_bounded r k

theorem loss_window (r : ℕ) : firstLoss r ≤ lossLimit r ∧
    lossLimit r ≤ firstLoss r + tailBound r := by
  have hb := bounded_range r
  constructor
  · exact (finite_window r 0).1.trans (le_ciSup hb 0)
  · exact ciSup_le (defect_bounded r)

theorem tendsto_sumDefect (r : ℕ) : Tendsto (sumDefect r) atTop (𝓝 (lossLimit r)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro k
    rw [sumDefect_succ r (k+1)]
    have h := defect_nonneg (relativeStep_le r (k+2) (by omega)).1
    linarith
  · exact bounded_range r

end OMA.HarmonicDepth

namespace OMA.HarmonicDepth
open OMA.S_mo_511021 Filter Finset
open scoped Topology

theorem harmonic_top : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun n => log_add_one_le_harmonic n)
  apply Real.tendsto_log_atTop.comp
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x:=1))

theorem scale_window (r : ℕ) :
    (((r:ℝ)+2)/((r:ℝ)+3))^2 / 2 ≤ ((r:ℝ)+2)^2 * lossLimit r ∧
    ((r:ℝ)+2)^2 * lossLimit r ≤ 1/2 + 9/(harmonic (r+2) : ℝ)^2 := by
  let s : ℝ := (r:ℝ)+2
  let h : ℝ := harmonic (r+2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hp : 0 < s+1 := by positivity
  have hD : M r 2 = s*h := entryTwo r
  have hh : 0 < h := pos_of_mul_pos_right (hD ▸ entryPos r 2) hs.le
  have hw := loss_window r
  have hd := defect_sandwich (inv_pos.mpr hs).le
  have hm : 0 ≤ s^2 := sq_nonneg s
  have h3 : (r:ℝ)+3 = s+1 := by dsimp [s]; ring
  rw [h3]
  constructor
  · calc
      (s/(s+1))^2/2 = s^2 * ((s⁻¹/(1+s⁻¹))^2/2) := by field_simp
      _ ≤ s^2 * lossLimit r := mul_le_mul_of_nonneg_left (hd.1.trans hw.1) hm
  · calc
      s^2 * lossLimit r ≤ s^2 * (s⁻¹^2/2 + tailBound r) :=
        mul_le_mul_of_nonneg_left (hw.2.trans (add_le_add hd.2 le_rfl)) hm
      _ = 1/2+9/h^2 := by unfold tailBound; rw [hD]; field_simp

theorem scaled_loss : Tendsto (fun r : ℕ => ((r:ℝ)+2)^2 * lossLimit r) atTop (𝓝 (1/2)) := by
  have hRatio : Tendsto (fun r : ℕ => ((r:ℝ)+2)/((r:ℝ)+3)) atTop (𝓝 1) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (𝕜:=ℝ) 2 3 1 (d:=1) one_ne_zero
    simpa [add_comm] using h
  have hLow := (hRatio.pow 2).div_const 2
  have hH : Tendsto (fun r : ℕ => (harmonic (r+2) : ℝ)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 2).2 harmonic_top
  have hTail : Tendsto (fun r : ℕ => 9/(harmonic (r+2) : ℝ)^2) atTop (𝓝 0) := by
    have hi := hH.inv_tendsto_atTop
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (9:ℝ))).mul (hi.pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ (fun r => (scale_window r).1) (fun r => (scale_window r).2)
  · simpa using hLow
  · simpa using (tendsto_const_nhds (x := (1/2:ℝ))).add hTail

noncomputable def depthConstant : ℕ → ℝ
  | 0 => Real.eulerMascheroniConstant
  | r+1 => 1 - lossLimit r

theorem rate : Tendsto (fun r : ℕ => (r:ℝ)^2 * (1-depthConstant r)) atTop (𝓝 (1/2)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hRatio : Tendsto (fun r : ℕ => ((r:ℝ)+1)/((r:ℝ)+2)) atTop (𝓝 1) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (𝕜:=ℝ) 1 2 1 (d:=1) one_ne_zero
    simpa [add_comm] using h
  have h := (hRatio.pow 2).mul scaled_loss
  norm_num only [one_pow, one_mul] at h
  apply h.congr'
  filter_upwards with r
  simp only [Nat.cast_succ,depthConstant,sub_sub_cancel]
  have ha : (r:ℝ)+2 ≠ 0 := by positivity
  field_simp

end OMA.HarmonicDepth

namespace OMA.HarmonicDepth
open OMA.S_mo_511021 Filter Finset
open scoped Topology

theorem sum_zero_row (n : ℕ) : partialSum 0 n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [increment,ih,harmonic_succ]; simp [M]

theorem iterLog_top (r : ℕ) : Tendsto (fun n : ℕ => iterLog r (n : ℝ)) atTop atTop := by
  induction r with
  | zero => exact tendsto_natCast_atTop_atTop
  | succ r ih => exact Real.tendsto_log_atTop.comp ih

theorem log_gap_zero {f g : ℕ → ℝ} {c : ℝ} (hg : Tendsto g atTop atTop)
    (hf : ∀ᶠ n in atTop, 0 < f n) (hc : Tendsto (fun n => f n-g n) atTop (𝓝 c)) :
    Tendsto (fun n => Real.log (f n) - Real.log (g n)) atTop (𝓝 0) := by
  have hg' : ∀ᶠ n in atTop, 0 < g n := hg.eventually_gt_atTop 0
  have ht := (tendsto_const_nhds (x:= (1:ℝ))).add (hc.mul hg.inv_tendsto_atTop)
  have hq : Tendsto (fun n => f n/g n) atTop (𝓝 1) := by
    simp only [mul_zero,add_zero] at ht
    apply ht.congr'
    filter_upwards [hg'] with n h
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  rw [Real.log_one] at hl
  apply hl.congr'
  filter_upwards [hf,hg'] with n hF hG
  exact Real.log_div hF.ne' hG.ne'

theorem fixed_depth (r : ℕ) :
    Tendsto (fun n : ℕ => partialSum r n - iterLog (r+1) n) atTop (𝓝 (depthConstant r)) := by
  induction r with
  | zero =>
    simpa only [depthConstant, sum_zero_row,iterLog] using Real.tendsto_harmonic_sub_log
  | succ r ih =>
    have hq : Tendsto (fun n : ℕ => partialSum (r+1) n - Real.log (partialSum r n))
        atTop (𝓝 (1-lossLimit r)) := by
      apply (tendsto_add_atTop_iff_nat 1).mp
      apply ((tendsto_const_nhds (x:= (1:ℝ))).sub (tendsto_sumDefect r)).congr'
      filter_upwards with n
      dsimp [sumDefect]; ring
    have hpos : ∀ᶠ n in atTop, 0 < partialSum r n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact zero_lt_one.trans_le (sum_one_le r n hn)
    have hl := log_gap_zero (iterLog_top (r+1)) hpos ih
    have hah := hq.add hl
    rw [add_zero] at hah
    apply hah.congr'
    filter_upwards with n
    dsimp only [iterLog]
    ring

/-- The leading error term is independent of the value assigned at depth zero. -/
theorem sharp_rate_for_constants (C : ℕ → ℝ)
    (hC : ∀ r : ℕ, 0 < r → Tendsto (fun n : ℕ => partialSum r n - iterLog (r+1) n)
      atTop (𝓝 (C r))) :
    Tendsto (fun r : ℕ => (r:ℝ)^2 * (1-C r)) atTop (𝓝 (1/2)) := by
  apply rate.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [tendsto_nhds_unique (fixed_depth r) (hC r hr)]

theorem depthConstant_top : Tendsto depthConstant atTop (𝓝 1) := by
  have hi : Tendsto (fun r : ℕ => ((r:ℝ)^2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hl := rate.mul hi
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hl
  norm_num only [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hn : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp <;> ring

end OMA.HarmonicDepth

theorem OMA.solution : type_of% @OMA.S_mo_511021.main := by
  exact ⟨OMA.HarmonicDepth.depthConstant, fun r _ => OMA.HarmonicDepth.fixed_depth r,
    OMA.HarmonicDepth.depthConstant_top⟩
