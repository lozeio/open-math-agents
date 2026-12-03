import OMAReductions.R_mo_507347_R2
import Mathlib

noncomputable section
open Polynomial Set
namespace HermiteEnergy

theorem derivative_succ (n : ℕ) :
    derivative (hermite (n + 1)) = (n + 1 : Polynomial ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih]
    rw [derivative_mul]
    simp only [map_add, derivative_natCast, derivative_one, zero_add, zero_mul, zero_add,
      Nat.cast_succ]
    rw [hermite_succ n]
    ring

end HermiteEnergy

noncomputable section
open Polynomial MeasureTheory ProbabilityTheory
namespace HermiteStein

abbrev γ := gaussianReal 0 1

theorem integrable_eval (p : Polynomial ℤ) :
    Integrable (fun x : ℝ => aeval x p) γ := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    simp only [map_add]
    exact ih.add jh
  | monomial n a =>
    have hmem : MemLp (fun x : ℝ => x) n γ := memLp_id_gaussianReal' _ (by simp)
    have hint : Integrable (fun x : ℝ => x ^ n) γ := by
      rw [← integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ n) γ)]
      simpa only [norm_pow] using hmem.integrable_norm_pow'
    simpa [← C_mul_X_pow_eq_monomial, mul_comm] using hint.const_mul (a : ℝ)

def mean (p : Polynomial ℤ) : ℝ := ∫ x : ℝ, aeval x p ∂γ

theorem mean_add (p q : Polynomial ℤ) : mean (p + q) = mean p + mean q := by
  simp only [mean, map_add, integral_add (integrable_eval p) (integrable_eval q)]

theorem mean_sub (p q : Polynomial ℤ) : mean (p - q) = mean p - mean q := by
  simp only [mean, map_sub, integral_sub (integrable_eval p) (integrable_eval q)]

theorem weighted_integrable (p : Polynomial ℤ) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * aeval x p) := by
  have h := integrable_eval p
  rw [γ, gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa only [toReal_gaussianPDF, smul_eq_mul] using h

theorem density_deriv (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1)
    (-x * gaussianPDFReal 0 1 x) x := by
  have he : HasDerivAt (fun z : ℝ => -(z^2)/2) (-x) x := by
    apply (((hasDerivAt_id x).pow 2).neg.div_const 2).congr_deriv
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  apply (he.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)).congr_deriv
  ring

theorem stein (p : Polynomial ℤ) : mean (X * p) = mean (derivative p) := by
  let u := fun x : ℝ => aeval x p
  let u' := fun x : ℝ => aeval x (derivative p)
  let v := gaussianPDFReal 0 1
  let v' := fun x : ℝ => -x * v x
  have hi : Integrable (u * v') := by
    convert (weighted_integrable (X * p)).neg using 1
    ext x
    simp [u, v', v]
    ring
  have hj : Integrable (u' * v) := by
    simpa [u', v, Pi.mul_def, mul_comm] using weighted_integrable (derivative p)
  have hk : Integrable (u * v) := by
    simpa [u, v, Pi.mul_def, mul_comm] using weighted_integrable p
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := u') (v := v) (v' := v')
    (fun x _ => p.hasDerivAt_aeval x) (fun x _ => density_deriv x) hi hj hk
  have hneg : (fun x => u x * v' x) = fun x : ℝ => -(gaussianPDFReal 0 1 x * aeval x (X * p)) := by
    ext x
    simp [u, v', v]
    ring
  rw [hneg, integral_neg, neg_inj] at hparts
  simp only [mean, γ, integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero, smul_eq_mul]
  simpa only [u', v, mul_comm] using hparts

theorem raise (n : ℕ) (p : Polynomial ℤ) :
    mean (hermite (n+1) * p) = mean (hermite n * derivative p) := by
  have hh := stein (hermite n * p)
  rw [derivative_mul, mean_add] at hh
  rw [hermite_succ, sub_mul, mean_sub, mul_assoc, hh]
  ring

end HermiteStein

noncomputable section
open Polynomial
namespace HermiteContractions
open HermiteStein

def product : List ℕ → Polynomial ℤ
  | [] => 1
  | n :: l => hermite n * product l

/-- Each element records the factors after differentiating in one of their total degrees. -/
def lower : List ℕ → List (List ℕ)
  | [] => []
  | n :: l => List.replicate n ((n-1) :: l) ++ (lower l).map (n :: ·)

theorem lower_length (l : List ℕ) : (lower l).length = l.sum := by
  induction l with
  | nil => rfl
  | cons n l ih => simp [lower, ih]

theorem lower_size {l a : List ℕ} (ha : a ∈ lower l) :
    a.sum + 1 = l.sum ∧ a.length = l.length := by
  induction l generalizing a with
  | nil => simp [lower] at ha
  | cons n l ih =>
    simp only [lower, List.mem_append, List.mem_replicate, List.mem_map] at ha
    rcases ha with ⟨hn, rfl⟩ | ⟨b,hb,rfl⟩
    · refine ⟨?_, by simp⟩
      change (n-1 + l.sum) + 1 = n + l.sum
      omega
    · obtain ⟨hs, hl⟩ := ih hb
      refine ⟨?_, by simp [hl]⟩
      change (n+b.sum)+1 = n+l.sum
      omega

theorem derivative_product (l : List ℕ) :
    derivative (product l) = ((lower l).map product).sum := by
  induction l with
  | nil => simp [product, lower]
  | cons n l ih =>
    simp only [product, lower, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, List.map_map, derivative_mul, ih]
    have hd : derivative (hermite n) = (n : Polynomial ℤ) * hermite (n-1) := by
      cases n with
      | zero => simp
      | succ n => simpa only [Nat.succ_sub_one, Nat.cast_succ] using HermiteEnergy.derivative_succ n
    rw [hd]
    simp only [nsmul_eq_mul, product, Function.comp_def]
    rw [List.sum_map_mul_left]
    ring

theorem mean_sum (l : List (Polynomial ℤ)) : mean l.sum = (l.map mean).sum := by
  induction l with
  | nil => simp [mean]
  | cons p l ih => simp [mean_add, ih]

theorem contraction (n : ℕ) (l : List ℕ) :
    mean (product ((n+1) :: l)) = ((lower l).map (fun a => mean (product (n :: a)))).sum := by
  rw [product, raise, derivative_product, ← List.sum_map_mul_left, mean_sum]
  simp [List.map_map, Function.comp_def, product]

def pairings : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => (n+1) * pairings n

theorem pairings_pos (n : ℕ) : 0 < pairings n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ => exact Nat.mul_pos (by omega) ih

theorem bounds (l : List ℕ) : 0 ≤ mean (product l) ∧ mean (product l) ≤ (pairings l.sum : ℝ) := by
  induction l using (measure (fun a : List ℕ => a.sum + a.length)).wf.induction with
  | h l ih =>
    cases l with
    | nil => simp [product, mean, pairings]
    | cons m l =>
      cases m with
      | zero =>
        have hlt : l.sum + l.length < (0 :: l).sum + (0 :: l).length := by simp
        simpa [product, hermite_zero] using ih l hlt
      | succ n =>
        rw [contraction]
        let s := lower l
        by_cases hs : s = []
        · change 0 ≤ (s.map _).sum ∧ (s.map _).sum ≤ _
          simp only [hs, List.map_nil, List.sum_nil, le_refl, true_and]
          positivity
        · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil s hs
          obtain ⟨d,hd⟩ : ∃ d, l.sum = d+1 := by
            have hz := (lower_size ha).1
            exact ⟨a.sum, hz.symm⟩
          have pointwise (b : List ℕ) (hb : b ∈ s) :
              0 ≤ mean (product (n::b)) ∧ mean (product (n::b)) ≤ (pairings (n+d) : ℝ) := by
            obtain ⟨he,hl⟩ := lower_size hb
            have hd' : b.sum = d := by omega
            have hsmall : (n::b).sum + (n::b).length < ((n+1)::l).sum + ((n+1)::l).length := by
              simp only [List.sum_cons, List.length_cons]
              omega
            simpa only [List.sum_cons, hd'] using ih (n::b) hsmall
          constructor
          · apply List.sum_nonneg
            intro z hz
            obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
            exact (pointwise b hb).1
          · calc
              _ ≤ (s.map (fun b => mean (product (n::b)))).length • (pairings (n+d) : ℝ) := by
                apply List.sum_le_card_nsmul
                intro z hz
                obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
                exact (pointwise b hb).2
              _ ≤ (pairings (((n+1)::l).sum) : ℝ) := by
                simp only [s, List.length_map, lower_length, hd, nsmul_eq_mul, List.sum_cons]
                rw [show n+1+(d+1) = (n+d)+2 by omega, pairings, Nat.cast_mul]
                gcongr
                omega

theorem pairings_even_le (j : ℕ) : pairings (2*j) ≤ 2^j * j.factorial := by
  induction j with
  | zero => simp [pairings]
  | succ j ih =>
    rw [Nat.mul_succ, pairings, pow_succ, Nat.factorial_succ]
    calc
      (2*j+1) * pairings (2*j) ≤ (2*(j+1)) * (2^j * j.factorial) :=
        Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

theorem block_moment (k m : ℕ) :
    0 ≤ mean (hermite (2*k) ^ m) ∧
    mean (hermite (2*k) ^ m) ≤ (2 : ℝ)^(k*m) * ((k*m).factorial : ℝ) := by
  have hp (i : ℕ) : product (List.replicate i (2*k)) = hermite (2*k) ^ i := by
    induction i with
    | zero => simp [product]
    | succ i hi => simp [List.replicate_succ, product, hi, pow_succ']
  have hh := bounds (List.replicate m (2*k))
  rw [hp] at hh
  refine ⟨hh.1, hh.2.trans ?_⟩
  simp only [List.sum_replicate, nsmul_eq_mul]
  change (pairings (m*(2*k)) : ℝ) ≤ _
  rw [show m*(2*k) = 2*(k*m) by ring]
  exact_mod_cast pairings_even_le (k*m)

end HermiteContractions

noncomputable section
open Polynomial Real Set MeasureTheory ProbabilityTheory OMA.S_mo_507347
namespace HermiteSeries

def D (k : ℕ) : ℝ := Real.sqrt ((2*k).factorial : ℝ)
def radius (k : ℕ) : ℝ := D k / 2^k

theorem D_pos (k : ℕ) : 0 < D k := by unfold D; positivity
theorem radius_pos (k : ℕ) : 0 < radius k := div_pos (D_pos k) (by positivity)

def MomentBound (k : ℕ) : Prop := ∀ m : ℕ,
    |∫ x : ℝ, (aeval x (hermite (2*k)) : ℝ)^m ∂gaussianReal 0 1| ≤
      (2 : ℝ)^(k*m) * ((k*m).factorial : ℝ)

theorem normalized_moment (k m : ℕ) :
    (∫ x, (H (2*k) x)^m ∂gaussianReal 0 1) =
    (∫ x : ℝ, (aeval x (hermite (2*k)) : ℝ)^m ∂gaussianReal 0 1) / (D k)^m := by
  simp only [H, div_pow, D, integral_div]

theorem term_bound {k : ℕ} (hm : MomentBound k) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |term k n t| ≤ (t / radius k)^(n+2) := by
  let m := n+2
  let v := ∫ x : ℝ, (aeval x (hermite (2*k)) : ℝ)^m ∂gaussianReal 0 1
  have hd := D_pos k
  have hd' : 0 < (D k)^m := pow_pos hd _
  have hf : (0 : ℝ) < (k*m).factorial := by positivity
  have hfac : k*n+2*k = k*m := by dsimp [m]; ring
  have hn : (0 : ℝ) < n+1 := by positivity
  have hm' : |v| ≤ (2 : ℝ)^(k*m) * ((k*m).factorial : ℝ) := hm m
  rw [term, c, normalized_moment, hfac]
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_div,
    abs_inv, abs_of_pos hn, abs_of_nonneg ht, abs_of_pos hd, abs_of_pos hf]
  change (↑n + 1 : ℝ)⁻¹ * (|v| / (D k)^m) * t^m / ((k*m).factorial : ℝ) ≤ _
  calc
    _ ≤ (1 : ℝ) * (((2 : ℝ)^(k*m) * ((k*m).factorial : ℝ)) / (D k)^m) *
          t^m / ((k*m).factorial : ℝ) := by
        gcongr
        · exact (inv_le_one₀ hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    _ = (t / radius k)^m := by
      rw [radius, div_div_eq_mul_div, div_pow, mul_pow, ← pow_mul]
      field_simp

theorem near_origin {k : ℕ} (hm : MomentBound k) {t : ℝ} (ht : 0 ≤ t)
    (hhalf : t/radius k ≤ 1/2) (hscale : 4*(k : ℝ)*(t/radius k)^2 ≤ 1) :
    Summable (fun n => term k n t) ∧
      0 ≤ 1 + 2*(k : ℝ) * ∑' n, term k n t := by
  let r := t/radius k
  have hr : 0 ≤ r := div_nonneg ht (radius_pos k).le
  have hr' : r < 1 := lt_of_le_of_lt hhalf (by norm_num)
  let g := fun n : ℕ => r^2 * r^n
  have hg : Summable g := (summable_geometric_of_lt_one hr hr').mul_left _
  have he (n : ℕ) : ‖term k n t‖ ≤ g n := by
    rw [Real.norm_eq_abs]
    simpa [g, r, pow_add, mul_comm] using term_bound hm n ht
  have hterm := hg.of_norm_bounded he
  refine ⟨hterm, ?_⟩
  have hts : ∑' n, g n = r^2 / (1-r) := by
    simp [g, tsum_mul_left, tsum_geometric_of_lt_one hr hr', div_eq_mul_inv]
  have habs : |∑' n, term k n t| ≤ r^2/(1-r) := calc
    _ ≤ ∑' n, ‖term k n t‖ := norm_tsum_le_tsum_norm hterm.norm
    _ ≤ ∑' n, g n := hterm.norm.tsum_le_tsum he hg
    _ = _ := hts
  have hmz := (abs_le.mp habs).1
  have hb : (2*(k : ℝ))*(r^2/(1-r)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1-r)]
    change 4*(k : ℝ)*r^2 ≤ 1 at hscale
    change r ≤ 1/2 at hhalf
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hmz (by positivity : (0:ℝ) ≤ 2*(k : ℝ))
  linarith

theorem small {k : ℕ} (hk : 3 ≤ k) (hm : MomentBound k) {t : ℝ} (ht : 0 ≤ t)
    (h : t ≤ (1/5 : ℝ)^k * D k) :
    Summable (fun n => term k n t) ∧ 0 ≤ 1 + 2*(k : ℝ) * ∑' n, term k n t := by
  let r := t/radius k
  let u := (2/5 : ℝ)^k
  have hr0 : 0 ≤ r := div_nonneg ht (radius_pos k).le
  have hur : r ≤ u := by
    apply (div_le_iff₀ (radius_pos k)).2
    apply h.trans_eq
    simp only [u, radius, div_pow, one_pow]
    field_simp
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1/8 := calc
    _ ≤ (2/5 : ℝ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ ≤ _ := by norm_num
  have hkpow : (k : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hku : (k : ℝ)*r ≤ 1 := calc
    _ ≤ (2 : ℝ)^k * u := mul_le_mul hkpow hur hr0 (by positivity)
    _ = (4/5 : ℝ)^k := by dsimp [u]; rw [← mul_pow]; norm_num
    _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  apply near_origin hm ht
  · change r ≤ _; linarith
  · change 4*(k : ℝ)*r^2 ≤ 1
    have hp := mul_le_mul_of_nonneg_right hku hr0
    nlinarith

end HermiteSeries
open Polynomial MeasureTheory ProbabilityTheory
theorem OMA.solution : OMA.R_mo_507347_R2.H1 := by
  intro k hk t ht hsmall
  apply HermiteSeries.small hk _ ht hsmall
  intro m
  have hh := HermiteContractions.block_moment k m
  have habs := (abs_of_nonneg hh.1).le.trans hh.2
  simpa only [HermiteStein.mean, HermiteStein.γ, map_pow] using habs
