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

theorem ode (n : ℕ) : derivative (derivative (hermite n)) =
    X * derivative (hermite n) - (n : Polynomial ℤ) * hermite n := by
  have h := derivative_succ n
  conv_lhs at h => rw [hermite_succ, derivative_sub, derivative_mul, derivative_X, one_mul]
  linear_combination -h

def energy (n : ℕ) : Polynomial ℤ :=
  (n : Polynomial ℤ) * hermite n ^ 2 + derivative (hermite n) ^ 2

theorem energy_derivative (n : ℕ) :
    derivative (energy n) = 2 * X * derivative (hermite n) ^ 2 := by
  rw [energy, derivative_add, derivative_mul, derivative_natCast, zero_mul, zero_add,
    derivative_pow, derivative_pow, ode]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat]
  ring

theorem energy_mono (n : ℕ) : MonotoneOn (fun x : ℝ => aeval x (energy n)) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun x _ => ((energy n).hasDerivAt_aeval x).continuousAt.continuousWithinAt
  · exact fun x _ => ((energy n).hasDerivAt_aeval x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(energy n).deriv_aeval, energy_derivative]
    simp only [map_mul, map_ofNat, aeval_X, map_pow]
    have hx0 : 0 ≤ x := interior_subset hx
    positivity

theorem energy_strict {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (fun x : ℝ => aeval x (energy n)) (Ici 0) := by
  intro x hx y hy hxy
  have mon := energy_mono n
  apply lt_of_le_of_ne (mon hx hy hxy.le)
  intro eqxy
  let p := (energy n).map (algebraMap ℤ ℝ)
  have hp : p = C (aeval x (energy n)) := by
    apply p.eq_of_infinite_eval_eq
    apply (Icc_infinite hxy).mono
    intro z hz
    change p.eval z = (C _).eval z
    rw [eval_C, show p.eval z = aeval z (energy n) from eval_map_algebraMap _ _]
    have hz0 : z ∈ Ici (0 : ℝ) := le_trans hx hz.1
    exact le_antisymm ((mon hz0 hy hz.2).trans_eq eqxy.symm) (mon hx hz0 hz.1)
  have hpd := congrArg derivative hp
  change derivative ((energy n).map (algebraMap ℤ ℝ)) = _ at hpd
  rw [derivative_map, derivative_C, ← Polynomial.map_zero (algebraMap ℤ ℝ)] at hpd
  have hz := Polynomial.map_injective (algebraMap ℤ ℝ) Int.cast_injective hpd
  rw [energy_derivative] at hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [derivative_succ] at hz
  have hnum : (m + 1 : Polynomial ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  exact (mul_ne_zero (mul_ne_zero (by norm_num) X_ne_zero)
    (pow_ne_zero _ (mul_ne_zero hnum (hermite_monic m).ne_zero))) hz

theorem critical_abs {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hx' : deriv (OMA.S_mo_507347.H n) x = 0)
    (hy' : deriv (OMA.S_mo_507347.H n) y = 0) :
    |OMA.S_mo_507347.H n x| < |OMA.S_mo_507347.H n y| := by
  have hs : 0 < Real.sqrt (n.factorial : ℝ) := by positivity
  have hd (z : ℝ) : deriv (OMA.S_mo_507347.H n) z =
      aeval z (derivative (hermite n)) / Real.sqrt (n.factorial : ℝ) := by
    change deriv (fun v : ℝ => aeval v (hermite n) / Real.sqrt (n.factorial : ℝ)) z = _
    rw [deriv_div_const, (hermite n).deriv_aeval]
  rw [hd, div_eq_zero_iff] at hx' hy'
  have ho := energy_strict hn hx (le_trans hx hxy.le) hxy
  change aeval x (energy n) < aeval y (energy n) at ho
  simp only [energy, map_add, map_mul, map_natCast, map_pow, hx'.resolve_right hs.ne',
    hy'.resolve_right hs.ne', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at ho
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := lt_of_mul_lt_mul_left ho hn'.le
  simp only [OMA.S_mo_507347.H, abs_div, abs_of_pos hs]
  apply (div_lt_div_iff_of_pos_right hs).2
  exact (sq_lt_sq).1 hsq

end HermiteEnergy
theorem OMA.solution : OMA.R_mo_507347_R2.H2 := by
  intro k hk x y hx hxy hdx hdy
  exact HermiteEnergy.critical_abs (by omega) hx hxy hdx hdy
