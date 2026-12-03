import OMAReductions.R_mo_375271_R1
import Mathlib

/-! Rational functions of the slope s = -t₁/t₂. The hook factors can only
vanish at nonpositive rational slopes. A constant trace under s ↦ -s
therefore removes every pole except zero and infinity. -/
namespace OMA.HilbertSlope
open Polynomial

noncomputable def factors : List ℚ → ℚ[X]
  | [] => 1
  | r :: rs => (X + C r) * factors rs

noncomputable def denominator (m : ℕ) (rs : List ℚ) : ℚ[X] := X^m * factors rs

theorem factors_eval_pos (rs : List ℚ) (hr : ∀ r ∈ rs, 0 < r)
    {x : ℚ} (hx : 0 < x) : 0 < (factors rs).eval x := by
  induction rs with
  | nil => simp [factors]
  | cons r rs ih =>
    simp only [factors, eval_mul, eval_add, eval_X, eval_C]
    exact mul_pos (add_pos hx (hr r (by simp))) (ih (fun q h => hr q (by simp [h])))

theorem denominator_eval_pos (m : ℕ) (rs : List ℚ) (hr : ∀ r ∈ rs, 0 < r)
    {x : ℚ} (hx : 0 < x) : 0 < (denominator m rs).eval x := by
  simpa [denominator] using mul_pos (pow_pos hx m) (factors_eval_pos rs hr hx)

theorem factors_coprime {q : ℚ[X]} {rs : List ℚ}
    (h : ∀ r ∈ rs, q.eval (-r) ≠ 0) : IsCoprime (factors rs) q := by
  induction rs with
  | nil => exact isCoprime_one_left
  | cons r rs ih =>
    apply IsCoprime.mul_left
    · have hl := (irreducible_X_sub_C (-r : ℚ)).isCoprime_or_dvd q
      rw [map_neg, sub_neg_eq_add] at hl
      refine hl.resolve_right ?_
      rintro ⟨u, rfl⟩
      apply h r (by simp)
      simp
    · exact ih (fun a ha => h a (by simp [ha]))

def Trace (p d : ℚ[X]) : Prop :=
  ∃ c : ℚ, p * d.comp (-X) + p.comp (-X) * d = C c * d * d.comp (-X)

theorem trace_cancels {p : ℚ[X]} {m : ℕ} {rs : List ℚ}
    (hr : ∀ r ∈ rs, 0 < r) (h : Trace p (denominator m rs)) :
    factors rs ∣ p := by
  let d := denominator m rs
  obtain ⟨c, hc⟩ := h
  change p * d.comp (-X) + p.comp (-X) * d = C c * d * d.comp (-X) at hc
  have hd : factors rs ∣ d := dvd_mul_left _ _
  have he : p * d.comp (-X) = d * (C c * d.comp (-X) - p.comp (-X)) := by
    linear_combination hc
  apply (factors_coprime (q := d.comp (-X)) (rs := rs) (by
    intro r rmem
    simpa [d] using (denominator_eval_pos m rs hr (hr r rmem)).ne')).dvd_of_dvd_mul_right
  rw [he]
  exact dvd_mul_of_dvd_left hd _

end OMA.HilbertSlope

namespace OMA.HilbertSlope
open Polynomial Filter Topology

/-- Divide a polynomial by a monomial, separating the ordinary and reciprocal powers. -/
theorem split_laurent (m : ℕ) (p : ℚ[X]) :
    ∃ A B : ℚ[X], ∀ x : ℚ, x ≠ 0 →
      p.eval x / x^m = A.eval x + B.eval x⁻¹ := by
  induction m generalizing p with
  | zero => exact ⟨p, 0, by simp⟩
  | succ m ih =>
    obtain ⟨A,B,h⟩ := ih p.divX
    refine ⟨A, B + C (p.coeff 0) * X^(m+1), ?_⟩
    intro x hx
    have hp := congrArg (Polynomial.eval x) (divX_mul_X_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C] at hp
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [← add_assoc, ← h x hx, ← hp, pow_succ, inv_pow]
    field_simp
    ring

/-- A reciprocal Laurent polynomial can be written as Q(s) + Q(1/s). -/
theorem symmetric_laurent {g : ℚ → ℚ} {m : ℕ} {p : ℚ[X]}
    (h : ∀ x : ℚ, 0 < x → g x = p.eval x / x^m)
    (hs : ∀ x : ℚ, 0 < x → g x = g x⁻¹) :
    ∃ Q : ℚ[X], ∀ x : ℚ, 0 < x → g x = Q.eval x + Q.eval x⁻¹ := by
  obtain ⟨A,B,hab⟩ := split_laurent m p
  refine ⟨C (1/2) * (A+B), ?_⟩
  intro x hx
  have ha := (h x hx).trans (hab x hx.ne')
  have hb := (h x⁻¹ (inv_pos.mpr hx)).trans (hab x⁻¹ (inv_ne_zero hx.ne'))
  rw [inv_inv] at hb
  have hc := hs x hx
  simp only [eval_mul, eval_C, eval_add]
  linarith

theorem poly_affine_of_difference {Q : ℚ[X]} {c : ℚ}
    (h : ∀ x : ℚ, Q.eval (x+1) = Q.eval x + c) :
    Q = C c * X + C (Q.eval 0) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨n,rfl⟩
  simp only [Set.mem_ofPred_eq, eval_add, eval_mul, eval_C, eval_X]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, h, ih]; ring

/-- A constant toric blow-up difference forces the positive-power part to be affine. -/
theorem affine_of_blowup {g : ℚ → ℚ} {Q : ℚ[X]} {c : ℚ}
    (hQ : ∀ x : ℚ, 0 < x → g x = Q.eval x + Q.eval x⁻¹)
    (hb : ∀ x : ℚ, 0 < x → g x - g (x+1) - g (1+x⁻¹) = c) :
    ∃ a b : ℚ, ∀ x : ℚ, 0 < x → g x = a * (x + x⁻¹) + b := by
  let D := Q.comp (X+1) - Q
  have hi : Tendsto (fun x : ℚ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hj : Tendsto (fun x : ℚ => (x+1)⁻¹) atTop (𝓝 0) :=
    hi.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hk : Tendsto (fun x : ℚ => 1+x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℚ))).add hi
  have hl := hk.inv₀ (one_ne_zero : (1:ℚ) ≠ 0)
  have evalLim {f : ℚ → ℚ} {l : ℚ} (hf : Tendsto f atTop (𝓝 l)) :
      Tendsto (fun x => Q.eval (f x)) atTop (𝓝 (Q.eval l)) :=
    Q.continuous.continuousAt.tendsto.comp hf
  have hd : Tendsto D.eval atTop
      (𝓝 (Q.eval 0 - Q.eval 0 - (Q.eval 1 + Q.eval (1:ℚ)⁻¹) - c)) := by
    apply (((evalLim hi).sub (evalLim hj)).sub ((evalLim hk).add (evalLim hl)) |>.sub
      (tendsto_const_nhds (x := c))).congr'
    filter_upwards [eventually_gt_atTop (0:ℚ)] with x hx
    have H := hb x hx
    rw [hQ x hx, hQ (x+1) (by positivity), hQ (1+x⁻¹) (by positivity)] at H
    simp only [D, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    linarith
  have he : D = C (D.coeff 0) := eq_C_of_degree_le_zero (D.tendsto_nhds_iff.mp hd).2
  have hp : Q = C (D.coeff 0) * X + C (Q.eval 0) := by
    apply poly_affine_of_difference
    intro x
    have e := congrArg (Polynomial.eval x) he
    simp only [D, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C] at e
    linarith
  refine ⟨D.coeff 0, 2*Q.eval 0, ?_⟩
  intro x hx
  rw [hQ x hx]
  conv_lhs => rw [hp]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

end OMA.HilbertSlope

namespace OMA.HilbertSlope
open Polynomial Filter Topology

theorem factors_eq (rs : List ℚ) :
    factors rs = (rs.map (fun r : ℚ => (X : ℚ[X]) + C r)).prod := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [factors, ih]

theorem eq_from_tail (A B : ℚ[X]) (h : ∀ᶠ x : ℚ in atTop, A.eval x = B.eval x) : A = B := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp h
  exact A.eq_of_infinite_eval_eq B ((Set.Ici_infinite z).mono fun x hx => hz x hx)

theorem trace_of_tail {p d : ℚ[X]} (hd : d ≠ 0) {c : ℚ}
    (h : ∀ᶠ x : ℚ in atTop,
        p.eval x / d.eval x + p.eval (-x) / d.eval (-x) = c) : Trace p d := by
  refine ⟨c,eq_from_tail _ _ ?_⟩
  have hd' : ∀ᶠ x : ℚ in atTop, ¬ d.IsRoot (-x) :=
    tendsto_neg_atTop_atBot.eventually (d.eventually_atBot_not_isRoot hd)
  filter_upwards [h, d.eventually_atTop_not_isRoot hd, hd'] with x hx hn hm
  change d.eval x ≠ 0 at hn
  change d.eval (-x) ≠ 0 at hm
  simp only [eval_add,eval_mul,eval_comp,eval_neg,eval_X,eval_C]
  field_simp [hn,hm] at hx
  linear_combination hx

theorem rational_rigidity (m : ℕ) (rs : List ℚ) (p d : ℚ[X])
    (hr : ∀ r ∈ rs, 0 < r) (hd : d = X^m * (rs.map (fun r : ℚ => (X : ℚ[X]) + C r)).prod)
    (ht : ∃ c : ℚ, ∀ᶠ x : ℚ in atTop,
      p.eval x / d.eval x + p.eval (-x) / d.eval (-x) = c)
    (hs : ∀ x : ℚ, 0 < x → p.eval x / d.eval x = p.eval x⁻¹ / d.eval x⁻¹)
    (hb : ∃ c : ℚ, ∀ x : ℚ, 0 < x →
      p.eval x / d.eval x - p.eval (x+1) / d.eval (x+1) -
      p.eval (1+x⁻¹) / d.eval (1+x⁻¹) = c) :
    ∃ a b : ℚ, X*p = (C a * (X^2+1) + C b * X) * d := by
  rw [← factors_eq] at hd
  subst d
  let d := denominator m rs
  have pos (x : ℚ) (hx : 0 < x) : 0 < d.eval x := denominator_eval_pos m rs hr hx
  have dn : d ≠ 0 := fun e => (pos 1 one_pos).ne' (by rw [e]; simp)
  obtain ⟨c,hc⟩ := ht
  obtain ⟨q,hq⟩ := trace_cancels hr (trace_of_tail dn hc)
  let g := fun x : ℚ => p.eval x / d.eval x
  have gq (x : ℚ) (hx : 0 < x) : g x = q.eval x / x^m := by
    dsimp [g,d,denominator]
    rw [hq]
    simp only [eval_mul,eval_pow,eval_X]
    field_simp [(factors_eval_pos rs hr hx).ne',hx.ne']
  obtain ⟨Q,hQ⟩ := symmetric_laurent (g := g) gq hs
  obtain ⟨c,hb'⟩ := hb
  obtain ⟨a,b,hab⟩ := affine_of_blowup hQ hb'
  refine ⟨a,b,eq_from_tail _ _ ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℚ)] with x hx
  have he := hab x hx
  change p.eval x / d.eval x = _ at he
  field_simp [hx.ne',(pos x hx).ne'] at he
  simp only [eval_mul,eval_X,eval_add,eval_C,eval_pow,eval_one]
  simp only [d,denominator,eval_mul,eval_pow,eval_X] at he
  linear_combination he

end OMA.HilbertSlope

theorem OMA.solution : OMA.R_mo_375271_R1.H1 := by
  exact OMA.HilbertSlope.rational_rigidity
