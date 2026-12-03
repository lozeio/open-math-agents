import OMAStatements.S_mo_507347
import Mathlib

/-!
# The Gaussian Hermite moment series

Write Y=He_{2k}/sqrt((2k)!), alpha=1/sqrt((2k)!), and R=1/(2^k alpha).
The Gaussian integral of a product of Hermite polynomials counts the pairings
which join distinct factors. Its unrestricted pairing bound gives absolute
summability and positivity near zero. The open analytic step has the following
derivation. Set Y(x)=P(x²), let r be the largest positive critical point,
and A=(-Y(r))^(1/k). The energy n Y²+(Y')² has derivative 2x(Y')², so
among the critical points the largest amplitude occurs precisely at ±r.
Hermite root interlacing gives Y(r)<0. For the outer branch v=Y(x)^(1/k),
the algebraic inverse x²=S(v) has Laurent expansion
alpha^(-1/k) v + (2k-1) + O(1/v). All its finite branch points lie in
|v|≤A, since they come from the critical values of P. The density for
v>rho>A is v^(-1/2) exp(-R^(1/k)*v) W(1/v) with W holomorphic
for |1/v|<1/A. Its Laplace transform extends off [R^(1/k),infinity)
by rotating the integration ray. Averaging these continuations over
s^k=-t gives B(t)=E[sum_m (-tY)^m/(km)!] on the slit plane. The desired
continuation is F(t)=1+2kt ∫₀ᵗ (B(u)-B(0)-uB'(0))/u² du.

For t positive and large take rho close enough that rho cos(pi/k)<A.
On the positive branch each exponential has an angle |theta|≥pi/k.
Deform the tail to the arc at rho and then the ray at angle
sign(theta)(pi-|theta|). This bounds its exponential rate strictly
below A in the parameter L=t^(1/k). The negative-Y part has two
nondegenerate maxima at ±r, with ((-Y)^(1/k))''=-2A there. Laplace's
method gives F(t) asymptotic to
2 sqrt(2) k exp(-r²/2) exp(AL)/(AL)^(3/2).
In particular F tends to positive infinity. The density asymptotic also
gives R^m E[Y^m]/(km)! asymptotic to exp(-(2k-1)/2)/sqrt(pi k m),
which verifies agreement up to the convergence endpoint by Abel's theorem.
The contour deformation and asymptotic estimates are the content of H3.
The remaining sign issue is exclusion of a negative critical value above
the explicit small-argument interval. The reduction uses a minimum on
a compact interval to pass from this critical-value test to the target.

The original question is https://mathoverflow.net/questions/507347 .
The earlier reduction at https://github.com/lefttosolve2/open-math-agents/pull/183307
introduced the small-argument threshold used here. The Hermite interlacing
and differential equation are in https://dlmf.nist.gov/18.2.vi
and https://dlmf.nist.gov/18.8 .
-/

noncomputable section
open Set Filter Polynomial MeasureTheory ProbabilityTheory OMA.S_mo_507347
namespace OMA.R_mo_507347_R2

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ t : ℝ, 0 ≤ t →
    t ≤ (1/5 : ℝ)^k * Real.sqrt ((2*k).factorial : ℝ) →
    Summable (fun n => term k n t) ∧ 0 ≤ 1+2*(k : ℝ)*∑' n, term k n t

def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ x y : ℝ, 0 ≤ x → x < y →
    deriv (H (2*k)) x = 0 → deriv (H (2*k)) y = 0 → |H (2*k) x| < |H (2*k) y|

def H3 : Prop := ∀ k : ℕ, 3 ≤ k →
    (∀ x y : ℝ, 0 ≤ x → x < y → deriv (H (2*k)) x = 0 → deriv (H (2*k)) y = 0 →
      |H (2*k) x| < |H (2*k) y|) →
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → Summable (fun n => term k n t) →
        F t = 1+2*(k : ℝ)*∑' n, term k n t) ∧ Tendsto F atTop atTop

def H4 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Ici 0) →
    (∀ t : ℝ, 0 ≤ t → Summable (fun n => term k n t) →
      F t = 1+2*(k : ℝ)*∑' n, term k n t) →
    ∀ x : ℝ, (1/5 : ℝ)^k * Real.sqrt ((2*k).factorial : ℝ) < x → deriv F x = 0 → 0 ≤ F x

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_507347.main := by
  intro h1 h2 h3 h4 k hk
  obtain ⟨F, ha, heq, htop⟩ := h3 k hk (h2 k hk)
  refine ⟨F, ha, heq, ?_⟩
  let δ := (1/5 : ℝ)^k * Real.sqrt ((2*k).factorial : ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hsmall (x : ℝ) (hx : 0 ≤ x) (hxδ : x ≤ δ) : 0 ≤ F x := by
    obtain ⟨hs,hn⟩ := h1 k hk x hx hxδ
    rwa [heq x hx hs]
  intro t ht
  by_contra! hneg
  have hδt : δ < t := lt_of_not_ge fun htδ => hneg.not_ge (hsmall t ht htδ)
  have hex : ∀ᶠ b : ℝ in atTop, 0 ≤ F b ∧ t ≤ b :=
    ((tendsto_atTop.1 htop) 0).and (eventually_ge_atTop t)
  obtain ⟨b,hFb,htb⟩ := hex.exists
  have hcont : ContinuousOn F (Icc δ b) :=
    ha.continuousOn.mono (fun x hx => le_trans hδ hx.1)
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,hδt.le,htb⟩ hcont
  have hFu : F u < 0 := (isMinOn_iff.1 hmin t ⟨hδt.le,htb⟩).trans_lt hneg
  have hleft : δ < u := lt_of_le_of_ne hu.1 (fun he => hFu.not_ge (he ▸ hsmall δ hδ le_rfl))
  have hright : u < b := lt_of_le_of_ne hu.2 (fun he => hFu.not_ge (he ▸ hFb))
  have hcrit := (hmin.isLocalMin (Icc_mem_nhds hleft hright)).deriv_eq_zero
  exact hFu.not_ge (h4 k hk F ha heq u hleft hcrit)

end OMA.R_mo_507347_R2
