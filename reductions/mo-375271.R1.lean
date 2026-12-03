import OMAStatements.S_mo_375271
import Mathlib

/-!
# A toric blow-up reduction for the Hilbert-scheme partition sum

The local variable is the negative slope, s = -t₁/t₂. The tangent weights
permit only poles at s ≤ 0. Localization on ℙ¹ × ℙ¹ gives a constant
reflection trace. Comparing a compact smooth toric surface with its point
blow-up gives a constant difference at s, s+1 and 1+1/s. Transposing the
partitions interchanges the two weights. Together these identities force
the desired denominator.

The question is by Drew on MathOverflow and the registered statement by
@matteson. The fixed-point formulas are described by Göttsche and Mellit,
“Refined Verlinde and Segre formula for Hilbert schemes”, section 3.2.

## Compact localization and the generating function

Let x,y be the tangent weights of one affine chart. Form Z(q,u) by summing
over single partitions λ, including the empty contribution 1. The term for λ
is q^|λ| times the product of the ψ and inverse γ factors in the question,
times exp(u Σ φ). Keep X in every power-series argument.

The required F is k! [q^n u^k X^0] (−log Z). In degree l the logarithm
contributes (−1)^l/l. Ordering l sizes with multiplicities m_j gives
l!/∏m_j!, and the exponential supplies the kth power of the sum across
all boxes. The inner partitions are chosen independently, including when
sizes coincide. Fixed q-degree bounds pole orders in X.

On a smooth projective toric surface S take the product Z_S of Z over
all charts. Put η(T)=T/γ(T). On Hilb^m(S) let τ_i be its tangent Chern
roots and ξ_j the roots of the dual tautological bundle of the trivial
line. The coefficient of q^m in Z_S equals the equivariant integral

  X^(−2m) ∫ ∏_i η(X τ_i) ∏_j ψ(X ξ_j) exp(u Σ_j φ(X ξ_j)).

Indeed the fixed subschemes are tuples of monomial ideals with total
colength m. Their 2m tangent weights are the two arm and leg weights in
each box. The dual tautological weights are exactly the box contents,
with indices starting at zero. Localization divides by ∏τ_i. This and
the prefactor X^(−2m) turn the product of η factors into the prescribed
reciprocals of γ. Göttsche and Mellit give the two weight lists in §3.2,
with column and row variables y and x.
https://arxiv.org/html/2210.01059#S3.SS2

Before the prefactor, the coefficient of X^j has complex degree j−2m
after proper pushforward. Degrees below zero vanish on a point. Degree
zero consists of rational constants. Thus Z_S has no negative powers of
X and its X^0 coefficient is independent of the equivariant variables.
This holds for arbitrary ψ, including ψ(0)=0. Taking the q-adic logarithm
shows that the sum of the chart contributions F is a rational constant I_S.

The four charts of ℙ¹×ℙ¹ have weights (±x,±y). Degree zero gives the
reflection trace. Transposing the partitions gives F(x,y)=F(y,x).
Blowing up one fixed point replaces (x,y) by (x,y−x) and (x−y,y).
The other charts cancel when the two compact constants are subtracted.
For s=−x/y>0 the new slopes are s/(1+s) and s+1. Reciprocity replaces
the former by 1+1/s. Both avoid every possible hook pole. This proves
the identities formulated in H3 by ordinary equivariant localization.

The resulting formula F=a(x/y+y/x)+b also gives a generating function.
The four charts of ℙ¹×ℙ¹ give b=I_(ℙ¹×ℙ¹)/4. The three pairs on ℙ² are
(x,y), (−x,y−x), (x−y,−y). Their three values of x/y+y/x sum to 3,
so a=I_(ℙ²)/3−b. Equivalently keep q,u throughout and use the compact
series [X^0](−log Z_S) in these two formulas. The geometric pushforward
in this argument remains to be formalized in Lean.
-/
namespace OMA.R_mo_375271_R1
open Polynomial OMA.S_mo_375271

/-- Rigidity of a rational function with the two compact-surface identities. -/
def H1 : Prop :=
  ∀ (m : ℕ) (rs : List ℚ) (p d : ℚ[X]),
    (∀ r ∈ rs, 0 < r) → d = X^m * (rs.map (fun r : ℚ => (X : ℚ[X]) + C r)).prod →
    let g := fun x : ℚ => p.eval x / d.eval x
    (∃ c : ℚ, ∀ᶠ x : ℚ in Filter.atTop, g x + g (-x) = c) →
    (∀ x : ℚ, 0 < x → g x = g x⁻¹) →
    (∃ c : ℚ, ∀ x : ℚ, 0 < x → g x - g (x+1) - g (1+x⁻¹) = c) →
    ∃ a b : ℚ, X*p = (C a * (X^2+1) + C b * X) * d

/-- Homogeneous chart coefficients have only the linear hook factors in their denominators. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 0 < n → ∀ (phi psi gamma : PowerSeries ℚ),
    PowerSeries.coeff 0 gamma = 0 → PowerSeries.coeff 1 gamma ≠ 0 →
    ∃ (m : ℕ) (rs : List ℚ) (p d : ℚ[X]),
      (∀ r ∈ rs, 0 < r) ∧ d = X^m * (rs.map (fun r : ℚ => (X : ℚ[X]) + C r)).prod ∧
      let z := -t1 / t2
      aeval z d ≠ 0 ∧ constantTerm n k phi psi gamma = aeval z p / aeval z d

/-- The product surface, transposition, and comparison with a point blow-up. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 0 < n → ∀ (phi psi gamma : PowerSeries ℚ),
    PowerSeries.coeff 0 gamma = 0 → PowerSeries.coeff 1 gamma ≠ 0 →
    ∀ (m : ℕ) (rs : List ℚ) (p d : ℚ[X]),
      (∀ r ∈ rs, 0 < r) → d = X^m * (rs.map (fun r : ℚ => (X : ℚ[X]) + C r)).prod →
      let z := -t1/t2
      aeval z d ≠ 0 → constantTerm n k phi psi gamma = aeval z p / aeval z d →
      let g := fun x : ℚ => p.eval x / d.eval x
      (∃ c : ℚ, ∀ᶠ x : ℚ in Filter.atTop, g x + g (-x) = c) ∧
    (∀ x : ℚ, 0 < x → g x = g x⁻¹) ∧
    (∃ c : ℚ, ∀ x : ℚ, 0 < x → g x - g (x+1) - g (1+x⁻¹) = c)

/-- The field identity transports the univariate shape to the two independent torus weights. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_375271.main := by
  intro h₁ h₂ h₃ n k hn phi psi gamma h₀ hγ
  obtain ⟨m,rs,p,d,hr,hd,hv,hf⟩ := h₂ n k hn phi psi gamma h₀ hγ
  obtain ⟨trace,swap,blow⟩ := h₃ n k hn phi psi gamma h₀ hγ m rs p d hr hd hv hf
  obtain ⟨a,b,e⟩ := h₁ m rs p d hr hd trace swap blow
  have h₁' : t1 ≠ 0 := by
    simp [t1, MvPolynomial.X_ne_zero]
  have h₂' : t2 ≠ 0 := by
    simp [t2, MvPolynomial.X_ne_zero]
  let z := -t1 / t2
  have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr h₁') h₂'
  have he := congrArg (aeval z) e
  simp only [map_mul,aeval_X,map_add,map_pow,map_one,aeval_C] at he
  have liftRat (u : ℚ) : algebraMap ℚ Coeff u = (u : Coeff) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ Coeff) u
  simp only [liftRat] at he
  change aeval z d ≠ 0 at hv
  change constantTerm n k phi psi gamma = aeval z p / aeval z d at hf
  have value : constantTerm n k phi psi gamma = (a : Coeff)*(z+z⁻¹)+(b : Coeff) := by
    rw [hf]
    apply (div_eq_iff hv).mpr
    apply mul_left_cancel₀ hz
    rw [he]
    field_simp
  refine ⟨-a,b,?_⟩
  rw [value]
  dsimp [z]
  push_cast
  field_simp
  ring

end OMA.R_mo_375271_R1
