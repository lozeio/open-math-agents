import OMAReductions.R_mo_375271_R1
import Mathlib

/-!
# Transposition and the two compact fixed-point sums

Let z = −t₁/t₂ and write G for the local constant term as a function of
the slope. The four charts of the product of two projective lines have
slopes z, −z, −z, z. Blowing up one chart of slope z leaves the other
three charts and introduces the slopes z+1 and z/(z+1).

H1 expresses reciprocity by transposing every Young diagram. H2 asks for
the two compact fixed-point sums to have rational values at the generic
slope. H3 specializes their difference at every positive rational slope
and their reflection sum outside its finite set of poles. This allows
the compact localization argument to be formalized entirely at generic
torus weights. The proof of H1 uses the registered arm and leg functions.
-/
namespace OMA.R_mo_375271_R1_H3_R1
open Polynomial OMA.S_mo_375271

/-- Transposition gives reciprocity wherever both denominators are nonzero. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (phi psi gamma : PowerSeries ℚ) (p d : ℚ[X]),
    let z := -t1/t2
    aeval z d ≠ 0 → constantTerm n k phi psi gamma = aeval z p / aeval z d →
    ∀ x : ℚ, x ≠ 0 → d.eval x ≠ 0 → d.eval x⁻¹ ≠ 0 →
      p.eval x / d.eval x = p.eval x⁻¹ / d.eval x⁻¹

/-- Proper integration on the product surface and its point blow-up gives
two rational constants. Each summand corresponds to a fixed chart. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 0 < n → ∀ (phi psi gamma : PowerSeries ℚ),
    PowerSeries.coeff 0 gamma = 0 → PowerSeries.coeff 1 gamma ≠ 0 →
    ∀ (p d : ℚ[X]), let z := -t1/t2
    let G := fun u : Coeff => aeval u p / aeval u d
    aeval z d ≠ 0 → constantTerm n k phi psi gamma = G z →
    ∃ c₄ c₅ : ℚ, 2*(G z + G (-z)) = algebraMap ℚ Coeff c₄ ∧
      G z + 2*G (-z) + G (z+1) + G (z/(z+1)) = algebraMap ℚ Coeff c₅

/-- Two identities at the generic slope specialize through every regular chart. -/
def H3 : Prop :=
  ∀ (p d : ℚ[X]), (∀ x : ℚ, 0 < x → d.eval x ≠ 0) → ∀ (c₄ c₅ : ℚ),
    let z := -t1/t2
    let G := fun u : Coeff => aeval u p / aeval u d
    2*(G z + G (-z)) = algebraMap ℚ Coeff c₄ →
    G z + 2*G (-z) + G (z+1) + G (z/(z+1)) = algebraMap ℚ Coeff c₅ →
    let g := fun x : ℚ => p.eval x / d.eval x
    (∀ᶠ x : ℚ in Filter.atTop, g x + g (-x) = c₄/2) ∧
    ∀ x : ℚ, 0 < x → g x - g (x+1) - g (x/(x+1)) = c₄-c₅

theorem main : H1 → H2 → H3 → OMA.R_mo_375271_R1.H3 := by
  intro hs hc ht n k hn phi psi gamma h₀ hγ m rs p d hr hd
  dsimp only
  intro hden hf
  have hpos (x : ℚ) (hx : 0<x) : d.eval x ≠ 0 := by
    rw [hd,eval_mul,eval_pow,eval_X]
    apply mul_ne_zero (pow_ne_zero _ hx.ne')
    have e (ys : List ℚ) (hy : ∀ r ∈ ys, 0<r) :
        0 < ((ys.map (fun r : ℚ => (X : ℚ[X])+C r)).prod).eval x := by
      induction ys with
      | nil => simp
      | cons a ys ih =>
        simpa using mul_pos (add_pos hx (hy a (by simp))) (ih (fun r h => hy r (by simp [h])))
    exact (e rs hr).ne'
  obtain ⟨c₄,c₅,h₄,h₅⟩ := hc n k hn phi psi gamma h₀ hγ p d hden hf
  obtain ⟨refl,blow⟩ := ht p d hpos c₄ c₅ h₄ h₅
  let g := fun x : ℚ => p.eval x / d.eval x
  have swap (x : ℚ) (hx : 0<x) : g x = g x⁻¹ :=
    hs n k phi psi gamma p d hden hf x hx.ne' (hpos x hx) (hpos x⁻¹ (inv_pos.mpr hx))
  refine ⟨⟨c₄/2,refl⟩,swap,c₄-c₅,?_⟩
  intro x hx
  have hx' : 0 < x+1 := by linarith
  have inv : (x/(x+1))⁻¹ = 1+x⁻¹ := by field_simp [hx.ne',hx'.ne']
  have e : g (x/(x+1)) = g (1+x⁻¹) := (swap _ (div_pos hx hx')).trans (congrArg g inv)
  change g x - g (x+1) - g (1+x⁻¹) = c₄-c₅
  rw [← e]
  exact blow x hx

end OMA.R_mo_375271_R1_H3_R1
