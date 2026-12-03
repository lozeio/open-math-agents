import OMAStatements.S_mo_222250
import Mathlib

/-!
# Opposite-parity prime covers in Prime Nim

Source: https://mathoverflow.net/questions/222250/asymptotic-density-of-winning-positions-in-prime-nim
The full target asks whether losing positions have natural density zero. Removing the single
even prime gives two additive covering problems. Each asks whether almost every integer of
one parity is an odd prime plus a losing position of the other parity.
-/

namespace OMA.R_mo_222250_R1
open OMA.S_mo_222250 Finset Filter
open scoped Topology

/-- Finite comparison in both directions. The factor two accounts for moves of size two. -/
def H1 : Prop := by
  classical
  let missed (N r : ℕ) : ℕ := ((range N).filter fun n => n%2=r ∧
    ¬ ∃ a p : ℕ, a+p=n ∧ Nat.Prime p ∧ p≠2 ∧ isP a=true).card
  exact ∀ N : ℕ, let A := ((range N).filter fun n => isP n=true).card
    A ≤ missed N 0 + missed N 1 ∧ missed N 0 + missed N 1 ≤ 2*A

/-- Almost every even integer has an odd-prime move to an odd losing position. -/
def H2 : Prop := by
  classical
  let missed (N r : ℕ) : ℕ := ((range N).filter fun n => n%2=r ∧
    ¬ ∃ a p : ℕ, a+p=n ∧ Nat.Prime p ∧ p≠2 ∧ isP a=true).card
  exact Tendsto (fun n : ℕ => (missed (n+1) 0:ℝ)/((n:ℝ)+1)) atTop (𝓝 0)

/-- Almost every odd integer has an odd-prime move to an even losing position. -/
def H3 : Prop := by
  classical
  let missed (N r : ℕ) : ℕ := ((range N).filter fun n => n%2=r ∧
    ¬ ∃ a p : ℕ, a+p=n ∧ Nat.Prime p ∧ p≠2 ∧ isP a=true).card
  exact Tendsto (fun n : ℕ => (missed (n+1) 1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_222250.main := by
  intro h hE hO
  have H := hE.add hO
  simp only [add_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ))) H ?_ ?_
  · intro n
    dsimp
    positivity
  · intro n
    dsimp
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (h (n+1)).1

end OMA.R_mo_222250_R1
