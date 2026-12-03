import OMAStatements.S_mo_326138
import Mathlib

/-!
# The square-free Pascal triangle: edge bands and large interior entries

Source: https://mathoverflow.net/questions/326138/modified-pascals-triangle.
The original Lean statement is by @MBMMurad. Aaron Meyerowitz's answer sketches the
periodic-forcing analysis for fixed edge bands. This reduction combines edge control
with an ancestral-path obstruction to global unboundedness.
-/

namespace OMA.R_mo_326138_R1
open OMA.S_mo_326138

/-- Every fixed-width edge band is bounded. Both edges and the whole transient are included. -/
def H1 : Prop := ∀ (xs : List ℕ), xs ≠ [] → (∀ a ∈ xs, 0 < a) → ∀ k : ℕ,
  ∃ W : ℕ, ∀ r j : ℕ, j < (row xs r).length →
    (j < k ∨ (row xs r).length ≤ j+k) → (row xs r).getD j 0 ≤ W

/-- If the triangle is unbounded, arbitrarily large squarefree entries have ancestral paths
with arbitrarily large excess of squarefree over nonsquarefree entries. The seed is positive,
so being unchanged by the square-free-part operation is equivalent to being squarefree. -/
def H2 : Prop := ∀ (xs : List ℕ), xs ≠ [] → (∀ a ∈ xs, 0 < a) →
  (∀ B : ℕ, ∃ r j : ℕ, j < (row xs r).length ∧ B < (row xs r).getD j 0) → ∀ k B : ℕ,
  ∃ r j : ℕ, j < (row xs r).length ∧ B < (row xs r).getD j 0 ∧ Squarefree ((row xs r).getD j 0) ∧
    ∃ u : ℕ → ℕ, u r=j ∧ (∀ s ≤ r, u s < (row xs s).length) ∧
      (∀ s < r, u (s+1)=u s ∨ u (s+1)=u s+1) ∧
      let g := ((Finset.range r).filter fun s => sqfPart ((row xs s).getD (u s) 0) = (row xs s).getD (u s) 0).card
      r-g+k < g

/-- Exclude simultaneous escape from both boundaries, in size, and in the squarefree
excess of an actual path ending at a squarefree cell. -/
def H3 : Prop := ∀ (xs : List ℕ), xs ≠ [] → (∀ a ∈ xs, 0 < a) → ¬(∀ k : ℕ,
  ∃ r j : ℕ, k ≤ j ∧ j+k < (row xs r).length ∧ k < (row xs r).getD j 0 ∧ Squarefree ((row xs r).getD j 0) ∧
    ∃ u : ℕ → ℕ, u r=j ∧ (∀ s ≤ r, u s < (row xs s).length) ∧
      (∀ s < r, u (s+1)=u s ∨ u (s+1)=u s+1) ∧
      let g := ((Finset.range r).filter fun s => sqfPart ((row xs s).getD (u s) 0) = (row xs s).getD (u s) 0).card
      r-g+k < g)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_326138.main := by
  intro bands paths residual xs ne pos
  by_contra bad
  have unbounded : (∀ B : ℕ, ∃ r j : ℕ, j < (row xs r).length ∧ B < (row xs r).getD j 0) := by
    intro B
    by_contra missing
    apply bad
    refine ⟨B+1,fun r x hx => ?_⟩
    obtain ⟨i,valid,eq⟩ := List.mem_iff_getElem.mp hx
    have value : (row xs r).getD i 0=x := (List.getD_eq_getElem _ _ valid).trans eq
    have bound : (row xs r).getD i 0 ≤ B := le_of_not_gt (fun h => missing ⟨r,i,valid,h⟩)
    omega
  apply residual xs ne pos
  intro k
  obtain ⟨W,edge⟩ := bands xs ne pos k
  obtain ⟨r,j,valid,big,square,path⟩ := paths xs ne pos unbounded k (max W k)
  have deep : ¬(j < k ∨ (row xs r).length ≤ j+k) :=
    fun on => (not_le_of_gt ((le_max_left _ _).trans_lt big)) (edge r j valid on)
  exact ⟨r,j,by omega,by omega,(le_max_right _ _).trans_lt big,square,path⟩

end OMA.R_mo_326138_R1
