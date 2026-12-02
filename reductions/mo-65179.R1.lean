import OMAStatements.S_mo_65179
import Mathlib

/-!
# A threshold reduction for maximum-mean Gaussian cycles

Source: https://mathoverflow.net/questions/65179/length-of-the-maximum-mean-cycle.
The source question is by Ngoc Mai Tran and the original Lean statement is by @evstki.
The asymptotic comparison uses a threshold just below the leading extreme-value scale,
as in @evstki's truncated-cycle argument on the project board.
-/

namespace OMA.R_mo_65179_R1
open OMA.S_mo_65179 Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

/-- Recover every finite-dimensional probability from the prescribed integer grids. -/
def H1 : Prop := ∀ n k (hk : 3 ≤ k) (hn : k ≤ n),
  Tendsto (fun m => approximation n k m hn) atTop (𝓝 (probability n k))

/-- Existence of a cycle of the specified length above the threshold is rare in both
regimes. These upper bounds use the single-cycle Gaussian law and the cycle count. -/
def H2 : Prop :=
  let tail (n k : ℕ) := (Measure.pi (fun _ : Edge n => gaussianReal 0 1)).real
    (⋃ c : Fin k ↪ Fin n, {w | (k:ℝ)*Real.sqrt (2*Real.log ((16:ℝ)*n/17)) ≤ cycleSum w c})
  (∀ k, 3 ≤ k → Tendsto (fun n => tail n k) atTop (𝓝 0)) ∧
    Tendsto (fun k => tail (2*k) k) atTop (𝓝 0)

/-- Somewhere in the graph, a cycle reaches the same level with probability tending to one. -/
def H3 : Prop := Tendsto (fun n : ℕ =>
  (Measure.pi (fun _ : Edge n => gaussianReal 0 1)).real
    {w | ∀ j, 3 ≤ j → j ≤ n → ∀ d : Fin j ↪ Fin n,
      cycleSum w d < (j:ℝ)*Real.sqrt (2*Real.log ((16:ℝ)*n/17))}) atTop (𝓝 0)

theorem winning_bound (n k : ℕ) (t : ℝ) :
    probability n k ≤
    (Measure.pi (fun _ : Edge n => gaussianReal 0 1)).real
      {w | ∀ j, 3 ≤ j → j ≤ n → ∀ d : Fin j ↪ Fin n, cycleSum w d < (j:ℝ)*t} +
    (Measure.pi (fun _ : Edge n => gaussianReal 0 1)).real
      (⋃ c : Fin k ↪ Fin n, {w | (k:ℝ)*t ≤ cycleSum w c}) := by
  classical
  let μ := Measure.pi (fun _ : Edge n => gaussianReal 0 1)
  let low : Set (Edge n → ℝ) := {w | ∀ j, 3 ≤ j → j ≤ n → ∀ d : Fin j ↪ Fin n,
    cycleSum w d < (j:ℝ)*t}
  let high : Set (Edge n → ℝ) := ⋃ c : Fin k ↪ Fin n, {w | (k:ℝ)*t ≤ cycleSum w c}
  have _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  apply (measureReal_mono (μ:=μ) (s₂:=low ∪ high) _).trans (measureReal_union_le low high)
  rintro w ⟨hk,c,hw⟩
  by_cases h : w ∈ low
  · exact Or.inl h
  right
  change ¬(∀ j, 3 ≤ j → j ≤ n → ∀ d : Fin j ↪ Fin n, cycleSum w d < (j:ℝ)*t) at h
  push_neg at h
  obtain ⟨j,hj,hn,d,hd⟩ := h
  apply Set.mem_iUnion.mpr
  refine ⟨c,?_⟩
  change (k:ℝ)*t ≤ cycleSum w c
  have hc := hw j hj hn d
  simp only [nsmul_eq_mul] at hc
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  apply le_of_mul_le_mul_left _ hj'
  calc
    (j:ℝ)*((k:ℝ)*t) = (k:ℝ)*((j:ℝ)*t) := by ring
    _ ≤ (k:ℝ)*cycleSum w d := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ ≤ (j:ℝ)*cycleSum w c := hc

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_65179.main := by
  intro grid upper lower
  obtain ⟨fixed,half⟩ := upper
  refine ⟨grid,?_,?_⟩
  · intro k hk
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using lower.add (fixed k hk))
    · exact fun n => measureReal_nonneg
    · exact fun n => winning_bound n k _
  · have double : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b,fun k hk => by omega⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (lower.comp double).add half)
    · exact fun k => measureReal_nonneg
    · exact fun k => winning_bound (2*k) k _

end OMA.R_mo_65179_R1
