import OMAReductions.R_mo_421334_R2
import Mathlib

noncomputable section
open Finset
namespace ToeRootSign

/-- The signed characteristic value at t detects the position of the k-th
ordered root as soon as its two neighbors have been isolated. -/
theorem root_sign (x : ℕ → ℝ) (N k : ℕ) (hk : k < N) (t : ℝ)
    (hl : ∀ j < k, t < x j) (hr : ∀ j < N, k < j → x j < t) :
    (0 < (-1:ℝ)^k * (∏ j ∈ range N, (t-x j)) ↔ x k < t) ∧
    ((-1:ℝ)^k * (∏ j ∈ range N, (t-x j)) < 0 ↔ t < x k) := by
  let L := ∏ j ∈ range k, (x j - t)
  let R := ∏ j ∈ range (N-(k+1)), (t - x (k+1+j))
  have hL : 0 < L := Finset.prod_pos fun j hj => sub_pos.mpr (hl j (Finset.mem_range.mp hj))
  have hR : 0 < R := by
    apply Finset.prod_pos
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact sub_pos.mpr (hr _ (by omega) (by omega))
  have hsplit : (∏ j ∈ range N, (t-x j)) =
      (∏ j ∈ range k, (t-x j)) * (t-x k) * R := by
    calc
      _ = ∏ j ∈ range (k+1+(N-(k+1))), (t-x j) := by rw [show k+1+(N-(k+1)) = N by omega]
      _ = _ := by rw [Finset.prod_range_add, Finset.prod_range_succ]
  have hleft : (-1:ℝ)^k * (∏ j ∈ range k, (t-x j)) = L := by
    simpa [L] using (Finset.prod_neg (s := range k) (fun j => t - x j)).symm
  have hfull : (-1:ℝ)^k * (∏ j ∈ range N, (t-x j)) = (t-x k) * (L*R) := by
    rw [hsplit, ← hleft]
    ring
  rw [hfull, mul_pos_iff_of_pos_right (mul_pos hL hR)]
  refine ⟨sub_pos, ?_⟩
  constructor
  · intro hn
    by_contra! h
    exact hn.not_ge (mul_nonneg (sub_nonneg.mpr h) (mul_pos hL hR).le)
  · intro hn
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hn) (mul_pos hL hR)

end ToeRootSign

noncomputable section
open Finset Matrix
theorem OMA.solution : OMA.R_mo_421334_R2.H2 := by
  intro m B hB k t hl hr
  let N := Fintype.card (Fin m)
  let x (i : ℕ) := if hi : i < N then hB.eigenvalues₀ ⟨i,hi⟩ else 0
  have hv (i : Fin N) : x i.val = hB.eigenvalues₀ i := by simp [x, i.isLt]
  have heval : B.charpoly.eval t = ∏ j ∈ range N, (t-x j) := by
    rw [hB.splits_charpoly.eval_eq_prod_roots_of_monic B.charpoly_monic, hB.roots_charpoly_eq_eigenvalues₀,
        Multiset.map_map, Finset.prod_map_val, ← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    rw [hv]
    rfl
  have h := ToeRootSign.root_sign x N k.val k.isLt t (by
    intro j hj
    have hjN : j < N := hj.trans k.isLt
    simpa only [x, dif_pos hjN] using hl ⟨j,hjN⟩ hj) (by
    intro j hj hk
    simpa only [x, dif_pos hj] using hr ⟨j,hj⟩ hk)
  rwa [← heval, hv] at h
