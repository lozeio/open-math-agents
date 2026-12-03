import OMAStatements.S_mo_421334
import Mathlib

/-!
# A coefficient criterion for the two Toeplitz spectra

The registered question is https://mathoverflow.net/questions/421334 .
The high-index coefficient estimate and the characteristic-product sign argument
appear in @mwbimh's written argument at https://lefttosolve.com/p/mo-421334 .
For background see Chen, Stoudenmire and White, Appendix D,
https://arxiv.org/abs/2210.08468 .

Write eᵢ for the elementary symmetric coefficients of the sampled spectrum.
Each is the sum of the i-row principal minors, including when the matrix is
singular. Put C₀=1, Cᵢ=eᵢ²−2eᵢ₋₁eᵢ₊₁ and Dᵢ=eᵢeᵢ₊₁. For the decreasing,
zero-indexed eigenvalues xᵢ, H1 follows from xᵢCᵢ ≤ Dᵢ and Cᵢ₊₁ ≤ xᵢDᵢ.
The coefficient proof uses induction after adjoining one variable. At a
positive continuous-matrix eigenvalue t, eᵢ₊₁=0 also suffices for xᵢ<t.

H2 determines the sign of the characteristic polynomial between isolated
neighbors. H3 only involves principal-minor sums of the sampled matrix, the
value of its characteristic polynomial at t, and the continuous eigenvalue t.
It includes a choice between a direct coefficient enclosure and the signed
test. Positivity of the sampled spectrum follows here from its exact real
Fourier Gram expansion. H1 and H2 have accompanying project proofs.
-/

noncomputable section
open Finset Matrix OMA.S_mo_421334
namespace ToeSampleGram

/-- A finite cosine kernel is a sum of two real rank-one Gram matrices. -/
theorem cosine_psd {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    (Matrix.of fun i j => Real.cos (θ i - θ j)).PosSemidef := by
  let c : ι → ℝ := fun i => Real.cos (θ i)
  let s : ι → ℝ := fun i => Real.sin (θ i)
  have h : (Matrix.of fun i j => Real.cos (θ i - θ j)) =
      Matrix.vecMulVec c (star c) + Matrix.vecMulVec s (star s) := by
    ext i j
    simp [c, s, Matrix.vecMulVec, Real.cos_sub]
  rw [h]
  exact (Matrix.posSemidef_vecMulVec_self_star c).add (Matrix.posSemidef_vecMulVec_self_star s)

theorem dirichlet_sum (D : ℕ) (a : ℝ) :
    Real.sin a * ∑ l ∈ range D, Real.cos ((2*(l:ℝ)-((D:ℝ)-1))*a) = Real.sin ((D:ℝ)*a) := by
  have h := Real.sin_mul_sum_cos D (2*a) (-((D:ℝ)-1)*a)
  convert h using 1
  · congr 1
    · ring_nf
    · apply Finset.sum_congr rfl
      intro l _
      congr 1
      ring
  · rw [show ((D:ℝ)-1)*(2*a)/2 + (-((D:ℝ)-1)*a) = 0 by ring, Real.cos_zero, mul_one]
    congr 1
    ring

/-- A real Gram expansion for the sampled sinc matrix, including its diagonal. -/
theorem kernel_entry (j n : ℕ) (hjn : j ≤ n) (v w : Fin (2^j)) :
    M₂ j n v w =
      1/(2:ℝ)^n * ∑ l ∈ range (2^(n-j)), Real.cos
        (((2*(l:ℝ)-((2:ℝ)^(n-j)-1))*Real.pi/(2:ℝ)^n)*(v.val:ℝ) -
         ((2*(l:ℝ)-((2:ℝ)^(n-j)-1))*Real.pi/(2:ℝ)^n)*(w.val:ℝ)) := by
  let D := 2^(n-j)
  let a := Real.pi * ((v.val:ℝ)-(w.val:ℝ))/(2:ℝ)^n
  have hD : (D:ℝ) = (2:ℝ)^(n-j) := by simp [D]
  have hpow : (2:ℝ)^n = (2:ℝ)^(n-j)*(2:ℝ)^j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  have hDa : (D:ℝ)*a = Real.pi*((v.val:ℝ)-(w.val:ℝ))/(2:ℝ)^j := by
    dsimp [a]
    rw [hD,hpow]
    field_simp
  have hsum : (∑ l ∈ range D, Real.cos
        (((2*(l:ℝ)-((2:ℝ)^(n-j)-1))*Real.pi/(2:ℝ)^n)*(v.val:ℝ) -
         ((2*(l:ℝ)-((2:ℝ)^(n-j)-1))*Real.pi/(2:ℝ)^n)*(w.val:ℝ))) =
      ∑ l ∈ range D, Real.cos ((2*(l:ℝ)-((D:ℝ)-1))*a) := by
    apply Finset.sum_congr rfl
    intro l _
    rw [hD]
    congr 1
    dsimp [a]
    ring
  change M₂ j n v w = 1/(2:ℝ)^n * ∑ l ∈ range D, _
  rw [hsum]
  by_cases he : v = w
  · subst w
    simp [M₂, a, hD, hpow]
  · have h0 : a ≠ 0 := by
      dsimp [a]
      apply div_ne_zero
      · apply mul_ne_zero Real.pi_ne_zero
        apply sub_ne_zero.mpr
        exact_mod_cast (show v.val ≠ w.val from fun h => he (Fin.ext h))
      · positivity
    have hsize : (2:ℝ)^j ≤ (2:ℝ)^n := by
      exact pow_le_pow_right₀ (by norm_num) hjn
    have hv : (v.val:ℝ) < (2:ℝ)^j := by exact_mod_cast v.isLt
    have hw : (w.val:ℝ) < (2:ℝ)^j := by exact_mod_cast w.isLt
    have hg : -(2:ℝ)^n < (v.val:ℝ)-(w.val:ℝ) := by
      have hv0 : 0 ≤ (v.val:ℝ) := by positivity
      linarith
    have hl : (v.val:ℝ)-(w.val:ℝ) < (2:ℝ)^n := by
      have hw0 : 0 ≤ (w.val:ℝ) := by positivity
      linarith
    have haL : -Real.pi < a := by
      apply (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr
      nlinarith only [mul_lt_mul_of_pos_left hg Real.pi_pos]
    have haU : a < Real.pi := by
      apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr
      exact mul_lt_mul_of_pos_left hl Real.pi_pos
    have hsin : Real.sin a ≠ 0 := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt h haL).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi h haU).ne'
    have hs := dirichlet_sum D a
    rw [hDa] at hs
    simp only [M₂, Matrix.of_apply, if_neg he]
    congr 1
    apply (div_eq_iff hsin).mpr
    simpa only [mul_comm] using hs.symm

theorem sampled_psd (j n : ℕ) (hjn : j ≤ n) : (M₂ j n).PosSemidef := by
  let θ (l : ℕ) (v : Fin (2^j)) :=
    ((2*(l:ℝ)-((2:ℝ)^(n-j)-1))*Real.pi/(2:ℝ)^n)*(v.val:ℝ)
  have h : M₂ j n = (1/(2:ℝ)^n) •
      ∑ l ∈ range (2^(n-j)), Matrix.of (fun v w => Real.cos (θ l v - θ l w)) := by
    ext v w
    simpa [θ, Matrix.sum_apply] using kernel_entry j n hjn v w
  rw [h]
  exact (Matrix.posSemidef_sum _ fun l _ => cosine_psd (θ l)).smul (by positivity)

end ToeSampleGram

noncomputable section
open Finset Matrix OMA.S_mo_421334
namespace OMA.R_mo_421334_R2

def H1 : Prop := ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsHermitian), B.PosSemidef →
    let e (i : ℕ) := ∑ s ∈ (univ : Finset (Fin m)).powersetCard i,
      (B.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det
    let C : ℕ → ℝ := fun | 0 => 1 | i+1 => e (i+1)^2-2*e i*e (i+2)
    let D (i : ℕ) := e i * e (i+1)
    ∀ (k : Fin (Fintype.card (Fin m))) (t : ℝ),
      (((0 < C k.val ∧ D k.val < t*C k.val) ∨ (e (k.val+1) = 0 ∧ 0 < t)) →
        hB.eigenvalues₀ k < t) ∧
      ((0 < D k.val ∧ t*D k.val < C (k.val+1)) → t < hB.eigenvalues₀ k)

def H2 : Prop := ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsHermitian)
    (k : Fin (Fintype.card (Fin m))) (t : ℝ),
    (∀ j < k, t < hB.eigenvalues₀ j) → (∀ j, k < j → hB.eigenvalues₀ j < t) →
    (0 < (-1:ℝ)^k.val * B.charpoly.eval t ↔ hB.eigenvalues₀ k < t) ∧
    ((-1:ℝ)^k.val * B.charpoly.eval t < 0 ↔ t < hB.eigenvalues₀ k)

def H3 : Prop := ∀ (j n : ℕ), 1 < j → j < n → ∀ hA : (M₁ j).IsHermitian,
    let B := M₂ j n
    let N := Fintype.card (Fin (2^j))
    let e (i : ℕ) := ∑ s ∈ (univ : Finset (Fin (2^j))).powersetCard i,
      (B.submatrix (Subtype.val : s → Fin (2^j)) (Subtype.val : s → Fin (2^j))).det
    let C : ℕ → ℝ := fun | 0 => 1 | i+1 => e (i+1)^2-2*e i*e (i+2)
    let D (i : ℕ) := e i * e (i+1)
    let below (i : ℕ) (t : ℝ) := (0 < C i ∧ D i < t*C i) ∨ (e (i+1) = 0 ∧ 0 < t)
    let above (i : ℕ) (t : ℝ) := 0 < D i ∧ t*D i < C (i+1)
    ∀ k : Fin N, let t := hA.eigenvalues₀ k
      let bracket := (k.val = 0 ∨ above (k.val-1) t) ∧ (k.val+1 = N ∨ below (k.val+1) t)
      if k.val = 0 then above k.val t ∨ (bracket ∧ B.charpoly.eval t < 0)
      else below k.val t ∨ (bracket ∧ 0 < (-1:ℝ)^k.val * B.charpoly.eval t)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_421334.main := by
  intro h1 h2 h3 j n hj hn hA hB k
  let N := Fintype.card (Fin (2^j))
  let t := hA.eigenvalues₀ k
  let B := M₂ j n
  let e (i : ℕ) := ∑ s ∈ (univ : Finset (Fin (2^j))).powersetCard i,
      (B.submatrix (Subtype.val : s → Fin (2^j)) (Subtype.val : s → Fin (2^j))).det
  let C : ℕ → ℝ := fun | 0 => 1 | i+1 => e (i+1)^2-2*e i*e (i+2)
  let D (i : ℕ) := e i * e (i+1)
  let below (i : ℕ) := (0 < C i ∧ D i < t*C i) ∨ (e (i+1) = 0 ∧ 0 < t)
  let above (i : ℕ) := 0 < D i ∧ t*D i < C (i+1)
  let bracket := (k.val = 0 ∨ above (k.val-1)) ∧ (k.val+1 = N ∨ below (k.val+1))
  have hbounds (u : Fin N) : (below u.val → hB.eigenvalues₀ u < t) ∧
      (above u.val → t < hB.eigenvalues₀ u) :=
    h1 _ B hB (ToeSampleGram.sampled_psd j n hn.le) u t
  have hcert : if k.val = 0 then above k.val ∨ (bracket ∧ B.charpoly.eval t < 0)
      else below k.val ∨ (bracket ∧ 0 < (-1:ℝ)^k.val * B.charpoly.eval t) :=
    h3 j n hj hn hA k
  have hsign (hb : bracket) :
      (0 < (-1:ℝ)^k.val * B.charpoly.eval t ↔ hB.eigenvalues₀ k < t) ∧
      ((-1:ℝ)^k.val * B.charpoly.eval t < 0 ↔ t < hB.eigenvalues₀ k) := by
    apply h2 _ B hB k t
    · intro u hu
      have hv : u.val < k.val := hu
      rcases hb.1 with h | h
      · omega
      · have hk : k.val-1 < N := (Nat.sub_le k.val 1).trans_lt k.isLt
        exact ((hbounds ⟨k.val-1,hk⟩).2 h).trans_le (hB.eigenvalues₀_antitone (show u.val ≤ k.val-1 by omega))
    · intro u hu
      have hv : k.val < u.val := hu
      have huN : u.val < N := u.isLt
      rcases hb.2 with h | h
      · omega
      · have hk : k.val+1 < N := by omega
        exact (hB.eigenvalues₀_antitone (show k.val+1 ≤ u.val by omega)).trans_lt
          ((hbounds ⟨k.val+1,hk⟩).1 h)
  constructor
  · intro hk
    rw [if_pos hk] at hcert
    rcases hcert with h | ⟨hb,hs⟩
    · exact (hbounds k).2 h
    · apply (hsign hb).2.mp
      simpa [hk] using hs
  · intro hk
    rw [if_neg (Nat.ne_of_gt hk)] at hcert
    rcases hcert with h | ⟨hb,hs⟩
    · exact (hbounds k).1 h
    · exact (hsign hb).1.mp hs

end OMA.R_mo_421334_R2
