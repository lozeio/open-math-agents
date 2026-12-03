import OMAStatements.S_mo_514613
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Bracketing by odd prime-difference determinants

The first hypothesis supplies odd determinants in multiplicative intervals.
Inside two consecutive such orders the smaller of two matrices controls
nonsingularity: a Schur complement at the lower end, or a complementary block
of the inverse at the upper end. Each remaining matrix has order at most half
that of the section under consideration.

The prime-difference conjecture is by Zhi-Wei Sun. This reduction builds on
@zhoubobby's qualitative normal-index argument in team note 876403.
-/
namespace OMA.R_mo_514613_R3
open Matrix OMA.S_mo_514613

private theorem transfer {n : ℕ} (h : (Matrix.of (fun i j : Fin n => if ((i.val:ℤ)-j.val).natAbs.Prime then (1 : ZMod 2) else 0)).det ≠ 0) : (A n).det ≠ 0 := by
  let Z : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => if ((i.val:ℤ)-j.val).natAbs.Prime then 1 else 0
  have p : (Int.castRingHom (ZMod 2)).mapMatrix Z = (Matrix.of (fun i j : Fin n => if ((i.val:ℤ)-j.val).natAbs.Prime then (1 : ZMod 2) else 0)) := by
    ext i j
    simp [Z,apply_ite]
  have q : (Int.castRingHom ℚ).mapMatrix Z = A n := by
    ext i j
    simp [Z,A,apply_ite]
  intro zero
  rw [← q,← RingHom.map_det] at zero
  change (Z.det : ℚ)=0 at zero
  have zi : Z.det=0 := by exact_mod_cast zero
  apply h
  rw [← p,← RingHom.map_det,zi,map_zero]

private theorem four : (Matrix.of (fun i j : Fin 4 => if ((i.val:ℤ)-j.val).natAbs.Prime then (1 : ZMod 2) else 0)).det ≠ 0 := by
  intro h
  obtain ⟨x,hn,hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have trivial : ∀ v : Fin 4 → ZMod 2, (Matrix.of (fun i j : Fin 4 => if ((i.val:ℤ)-j.val).natAbs.Prime then (1 : ZMod 2) else 0)) *ᵥ v=0 → v=0 := by decide +kernel
  exact hn (trivial x hx)

private theorem leading (k s : ℕ) : ((A (k+s)).submatrix (finSumFinEquiv : Fin k ⊕ Fin s ≃ Fin (k+s)) finSumFinEquiv).toBlocks₁₁=A k := by
  ext i j
  rfl

private theorem blockDet (k s : ℕ) : ((A (k+s)).submatrix (finSumFinEquiv : Fin k ⊕ Fin s ≃ Fin (k+s)) finSumFinEquiv).det=(A (k+s)).det :=
  Matrix.det_submatrix_equiv_self _ _

private theorem use_lower (k s : ℕ) (ha : (A k).det ≠ 0)
    (ht : let M := ((A (k+s)).submatrix (finSumFinEquiv : Fin k ⊕ Fin s ≃ Fin (k+s)) finSumFinEquiv); (M.toBlocks₂₂ - M.toBlocks₂₁ * (A k)⁻¹ * M.toBlocks₁₂).det ≠ 0) :
    (A (k+s)).det ≠ 0 := by
  let M := ((A (k+s)).submatrix (finSumFinEquiv : Fin k ⊕ Fin s ≃ Fin (k+s)) finSumFinEquiv)
  have top : M.toBlocks₁₁ = A k := leading ..
  have hM : IsUnit M.toBlocks₁₁ := by rw [Matrix.isUnit_iff_isUnit_det,top]; exact isUnit_iff_ne_zero.mpr ha
  let _ := hM.invertible
  have eq := Matrix.det_fromBlocks₁₁ M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
  rw [Matrix.fromBlocks_toBlocks,Matrix.invOf_eq_nonsing_inv,top] at eq
  rw [← blockDet]
  exact eq ▸ mul_ne_zero ha ht

private theorem complementary {k t : ℕ} {M : Matrix (Fin k ⊕ Fin t) (Fin k ⊕ Fin t) ℚ}
    (hM : M.det ≠ 0) (hi : M⁻¹.toBlocks₂₂.det ≠ 0) : M.toBlocks₁₁.det ≠ 0 := by
  intro h
  obtain ⟨x,nz,hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let v : Fin k ⊕ Fin t → ℚ := Sum.elim x 0
  let w := M.toBlocks₂₁ *ᵥ x
  have mv : M *ᵥ v = Sum.elim (0 : Fin k → ℚ) w := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M,Matrix.fromBlocks_mulVec]
    change Sum.elim (M.toBlocks₁₁ *ᵥ x + M.toBlocks₁₂ *ᵥ (0 : Fin t → ℚ))
      (w + M.toBlocks₂₂ *ᵥ (0 : Fin t → ℚ)) = _
    rw [hx,Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero,add_zero]
  have recover : M⁻¹ *ᵥ Sum.elim (0 : Fin k → ℚ) w = v := by
    rw [← mv,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),Matrix.one_mulVec]
  have wn : w ≠ 0 := by
    intro zero
    have ez : (Sum.elim (0 : Fin k → ℚ) (0 : Fin t → ℚ)) = 0 := by ext i; cases i <;> rfl
    rw [zero,ez,Matrix.mulVec_zero] at recover
    apply nz
    ext i
    exact (congrFun recover (.inl i)).symm
  have bottom : (M⁻¹).toBlocks₂₂ *ᵥ w = 0 := by
    conv_lhs at recover => rw [← Matrix.fromBlocks_toBlocks (M⁻¹),Matrix.fromBlocks_mulVec]
    ext i
    have eq := congrFun recover (.inr i)
    change ((M⁻¹).toBlocks₂₁ *ᵥ (0 : Fin k → ℚ) + (M⁻¹).toBlocks₂₂ *ᵥ w) i=0 at eq
    change ((M⁻¹).toBlocks₂₂ *ᵥ w) i=(0:ℚ)
    simpa only [Matrix.mulVec_zero,zero_add] using eq
  exact hi (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w,wn,bottom⟩)

private theorem use_upper (n t : ℕ) (hr : (A (n+t)).det ≠ 0)
    (h : let M := ((A (n+t)).submatrix (finSumFinEquiv : Fin n ⊕ Fin t ≃ Fin (n+t)) finSumFinEquiv); (M⁻¹.toBlocks₂₂).det ≠ 0) : (A n).det ≠ 0 := by
  rw [← leading n t]
  exact complementary (by rw [blockDet]; exact hr) h

theorem residual_sizes {k s t : ℕ} (h : k+s+t ≤ 3*k) : 2*min s t ≤ k+s := by omega

def H1 : Prop :=
  let regular := (fun n : ℕ => (Matrix.of (fun i j : Fin n => if ((i.val:ℤ)-j.val).natAbs.Prime then (1 : ZMod 2) else 0)).det ≠ 0)
  ∀ N : ℕ, 4 ≤ N → ∃ n : ℕ, N ≤ n ∧ n ≤ 3*(N-1) ∧ regular n

def H2 : Prop :=
  let regular := (fun n : ℕ => (Matrix.of (fun i j : Fin n => if ((i.val:ℤ)-j.val).natAbs.Prime then (1 : ZMod 2) else 0)).det ≠ 0)
  ∀ k s t : ℕ, 4 ≤ k → 0 < s → 0 < t → k+s+t ≤ 3*k →
    regular k → regular (k+s+t) →
    (∀ j : ℕ, k < j → j < k+s+t → ¬ regular j) → s ≤ t →
    let M := ((A (k+s)).submatrix (finSumFinEquiv : Fin k ⊕ Fin s ≃ Fin (k+s)) finSumFinEquiv)
    (M.toBlocks₂₂ - M.toBlocks₂₁ * (A k)⁻¹ * M.toBlocks₁₂).det ≠ 0

def H3 : Prop :=
  let regular := (fun n : ℕ => (Matrix.of (fun i j : Fin n => if ((i.val:ℤ)-j.val).natAbs.Prime then (1 : ZMod 2) else 0)).det ≠ 0)
  ∀ k s t : ℕ, 4 ≤ k → 0 < s → 0 < t → k+s+t ≤ 3*k →
    regular k → regular (k+s+t) →
    (∀ j : ℕ, k < j → j < k+s+t → ¬ regular j) → t < s →
    let M := ((A (k+s+t)).submatrix (finSumFinEquiv : Fin (k+s) ⊕ Fin t ≃ Fin (k+s+t)) finSumFinEquiv)
    (M⁻¹.toBlocks₂₂).det ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_514613.main := by
  classical
  intro h₁ h₂ h₃ n hn
  let regular := (fun n : ℕ => (Matrix.of (fun i j : Fin n => if ((i.val:ℤ)-j.val).natAbs.Prime then (1 : ZMod 2) else 0)).det ≠ 0)
  change (∀ N : ℕ, 4 ≤ N → ∃ j : ℕ, N ≤ j ∧ j ≤ 3*(N-1) ∧ regular j) at h₁
  by_cases anchor : regular n
  · exact transfer anchor
  let S := (Finset.range (n+1)).filter regular
  have base : 4 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),four⟩
  let k := S.max' ⟨4,base⟩
  have ks : k ∈ S := Finset.max'_mem _ _
  have kreg : regular k := (Finset.mem_filter.mp ks).2
  have kb : k ≤ n := by have := Finset.mem_range.mp (Finset.mem_filter.mp ks).1; omega
  have k4 : 4 ≤ k := Finset.le_max' _ _ base
  have kn : k < n := lt_of_le_of_ne kb (fun e => anchor (e ▸ kreg))
  obtain ⟨b,hb,hub,rb⟩ := h₁ (k+1) (by omega)
  have later : ∃ l : ℕ, k < l ∧ regular l := ⟨b,by omega,rb⟩
  let l := Nat.find later
  obtain ⟨kl,lr⟩ := Nat.find_spec later
  change k < l at kl
  change regular l at lr
  have ub : l ≤ b := Nat.find_min' later ⟨by omega,rb⟩
  have no (j : ℕ) (jk : k < j) (jl : j < l) : ¬ regular j :=
    fun r => (Nat.not_le_of_lt jl) (Nat.find_min' later ⟨jk,r⟩)
  have nl : n < l := by
    by_contra! small
    have ls : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),lr⟩
    have := Finset.le_max' _ _ ls
    change l ≤ k at this
    omega
  have bound : l ≤ 3*k := by omega
  let s := n-k
  let t := l-n
  have es : k+s=n := by dsimp [s]; omega
  have et : k+s+t=l := by dsimp [s,t]; omega
  have bound' : k+s+t ≤ 3*k := by omega
  have er : regular (k+s+t) := et.symm ▸ lr
  have no' : ∀ j : ℕ, k < j → j < k+s+t → ¬ regular j := by simpa [et] using no
  have sp : 0 < s := by dsimp [s]; omega
  have tp : 0 < t := by dsimp [t]; omega
  by_cases near : s ≤ t
  · have test := h₂ k s t k4 sp tp bound' kreg er no' near
    exact es ▸ use_lower k s (transfer kreg) test
  · have test := h₃ k s t k4 sp tp bound' kreg er no' (by omega)
    exact es ▸ use_upper (k+s) t (transfer er) test

end OMA.R_mo_514613_R3
