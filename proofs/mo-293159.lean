import OMAStatements.S_mo_293159
import Mathlib

/-!
# Power traces and logarithmic trace of the cosecant Hankel matrix

Source: https://mathoverflow.net/questions/293159
Lean statement: @jiyongparkphysics.

One-index Schur complements give the ordered sine-product formula for all
principal minors, including the determinant. Their signed subset sums
therefore give the product of the linear spectral factors. Its formal
logarithmic derivative recovers every power trace.
-/

namespace OMA.CosecantHankel
open Matrix Real Finset

noncomputable def kernel {ι : Type*} (x : ι → ℝ) : Matrix ι ι ℝ := fun i j => 1/sin (x i+x j)
noncomputable def ratio (x z : ℝ) : ℝ := sin (z-x)/sin (x+z)
noncomputable def minorProduct {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → ℝ) : ℝ :=
  (∏ i, 1/sin (2*x i)) * ∏ i, ∏ j, if i < j then (ratio (x i) (x j))^2 else 1

theorem sine_sum_positive {x y : ℝ} (hx : 0 < x ∧ x < π/2) (hy : 0 < y ∧ y < π/2) :
    0 < sin (x+y) := sin_pos_of_pos_of_lt_pi (by linarith [hx.1,hy.1]) (by linarith [hx.2,hy.2])

theorem sine_elimination {x y z : ℝ} (hx : 0 < x ∧ x < π/2) (hy : 0 < y ∧ y < π/2)
    (hz : 0 < z ∧ z < π/2) :
    1/sin (x+y) - (1/sin (x+z))*sin (2*z)*(1/sin (y+z)) =
      ratio x z * (1/sin (x+y)) * ratio y z := by
  unfold ratio
  rw [two_mul z, Real.sin_add z z]
  field_simp [(sine_sum_positive hx hy).ne',(sine_sum_positive hx hz).ne',(sine_sum_positive hy hz).ne']
  simp only [sin_add,sin_sub]
  ring

theorem product_succ {n : ℕ} (x : Fin (n+1) → ℝ) :
    minorProduct x = (1/sin (2*x (Fin.last n)))*minorProduct (fun i : Fin n => x i.castSucc)*
      (∏ i : Fin n, ratio (x i.castSucc) (x (Fin.last n)))^2 := by
  let f (i j : Fin (n+1)) := if i < j then (ratio (x i) (x j))^2 else 1
  have lastrow : ∏ j, f (Fin.last n) j=1 := prod_eq_one fun j _ => if_neg (not_lt_of_ge (Fin.le_last j))
  have row (i : Fin n) : ∏ j, f i.castSucc j = (∏ j : Fin n, f i.castSucc j.castSucc) *
      (ratio (x i.castSucc) (x (Fin.last n)))^2 := by
    rw [Fin.prod_univ_castSucc,show f i.castSucc (Fin.last n)=_ from if_pos (Fin.castSucc_lt_last i)]
  have pairs : (∏ i, ∏ j, f i j) = (∏ i : Fin n, ∏ j : Fin n, f i.castSucc j.castSucc)*
      (∏ i : Fin n, ratio (x i.castSucc) (x (Fin.last n)))^2 := by
    rw [Fin.prod_univ_castSucc,lastrow,mul_one]
    simp_rw [row]
    rw [prod_mul_distrib,prod_pow]
  change (∏ i, 1/sin (2*x i))*(∏ i, ∏ j, f i j) = _
  rw [Fin.prod_univ_castSucc,pairs]
  dsimp only [minorProduct,f]
  simp only [Fin.castSucc_lt_castSucc_iff]
  ring

theorem product_pos {ι : Type*} [Fintype ι] [LinearOrder ι] {x : ι → ℝ}
    (range : ∀ i, 0 < x i ∧ x i < π/2) (order : StrictMono x) : 0 < minorProduct x := by
  apply mul_pos
  · exact prod_pos fun i _ => one_div_pos.mpr (by simpa only [two_mul] using sine_sum_positive (range i) (range i))
  · apply prod_pos
    intro i _
    apply prod_pos
    intro j _
    split_ifs with h
    · apply sq_pos_of_pos
      apply div_pos _ (sine_sum_positive (range i) (range j))
      apply sin_pos_of_pos_of_lt_pi (sub_pos.mpr (order h))
      linarith [(range i).1,(range j).2,Real.pi_pos]
    · exact zero_lt_one

end OMA.CosecantHankel

namespace OMA.CosecantHankel
open Matrix Real Finset

/-- Successive one-index Schur complements yield every ordered principal minor. -/
theorem kernel_schur {n : ℕ} (x : Fin n → ℝ) (range : ∀ i, 0 < x i ∧ x i < π/2) :
    (kernel x).det = minorProduct x ∧ (kernel x).PosSemidef := by
  classical
  induction n with
  | zero =>
    have hempty : kernel x = 0 := Subsingleton.elim _ _
    simp [hempty, minorProduct, Matrix.PosSemidef.zero]
  | succ n ih =>
    let y (i : Fin n) := x i.castSucc
    let z := x (Fin.last n)
    let A := kernel y
    let B : Matrix (Fin n) (Fin 1) ℝ := fun i _ => 1/sin (y i+z)
    let P : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => 1/sin (2*z)
    let L : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => ratio (y i) z
    let E : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
    have left (i : Fin n) : E (Sum.inl i) = i.castSucc := rfl
    have right (j : Fin 1) : E (Sum.inr j) = Fin.last n := by fin_cases j; rfl
    have block : (kernel x).submatrix E E = fromBlocks A B Bᴴ P := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => rfl
        | inr j =>
          change 1/sin (x (E (Sum.inl i))+x (E (Sum.inr j))) = 1/sin (y i+z)
          rw [left,right]
      | inr i =>
        cases j with
        | inl j =>
          change 1/sin (x (E (Sum.inr i))+x (E (Sum.inl j))) = 1/sin (y j+z)
          rw [left,right,add_comm]
        | inr j =>
          fin_cases i
          fin_cases j
          simp [submatrix_apply,fromBlocks_apply₂₂,kernel,right,P,z,two_mul]
    have hsin : 0 < sin (2*z) := by
      simpa only [two_mul] using sine_sum_positive (range (Fin.last n)) (range (Fin.last n))
    have ppos : P.PosDef := Matrix.PosDef.diagonal (fun _ => one_div_pos.mpr hsin)
    let I : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => sin (2*z)
    let _ : Invertible P := {
      invOf := I
      invOf_mul_self := by ext i j; fin_cases i; fin_cases j; simp [I,P,Matrix.mul_apply,hsin.ne']
      mul_invOf_self := by ext i j; fin_cases i; fin_cases j; simp [I,P,Matrix.mul_apply,hsin.ne'] }
    have schur : A-B*⅟P*Bᴴ = L*A*L := by
      ext i j
      change A i j - (B*I*Bᴴ) i j =
        ((diagonal fun i => ratio (y i) z) * A * (diagonal fun i => ratio (y i) z)) i j
      rw [mul_diagonal,diagonal_mul]
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      change A i j - (B*(diagonal fun _ : Fin 1 => sin (2*z)) : Matrix (Fin n) (Fin 1) ℝ) i 0 * (1/sin (y j+z)) = _
      rw [mul_diagonal]
      exact sine_elimination (range i.castSucc) (range j.castSucc) (range (Fin.last n))
    obtain ⟨hdet,hpos⟩ := ih y fun i => range i.castSucc
    have hl : Lᴴ=L := by simp [L]
    constructor
    · rw [← det_submatrix_equiv_self E,block,det_fromBlocks₂₂,schur,det_mul,det_mul,
        show A.det=minorProduct y from hdet, show L.det = ∏ i, ratio (y i) z from det_diagonal,
        show P.det=1/sin (2*z) by simp [P], product_succ]
      change _ = 1/sin (2*z) * minorProduct y * (∏ i, ratio (y i) z)^2
      ring
    · rw [← posSemidef_submatrix_equiv E,block,PosDef.fromBlocks₂₂ A B ppos,
        ← invOf_eq_nonsing_inv P,schur]
      simpa only [hl] using hpos.conjTranspose_mul_mul_same L

end OMA.CosecantHankel

namespace OMA.CosecantHankel
open Matrix Real Finset OMA.S_mo_293159

theorem angle_range {m : ℕ} (i : Fin m) : 0 < angle m i ∧ angle m i < π/2 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
  have gap : 0 < (m : ℝ)-((i.val : ℝ)+1/4) := by linarith
  constructor
  · unfold angle
    positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 2*(m:ℝ))).mpr
    nlinarith [mul_pos Real.pi_pos gap]

theorem angle_increasing (m : ℕ) : StrictMono (angle m) := by
  intro i j hij
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hv : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  unfold angle
  gcongr

theorem minorProduct_iso {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
    (e : ι ≃o κ) (x : κ → ℝ) : minorProduct (fun i => x (e i)) = minorProduct x := by
  unfold minorProduct
  congr 1
  · apply Fintype.prod_equiv e.toEquiv
    intro i
    rfl
  · apply Fintype.prod_equiv e.toEquiv
    intro i
    apply Fintype.prod_equiv e.toEquiv
    intro j
    simp

theorem principal_det {m : ℕ} (s : Finset (Fin m)) :
    ((G m).submatrix ((↑) : s → Fin m) ((↑) : s → Fin m)).det = weight s := by
  let e := s.orderIsoOfFin rfl
  let x (i : s) := angle m i.val
  rw [← det_submatrix_equiv_self e.toEquiv]
  change (kernel (fun i => x (e i))).det = minorProduct x
  exact (kernel_schur _ fun i => angle_range (e i).val).1.trans (minorProduct_iso e x)

theorem full_det (m : ℕ) : (G m).det = weight (univ : Finset (Fin m)) := by
  let e : (univ : Finset (Fin m)) ≃ Fin m := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun i => ⟨⟨i,mem_univ _⟩,rfl⟩⟩
  rw [← det_submatrix_equiv_self e]
  exact principal_det _

theorem hankel_posDef (m : ℕ) : (G m).PosDef := by
  change (kernel (angle m)).PosDef
  obtain ⟨h,hs⟩ := kernel_schur (angle m) angle_range
  apply hs.posDef_iff_det_ne_zero.mpr
  rw [h]
  exact (product_pos angle_range (angle_increasing m)).ne'

end OMA.CosecantHankel

namespace OMA.CosecantHankel
open Finset PowerSeries

noncomputable def linearFactor (a : ℝ) : PowerSeries ℝ := 1-C a*X
noncomputable def geometric (a : ℝ) : PowerSeries ℝ := mk fun n => a^n

theorem geometric_factor (a : ℝ) : geometric a * linearFactor a = 1 := by
  change geometric a*(1-C a*X)=1
  rw [mul_sub,mul_one,show geometric a*(C a*X)=C a*(X*geometric a) by ring]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [geometric]
  | succ n => simp [geometric,coeff_succ_X_mul,pow_succ,mul_comm]

theorem linearFactor_derivative (a : ℝ) : derivative ℝ (linearFactor a) = -C a := by
  simp [linearFactor,Derivation.leibniz]

theorem product_derivative {ι : Type*} (a : ι → ℝ) (s : Finset ι) :
    derivative ℝ (∏ i ∈ s, linearFactor (a i)) =
      -(∑ i ∈ s, C (a i)*geometric (a i)) * ∏ i ∈ s, linearFactor (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp only [prod_insert hb,sum_insert hb,Derivation.leibniz,smul_eq_mul,linearFactor_derivative,ih]
    linear_combination (norm := ring) (C (a b) * (∏ i ∈ s, linearFactor (a i))) * (geometric_factor (a b))

theorem logDerivative_coeff {ι : Type*} [Fintype ι] (a : ι → ℝ) (n : ℕ) :
    -coeff n (derivative ℝ (∏ i, linearFactor (a i)) * (∏ i, linearFactor (a i))⁻¹) =
      ∑ i, (a i)^(n+1) := by
  have h : constantCoeff (∏ i, linearFactor (a i)) ≠ 0 := by simp [linearFactor]
  rw [product_derivative,mul_assoc,PowerSeries.mul_inv_cancel _ h,mul_one,map_neg,neg_neg,map_sum]
  apply sum_congr rfl
  intro i _
  simp [geometric,pow_succ,mul_comm]

end OMA.CosecantHankel

namespace OMA.CosecantHankel
open Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_conjugate (u : unitary (Matrix ι ι ℝ)) (B : (Matrix ι ι ℝ)) :
    ((Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) u) B).trace = B.trace := by
  rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle]
  simp

theorem det_conjugate (u : unitary (Matrix ι ι ℝ)) (B : (Matrix ι ι ℝ)) :
    ((Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) u) B).det = B.det := by
  calc
    _ = (((star u : (Matrix ι ι ℝ))*u)*B).det := by
      simp only [Unitary.conjStarAlgAut_apply, det_mul]
      ring
    _ = _ := by simp

theorem trace_power {A : (Matrix ι ι ℝ)} (h : A.IsHermitian) (k : ℕ) :
    (A^k).trace = ∑ i, (h.eigenvalues i)^k := by
  calc
    _ = (((Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary)
      (diagonal (RCLike.ofReal ∘ h.eigenvalues)))^k).trace :=
      congrArg (fun B : (Matrix ι ι ℝ) => (B^k).trace) h.spectral_theorem
    _ = _ := by
      rw [← map_pow,trace_conjugate,diagonal_pow,trace_diagonal]
      rfl

theorem trace_log_det {A : (Matrix ι ι ℝ)} (h : A.PosDef) : (CFC.log A).trace = Real.log A.det := by
  rw [CFC.log,h.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,trace_conjugate,trace_diagonal,
    h.isHermitian.det_eq_prod_eigenvalues]
  change (∑ i, Real.log (h.isHermitian.eigenvalues i)) = Real.log (∏ i, h.isHermitian.eigenvalues i)
  exact (Real.log_prod fun i _ => (h.eigenvalues_pos i).ne').symm

theorem scaled_det {A : (Matrix ι ι ℝ)} (h : A.IsHermitian) (t : ℝ) :
    (1-t • A).det = ∏ i, (1-t*h.eigenvalues i) := by
  let U := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) h.eigenvectorUnitary
  let D : (Matrix ι ι ℝ) := diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have hd : diagonal (fun i => 1-t*h.eigenvalues i) = (1 : (Matrix ι ι ℝ))-t • D := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [D]
    · simp [D,hij]
  have he : U (diagonal (fun i => 1-t*h.eigenvalues i)) = 1-t • A := by
    rw [hd,map_sub,map_one,map_smul]
    exact congrArg (fun B : (Matrix ι ι ℝ) => 1-t • B) h.spectral_theorem.symm
  rw [← he,det_conjugate,det_diagonal]

theorem det_polynomial {A : (Matrix ι ι ℝ)} (h : A.IsHermitian) :
    (1 + (Polynomial.X : ℝ[X]) • (-A).map Polynomial.C).det =
      ∏ i, (1-Polynomial.C (h.eigenvalues i)*Polynomial.X) := by
  apply Polynomial.funext
  intro t
  let ev := Polynomial.evalRingHom t
  have mat : (1 + (Polynomial.X : ℝ[X]) • (-A).map Polynomial.C).map ev = 1-t • A := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [ev,sub_eq_add_neg]; ring
    · simp [ev,hij,sub_eq_add_neg]; ring
  change ev _ = _
  rw [RingHom.map_det,RingHom.mapMatrix_apply,mat,scaled_det h]
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_one,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  apply prod_congr rfl
  intro i _
  ring

end OMA.CosecantHankel

namespace OMA.CosecantHankel
open Matrix Finset OMA.S_mo_293159
open scoped Matrix.Norms.L2Operator

theorem signed_minors (m : ℕ) :
    Q m = (((1 + (Polynomial.X : Polynomial ℝ) • (-(G m)).map Polynomial.C).det :
      Polynomial ℝ) : PowerSeries ℝ) := by
  apply PowerSeries.ext
  intro k
  rw [Q,PowerSeries.coeff_mk,Polynomial.coeff_coe,coeff_det_one_add_X_smul_eq_sum_minors,
      Finset.mul_sum]
  apply sum_congr rfl
  intro s hs
  have hcard := (mem_powersetCard.mp hs).2
  rw [show (-(G m)).submatrix ((↑) : s → Fin m) ((↑) : s → Fin m) =
        -((G m).submatrix ((↑) : s → Fin m) ((↑) : s → Fin m)) from rfl,
      det_neg,principal_det,Fintype.card_coe,hcard]

theorem signed_factors (m : ℕ) (h : (G m).IsHermitian) :
    Q m = ∏ i, linearFactor (h.eigenvalues i) := by
  rw [signed_minors,det_polynomial h,← Polynomial.coeToPowerSeries.ringHom_apply,map_prod]
  apply prod_congr rfl
  intro i _
  simp [linearFactor]

end OMA.CosecantHankel

open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_293159.main := by
  intro m _
  have hp := OMA.CosecantHankel.hankel_posDef m
  refine ⟨hp,by simp,?_,?_⟩
  · intro k
    rw [OMA.CosecantHankel.signed_factors m hp.isHermitian,OMA.CosecantHankel.logDerivative_coeff]
    exact OMA.CosecantHankel.trace_power hp.isHermitian _
  · rw [OMA.CosecantHankel.trace_log_det hp,OMA.CosecantHankel.full_det]
