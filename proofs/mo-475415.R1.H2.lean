import OMAReductions.R_mo_475415_R1
import Mathlib

/-!
# Integer recurrence at the same order

Source: Richard Stanley, https://mathoverflow.net/questions/475415. The original statement is by @JeremyDevs.
-/

section

namespace OMA.PrimeRecurrences
open Polynomial Finset
open scoped nonZeroDivisors

theorem extract_scalar (L : ℝ →ₗ[ℚ] ℚ) (a : ℝ) (r : ℚ) : L (a*(r:ℝ)) = L a*r := by
  simpa [Algebra.smul_def,mul_comm] using L.map_smul r a


/-- One rational linear functional detects a whole finite family of nonzero scalars. -/
theorem finite_scalar_functional {ι : Type*} (v : ι → ℝ) (S : Finset ι) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ i ∈ S, v i ≠ 0 → L (v i) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨L,hl⟩ := ih
    by_cases safe : v a ≠ 0 → L (v a) ≠ 0
    · exact ⟨L,fun i hi => by rcases mem_insert.mp hi with rfl | rem; exact safe; exact hl i rem⟩
    push Not at safe
    obtain ⟨M,hm⟩ := Module.Projective.exists_dual_ne_zero ℚ safe.1
    let forbidden := S.image (fun i => -(L (v i)) / M (v i))
    obtain ⟨B,hB⟩ := forbidden.finite_toSet.bddAbove
    let c := max B 0 + 1
    have pos : 0 < c := by dsimp [c]; linarith [le_max_right B 0]
    refine ⟨L+c • M,fun i hi hn => ?_⟩
    change L (v i) + c*M (v i) ≠ 0
    rcases mem_insert.mp hi with rfl | rem
    · rw [safe.2,zero_add]
      exact mul_ne_zero pos.ne' hm
    by_cases z : M (v i) = 0
    · simpa only [z,mul_zero,add_zero] using hl i rem hn
    intro eq
    have bad : c = -(L (v i)) / M (v i) := (eq_div_iff z).mpr (by linarith)
    have low := hB (show -(L (v i)) / M (v i) ∈ forbidden from mem_image_of_mem _ rem)
    dsimp [c] at bad
    linarith [le_max_left B 0]

/-- A recurrence with real polynomial coefficients for an integer sequence descends to the
integers at the same order. One rational linear functional preserves the nonzero leading term. -/
theorem integral_recurrence_support (f : ℕ → ℤ) {d : ℕ} (P : Fin (d+1) → Polynomial ℝ)
    (hp : P (Fin.last d) ≠ 0) (rec : ∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℝ)*(f (n+i):ℝ)=0) :
    ∃ Q : Fin (d+1) → Polynomial ℤ, Q (Fin.last d) ≠ 0 ∧
      (∀ i k, (Q i).coeff k = 0 ↔ (P i).coeff k = 0) ∧
      ∀ n : ℕ, ∑ i : Fin (d+1), (Q i).eval (n:ℤ)*f (n+i)=0 := by
  classical
  let N := (univ.sup fun i => (P i).natDegree)+1
  have ltN (i : Fin (d+1)) : (P i).natDegree<N := Nat.lt_succ_of_le (le_sup (f:=fun i => (P i).natDegree) (mem_univ i))
  let lead := Fin.last d
  let top : Fin N := ⟨(P lead).natDegree,ltN lead⟩
  have nz : (P lead).coeff top.val ≠ 0 := by
    change (P lead).leadingCoeff ≠ 0
    exact leadingCoeff_ne_zero.mpr hp
  obtain ⟨L,keep⟩ := finite_scalar_functional (fun s : Fin (d+1) × Fin N => (P s.1).coeff s.2.val) univ
  let b (s : Fin (d+1) × Fin N) : ℚ := L ((P s.1).coeff s.2.val)
  obtain ⟨D,hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) b
  have numer (s : Fin (d+1) × Fin N) : ∃ a : ℤ, (a:ℚ) = (D.val:ℚ)*b s := by
    obtain ⟨a,ha⟩ := hD s
    exact ⟨a,by simpa [Algebra.smul_def] using ha⟩
  choose a ha using numer
  let Q (i : Fin (d+1)) := Polynomial.ofFn N (fun j => a (i,j))
  have dn : (D.val:ℚ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero D.property)
  refine ⟨Q,?_,?_,?_⟩
  · have an : (a (lead,top):ℚ) ≠ 0 := (ha _).trans_ne (mul_ne_zero dn (keep (lead,top) (mem_univ _) nz))
    intro h0
    have eq := congrArg (fun p : Polynomial ℤ => p.coeff top.val) h0
    change (Polynomial.ofFn N (fun j => a (lead,j))).coeff top.val = (0:Polynomial ℤ).coeff top.val at eq
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ top.isLt,coeff_zero] at eq
    exact an (by exact_mod_cast eq)

  · intro i k
    by_cases hk : k < N
    · let j : Fin N := ⟨k,hk⟩
      change (Polynomial.ofFn N (fun l => a (i,l))).coeff k = 0 ↔ _
      rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hk]
      constructor
      · intro zero
        by_contra bad
        have nq : (a (i,j) : ℚ) ≠ 0 := (ha _).trans_ne (mul_ne_zero dn (keep (i,j) (mem_univ _) bad))
        exact nq (by exact_mod_cast zero)
      · intro zero
        have eq := ha (i,j)
        simp only [b,j,zero,map_zero,mul_zero] at eq
        exact_mod_cast eq
    · have high : (P i).natDegree < k := (ltN i).trans_le (Nat.le_of_not_gt hk)
      simp only [Q,Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk),
        coeff_eq_zero_of_natDegree_lt high]
  intro n
  have ev (i : Fin (d+1)) : (P i).eval (n:ℝ) = ∑ j : Fin N,(P i).coeff j.val*(n:ℝ)^j.val := by
    rw [Polynomial.eval_eq_sum_range' (ltN i),← Fin.sum_univ_eq_sum_range]
  have term (i : Fin (d+1)) (j : Fin N) :
      L ((P i).coeff j.val*(n:ℝ)^j.val*(f (n+i):ℝ)) = b (i,j)*((n:ℚ)^j.val*(f (n+i):ℚ)) := by
    rw [mul_assoc]
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast] using
      extract_scalar L ((P i).coeff j.val) ((n:ℚ)^j.val*(f (n+i):ℚ))
  have relation := congrArg L (rec n)
  simp only [ev,Finset.sum_mul,map_sum,map_zero,term] at relation
  have qev (i : Fin (d+1)) : (Q i).eval (n:ℤ) = ∑ j : Fin N, a (i,j)*(n:ℤ)^j.val := by
    simp [Q,Polynomial.ofFn_eq_sum_monomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  have rat : (∑ i : Fin (d+1), ∑ j : Fin N, (a (i,j):ℚ)*(n:ℚ)^j.val*(f (n+i):ℚ)) = 0 := by
    simp_rw [ha, mul_assoc]
    simp_rw [← Finset.mul_sum]
    rw [relation,mul_zero]
  simp_rw [qev,Finset.sum_mul]
  exact_mod_cast rat


theorem integral_recurrence (f : ℕ → ℤ) {d : ℕ} (P : Fin (d+1) → Polynomial ℝ)
    (hp : P (Fin.last d) ≠ 0) (rec : ∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℝ)*(f (n+i):ℝ)=0) :
    ∃ Q : Fin (d+1) → Polynomial ℤ, Q (Fin.last d) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (d+1), (Q i).eval (n:ℤ)*f (n+i)=0 := by
  obtain ⟨Q,hl,_,eq⟩ := integral_recurrence_support f P hp rec
  exact ⟨Q,hl,eq⟩


/-- An individual constant polynomial stays constant under support-preserving descent. -/
theorem transferred_constant {P : Polynomial ℝ} {Q : Polynomial ℤ} {x : ℝ}
    (support : ∀ k, Q.coeff k = 0 ↔ P.coeff k = 0) (h : P = C x) :
    Q = C (Q.coeff 0) ∧ (Q.coeff 0 = 0 ↔ x = 0) := by
  refine ⟨?_,by simpa only [h,coeff_C_zero] using support 0⟩
  ext k
  cases k with
  | zero => simp
  | succ k =>
    have zero := (support (k+1)).mpr (by simp [h])
    rw [coeff_C]
    simpa only [Nat.succ_ne_zero,if_false] using zero

end OMA.PrimeRecurrences
end

theorem OMA.solution : OMA.R_mo_475415_R1.H2 := by
  intro f d P hl rec
  exact OMA.PrimeRecurrences.integral_recurrence f P hl rec
