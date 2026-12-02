import OMAReductions.R_mo_315925_R1
import Mathlib

/-!
# Exceptional primitive conjugates of a sign polynomial

Its values are conjugate algebraic integers. Their nonzero product is the integer
resultant with the cyclotomic polynomial. Splitting this product at an arbitrary
subset of embeddings gives a logarithmic upper bound on the number of small values.

Source: https://mathoverflow.net/questions/315925/lower-bound-for-some-sums-of-roots-of-unity.
The source question is by shurtados. The formal statement credits Sudharsan Rajendiran.
-/

namespace OMA.SignedRoots
open OMA.S_mo_315925 Polynomial Finset Complex
open scoped Polynomial

noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/n)

noncomputable def wordPoly {n : ℕ} (a : Fin n → ℤ) : ℤ[X] :=
  ∑ i, C (a i)*X^(i:ℕ)

noncomputable def value {n : ℕ} (a : Fin n → ℤ) (z : ℂ) : ℂ := ∑ i, (a i:ℂ)*z^(i:ℕ)

theorem eval_word {n : ℕ} (a : Fin n → ℤ) (z : ℂ) :
    aeval z (wordPoly a) = value a z := by simp [wordPoly,value]

theorem value_zeta {n : ℕ} (a : Fin n → ℤ) : value a (zeta n)=signSum n a := rfl

theorem zeta_primitive {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- Nonvanishing at one primitive root is equivalent to nonvanishing at them all. -/
theorem eval_nonzero_at_conjugates {n : ℕ} (hn : 0 < n) {z y : ℂ} (hz : IsPrimitiveRoot z n)
    (hy : IsPrimitiveRoot y n) (P : ℤ[X]) (h : aeval z P ≠ 0) : aeval y P ≠ 0 := by
  intro q
  apply h
  rw [minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral hn),← cyclotomic_eq_minpoly hz hn,
    cyclotomic_eq_minpoly hy hn]
  exact (minpoly.isIntegrallyClosed_dvd_iff (hy.isIntegral hn) P).mp q

/-- The product over primitive conjugates is an integer resultant. -/
theorem integral_product (n : ℕ) (hn : 0 < n) (P : ℤ[X]) :
    ∃ D : ℤ, (D:ℂ)=∏ z ∈ primitiveRoots n ℂ, aeval z P := by
  classical
  let f := cyclotomic n ℤ
  let i : ℤ →+* ℂ := Int.castRingHom ℂ
  let _ : NeZero n := ⟨hn.ne'⟩
  refine ⟨resultant f P f.natDegree P.natDegree,?_⟩
  have hm : f.map i=cyclotomic n ℂ := map_cyclotomic n i
  have hi : Function.Injective i := Int.cast_injective
  have hdf : (f.map i).natDegree=f.natDegree := natDegree_map_eq_of_injective hi f
  have eq := resultant_eq_prod_eval (f.map i) (P.map i) P.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [hdf,resultant_map_map,hm,(cyclotomic.monic n ℂ).leadingCoeff,one_pow,one_mul,
    cyclotomic.roots_eq_primitiveRoots_val] at eq
  change i (resultant f P f.natDegree P.natDegree) = _
  refine eq.trans ?_
  change (∏ z ∈ primitiveRoots n ℂ, (P.map i).eval z) = _
  exact prod_congr rfl fun z _ => by rw [aeval_def,eval₂_eq_eval_map]; rfl

theorem conjugate_norm_product {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (P : ℤ[X]) (h : aeval z P ≠ 0) :
    1 ≤ ∏ y ∈ primitiveRoots n ℂ, ‖aeval y P‖ := by
  classical
  obtain ⟨D,he⟩ := integral_product n hn P
  have hneq : (∏ y ∈ primitiveRoots n ℂ, aeval y P) ≠ 0 := prod_ne_zero_iff.mpr
    fun y hy => eval_nonzero_at_conjugates hn hz ((mem_primitiveRoots hn).mp hy) P h
  have hD : D ≠ 0 := by intro e; rw [e,Int.cast_zero] at he; exact hneq he.symm
  have hI : (1:ℤ) ≤ |D| := by have v := abs_pos.mpr hD; omega
  have H : (1:ℝ) ≤ |(D:ℝ)| := by exact_mod_cast hI
  rw [← Complex.norm_intCast,he,norm_prod] at H
  exact H

/-- Any chosen subset of primitive conjugates can be isolated in the norm bound. -/
theorem product_split {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (P : ℤ[X]) (h : aeval z P ≠ 0) {U : Finset ℂ} (hU : U ⊆ primitiveRoots n ℂ)
    {a b : ℝ} (hsmall : ∀ y ∈ U, ‖aeval y P‖ ≤ a)
    (hlarge : ∀ y ∈ primitiveRoots n ℂ, y ∉ U → ‖aeval y P‖ ≤ b) :
    1 ≤ a^U.card*b^(n.totient-U.card) := by
  classical
  let S := primitiveRoots n ℂ
  have hU' : U ⊆ S := hU
  have eq := Finset.prod_sdiff hU' (f:=fun y => ‖aeval y P‖)
  have A : (∏ y ∈ U, ‖aeval y P‖) ≤ a^U.card := by
    simpa using (Finset.prod_le_prod (s:=U) (g:=fun _ => a) (fun _ _ => norm_nonneg _) hsmall)
  have B : (∏ y ∈ S \ U, ‖aeval y P‖) ≤ b^(n.totient-U.card) := by
    have H := Finset.prod_le_prod (s:=S \ U) (g:=fun _ => b) (fun y _ => norm_nonneg (aeval y P))
      (fun y hy => hlarge y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2)
    simpa only [prod_const,Finset.card_sdiff_of_subset hU',S,Complex.card_primitiveRoots] using H
  have hg := conjugate_norm_product hn hz P h
  change 1 ≤ ∏ y ∈ S, ‖aeval y P‖ at hg
  rw [← eq,mul_comm] at hg
  apply hg.trans
  exact mul_le_mul A B (prod_nonneg fun _ _ => norm_nonneg _) ((prod_nonneg fun _ _ => norm_nonneg _).trans A)

end OMA.SignedRoots

namespace OMA.SignedRoots
open OMA.S_mo_315925 Finset Polynomial Real Complex

def signWord {n : ℕ} (a : Fin n → ℤ) : Prop := ∀ i, a i=1 ∨ a i = -1

theorem value_le_length {n : ℕ} (a : Fin n → ℤ) (hs : signWord a) {z : ℂ} (hz : ‖z‖=1) :
    ‖value a z‖ ≤ n := by
  apply (norm_sum_le _ _).trans
  have h (i : Fin n) : ‖(a i:ℂ)*z^(i:ℕ)‖=1 := by
    rw [norm_mul,norm_pow,hz,one_pow,mul_one]
    rcases hs i with h | h <;> simp [h]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,le_refl]

noncomputable def exceptional {n : ℕ} (a : Fin n → ℤ) (c : ℝ) : Finset ℂ := by
  classical
  exact (primitiveRoots n ℂ).filter (fun z => ‖value a z‖ < Real.exp (-(c*(n:ℝ))))

/-- For every sign vector separately, only logarithmically many primitive Fourier modes
can be smaller than the proposed exponential threshold. -/
theorem exceptional_count {n : ℕ} (hn : 0 < n) (a : Fin n → ℤ) (hs : signWord a)
    (hne : signSum n a ≠ 0) {c : ℝ} (hc : 0 < c) :
    c*((exceptional a c).card:ℝ) ≤ Real.log n := by
  classical
  let S := exceptional a c
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnf : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hU : S ⊆ primitiveRoots n ℂ := Finset.filter_subset _ _
  have hζ : aeval (zeta n) (wordPoly a) ≠ 0 := by simpa only [eval_word,value_zeta] using hne
  have h := product_split hn (zeta_primitive hn.ne') (wordPoly a) hζ hU
    (a:=Real.exp (-(c*(n:ℝ)))) (b:=(n:ℝ))
    (fun z h => by rw [eval_word]; exact (Finset.mem_filter.mp h).2.le)
    (fun z hz _ => by rw [eval_word]; exact value_le_length a hs (((mem_primitiveRoots hn).mp hz).norm'_eq_one hn.ne'))
  have e := Real.log_le_log zero_lt_one h
  rw [Real.log_one,Real.log_mul (pow_pos (Real.exp_pos _) _).ne' (pow_pos hn' _).ne',
    Real.log_pow,Real.log_exp,Real.log_pow] at e
  have hcard : n.totient-S.card ≤ n := (Nat.sub_le _ _).trans (Nat.totient_le n)
  have hcard' : ((n.totient-S.card:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcard' (Real.log_nonneg hnf)
  change c*(S.card:ℝ) ≤ Real.log n
  apply le_of_mul_le_mul_left _ hn'
  nlinarith only [e,hmul]

theorem resulting_lower {n : ℕ} (hn : 0 < n) (a : Fin n → ℤ) (hs : signWord a)
    (hne : signSum n a ≠ 0) (U : Finset ℂ) (hU : U ⊆ primitiveRoots n ℂ)
    (he : ∀ z ∈ U, ‖value a z‖ ≤ ‖signSum n a‖) {c : ℝ} (hc : 0 < c)
    (hcount : Real.log n < c*(U.card:ℝ)) :
    Real.exp (-(c*(n:ℝ))) ≤ ‖signSum n a‖ := by
  classical
  by_contra! h
  have sub : U ⊆ exceptional a c := fun z hz => Finset.mem_filter.mpr ⟨hU hz,(he z hz).trans_lt h⟩
  have hsize : (U.card:ℝ) ≤ (exceptional a c).card := by exact_mod_cast Finset.card_le_card sub
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hsize hc.le).trans (exceptional_count hn a hs hne hc))) hcount

end OMA.SignedRoots

open OMA.SignedRoots Finset

theorem OMA.solution : OMA.R_mo_315925_R1.H1 := by
  classical
  intro n hn a hs hne c hc T hT hsmall
  have hsub : T ⊆ exceptional a c := fun y hy => Finset.mem_filter.mpr ⟨hT hy,hsmall y hy⟩
  have hcard : (T.card:ℝ) ≤ ((exceptional a c).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
  exact (mul_le_mul_of_nonneg_left hcard hc.le).trans (exceptional_count hn.pos a hs hne hc)
