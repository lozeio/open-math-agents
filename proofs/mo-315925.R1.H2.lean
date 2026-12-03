import OMAReductions.R_mo_315925_R1
import Mathlib

/-!
# Uniform bounds for cyclic sign changes and geometric progressions

A nonzero cyclic difference turns a word with B changes into an integer polynomial
of coefficient mass at most 2B. For K arithmetic progressions multiply by their K
geometric denominators. The remaining numerator has uniformly bounded values at all
primitive embeddings independently of the lengths, positions and step sizes.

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

namespace OMA.SignedRoots
open OMA.S_mo_315925 Finset Polynomial Real Complex

/-- A short integer polynomial certificate transfers a uniform conjugate upper bound to a
pointwise lower bound, irrespective of the coefficient count of the original word. -/
theorem multiplier_estimate {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (R : ℤ[X]) (D S : ℂ) (he : aeval z R=D*S) (hD : D ≠ 0) (hS : S ≠ 0)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hu : ‖D‖ ≤ B)
    (hb : ∀ y ∈ primitiveRoots n ℂ, ‖aeval y R‖ ≤ A) :
    Real.exp (-((Real.log A + Real.log B)*(n:ℝ))) ≤ ‖S‖ := by
  classical
  have hR : aeval z R ≠ 0 := he ▸ mul_ne_zero hD hS
  have hz' : z ∈ primitiveRoots n ℂ := (mem_primitiveRoots hn).mpr hz
  have e := product_split hn hz R hR (U:={z}) (Finset.singleton_subset_iff.mpr hz')
    (a:=B*‖S‖) (b:=A)
    (fun y hy => by
      obtain rfl := Finset.mem_singleton.mp hy
      rw [he,norm_mul]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    (fun y hy _ => hb y hy)
  simp only [Finset.card_singleton,pow_one] at e
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hSp : 0 < ‖S‖ := norm_pos_iff.mpr hS
  have H := Real.log_le_log zero_lt_one e
  rw [Real.log_one,Real.log_mul (mul_pos hBp hSp).ne' (pow_pos hAp _).ne',
    Real.log_mul hBp.ne' hSp.ne',Real.log_pow] at H
  have hf : ((n.totient-1:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n.totient 1).trans (Nat.totient_le n)
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have Ha := mul_le_mul_of_nonneg_right hf (Real.log_nonneg hA)
  have Hb := mul_le_mul_of_nonneg_right hN (Real.log_nonneg hB)
  rw [← Real.exp_log hSp,Real.exp_le_exp]
  nlinarith only [H,Ha,Hb]

theorem pow_fin_add {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n) (i q : Fin n) :
    z^((i+q:Fin n):ℕ) = z^(i:ℕ)*z^(q:ℕ) := by
  rw [Fin.val_add,← pow_add]
  simpa only [← hz.eq_orderOf] using pow_mod_orderOf z (i.val+q.val)

theorem one_sub_root_ne {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n)
    (q : Fin n) (hq : 0 < q.val) : 1-z^(q:ℕ) ≠ 0 := by
  intro h
  have hd := (hz.pow_eq_one_iff_dvd q.val).mp (sub_eq_zero.mp h).symm
  exact (Nat.not_le_of_lt q.isLt) (Nat.le_of_dvd hq hd)

theorem one_sub_root_norm {z : ℂ} (hz : ‖z‖=1) (q : ℕ) : ‖1-z^q‖ ≤ 2 := by
  simpa only [norm_one,norm_pow,hz,one_pow,one_add_one_eq_two] using norm_sub_le (1:ℂ) (z^q)

end OMA.SignedRoots

namespace OMA.SignedRoots
open Finset Polynomial Complex Real OMA.S_mo_315925

def diffWord {n : ℕ} (a : Fin n → ℤ) (q : Fin n) : Fin n → ℤ :=
  fun i => a i - a (i-q)

def changes {n : ℕ} (a : Fin n → ℤ) (q : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i ≠ a (i-q))

theorem value_diff {n : ℕ} [NeZero n] (a : Fin n → ℤ) (q : Fin n)
    {z : ℂ} (hz : IsPrimitiveRoot z n) :
    value (diffWord a q) z = (1-z^(q:ℕ))*value a z := by
  classical
  have e := Equiv.sum_comp (Equiv.addRight q) (fun i : Fin n => (a (i-q):ℂ)*z^(i:ℕ))
  change (∑ i : Fin n, (a ((i+q)-q):ℂ)*z^((i+q:Fin n):ℕ)) = _ at e
  simp only [add_sub_cancel_right,pow_fin_add hz] at e
  change (∑ i : Fin n, ((a i-a (i-q):ℤ):ℂ)*z^(i:ℕ)) = _
  simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [← e]
  unfold value
  simp only [← mul_assoc,← Finset.sum_mul]
  ring

theorem value_diff_bound {n : ℕ} (a : Fin n → ℤ) (hs : signWord a) (q : Fin n)
    {z : ℂ} (hz : ‖z‖=1) : ‖value (diffWord a q) z‖ ≤ 2*((changes a q).card:ℝ) := by
  classical
  apply (norm_sum_le _ _).trans
  let f : Fin n → ℝ := fun i => ‖((diffWord a q i:ℤ):ℂ)*z^(i:ℕ)‖
  have h (i : Fin n) : f i ≤ if a i ≠ a (i-q) then (2:ℝ) else 0 := by
    dsimp only [f,diffWord]
    rw [norm_mul,norm_pow,hz,one_pow,mul_one]
    by_cases he : a i = a (i-q)
    · simp [he]
    · simp only [if_pos he,Int.cast_sub]
      rcases hs i with hi | hi <;> rcases hs (i-q) with hj | hj <;> norm_num [hi,hj]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  change (∑ i : Fin n, f i) ≤ _
  apply H.trans
  rw [← Finset.sum_filter]
  simp [changes,mul_comm]

/-- Uniform exponential lower bound whenever at most B signs change under a nonzero
cyclic shift. The bound is uniform in the prime, the shift and the placement of the runs. -/
theorem lower_of_bounded_changes {B n : ℕ} (hn : 0 < n) (a : Fin n → ℤ)
    (hs : signWord a) (hne : signSum n a ≠ 0) (q : Fin n) (hq : 0 < q.val)
    (hb : (changes a q).card ≤ B) :
    Real.exp (-((Real.log (2*((B:ℝ)+1)) + Real.log 2)*(n:ℝ))) ≤ ‖signSum n a‖ := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  have hz := zeta_primitive hn.ne'
  apply multiplier_estimate hn hz (wordPoly (diffWord a q)) (1-zeta n^(q:ℕ)) (signSum n a)
  · rw [eval_word,value_diff a q hz,value_zeta]
  · exact one_sub_root_ne hz q hq
  · exact hne
  · have : 0 ≤ (B:ℝ) := by positivity
    linarith
  · norm_num
  · exact one_sub_root_norm (hz.norm'_eq_one hn.ne') _
  · intro y hy
    rw [eval_word]
    have hcard : ((changes a q).card:ℝ) ≤ (B:ℝ) := by exact_mod_cast hb
    have H := value_diff_bound a hs q (((mem_primitiveRoots hn).mp hy).norm'_eq_one hn.ne')
    linarith

end OMA.SignedRoots

namespace OMA.SignedRoots
open OMA.S_mo_315925 Polynomial Finset Real Complex

noncomputable def progressionValue {K : ℕ} (b d L : Fin K → ℕ) (v : Fin K → ℤ) (y : ℂ) : ℂ :=
  ∑ i, (v i:ℂ)*y^(b i)*(∑ l ∈ Finset.range (L i), (y^(d i))^l)

noncomputable def progressionPoly {K : ℕ} (b d L : Fin K → ℕ) (v : Fin K → ℤ) : ℤ[X] :=
  ∑ i, C (v i)*X^(b i)*(∑ l ∈ Finset.range (L i), (X^(d i))^l)

noncomputable def denomPoly {K : ℕ} (d : Fin K → ℕ) : ℤ[X] := ∏ i, (1-X^(d i))

theorem eval_progressions {K : ℕ} (b d L : Fin K → ℕ) (v : Fin K → ℤ) (y : ℂ) :
    aeval y (progressionPoly b d L v)=progressionValue b d L v y := by
  simp [progressionPoly,progressionValue]

theorem eval_denom {K : ℕ} (d : Fin K → ℕ) (y : ℂ) :
    aeval y (denomPoly d)=∏ i, (1-y^(d i)) := by simp [denomPoly]

theorem denom_bound {K : ℕ} (d : Fin K → ℕ) {y : ℂ} (hy : ‖y‖=1) (U : Finset (Fin K)) :
    ‖∏ j ∈ U, (1-y^(d j))‖ ≤ (2:ℝ)^K := by
  classical
  rw [norm_prod]
  have H := Finset.prod_le_prod (s:=U) (g:=fun _ => (2:ℝ)) (fun j _ => norm_nonneg (1-y^(d j)))
    (fun j _ => one_sub_root_norm hy (d j))
  simp only [Finset.prod_const] at H
  apply H.trans
  exact pow_le_pow_right₀ (by norm_num) (by simpa only [Fintype.card_fin] using Finset.card_le_univ U)

theorem geometric_cancel {K : ℕ} (b d L : Fin K → ℕ) (v : Fin K → ℤ) (y : ℂ) (i : Fin K) :
    (∏ j, (1-y^(d j)))*((v i:ℂ)*y^(b i)*(∑ l ∈ Finset.range (L i), (y^(d i))^l)) =
    ((v i:ℂ)*y^(b i))*(1-(y^(d i))^(L i))*
      (∏ j ∈ Finset.univ.erase i, (1-y^(d j))) := by
  classical
  have H := Finset.prod_erase_mul Finset.univ (fun j : Fin K => (1-y^(d j))) (Finset.mem_univ i)
  rw [← H,← geom_sum_mul_neg (y^(d i)) (L i)]
  ring

theorem progression_numerator_bound {K : ℕ} (b d L : Fin K → ℕ) (v : Fin K → ℤ)
    (hw : ∀ i, ‖(v i:ℂ)‖ ≤ 2) {y : ℂ} (hy : ‖y‖=1) :
    ‖aeval y (denomPoly d * progressionPoly b d L v)‖ ≤ 1+(K:ℝ)*2^(K+2) := by
  classical
  rw [map_mul,eval_denom,eval_progressions,progressionValue,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  have hterm (i : Fin K) : ‖(∏ j, (1-y^(d j)))*((v i:ℂ)*y^(b i)*
      (∑ l ∈ Finset.range (L i), (y^(d i))^l))‖ ≤ (2:ℝ)^(K+2) := by
    rw [geometric_cancel,norm_mul,norm_mul,norm_mul,norm_pow,hy,one_pow,mul_one,← pow_mul]
    have h := mul_le_mul (hw i) (one_sub_root_norm hy (d i*L i)) (norm_nonneg _) (by norm_num)
    have hh := mul_le_mul h (denom_bound d hy (Finset.univ.erase i)) (norm_nonneg _) (by norm_num)
    apply hh.trans
    rw [pow_add]
    ring_nf <;> exact le_rfl
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  linarith

/-- A signed sum which is a sum of K weighted geometric progressions satisfies the desired
exponential estimate, even if their lengths and distinct steps grow with n. -/
theorem lower_of_progressions {K n : ℕ} (hn : 0 < n) (a : Fin n → ℤ)
    (hne : signSum n a ≠ 0) (b d L : Fin K → ℕ) (v : Fin K → ℤ)
    (hw : ∀ i, ‖(v i:ℂ)‖ ≤ 2) (hd : ∀ i, ¬ n ∣ d i)
    (he : signSum n a=progressionValue b d L v (zeta n)) :
    Real.exp (-((Real.log (1+(K:ℝ)*2^(K+2)) + Real.log ((2:ℝ)^K))*(n:ℝ))) ≤
      ‖signSum n a‖ := by
  classical
  have hz := zeta_primitive hn.ne'
  have hp : 0 ≤ (K:ℝ)*2^(K+2) := by positivity
  apply multiplier_estimate hn hz (denomPoly d * progressionPoly b d L v)
    (∏ i, (1-zeta n^(d i))) (signSum n a)
  · rw [map_mul,eval_denom,eval_progressions,he]
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr fun h => hd i ((hz.pow_eq_one_iff_dvd _).mp h.symm)
  · exact hne
  · linarith
  · exact one_le_pow₀ (by norm_num)
  · exact denom_bound d (hz.norm'_eq_one hn.ne') Finset.univ
  · intro y hy
    exact progression_numerator_bound b d L v hw (((mem_primitiveRoots hn).mp hy).norm'_eq_one hn.ne')

end OMA.SignedRoots

open OMA.SignedRoots OMA.S_mo_315925 Finset

theorem OMA.solution : OMA.R_mo_315925_R1.H2 := by
  classical
  intro B
  let c := Real.log (2*((B:ℝ)+1))+Real.log 2
  let g := fun j : ℕ => Real.log (1+(j:ℝ)*2^(j+2))+Real.log ((2:ℝ)^j)
  let T := Finset.range (B+1)
  have hT : T.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let C := max 1 (max c (T.sup' hT g))
  have hc : c ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n hn a hs hne kind
  have hrate (b : ℝ) (hb : b ≤ C) : Real.exp (-(C*(n:ℝ))) ≤ Real.exp (-(b*(n:ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))
  rcases kind with ⟨q,hq,hb⟩ | ⟨m,hm,b,d,L,v,hv,hd,he⟩
  · exact (hrate c hc).trans (lower_of_bounded_changes hn.pos a hs hne q hq hb)
  · have hsup : g m ≤ T.sup' hT g := Finset.le_sup' g (Finset.mem_range.mpr (by omega))
    have hle : g m ≤ C := (hsup.trans (le_max_right _ _)).trans (le_max_right _ _)
    exact (hrate (g m) hle).trans (lower_of_progressions hn.pos a hne b d L v hv hd he)
