import OMAReductions.R_mo_315925_R1
import Mathlib

/-!
# Fourier energy and small-ball probability for signed prime-order root sums

For the positive-coordinate set of size m the exact nontrivial Fourier energy is
m(n-m). Two conjugate embeddings and the arithmetic-geometric mean inequality give
a pointwise lower bound with exponent (n-3)/4. A separate packing argument bounds
the number of sign vectors in any small disk by 2^n divided by a binomial coefficient.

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
open OMA.S_mo_315925 Polynomial Finset Complex Real
open scoped symmDiff

def bit {n : ℕ} (U : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ U then 1 else 0

def signedSet {n : ℕ} (U : Finset (Fin n)) (i : Fin n) : ℤ := 2*bit U i-1

def delta {n : ℕ} (U V : Finset (Fin n)) (i : Fin n) : ℤ := bit U i - bit V i

theorem signed_difference {n : ℕ} (U V : Finset (Fin n)) :
    signSum n (signedSet U)-signSum n (signedSet V) = 2*value (delta U V) (zeta n) := by
  change value (signedSet U) (zeta n)-value (signedSet V) (zeta n)=_
  simp only [value,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [signedSet,delta,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
  ring

theorem delta_nonzero {n : ℕ} (hn : n.Prime) {U V : Finset (Fin n)} (hne : U ≠ V)
    (hs : (U ∆ V).card < n) : value (delta U V) (zeta n) ≠ 0 := by
  classical
  intro h
  obtain ⟨i,hi⟩ := Finset.symmDiff_nonempty.mpr hne
  have hmiss : U ∆ V ≠ Finset.univ := by intro he; simpa [he] using hs
  have ex : ∃ j : Fin n, j ∉ U ∆ V := by
    by_contra! hh
    exact hmiss (Finset.eq_univ_of_forall hh)
  obtain ⟨j,hj⟩ := ex
  have H := ((zeta_primitive hn.ne_zero).sum_eq_zero_iff_forall_eq_int hn (delta U V)).mp h i j
  rw [Finset.mem_symmDiff] at hi hj
  rcases hi with hi | hi <;> by_cases hV : j ∈ V <;> by_cases hU : j ∈ U <;>
    simp_all [delta,bit]

theorem delta_bound {n : ℕ} (U V : Finset (Fin n)) {y : ℂ} (hy : ‖y‖=1) :
    ‖value (delta U V) y‖ ≤ ((U ∆ V).card:ℝ) := by
  classical
  apply (norm_sum_le _ _).trans
  have h (i : Fin n) : ‖((delta U V i:ℤ):ℂ)*y^(i:ℕ)‖ = if i ∈ U ∆ V then (1:ℝ) else 0 := by
    rw [norm_mul,norm_pow,hy,one_pow,mul_one]
    by_cases hu : i ∈ U <;> by_cases hv : i ∈ V <;> simp [delta,bit,hu,hv,Finset.mem_symmDiff]
  simp only [h]
  rw [← Finset.sum_filter]
  simp

theorem short_delta_lower {n r : ℕ} (hn : n.Prime) (hr : 0 < r) (hrn : 2*r < n)
    {U V : Finset (Fin n)} (hne : U ≠ V) (hd : (U ∆ V).card ≤ 2*r) :
    Real.exp (-(Real.log (2*(r:ℝ))*(n:ℝ))) ≤ ‖value (delta U V) (zeta n)‖ := by
  classical
  have hz := zeta_primitive hn.ne_zero
  have A : (1:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast (show 1 ≤ 2*r by omega)
  have H := multiplier_estimate hn.pos hz (wordPoly (delta U V)) 1 (value (delta U V) (zeta n))
    (by simp only [eval_word,one_mul]) one_ne_zero (delta_nonzero hn hne (hd.trans_lt hrn)) A
    (B:=1) (le_refl _) (by simp) (fun y hy => by
      rw [eval_word]
      apply (delta_bound U V (((mem_primitiveRoots hn.pos).mp hy).norm'_eq_one hn.ne_zero)).trans
      exact_mod_cast hd)
  simpa only [Real.log_one,add_zero] using H

noncomputable def smallWords (n : ℕ) (z : ℂ) (s : ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun U => ‖signSum n (signedSet U)-z‖ < s)

/-- In any open disk of this radius the contributing words have Hamming distance greater
than 2r. This includes the two constant words when the disk contains zero. -/
theorem smallWords_separated {n r : ℕ} (hn : n.Prime) (hr : 0 < r) (hrn : 2*r < n)
    {z : ℂ} {U V : Finset (Fin n)}
    (hU : U ∈ smallWords n z (Real.exp (-(Real.log (2*(r:ℝ))*(n:ℝ)))))
    (hV : V ∈ smallWords n z (Real.exp (-(Real.log (2*(r:ℝ))*(n:ℝ)))))
    (hd : (U ∆ V).card ≤ 2*r) : U=V := by
  classical
  by_contra hn'
  have H := short_delta_lower hn hr hrn hn' hd
  have hu := (Finset.mem_filter.mp hU).2
  have hv := (Finset.mem_filter.mp hV).2
  have ht := norm_sub_le (signSum n (signedSet U)-z) (signSum n (signedSet V)-z)
  rw [sub_sub_sub_cancel_right,signed_difference,norm_mul] at ht
  norm_num only [Complex.norm_ofNat] at ht
  linarith

/-- For uniformly random signs the probability in any disk is at most the reciprocal of
the binomial coefficient. The choice 2r ≤ exp(100) gives the threshold in the source. -/
theorem small_ball_packing {n r : ℕ} (hn : n.Prime) (hr : 0 < r) (hrn : 2*r < n) (z : ℂ) :
    (smallWords n z (Real.exp (-(Real.log (2*(r:ℝ))*(n:ℝ))))).card * n.choose r ≤ 2^n := by
  classical
  let B := smallWords n z (Real.exp (-(Real.log (2*(r:ℝ))*(n:ℝ))))
  let T := Finset.univ.powersetCard r (α:=Fin n)
  let f : B × T → Finset (Fin n) := fun x => x.1.val ∆ x.2.val
  have hi : Function.Injective f := by
    rintro ⟨⟨U,hU⟩,⟨E,hE⟩⟩ ⟨⟨V,hV⟩,⟨F,hF⟩⟩ he
    change U ∆ E = V ∆ F at he
    have hs : U ∆ V ⊆ E ∪ F := by
      intro i hi
      have q : i ∈ U ∆ E ↔ i ∈ V ∆ F := by rw [he]
      simp only [Finset.mem_symmDiff,Finset.mem_union] at hi q ⊢
      tauto
    have hec : E.card=r := (Finset.mem_powersetCard.mp hE).2
    have hfc : F.card=r := (Finset.mem_powersetCard.mp hF).2
    have hc := (Finset.card_le_card hs).trans (Finset.card_union_le E F)
    rw [hec,hfc] at hc
    obtain rfl := smallWords_separated hn hr hrn hU hV (by omega)
    have ef : E=F := by
      ext i
      have q : i ∈ U ∆ E ↔ i ∈ U ∆ F := by rw [he]
      simp only [Finset.mem_symmDiff] at q
      tauto
    subst F
    rfl
  have H := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_prod,Fintype.card_coe,T,Finset.card_powersetCard,Finset.card_univ,
    Fintype.card_fin,Fintype.card_finset,B] using H

end OMA.SignedRoots

namespace OMA.SignedRoots
open Polynomial Finset Complex
open scoped ComplexConjugate

theorem root_power_one {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n) (a : ℕ) : (z^a)^n=1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]

theorem root_sum_reindex {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0<n) {z : ℂ}
    (hz : IsPrimitiveRoot z n) (f : ℂ → M) :
    ∑ y ∈ nthRootsFinset n (1:ℂ), f y = ∑ j : Fin n, f (z^(j:ℕ)) := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  have eq : (Finset.univ.image (fun j : Fin n => z^(j:ℕ)))=nthRootsFinset n 1 := by
    ext y
    rw [Finset.mem_image,Polynomial.mem_nthRootsFinset hn]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact root_power_one hz _
    · intro hy
      obtain ⟨j,hj,rfl⟩ := hz.eq_pow_of_pow_eq_one hy
      exact ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩
  rw [← eq,Finset.sum_image]
  intro a _ b _ e
  exact Fin.ext (hz.pow_inj a.isLt b.isLt e)

theorem orthogonality {n : ℕ} (hn : 0<n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (i k : Fin n) :
    ∑ j : Fin n, (z^(j:ℕ))^(i:ℕ)*conj ((z^(j:ℕ))^(k:ℕ)) = if i=k then (n:ℂ) else 0 := by
  classical
  let q := z^(i:ℕ)*conj (z^(k:ℕ))
  have conj_mul_one (a : ℕ) : conj (z^a)*z^a=1 := by
    rw [Complex.conj_mul',norm_pow,hz.norm'_eq_one hn.ne',one_pow]
    norm_num
  have Hq : q^n=1 := by
    rw [show q=z^(i:ℕ)*conj (z^(k:ℕ)) from rfl,mul_pow,← map_pow,root_power_one hz,
      root_power_one hz,map_one,one_mul]
  trans ∑ j : Fin n, q^(j:ℕ)
  · apply Finset.sum_congr rfl
    intro j _
    dsimp only [q]
    rw [mul_pow,← map_pow]
    simp only [← pow_mul,Nat.mul_comm j.val]
  rw [Fin.sum_univ_eq_sum_range (fun j => q^j)]
  by_cases he : i=k
  · subst k
    have eq : q=1 := by dsimp only [q]; rw [mul_comm,conj_mul_one]
    simp [eq]
  · rw [if_neg he]
    have hne : q ≠ 1 := by
      intro h
      apply he
      apply Fin.ext
      apply hz.pow_inj i.isLt k.isLt
      calc
        z^(i:ℕ) = q*z^(k:ℕ) := by dsimp only [q]; rw [mul_assoc,conj_mul_one,mul_one]
        _ = z^(k:ℕ) := by rw [h,one_mul]
    have H := geom_sum_mul q n
    rw [Hq,sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hne)

noncomputable def subsetValue {n : ℕ} (U : Finset (Fin n)) (y : ℂ) : ℂ := ∑ i ∈ U, y^(i:ℕ)

theorem root_second_moment {n : ℕ} (hn : 0<n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (U : Finset (Fin n)) :
    ∑ y ∈ nthRootsFinset n (1:ℂ), ‖subsetValue U y‖^2 = (n:ℝ)*U.card := by
  classical
  rw [root_sum_reindex hn hz]
  have H : ∑ j : Fin n, subsetValue U (z^(j:ℕ))*conj (subsetValue U (z^(j:ℕ))) =
      (n:ℂ)*U.card := by
    simp only [subsetValue,map_sum,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ k ∈ U, ∑ i ∈ U, ∑ j : Fin n, (z^(j:ℕ))^(i:ℕ)*conj ((z^(j:ℕ))^(k:ℕ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp only [orthogonality hn hz]; simp [mul_comm]
  simpa only [Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.ofReal_inj] using H

theorem primitive_second_moment {n : ℕ} (hn : n.Prime) (U : Finset (Fin n)) :
    ∑ y ∈ primitiveRoots n ℂ, ‖subsetValue U y‖^2 = (U.card:ℝ)*((n:ℝ)-U.card) := by
  classical
  have H := root_second_moment hn.pos (zeta_primitive hn.ne_zero) U
  have hb : (1:ℂ) ∉ primitiveRoots n ℂ := by
    intro h
    have hh := ((mem_primitiveRoots hn.pos).mp h).ne_one hn.one_lt
    exact hh rfl
  rw [nthRootsFinset_eq_of_prime hn,Finset.sum_union (Finset.disjoint_singleton_right.mpr hb),
    Finset.sum_singleton] at H
  simp only [subsetValue,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at H ⊢
  rw [Complex.norm_natCast] at H
  nlinarith only [H]

end OMA.SignedRoots

namespace OMA.SignedRoots
open OMA.S_mo_315925 Polynomial Finset Real Complex
open scoped ComplexConjugate

theorem value_bit {n : ℕ} (U : Finset (Fin n)) (z : ℂ) : value (bit U) z = subsetValue U z := by
  classical
  have h (i : Fin n) : ((bit U i:ℤ):ℂ)*z^(i:ℕ)=if i ∈ U then z^(i:ℕ) else 0 := by
    by_cases he : i ∈ U <;> simp [bit,he]
  simp only [value,h,← Finset.sum_filter,subsetValue]
  simp

theorem signed_twice {n : ℕ} (hn : n.Prime) (U : Finset (Fin n)) :
    signSum n (signedSet U) = 2*subsetValue U (zeta n) := by
  have hz := zeta_primitive hn.ne_zero
  have hzero : (∑ i : Fin n, zeta n^(i:ℕ))=0 := by
    rw [Fin.sum_univ_eq_sum_range]; exact hz.geom_sum_eq_zero hn.one_lt
  rw [← value_bit, ← value_zeta]
  simp only [value,signedSet,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one,sub_mul,
    one_mul,Finset.sum_sub_distrib,hzero,sub_zero,Finset.mul_sum,mul_assoc]

theorem log_energy_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hp : ∀ i ∈ S, 0 < f i)
    {A : ℝ} (hA : 0 < A) (hs : ∑ i ∈ S, (f i)^2 ≤ (S.card:ℝ)*A) :
    2*(∑ i ∈ S, Real.log (f i)) ≤ (S.card:ℝ)*Real.log A := by
  classical
  have hi (i : ι) (h : i ∈ S) :
      2*Real.log (f i) - Real.log A ≤ (f i)^2/A - 1 := by
    have H := Real.log_le_sub_one_of_pos (div_pos (pow_pos (hp i h) 2) hA)
    rw [Real.log_div (pow_pos (hp i h) 2).ne' hA.ne',Real.log_pow] at H
    norm_num only [Nat.cast_ofNat] at H
    exact H
  have H := Finset.sum_le_sum hi
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Finset.sum_div] at H
  have hdiv := (div_le_iff₀ hA).mpr hs
  linarith

/-- Two conjugate embeddings account for the distinguished absolute value. Parseval bounds
the total energy at all remaining embeddings, whose geometric mean controls the norm. -/
theorem subset_energy_lower {n : ℕ} (hn : n.Prime) (hn5 : 5 ≤ n) (U : Finset (Fin n))
    (hne : subsetValue U (zeta n) ≠ 0) {A : ℝ} (hA : 0 < A)
    (hc : (U.card:ℝ)*((n:ℝ)-U.card) ≤ ((n-3:ℕ):ℝ)*A) :
    Real.exp (-(((n-3:ℕ):ℝ)*Real.log A/4)) ≤ ‖subsetValue U (zeta n)‖ := by
  classical
  let z := zeta n
  let S := primitiveRoots n ℂ
  let P := wordPoly (bit U)
  let f := fun y : ℂ => ‖subsetValue U y‖
  let pair : Finset ℂ := {z,conj z}
  let R := S \ pair
  have hz : IsPrimitiveRoot z n := zeta_primitive hn.ne_zero
  have hzC : IsPrimitiveRoot (conj z) n := hz.map_of_injective (RingHom.injective (starRingEnd ℂ))
  have hzc : z ≠ conj z := by
    intro e
    apply hz.pow_ne_one_of_pos_of_lt (l:=2) (by decide) (by omega)
    calc
      z^2 = z*conj z := by rw [← e,pow_two]
      _ = 1 := by rw [Complex.mul_conj',hz.norm'_eq_one hn.ne_zero]; norm_num
  have hpair : pair ⊆ S := by
    intro y hy
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (mem_primitiveRoots hn.pos).mpr hz
    · exact (mem_primitiveRoots hn.pos).mpr hzC
  have hR : R.card=n-3 := by
    rw [show R=S \ pair from rfl,Finset.card_sdiff_of_subset hpair]
    have hS : S.card=n-1 := (Complex.card_primitiveRoots n).trans (Nat.totient_prime hn)
    have hP : pair.card=2 := Finset.card_pair hzc
    rw [hS,hP]
    omega
  have he (y : ℂ) : aeval y P=subsetValue U y := (eval_word _ y).trans (value_bit U y)
  have hpz : aeval z P ≠ 0 := (he z).symm ▸ hne
  have pos (y : ℂ) (hy : y ∈ S) : 0 < f y := by
    apply norm_pos_iff.mpr
    rw [← he]
    exact eval_nonzero_at_conjugates hn.pos hz ((mem_primitiveRoots hn.pos).mp hy) P hpz
  have raw := conjugate_norm_product hn.pos hz P hpz
  simp only [he] at raw
  change 1 ≤ ∏ y ∈ S, f y at raw
  have logs := Real.log_le_log zero_lt_one raw
  rw [Real.log_one,Real.log_prod (fun y hy => (pos y hy).ne'),← Finset.sum_sdiff hpair] at logs
  have hconj : f (conj z)=f z := by
    have e : subsetValue U (conj z) = conj (subsetValue U z) := by simp [subsetValue]
    dsimp only [f]
    rw [e,Complex.norm_conj]
  have hsum : (∑ y ∈ pair, Real.log (f y))=2*Real.log (f z) := by
    simp [pair,hzc,hconj,two_mul]
  rw [hsum] at logs
  have hsub : R ⊆ S := Finset.sdiff_subset
  have energy : ∑ y ∈ R, (f y)^2 ≤ (R.card:ℝ)*A := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => sq_nonneg (f y))).trans
    rw [hR]
    exact (primitive_second_moment hn U).le.trans hc
  have H := log_energy_bound R f (fun y hy => pos y (hsub hy)) hA energy
  rw [hR] at H
  change 0 ≤ (∑ y ∈ R, Real.log (f y))+2*Real.log (f z) at logs
  have good : 0 < f z := pos z ((mem_primitiveRoots hn.pos).mpr hz)
  change Real.exp _ ≤ f z
  rw [← Real.exp_log good,Real.exp_le_exp]
  linarith

/-- Universal pointwise lower bound for every nonconstant sign vector, with the energy
of the positive-coordinate set retained in the base. -/
theorem sign_energy_lower {n : ℕ} (hn : n.Prime) (hn5 : 5 ≤ n) (a : Fin n → ℤ)
    (hs : ∀ i, a i=1 ∨ a i = -1) (hne : signSum n a ≠ 0) :
    let U := Finset.univ.filter (fun i => a i=1)
    let D : ℝ := (n-3:ℕ)
    2*Real.exp (-(D*Real.log ((U.card:ℝ)*((n:ℝ)-U.card)/D)/4)) ≤ ‖signSum n a‖ := by
  classical
  let U := Finset.univ.filter (fun i => a i=1)
  have hrep : a=signedSet U := by
    funext i
    rcases hs i with h | h <;> simp [signedSet,bit,U,h]
  have he : signSum n a=2*subsetValue U (zeta n) := hrep ▸ signed_twice hn _
  have hnon : subsetValue U (zeta n) ≠ 0 := by intro h; rw [he,h,mul_zero] at hne; exact hne rfl
  have h0 : 0 < U.card := by
    by_contra! hn0
    have hu := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn0)
    apply hnon
    simp [subsetValue,hu]
  have h1 : U.card<n := by
    by_contra! hh
    have eq : U=Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simpa only [Finset.card_univ,Fintype.card_fin] using hh
    apply hnon
    rw [subsetValue,eq,Fin.sum_univ_eq_sum_range]
    exact (zeta_primitive hn.ne_zero).geom_sum_eq_zero hn.one_lt
  have hp : 0 < (U.card:ℝ)*((n:ℝ)-U.card) := mul_pos (by exact_mod_cast h0) (by
    exact sub_pos.mpr (by exact_mod_cast h1))
  have hd : 0 < ((n-3:ℕ):ℝ) := by exact_mod_cast (show 0 < n-3 by omega)
  have H := subset_energy_lower hn hn5 U hnon (div_pos hp hd) (by rw [mul_div_cancel₀ _ hd.ne'])
  change 2*Real.exp _ ≤ ‖signSum n a‖
  rw [he,norm_mul]
  norm_num only [Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left H (by norm_num)

end OMA.SignedRoots

namespace OMA.SignedRoots
open OMA.S_mo_315925 Finset Real Complex

theorem uniform_quarter {n : ℕ} (hn : n.Prime) (hn5 : 5 ≤ n) (a : Fin n → ℤ)
    (hs : ∀ i, a i=1 ∨ a i = -1) (hne : signSum n a ≠ 0) :
    Real.exp (-((n:ℝ)*Real.log n/4)) ≤ ‖signSum n a‖ := by
  classical
  let U := Finset.univ.filter (fun i => a i=1)
  have hrep : a=signedSet U := by
    funext i
    rcases hs i with h | h <;> simp [signedSet,bit,U,h]
  have he : signSum n a=2*subsetValue U (zeta n) := hrep ▸ signed_twice hn _
  have hnon : subsetValue U (zeta n) ≠ 0 := by intro h; rw [he,h,mul_zero] at hne; exact hne rfl
  have hs3 : ((n-3:ℕ):ℝ)=(n:ℝ)-3 := by rw [Nat.cast_sub (show 3 ≤ n by omega)]; norm_num
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn.pos
  have hcap : (U.card:ℝ)*((n:ℝ)-U.card) ≤ ((n-3:ℕ):ℝ)*(n:ℝ) := by
    rw [hs3]
    nlinarith only [sq_nonneg ((U.card:ℝ)-(n:ℝ)/2),mul_nonneg hp.le (sub_nonneg.mpr hn4)]
  have H := subset_energy_lower hn hn5 U hnon hp hcap
  have hl : 0 ≤ Real.log n := Real.log_nonneg (le_trans (by norm_num) hn4)
  have step : Real.exp (-((n:ℝ)*Real.log n/4)) ≤
      Real.exp (-(((n-3:ℕ):ℝ)*Real.log n/4)) := by
    rw [Real.exp_le_exp,hs3]
    nlinarith
  apply (step.trans H).trans
  rw [he,norm_mul]
  norm_num only [Complex.norm_ofNat]
  linarith only [norm_nonneg (subsetValue U (zeta n))]

/-- The fixed radius from the probability question, uniformly over disk centers. -/
theorem small_ball_one_hundred {n r : ℕ} (hn : n.Prime) (hr : 0 < r) (hrn : 2*r < n)
    (hs : 2*(r:ℝ) ≤ Real.exp 100) (z : ℂ) :
    (smallWords n z (Real.exp (-(100*(n:ℝ))))).card * n.choose r ≤ 2^n := by
  classical
  have hr0 : 0 < 2*(r:ℝ) := by positivity
  have hl := (Real.log_le_iff_le_exp hr0).mpr hs
  have hrad : Real.exp (-(100*(n:ℝ))) ≤ Real.exp (-(Real.log (2*(r:ℝ))*(n:ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)))
  have sub : smallWords n z (Real.exp (-(100*(n:ℝ)))) ⊆
      smallWords n z (Real.exp (-(Real.log (2*(r:ℝ))*(n:ℝ)))) := by
    intro A hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hA).2).trans_le hrad⟩
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans (small_ball_packing hn hr hrn z)

end OMA.SignedRoots

open OMA.SignedRoots OMA.S_mo_315925 Finset

theorem OMA.solution : OMA.R_mo_315925_R1.H3 := by
  classical
  refine ⟨fun n hn hn5 a hs he => uniform_quarter hn hn5 a hs he,?_⟩
  intro n r hn hr hrn U V
  dsimp only
  intro hU hV hd
  have rep (W : Finset (Fin n)) : signedSet W = (fun i => if i ∈ W then (1:ℤ) else -1) := by
    funext i
    by_cases h : i ∈ W <;> simp [signedSet,bit,h]
  apply smallWords_separated hn hr hrn (z:=0) (U:=U) (V:=V) _ _ hd
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [rep,sub_zero] using hU⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [rep,sub_zero] using hV⟩
