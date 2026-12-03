import OMAReductions.R_mo_375271_R1_H3_R1
import Mathlib


namespace OMA.HilbertConjugation
open Polynomial OMA.S_mo_375271

abbrev Bivar := MvPolynomial (Fin 2) ℚ
noncomputable def specialize : Bivar →+* ℚ[X] := MvPolynomial.eval₂Hom C ![-X,1]

/-- Clear a power of the second coordinate before specializing it to one. -/
theorem lift_polynomial (p : ℚ[X]) :
    ∃ (r : Bivar) (n : ℕ),
      algebraMap Bivar Coeff r = t2^n * aeval (-t1/t2) p ∧ specialize r = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r,k,hr,er⟩ := hp
    obtain ⟨s,l,hs,es⟩ := hq
    refine ⟨r * MvPolynomial.X 1 ^ l + s * MvPolynomial.X 1 ^ k, k+l, ?_, ?_⟩
    · simp only [map_add,map_mul,map_pow,hr,hs,pow_add]
      change (t2^k * _) * t2^l + (t2^l * _) * t2^k = _
      ring
    · have e₁ : specialize (MvPolynomial.X (1 : Fin 2)) = 1 := by simp [specialize]
      simp [map_add,map_mul,map_pow,er,es,e₁]
  | monomial n a =>
    refine ⟨MvPolynomial.C a * (-MvPolynomial.X 0)^n,n,?_,?_⟩
    · have hn : t2 ≠ 0 := by simp [t2]
      have liftRat : algebraMap Bivar Coeff (MvPolynomial.C a) = algebraMap ℚ Coeff a :=
        (IsScalarTower.algebraMap_apply ℚ Bivar Coeff a).symm
      simp only [map_mul,map_pow,map_neg,liftRat,aeval_def,eval₂_monomial,div_pow]
      change _ * (-t1)^n = _
      field_simp
    · simp [specialize,← Polynomial.C_mul_X_pow_eq_monomial]

theorem slope_aeval_injective : Function.Injective (aeval (-t1/t2) : ℚ[X] →ₐ[ℚ] Coeff) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  obtain ⟨r,n,he,ev⟩ := lift_polynomial p
  rw [hp,mul_zero] at he
  have h : r=0 := (IsFractionRing.to_map_eq_zero_iff (R := Bivar) (K := Coeff)).mp he
  simpa [h] using ev.symm

end OMA.HilbertConjugation

/-! Specialization at a rational slope is defined on fractions whose denominator
does not vanish there. The generic slope is transcendental, so its regular
presentations give a unique specialized value. -/
namespace OMA.HilbertConjugation
open OMA.S_mo_375271 Polynomial Filter

def RegularValue (x : ℚ) (u : Coeff) (v : ℚ) : Prop :=
  ∃ p d : ℚ[X], aeval (-t1/t2) d ≠ 0 ∧ d.eval x ≠ 0 ∧
    u = aeval (-t1/t2) p / aeval (-t1/t2) d ∧ v = p.eval x / d.eval x

namespace RegularValue
variable {x a b : ℚ} {u v : Coeff}

theorem constant (x c : ℚ) : RegularValue x (algebraMap ℚ Coeff c) c :=
  ⟨C c,1,by simp,by simp,by simp,by simp⟩

theorem variable_value (x : ℚ) : RegularValue x (-t1/t2) x :=
  ⟨X,1,by simp,by simp,by simp,by simp⟩

theorem unique (ha : RegularValue x u a) (hb : RegularValue x u b) : a=b := by
  obtain ⟨p,d,h₁,h₂,hu,rfl⟩ := ha
  obtain ⟨q,e,h₃,h₄,hv,rfl⟩ := hb
  have eq : p*e=q*d := by
    apply slope_aeval_injective
    simp only [map_mul]
    exact (div_eq_div_iff h₁ h₃).mp (hu.symm.trans hv)
  apply (div_eq_div_iff h₂ h₄).mpr
  simpa only [eval_mul] using congrArg (Polynomial.eval x) eq

theorem plus (ha : RegularValue x u a) (hb : RegularValue x v b) :
    RegularValue x (u+v) (a+b) := by
  obtain ⟨p,d,h₁,h₂,rfl,rfl⟩ := ha
  obtain ⟨q,e,h₃,h₄,rfl,rfl⟩ := hb
  refine ⟨p*e+d*q,d*e,by simpa only [map_mul] using mul_ne_zero h₁ h₃,
    by simpa only [eval_mul] using mul_ne_zero h₂ h₄,?_,?_⟩
  · simp only [map_mul,map_add]
    exact div_add_div _ _ h₁ h₃
  · simp only [eval_mul,eval_add]
    exact div_add_div _ _ h₂ h₄

theorem times (ha : RegularValue x u a) (hb : RegularValue x v b) :
    RegularValue x (u*v) (a*b) := by
  obtain ⟨p,d,h₁,h₂,rfl,rfl⟩ := ha
  obtain ⟨q,e,h₃,h₄,rfl,rfl⟩ := hb
  refine ⟨p*q,d*e,by simpa only [map_mul] using mul_ne_zero h₁ h₃,
    by simpa only [eval_mul] using mul_ne_zero h₂ h₄,?_,?_⟩
  · simp only [map_mul,div_mul_div_comm]
  · simp only [eval_mul,div_mul_div_comm]

theorem opposite (ha : RegularValue x u a) : RegularValue x (-u) (-a) := by
  simpa using (constant x (-1)).times ha

theorem minus (ha : RegularValue x u a) (hb : RegularValue x v b) :
    RegularValue x (u-v) (a-b) := by simpa [sub_eq_add_neg] using ha.plus hb.opposite

theorem reciprocal (ha : RegularValue x u a) (hn : a ≠ 0) :
    RegularValue x u⁻¹ a⁻¹ := by
  have hu : u ≠ 0 := by
    intro e
    apply hn
    exact ha.unique (by simpa [e] using constant x 0)
  obtain ⟨p,d,h₁,h₂,rfl,rfl⟩ := ha
  refine ⟨d,p,?_,?_,by simp,by simp⟩
  · contrapose! hu
    simp [hu]
  · contrapose! hn
    simp [hn]

theorem quotient (ha : RegularValue x u a) (hb : RegularValue x v b) (hn : b≠0) :
    RegularValue x (u/v) (a/b) := by
  simpa only [div_eq_mul_inv] using ha.times (hb.reciprocal hn)

theorem power (ha : RegularValue x u a) (n : ℕ) : RegularValue x (u^n) (a^n) := by
  induction n with
  | zero => simpa using constant x 1
  | succ n ih => simpa [pow_succ] using ih.times ha

theorem polynomial (ha : RegularValue x u a) (p : ℚ[X]) :
    RegularValue x (aeval u p) (p.eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add,eval_add] using hp.plus hq
  | monomial n c =>
    simpa only [aeval_def,eval₂_monomial,eval_monomial] using (constant x c).times (ha.power n)

theorem fraction (ha : RegularValue x u a) (p d : ℚ[X]) (hd : d.eval a ≠ 0) :
    RegularValue x (aeval u p / aeval u d) (p.eval a / d.eval a) :=
  (ha.polynomial p).quotient (ha.polynomial d) hd

end RegularValue

theorem compact_traces (p d : ℚ[X]) (hpos : ∀ x : ℚ, 0 < x → d.eval x ≠ 0)
    (c₄ c₅ : ℚ)
    (h₄ : let z := -t1/t2; let G := fun u : Coeff => aeval u p / aeval u d
          2*(G z + G (-z)) = algebraMap ℚ Coeff c₄)
    (h₅ : let z := -t1/t2; let G := fun u : Coeff => aeval u p / aeval u d
          G z + 2*G (-z) + G (z+1) + G (z/(z+1)) = algebraMap ℚ Coeff c₅) :
    let g := fun x : ℚ => p.eval x / d.eval x
    (∀ᶠ x : ℚ in Filter.atTop, g x + g (-x) = c₄/2) ∧
    ∀ x : ℚ, 0 < x → g x - g (x+1) - g (x/(x+1)) = c₄-c₅ := by
  let z := -t1/t2
  let G := fun u : Coeff => aeval u p / aeval u d
  change 2*(G z + G (-z)) = _ at h₄
  change G z + 2*G (-z) + G (z+1) + G (z/(z+1)) = _ at h₅
  have er : G z + G (-z) = algebraMap ℚ Coeff (c₄/2) := by
    simp only [map_div₀,map_ofNat]
    apply (eq_div_iff (by norm_num : (2 : Coeff) ≠ 0)).mpr
    linear_combination h₄
  have eb : G z - G (z+1) - G (z/(z+1)) = algebraMap ℚ Coeff (c₄-c₅) := by
    rw [map_sub]
    linear_combination h₄ - h₅
  have dn : d ≠ 0 := by
    intro e
    exact hpos 1 (by norm_num) (by simp [e])
  constructor
  · have hm := Filter.Tendsto.eventually (tendsto_neg_atTop_atBot (G := ℚ))
        (d.eventually_atBot_not_isRoot dn)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℚ), hm] with x hx hn
    have v := RegularValue.variable_value x
    have h := (v.fraction p d (hpos x hx)).plus (v.opposite.fraction p d hn)
    apply h.unique
    change RegularValue x (G z+G (-z)) (c₄/2)
    rw [er]
    exact RegularValue.constant _ _
  · intro x hx
    have v := RegularValue.variable_value x
    have one : RegularValue x (1 : Coeff) 1 := by simpa using RegularValue.constant x 1
    have hp := v.plus one
    have xp : 0 < x+1 := by linarith
    have hf := v.quotient hp xp.ne'
    have h := ((v.fraction p d (hpos _ hx)).minus (hp.fraction p d (hpos _ xp))).minus
      (hf.fraction p d (hpos _ (div_pos hx xp)))
    apply h.unique
    change RegularValue x (G z-G (z+1)-G (z/(z+1))) (c₄-c₅)
    rw [eb]
    exact RegularValue.constant _ _

end OMA.HilbertConjugation

theorem OMA.solution : OMA.R_mo_375271_R1_H3_R1.H3 := by
  exact OMA.HilbertConjugation.compact_traces
