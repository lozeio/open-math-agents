import OMAReductions.R_mo_375271_R1
import Mathlib

/-! Rational functions of the slope s = -t₁/t₂. The hook factors can only
vanish at nonpositive rational slopes. A constant trace under s ↦ -s
therefore removes every pole except zero and infinity. -/
namespace OMA.HilbertSlope
open Polynomial

noncomputable def factors : List ℚ → ℚ[X]
  | [] => 1
  | r :: rs => (X + C r) * factors rs

noncomputable def denominator (m : ℕ) (rs : List ℚ) : ℚ[X] := X^m * factors rs

theorem factors_eval_pos (rs : List ℚ) (hr : ∀ r ∈ rs, 0 < r)
    {x : ℚ} (hx : 0 < x) : 0 < (factors rs).eval x := by
  induction rs with
  | nil => simp [factors]
  | cons r rs ih =>
    simp only [factors, eval_mul, eval_add, eval_X, eval_C]
    exact mul_pos (add_pos hx (hr r (by simp))) (ih (fun q h => hr q (by simp [h])))

theorem denominator_eval_pos (m : ℕ) (rs : List ℚ) (hr : ∀ r ∈ rs, 0 < r)
    {x : ℚ} (hx : 0 < x) : 0 < (denominator m rs).eval x := by
  simpa [denominator] using mul_pos (pow_pos hx m) (factors_eval_pos rs hr hx)

theorem factors_coprime {q : ℚ[X]} {rs : List ℚ}
    (h : ∀ r ∈ rs, q.eval (-r) ≠ 0) : IsCoprime (factors rs) q := by
  induction rs with
  | nil => exact isCoprime_one_left
  | cons r rs ih =>
    apply IsCoprime.mul_left
    · have hl := (irreducible_X_sub_C (-r : ℚ)).isCoprime_or_dvd q
      rw [map_neg, sub_neg_eq_add] at hl
      refine hl.resolve_right ?_
      rintro ⟨u, rfl⟩
      apply h r (by simp)
      simp
    · exact ih (fun a ha => h a (by simp [ha]))

def Trace (p d : ℚ[X]) : Prop :=
  ∃ c : ℚ, p * d.comp (-X) + p.comp (-X) * d = C c * d * d.comp (-X)

theorem trace_cancels {p : ℚ[X]} {m : ℕ} {rs : List ℚ}
    (hr : ∀ r ∈ rs, 0 < r) (h : Trace p (denominator m rs)) :
    factors rs ∣ p := by
  let d := denominator m rs
  obtain ⟨c, hc⟩ := h
  change p * d.comp (-X) + p.comp (-X) * d = C c * d * d.comp (-X) at hc
  have hd : factors rs ∣ d := dvd_mul_left _ _
  have he : p * d.comp (-X) = d * (C c * d.comp (-X) - p.comp (-X)) := by
    linear_combination hc
  apply (factors_coprime (q := d.comp (-X)) (rs := rs) (by
    intro r rmem
    simpa [d] using (denominator_eval_pos m rs hr (hr r rmem)).ne')).dvd_of_dvd_mul_right
  rw [he]
  exact dvd_mul_of_dvd_left hd _

end OMA.HilbertSlope

namespace OMA.HilbertSlope
open Polynomial

theorem factors_append (rs ts : List ℚ) : factors (rs++ts) = factors rs * factors ts := by
  induction rs with
  | nil => simp [factors]
  | cons a rs ih => simp [factors, ih, mul_assoc]

theorem denominator_pair (m n : ℕ) (rs ts : List ℚ) :
    denominator (m+n) (rs++ts) = denominator m rs * denominator n ts := by
  rw [denominator, factors_append, pow_add]
  unfold denominator
  ring

section fractions
variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Fractions obtained from rational polynomials by inverting s and s+r for r>0. -/
def Presented (s x : K) : Prop :=
  ∃ (m : ℕ) (rs : List ℚ) (p : ℚ[X]), (∀ r ∈ rs, 0 < r) ∧
    aeval s (denominator m rs) ≠ 0 ∧ x = aeval s p / aeval s (denominator m rs)

theorem presented_poly (s : K) (p : ℚ[X]) : Presented s (aeval s p) :=
  ⟨0, [], p, by simp, by simp [denominator,factors], by simp [denominator,factors]⟩

theorem presented_add {s x y : K} (hx : Presented s x) (hy : Presented s y) :
    Presented s (x+y) := by
  obtain ⟨m,rs,p,hrs,hd,rfl⟩ := hx
  obtain ⟨n,ts,q,hts,he,rfl⟩ := hy
  refine ⟨m+n,rs++ts,p * denominator n ts + q * denominator m rs, ?_, ?_, ?_⟩
  · simpa [List.mem_append] using (fun r (h : r ∈ rs ∨ r ∈ ts) => h.elim (hrs r) (hts r))
  · rw [denominator_pair, map_mul]
    exact mul_ne_zero hd he
  · simp only [denominator_pair,map_add,map_mul]
    field_simp

theorem presented_mul {s x y : K} (hx : Presented s x) (hy : Presented s y) :
    Presented s (x*y) := by
  obtain ⟨m,rs,p,hrs,hd,rfl⟩ := hx
  obtain ⟨n,ts,q,hts,he,rfl⟩ := hy
  refine ⟨m+n,rs++ts,p*q, ?_, ?_, ?_⟩
  · simpa [List.mem_append] using (fun r (h : r ∈ rs ∨ r ∈ ts) => h.elim (hrs r) (hts r))
  · rw [denominator_pair, map_mul]
    exact mul_ne_zero hd he
  · simp only [denominator_pair,map_mul,div_mul_div_comm]

theorem presented_neg {s x : K} (h : Presented s x) : Presented s (-x) := by
  obtain ⟨m,rs,p,hr,hd,rfl⟩ := h
  exact ⟨m,rs,-p,hr,hd,by simp [neg_div]⟩

noncomputable def chartRing (s : K) : Subring K where
  carrier := {x | Presented s x}
  zero_mem' := by simpa using presented_poly s 0
  one_mem' := by simpa using presented_poly s 1
  add_mem' := presented_add
  mul_mem' := presented_mul
  neg_mem' := presented_neg

theorem poly_mem_chartRing (s : K) (p : ℚ[X]) : aeval s p ∈ chartRing s := presented_poly .. 

theorem rat_mem_chartRing (s : K) (q : ℚ) : (q : K) ∈ chartRing s := by
  simpa using poly_mem_chartRing s (C q)

theorem slope_mem_chartRing (s : K) : s ∈ chartRing s := by
  simpa using poly_mem_chartRing s X

theorem inv_linear_mem (s : K) {q : ℚ} (hq : 0 ≤ q) (hn : s+(q:K) ≠ 0) :
    (s+(q:K))⁻¹ ∈ chartRing s := by
  rcases hq.eq_or_lt with h | h
  · subst q
    refine ⟨1,[],1,by simp,?_,?_⟩
    · simpa [denominator,factors] using hn
    · simp [denominator,factors]
  · refine ⟨0,[q],1,by simpa using h,?_,?_⟩
    · simpa [denominator,factors] using hn
    · simp [denominator,factors]

/-- The reciprocal of any nonzero form a s+b with nonnegative rational coefficients. -/
theorem inv_affine_mem [CharZero K] (s : K) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : (a:K)*s+(b:K) ≠ 0) : ((a:K)*s+(b:K))⁻¹ ∈ chartRing s := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa using rat_mem_chartRing s b⁻¹
  · have an : (a:K) ≠ 0 := by exact_mod_cast h.ne'
    have e : (a:K)*s+(b:K) = (a:K)*(s+((b/a:ℚ):K)) := by
      push_cast
      field_simp
    have sn : s+((b/a:ℚ):K) ≠ 0 := fun eq => hn (by rw [e,eq,mul_zero])
    rw [e,mul_inv_rev]
    exact (chartRing s).mul_mem (inv_linear_mem s (div_nonneg hb ha) sn)
      (by simpa using rat_mem_chartRing s a⁻¹)

end fractions
end OMA.HilbertSlope

namespace OMA.HilbertSlope
open HahnSeries
open scoped PowerSeries

variable {K : Type*} [Field K]

/-- At degree j the ambient torus weight u^j can be factored out. -/
def Graded (R : Subring K) (u : K) (s : LaurentSeries K) : Prop :=
  ∀ j : ℤ, s.coeff j / u^j ∈ R

theorem graded_single {R : Subring K} {u r : K} {l : ℤ} (h : r/u^l ∈ R) :
    Graded R u (single l r) := by
  intro j
  by_cases e : j = l
  · subst j
    simpa [coeff_single] using h
  · simp [e]

theorem graded_product {R : Subring K} {u : K} (hu : u ≠ 0)
    {s t : LaurentSeries K} (hs : Graded R u s) (ht : Graded R u t) :
    Graded R u (s*t) := by
  intro j
  rw [HahnSeries.coeff_mul,Finset.sum_div]
  apply R.sum_mem
  intro ab hab
  have e := (Finset.mem_antidiagonal.mp hab).2.2
  rw [← e, zpow_add₀ hu, ← div_mul_div_comm]
  exact R.mul_mem (hs ab.1) (ht ab.2)

noncomputable def gradedRing (R : Subring K) (u : K) (hu : u ≠ 0) : Subring (LaurentSeries K) where
  carrier := {s | Graded R u s}
  zero_mem' := by intro j; simp
  one_mem' := graded_single (l := 0) (r := 1) (by simp)
  add_mem' := by
    intro s t hs ht j
    simpa [add_div] using R.add_mem (hs j) (ht j)
  mul_mem' := graded_product hu
  neg_mem' := by
    intro s hs j
    simpa [neg_div] using R.neg_mem (hs j)

variable [Algebra ℚ K] [CharZero K]

/-- The substitution f(wX), viewed in Laurent series over K. -/
noncomputable def liftSeries (w : K) : PowerSeries ℚ →+* LaurentSeries K :=
  (ofPowerSeries ℤ K).comp ((PowerSeries.rescale w).comp (PowerSeries.map (algebraMap ℚ K)))

theorem lifted_mem {R : Subring K} {u w : K} (hu : u ≠ 0)
    (hr : ∀ q : ℚ, (q : K) ∈ R) (hw : w/u ∈ R) (f : PowerSeries ℚ) :
    liftSeries w f ∈ gradedRing R u hu := by
  intro j
  cases j with
  | ofNat n =>
    change (ofPowerSeries ℤ K (PowerSeries.rescale w (PowerSeries.map (algebraMap ℚ K) f))).coeff
      (n : ℤ) / u^(n : ℤ) ∈ R
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_map,zpow_natCast]
    have e : algebraMap ℚ K (PowerSeries.coeff n f) = ((PowerSeries.coeff n f : ℚ) : K) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) (PowerSeries.coeff n f)
    rw [e]
    convert R.mul_mem (R.pow_mem hw n) (hr (PowerSeries.coeff n f)) using 1
    rw [div_pow]
    ring
  | negSucc n =>
    change (ofPowerSeries ℤ K _).coeff (Int.negSucc n) / _ ∈ R
    rw [ofPowerSeries_apply,embDomain_notin_image_support]
    · simp
    · rintro ⟨m,_,he⟩
      change (m : ℤ) = Int.negSucc n at he
      omega

omit [CharZero K] in
theorem lifted_X (w : K) : liftSeries w PowerSeries.X = single 1 w := by
  simp [liftSeries,PowerSeries.rescale_X,HahnSeries.single_mul_single]

/-- After division by its linear factor, gamma has a unit formal power series as its inverse. -/
theorem gamma_unit {gamma : PowerSeries ℚ}
    (h₀ : PowerSeries.coeff 0 gamma = 0) (h₁ : PowerSeries.coeff 1 gamma ≠ 0) :
    ∃ eta : PowerSeries ℚ, gamma * eta = PowerSeries.X := by
  let f := PowerSeries.mk fun n => PowerSeries.coeff (n+1) gamma
  have hconst : PowerSeries.constantCoeff gamma = 0 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h₀
  have hfactor : gamma = PowerSeries.X * f := by
    simpa [hconst,f] using PowerSeries.sub_const_eq_X_mul_shift gamma
  have hunit : PowerSeries.constantCoeff f ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [f,PowerSeries.coeff_mk] using h₁
  refine ⟨f⁻¹,?_⟩
  rw [hfactor,mul_assoc,PowerSeries.mul_inv_cancel f hunit,mul_one]

theorem inv_lifted_mem {R : Subring K} {u w : K} (hu : u ≠ 0) (wn : w ≠ 0)
    (hr : ∀ q : ℚ, (q : K) ∈ R) (hw : w/u ∈ R) (hi : (w/u)⁻¹ ∈ R)
    {gamma eta : PowerSeries ℚ} (hge : gamma * eta = PowerSeries.X) :
    (liftSeries w gamma)⁻¹ ∈ gradedRing R u hu := by
  have he : liftSeries w gamma * liftSeries w eta = single 1 w := by
    rw [← map_mul,hge,lifted_X]
  have einv : (liftSeries w gamma)⁻¹ = liftSeries w eta * single (-1) w⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc,he,HahnSeries.single_mul_single]
    simp [wn]
  rw [einv]
  apply (gradedRing R u hu).mul_mem (lifted_mem hu hr hw eta)
  apply graded_single
  simpa [inv_div,div_eq_mul_inv,mul_comm] using hi

end OMA.HilbertSlope

namespace OMA.HilbertSlope
open OMA.S_mo_375271

noncomputable def chartSlope : Coeff := -t1/t2

theorem second_weight_ne : t2 ≠ 0 := by simp [t2]

/-- Independence of the two original torus weights. -/
theorem weights_independent (a b : ℚ) (h : (a : Coeff)*t1 + (b : Coeff)*t2 = 0) :
    a = 0 ∧ b = 0 := by
  let P := MvPolynomial (Fin 2) ℚ
  let f := algebraMap P Coeff
  have qmap (q : ℚ) : f (MvPolynomial.C q) = (q : Coeff) := by
    change algebraMap P Coeff (algebraMap ℚ P q) = _
    rw [← IsScalarTower.algebraMap_apply]
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ Coeff) q
  have hp : MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C b * MvPolynomial.X 1 = 0 := by
    apply (IsFractionRing.injective P Coeff)
    change f _ = f 0
    simpa only [map_zero,map_add,map_mul,qmap,t1,t2,f] using h
  have h₁ := congrArg (MvPolynomial.eval ![(1:ℚ),0]) hp
  have h₂ := congrArg (MvPolynomial.eval ![(0:ℚ),1]) hp
  exact ⟨by simpa using h₁,by simpa using h₂⟩

theorem linear_weight_ne (a b : ℕ) (hn : 0 < a+b) :
    (a:Coeff)*chartSlope+(b:Coeff) ≠ 0 := by
  intro h
  have he : ((-(a:ℚ)):Coeff) * t1 + ((b:ℚ):Coeff) * t2 = 0 := by
    unfold chartSlope at h
    push_cast
    field_simp [second_weight_ne] at h
    linear_combination h
  obtain ⟨ha,hb⟩ := weights_independent (-(a:ℚ)) b (by simpa only [Rat.cast_neg] using he)
  have aa : a=0 := by exact_mod_cast neg_eq_zero.mp ha
  have bb : b=0 := by exact_mod_cast hb
  omega

theorem affine_mem (a b : ℕ) : (a:Coeff)*chartSlope+(b:Coeff) ∈ chartRing chartSlope :=
  (chartRing chartSlope).add_mem ((chartRing chartSlope).mul_mem (natCast_mem (chartRing chartSlope) a)
    (slope_mem_chartRing chartSlope)) (natCast_mem (chartRing chartSlope) b)

theorem inv_nat_affine (a b : ℕ) (hn : 0 < a+b) :
    ((a:Coeff)*chartSlope+(b:Coeff))⁻¹ ∈ chartRing chartSlope := by
  simpa only [Rat.cast_natCast] using
    (inv_affine_mem chartSlope (a := (a:ℚ)) (b := (b:ℚ)) (by positivity) (by positivity)
      (by simpa only [Rat.cast_natCast] using linear_weight_ne a b hn))

theorem location_mem (b : ℕ × ℕ) : location b/t2 ∈ chartRing chartSlope := by
  have e : location b/t2 = -(b.1:Coeff)*chartSlope+b.2 := by
    unfold location chartSlope
    field_simp [second_weight_ne]
  rw [e]
  apply (chartRing chartSlope).add_mem _ (natCast_mem (chartRing chartSlope) _)
  exact (chartRing chartSlope).mul_mem ((chartRing chartSlope).neg_mem
    (natCast_mem (chartRing chartSlope) _)) (slope_mem_chartRing _)

theorem hook_one {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) :
    weight1 p b ≠ 0 ∧ weight1 p b/t2 ∈ chartRing chartSlope ∧
      (weight1 p b/t2)⁻¹ ∈ chartRing chartSlope := by
  let a := leg p b + 1
  let c := arm p b
  have hn : 0 < a+c := by dsimp [a,c]; omega
  have e : weight1 p b / t2 = -((a:Coeff)*chartSlope+(c:Coeff)) := by
    unfold weight1 chartSlope
    dsimp [a,c]
    field_simp [second_weight_ne]
    ring
  have hne := linear_weight_ne a c hn
  refine ⟨?_,?_,?_⟩
  · intro hz
    rw [hz,zero_div] at e
    exact hne (neg_eq_zero.mp e.symm)
  · rw [e]
    exact (chartRing chartSlope).neg_mem (affine_mem a c)
  · rw [e,inv_neg]
    exact (chartRing chartSlope).neg_mem (inv_nat_affine a c hn)

theorem hook_two {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) :
    weight2 p b ≠ 0 ∧ weight2 p b/t2 ∈ chartRing chartSlope ∧
      (weight2 p b/t2)⁻¹ ∈ chartRing chartSlope := by
  let a := leg p b
  let c := arm p b + 1
  have hn : 0 < a+c := by dsimp [a,c]; omega
  have e : weight2 p b / t2 = (a:Coeff)*chartSlope+(c:Coeff) := by
    unfold weight2 chartSlope
    dsimp [a,c]
    field_simp [second_weight_ne]
  refine ⟨?_,?_,?_⟩
  · intro hz
    rw [hz,zero_div] at e
    exact (linear_weight_ne a c hn) e.symm
  · rw [e]
    exact affine_mem a c
  · rw [e]
    exact inv_nat_affine a c hn

end OMA.HilbertSlope

namespace OMA.HilbertSlope
open OMA.S_mo_375271 HahnSeries

/-- All Laurent coefficients of the registered partition sum are homogeneous
after localization at the explicitly signed hook factors. -/
theorem coefficient_support (n k : ℕ) (phi psi gamma : PowerSeries ℚ)
    (h₀ : PowerSeries.coeff 0 gamma = 0) (h₁ : PowerSeries.coeff 1 gamma ≠ 0) :
    Presented chartSlope (constantTerm n k phi psi gamma) := by
  classical
  let R := chartRing chartSlope
  let G := gradedRing R t2 second_weight_ne
  have hr (q : ℚ) : (q : Coeff) ∈ R := rat_mem_chartRing _ _
  have rationals (q : ℚ) : algebraMap ℚ Series q ∈ G := by
    have e : (HahnSeries.C : Coeff →+* Series).comp (algebraMap ℚ Coeff) = algebraMap ℚ Series :=
      RingHom.ext_rat _ _
    rw [← e]
    change (single (0:ℤ) (algebraMap ℚ Coeff q) : Series) ∈ G
    apply graded_single
    have liftRat : algebraMap ℚ Coeff q = (q : Coeff) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ Coeff) q
    simpa [liftRat] using hr q
  have loc (f : PowerSeries ℚ) (b : ℕ × ℕ) : scaled f (location b) ∈ G :=
    lifted_mem second_weight_ne hr (location_mem b) f
  obtain ⟨eta,hge⟩ := gamma_unit h₀ h₁
  have invHook {w : Coeff} (hw : w ≠ 0 ∧ w/t2 ∈ R ∧ (w/t2)⁻¹ ∈ R) :
      (scaled gamma w)⁻¹ ∈ G :=
    inv_lifted_mem second_weight_ne hw.1 hr hw.2.1 hw.2.2 hge
  have oneTerm (p : Nat.Partition n) (qs : InnerPartitions p) :
      summand p qs k phi psi gamma ∈ G := by
    unfold summand
    apply G.mul_mem
    · apply G.mul_mem (rationals _)
      apply G.pow_mem
      exact G.sum_mem (fun i _ => G.sum_mem (fun b _ => loc phi b))
    · apply G.prod_mem
      intro i _
      apply G.prod_mem
      intro b _
      rw [div_eq_mul_inv,mul_inv_rev]
      exact G.mul_mem (loc psi b)
        (G.mul_mem (invHook (hook_two (qs i) b)) (invHook (hook_one (qs i) b)))
  have allTerms : (∑ p : Nat.Partition n, ∑ qs : InnerPartitions p,
      summand p qs k phi psi gamma) ∈ G :=
    G.sum_mem fun p _ => G.sum_mem fun qs _ => oneTerm p qs
  have hz := (show Graded R t2 _ from allTerms) 0
  change constantTerm n k phi psi gamma ∈ R
  simpa [constantTerm] using hz

end OMA.HilbertSlope

theorem OMA.solution : OMA.R_mo_375271_R1.H2 := by
  intro n k hn phi psi gamma h₀ h₁
  obtain ⟨m,rs,p,hpos,hd,hf⟩ := OMA.HilbertSlope.coefficient_support n k phi psi gamma h₀ h₁
  refine ⟨m,rs,p,OMA.HilbertSlope.denominator m rs,hpos,?_,hd,hf⟩
  unfold OMA.HilbertSlope.denominator
  congr 1
  have e (xs : List ℚ) : OMA.HilbertSlope.factors xs =
      (xs.map (fun r : ℚ => (Polynomial.X : Polynomial ℚ) + Polynomial.C r)).prod := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [OMA.HilbertSlope.factors, ih]
  exact e rs
