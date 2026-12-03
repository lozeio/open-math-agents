import OMAReductions.R_mo_375271_R1_H3_R1
import Mathlib


namespace OMA.HilbertConjugation
open OMA.S_mo_375271

theorem row_sorted {n : ℕ} (p : Nat.Partition n) : (rows p).SortedGE :=
  (Multiset.pairwise_sort _ _).sortedGE

theorem row_positive {n : ℕ} (p : Nat.Partition n) :
    ∀ a ∈ rows p, 0 < a := fun _ ha => p.parts_pos ((Multiset.mem_sort _).mp ha)

noncomputable def diagram {n : ℕ} (p : Nat.Partition n) : YoungDiagram :=
  YoungDiagram.ofRowLens (rows p) (row_sorted p)

@[simp] theorem rowLens_diagram {n : ℕ} (p : Nat.Partition n) :
    (diagram p).rowLens = rows p := YoungDiagram.rowLens_ofRowLens_eq_self (row_positive p)

theorem count_diagram_cells (u : List ℕ) : (YoungDiagram.cellsOfRowLens u).card = u.sum := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [YoungDiagram.cellsOfRowLens, Finset.card_union_of_disjoint]
    · simp [ih]
    · apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ h₁ h₂
      have : i=0 := by simpa using (Finset.mem_product.mp h₁).1
      subst i
      obtain ⟨⟨k,l⟩,_,e⟩ := Finset.mem_map.mp h₂
      have hk := congrArg Prod.fst e
      exact Nat.succ_ne_zero k hk

theorem sum_rowLens (d : YoungDiagram) : d.rowLens.sum = d.cells.card := by
  rw [← count_diagram_cells]
  exact congrArg (fun e : YoungDiagram => e.cells.card) (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := d))

theorem diagram_card {n : ℕ} (p : Nat.Partition n) : (diagram p).cells.card = n := by
  rw [← sum_rowLens,rowLens_diagram]
  simpa [rows,← Multiset.sum_coe] using p.parts_sum

noncomputable def fromDiagram {n : ℕ} (d : YoungDiagram) (h : d.cells.card = n) : Nat.Partition n where
  parts := d.rowLens
  parts_pos hi := d.pos_of_mem_rowLens _ hi
  parts_sum := by rw [Multiset.sum_coe,sum_rowLens,h]

@[simp] theorem rows_fromDiagram {n : ℕ} (d : YoungDiagram) (h : d.cells.card = n) :
    rows (fromDiagram d h) = d.rowLens := by
  unfold rows fromDiagram
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ d.rowLens_sorted.pairwise

@[simp] theorem diagram_fromDiagram {n : ℕ} (d : YoungDiagram) (h : d.cells.card = n) :
    diagram (fromDiagram d h) = d := by
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (diagram (fromDiagram d h)).rowLens = d.rowLens
  simp

theorem diagram_injective {n : ℕ} : Function.Injective (@diagram n) := by
  intro p q h
  apply Nat.Partition.ext
  have e := congrArg (fun d : YoungDiagram => (d.rowLens : Multiset ℕ)) h
  simpa [rows] using e

noncomputable def conjugate {n : ℕ} (p : Nat.Partition n) : Nat.Partition n :=
  fromDiagram (diagram p).transpose (by simpa [YoungDiagram.transpose] using diagram_card p)

@[simp] theorem diagram_conjugate {n : ℕ} (p : Nat.Partition n) :
    diagram (conjugate p) = (diagram p).transpose := diagram_fromDiagram .. 

@[simp] theorem conjugate_twice {n : ℕ} (p : Nat.Partition n) :
    conjugate (conjugate p) = p := diagram_injective (by simp)

noncomputable def conjugation (n : ℕ) : Equiv.Perm (Nat.Partition n) :=
  ⟨conjugate,conjugate,conjugate_twice,conjugate_twice⟩

theorem cell_iff {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) :
    b ∈ cells p ↔ b ∈ diagram p := by
  rw [cells, Finset.mem_filter, Finset.mem_product,Finset.mem_range,Finset.mem_range,
    diagram, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨⟨hi,_⟩,hj⟩
    exact ⟨hi,by simpa [List.getElem?_eq_getElem hi] using hj⟩
  · rintro ⟨hi,hj⟩
    have hm := List.getElem_mem (l := rows p) hi
    have hw := p.le_of_mem_parts ((Multiset.mem_sort _).mp hm)
    exact ⟨⟨hi,hj.trans_le hw⟩,by simpa [List.getElem?_eq_getElem hi] using hj⟩

theorem arm_eq {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) (hb : b ∈ cells p) :
    arm p b = (diagram p).rowLen b.1 - b.2 - 1 := by
  obtain ⟨hi,_⟩ := YoungDiagram.mem_ofRowLens.mp ((cell_iff p b).mp hb)
  have e := YoungDiagram.rowLen_ofRowLens (hw := row_sorted p) ⟨b.1,hi⟩
  simp [arm,List.getElem?_eq_getElem hi,diagram,e]

theorem leg_eq {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) :
    leg p b = (diagram p).colLen b.2 - b.1 - 1 := by
  unfold leg
  have e : ((Finset.range (rows p).length).filter fun i =>
      b.1 < i ∧ b.2 < (rows p)[i]?.getD 0) =
      Finset.Ico (b.1+1) ((diagram p).colLen b.2) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    constructor
    · rintro ⟨hi,hl,hb⟩
      refine ⟨hl,YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_ofRowLens.mpr ⟨hi,?_⟩)⟩
      simpa [List.getElem?_eq_getElem hi] using hb
    · rintro ⟨hl,hr⟩
      obtain ⟨hi,hb⟩ := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr)
      exact ⟨hi,hl,by simpa [List.getElem?_eq_getElem hi] using hb⟩
  rw [e,Nat.card_Ico]
  omega

theorem swapped_cell {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) :
    b.swap ∈ cells (conjugate p) ↔ b ∈ cells p := by
  simp [cell_iff]

theorem swapped_arms {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) (hb : b ∈ cells p) :
    arm (conjugate p) b.swap = leg p b ∧ leg (conjugate p) b.swap = arm p b := by
  simp [arm_eq _ _ ((swapped_cell p b).mpr hb),arm_eq _ _ hb,leg_eq]

end OMA.HilbertConjugation

namespace OMA.HilbertConjugation
open OMA.S_mo_375271 HahnSeries

noncomputable def swapWeights : Coeff ≃+* Coeff :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv

@[simp] theorem swap_t1 : swapWeights t1 = t2 := by
  simp [swapWeights,t1,t2]

@[simp] theorem swap_t2 : swapWeights t2 = t1 := by
  simp [swapWeights,t1,t2]

noncomputable def mapSeries : Series →+* Series where
  toFun f := f.map swapWeights
  map_zero' := by ext i; simp
  map_one' := by ext i; simp [HahnSeries.coeff_one, apply_ite]
  map_add' f g := by ext i; simp
  map_mul' f g := HahnSeries.map_mul swapWeights.toRingHom.toNonUnitalRingHom

@[simp] theorem coeff_mapSeries (f : Series) (i : ℤ) :
    (mapSeries f).coeff i = swapWeights (f.coeff i) := rfl

theorem negative_coeff (f : PowerSeries Coeff) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ Coeff f).coeff (Int.negSucc n) = 0 := by
  rw [ofPowerSeries_apply,embDomain_notin_image_support]
  rintro ⟨m,_,he⟩
  change (m : ℤ) = Int.negSucc n at he
  omega

theorem commutes_rat (f : Coeff →+* Coeff) (q : ℚ) :
    f (algebraMap ℚ Coeff q) = algebraMap ℚ Coeff q := by
  have e := RingHom.ext_rat (f.comp (algebraMap ℚ Coeff)) (algebraMap ℚ Coeff)
  exact DFunLike.congr_fun e q

theorem map_scaled (f : PowerSeries ℚ) (w : Coeff) :
    mapSeries (scaled f w) = scaled f (swapWeights w) := by
  ext i
  rw [coeff_mapSeries]
  cases i with
  | ofNat n =>
    change swapWeights ((scaled f w).coeff (n : ℤ)) =
      (scaled f (swapWeights w)).coeff (n : ℤ)
    simp only [scaled,HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_rescale,
      PowerSeries.coeff_map,map_mul,map_pow]
    rw [show swapWeights (algebraMap ℚ Coeff (PowerSeries.coeff n f)) = _ from
      commutes_rat swapWeights.toRingHom (PowerSeries.coeff n f)]
  | negSucc n => simp [scaled,negative_coeff]

theorem map_series_rat (q : ℚ) :
    mapSeries (algebraMap ℚ Series q) = algebraMap ℚ Series q :=
  DFunLike.congr_fun (RingHom.ext_rat (mapSeries.comp (algebraMap ℚ Series)) (algebraMap ℚ Series)) q

theorem map_location (b : ℕ × ℕ) : swapWeights (location b) = location b.swap := by
  simp [location,add_comm]

end OMA.HilbertConjugation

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

/-- Clearing reciprocal powers with the reversed polynomial works over any characteristic-zero field. -/
theorem inv_eval_formula {K : Type*} [Field K] [Algebra ℚ K] (x : K) (hx : x ≠ 0) (p : ℚ[X]) :
    aeval x⁻¹ p = aeval x p.reverse / x^p.natDegree := by
  let _ := invertibleOfNonzero (inv_ne_zero hx)
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap ℚ K) x⁻¹ p
  simpa only [invOf_eq_inv,inv_inv,← aeval_def,inv_pow,div_eq_mul_inv] using e.symm

theorem specialize_reciprocity {p d : ℚ[X]}
    (hs : let z := -t1/t2; aeval z p * aeval z⁻¹ d = aeval z⁻¹ p * aeval z d)
    (x : ℚ) (hx : x ≠ 0) :
    p.eval x * d.eval x⁻¹ = p.eval x⁻¹ * d.eval x := by
  let z := -t1/t2
  have zn : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by simp [t1])) (by simp [t2])
  let A := p * d.reverse * X^p.natDegree
  let B := p.reverse * d * X^d.natDegree
  have eq : A = B := by
    apply slope_aeval_injective
    change aeval z A = aeval z B
    change aeval z p * aeval z⁻¹ d = aeval z⁻¹ p * aeval z d at hs
    rw [inv_eval_formula z zn, inv_eval_formula z zn] at hs
    simp only [A,B,map_mul,map_pow,aeval_X]
    field_simp [zn] at hs
    linear_combination hs
  have e := congrArg (Polynomial.eval x) eq
  simp only [A,B,eval_mul,eval_pow,eval_X] at e
  have ex (f : ℚ[X]) : f.eval x⁻¹ = f.reverse.eval x / x^f.natDegree := by
    simpa [aeval_def,Algebra.algebraMap_self] using inv_eval_formula x hx f
  rw [ex d,ex p]
  field_simp [hx]
  linear_combination e

end OMA.HilbertConjugation

namespace OMA.HilbertConjugation
open OMA.S_mo_375271 Polynomial

theorem swapped_weights {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) (hb : b ∈ cells p) :
    swapWeights (weight1 p b) = weight2 (conjugate p) b.swap ∧
    swapWeights (weight2 p b) = weight1 (conjugate p) b.swap := by
  obtain ⟨ha,hl⟩ := swapped_arms p b hb
  simp [weight1,weight2,ha,hl]
  constructor <;> ring

theorem swapped_cells {n : ℕ} (p : Nat.Partition n) :
    cells (conjugate p) = (cells p).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext b
  simpa using swapped_cell p b.swap

theorem cell_sum {n : ℕ} (p : Nat.Partition n) (f g : ℕ×ℕ → Series)
    (h : ∀ b ∈ cells p, f b = g b.swap) :
    ∑ b ∈ cells p, f b = ∑ b ∈ cells (conjugate p), g b := by
  rw [swapped_cells,Finset.sum_map]
  exact Finset.sum_congr rfl h

theorem cell_prod {n : ℕ} (p : Nat.Partition n) (f g : ℕ×ℕ → Series)
    (h : ∀ b ∈ cells p, f b = g b.swap) :
    ∏ b ∈ cells p, f b = ∏ b ∈ cells (conjugate p), g b := by
  rw [swapped_cells,Finset.prod_map]
  exact Finset.prod_congr rfl h

noncomputable def conjugateInner {n : ℕ} (p : Nat.Partition n) :
    Equiv.Perm (InnerPartitions p) := Equiv.piCongrRight fun i => conjugation ((rows p).get i)

theorem map_summand {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (k : ℕ) (phi psi gamma : PowerSeries ℚ) :
    mapSeries (summand p q k phi psi gamma) =
      summand p (conjugateInner p q) k phi psi gamma := by
  simp only [summand,map_mul,map_series_rat,map_pow,map_sum,map_prod,map_div₀,map_scaled,map_location]
  apply congrArg₂ (· * ·)
  · apply congrArg (fun a : Series => _ * a^k)
    apply Finset.sum_congr rfl
    intro i _
    apply cell_sum (q i)
    intro b _
    rfl
  · apply Finset.prod_congr rfl
    intro i _
    apply cell_prod (q i)
    intro b hb
    obtain ⟨e₁,e₂⟩ := swapped_weights (q i) b hb
    rw [e₁,e₂,mul_comm]
    rfl

theorem symmetry (n k : ℕ) (phi psi gamma : PowerSeries ℚ) :
    swapWeights (constantTerm n k phi psi gamma) = constantTerm n k phi psi gamma := by
  let F := ∑ p : Nat.Partition n, ∑ q : InnerPartitions p, summand p q k phi psi gamma
  have e : mapSeries F = F := by
    simp only [F,map_sum,map_summand]
    apply Finset.sum_congr rfl
    intro p _
    exact Equiv.sum_comp (conjugateInner p) (fun q => summand p q k phi psi gamma)
  exact congrArg (fun f : Series => f.coeff 0) e

theorem swap_aeval (p : ℚ[X]) (z : Coeff) :
    swapWeights (aeval z p) = aeval (swapWeights z) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial n a =>
    simp only [aeval_def,eval₂_monomial,map_mul,map_pow]
    rw [show swapWeights (algebraMap ℚ Coeff a) = _ from commutes_rat swapWeights.toRingHom a]

theorem swap_slope : swapWeights (-t1/t2) = (-t1/t2)⁻¹ := by
  simp [inv_div,neg_div]

theorem reciprocity_of_presentation (n k : ℕ) (phi psi gamma : PowerSeries ℚ)
    (p d : ℚ[X]) (hd : aeval (-t1/t2) d ≠ 0)
    (hf : constantTerm n k phi psi gamma = aeval (-t1/t2) p / aeval (-t1/t2) d)
    (x : ℚ) (hx : x ≠ 0) (h₁ : d.eval x ≠ 0) (h₂ : d.eval x⁻¹ ≠ 0) :
    p.eval x / d.eval x = p.eval x⁻¹ / d.eval x⁻¹ := by
  let z := -t1/t2
  have hs : aeval z p / aeval z d = aeval z⁻¹ p / aeval z⁻¹ d := by
    have e := congrArg swapWeights hf
    rw [symmetry,hf,map_div₀,swap_aeval,swap_aeval,swap_slope] at e
    exact e
  have hd' : aeval z⁻¹ d ≠ 0 := by
    rw [← swap_slope,← swap_aeval]
    exact (_root_.map_ne_zero swapWeights).mpr hd
  apply (div_eq_div_iff h₁ h₂).mpr
  exact specialize_reciprocity ((div_eq_div_iff hd hd').mp hs) x hx

end OMA.HilbertConjugation

theorem OMA.solution : OMA.R_mo_375271_R1_H3_R1.H1 := by
  exact OMA.HilbertConjugation.reciprocity_of_presentation
