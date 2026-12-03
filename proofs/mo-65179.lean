import OMAStatements.S_mo_65179
import Mathlib

/-!
# Winning cycle lengths in the antisymmetric Gaussian complete digraph

Source: https://mathoverflow.net/questions/65179. Ngoc Mai Tran posed the question.
The Lean statement and the truncated-cycle approach in project note #583882 are by @evstki.

The rational grid count converges to the volume of a convex cone inside the Euclidean
unit ball. The joint standard normal density is radial. Distinct oriented cycles have
different score functionals unless they differ by a cyclic rotation, giving the exact
multiplicity and the finite probability.

Write t = sqrt(2 log(16n/17)). A one-sided tail bound makes both fixed-length cycles
and half-order cycles above t rare. To show that some cycle does reach t, count cycles of
length 2 floor(sqrt(t)) whose oriented edge values are at least t-8 and whose mean is at
least t. For the first moment, translate two bounded independent Gaussian blocks with
nearly equal sums. A common sum bin of width 1/t gives the required probability without
a local limit theorem. For the second moment, disjoint edge sets are independent and
rotations cost at most the cycle length per embedding. Every other simultaneous overlap
has fewer shared edges than shared vertices. After summing over the shared positions
the error tends to zero, giving both winning-length limits.
-/

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Finset Set MeasureTheory Bornology

noncomputable def edgeForm {n : ℕ} (i j : Fin n) : (Edge n → ℝ) →L[ℝ] ℝ :=
  if h : i < j then ContinuousLinearMap.proj ⟨(i,j),h⟩
  else if h : j < i then -ContinuousLinearMap.proj ⟨(j,i),h⟩ else 0

theorem edgeForm_apply {n : ℕ} (i j : Fin n) (w : Edge n → ℝ) :
    edgeForm i j w = weight w i j := by
  simp only [edgeForm,weight]
  split_ifs <;> rfl

noncomputable def cycleForm {n k : ℕ} (c : Fin k ↪ Fin n) : (Edge n → ℝ) →L[ℝ] ℝ :=
  ∑ i, edgeForm (c i) (c (finRotate k i))

theorem cycleForm_apply {n k : ℕ} (c : Fin k ↪ Fin n) (w : Edge n → ℝ) :
    cycleForm c w = cycleSum w c := by
  simp [cycleForm,cycleSum,edgeForm_apply]

noncomputable def chamber {n k : ℕ} (c : Fin k ↪ Fin n) : Set (Edge n → ℝ) :=
  {w | wins w c}

theorem chamber_halfspaces {n k : ℕ} (c : Fin k ↪ Fin n) :
    chamber c = ⋂ j, ⋂ (_ : 3 ≤ j), ⋂ (_ : j ≤ n), ⋂ (d : Fin j ↪ Fin n),
      {w | ((k : ℝ) • cycleForm d - (j : ℝ) • cycleForm c) w ≤ 0} := by
  ext w
  simp only [chamber,Set.mem_iInter,Set.mem_ofPred_eq,wins,sub_apply,
    smul_apply,smul_eq_mul,sub_nonpos,cycleForm_apply,nsmul_eq_mul]

theorem chamber_closed {n k : ℕ} (c : Fin k ↪ Fin n) : IsClosed (chamber c) := by
  rw [chamber_halfspaces]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun d => isClosed_le (ContinuousLinearMap.continuous _) continuous_const

theorem chamber_convex {n k : ℕ} (c : Fin k ↪ Fin n) : Convex ℝ (chamber c) := by
  rw [chamber_halfspaces]
  apply convex_iInter; intro j
  apply convex_iInter; intro _
  apply convex_iInter; intro _
  apply convex_iInter; intro d
  exact convex_halfSpace_le ((k : ℝ) • cycleForm d - (j : ℝ) • cycleForm c).toLinearMap.isLinear _

theorem chamber_smul {n k : ℕ} (c : Fin k ↪ Fin n) {r : ℝ} (hr : 0 < r) (w : Edge n → ℝ) :
    r • w ∈ chamber c ↔ w ∈ chamber c := by
  have cancel (x : ℝ) : r*x ≤ 0 ↔ x ≤ 0 := by
    constructor
    · intro h; by_contra! hx; exact (not_lt_of_ge h) (mul_pos hr hx)
    · exact mul_nonpos_of_nonneg_of_nonpos hr.le
  simp only [chamber_halfspaces,Set.mem_iInter,Set.mem_ofPred_eq,map_smul,smul_eq_mul,cancel]

noncomputable def energy {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, (w i)^2
noncomputable def disk (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {w | energy w ≤ 1}

theorem energy_continuous (ι : Type*) [Fintype ι] : Continuous (energy (ι:=ι)) := by
  unfold energy
  fun_prop

theorem energy_nonneg {ι : Type*} [Fintype ι] (w : ι → ℝ) : 0 ≤ energy w :=
  sum_nonneg fun i _ => sq_nonneg (w i)

theorem energy_smul {ι : Type*} [Fintype ι] (r : ℝ) (w : ι → ℝ) :
    energy (r • w) = r^2 * energy w := by
  simp [energy,Pi.smul_apply,mul_pow,mul_sum]

theorem disk_closed (ι : Type*) [Fintype ι] : IsClosed (disk ι) :=
  isClosed_le (energy_continuous ι) continuous_const

theorem disk_convex (ι : Type*) [Fintype ι] : Convex ℝ (disk ι) := by
  intro x hx y hy a b ha hb hab
  change energy (a • x+b • y) ≤ 1
  calc
    _ ≤ ∑ i, (a*(x i)^2 + b*(y i)^2) := by
      apply sum_le_sum
      intro i _
      change (a*x i+b*y i)^2 ≤ _
      calc
        _ ≤ (a+b)*(a*(x i)^2+b*(y i)^2) := by
          nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i-y i))]
        _ = _ := by rw [hab,one_mul]
    _ = a*energy x + b*energy y := by simp [energy,sum_add_distrib,mul_sum]
    _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by simpa using hab

theorem disk_coord {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ disk ι) (i : ι) :
    -1 ≤ w i ∧ w i ≤ 1 := by
  have h : (w i)^2 ≤ energy w := single_le_sum (fun j _ => sq_nonneg (w j)) (mem_univ i)
  change energy w ≤ 1 at hw
  constructor <;> nlinarith

theorem disk_bounded (ι : Type*) [Fintype ι] : IsBounded (disk ι) := by
  apply (isCompact_Icc (a:=(fun _ : ι => (-1 : ℝ))) (b:=(fun _ => (1 : ℝ)))).isBounded.subset
  intro w hw
  exact ⟨fun i => (disk_coord hw i).1,fun i => (disk_coord hw i).2⟩

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Finset Set MeasureTheory Filter
open scoped Pointwise Topology

def gridInt {ι : Type*} {m : ℕ} (v : ι → Fin (2*m+1)) (i : ι) : ℤ := (v i : ℕ)-(m : ℤ)

noncomputable def gridPoint {ι : Type*} (m : ℕ) (v : ι → Fin (2*m+1)) : ι → ℝ :=
  (m : ℝ)⁻¹ • fun i => (gridInt v i : ℝ)

noncomputable def gridIn {ι : Type*} [Fintype ι] (m : ℕ) (s : Set (ι → ℝ)) :
    Finset (ι → Fin (2*m+1)) := by
  classical
  exact Finset.univ.filter fun v => gridPoint m v ∈ s

theorem mem_gridIn {ι : Type*} [Fintype ι] {m : ℕ} {s : Set (ι → ℝ)} {v : ι → Fin (2*m+1)} :
    v ∈ gridIn m s ↔ gridPoint m v ∈ s := by classical simp [gridIn]

theorem grid_injective {ι : Type*} {m : ℕ} (hm : 0 < m) : Function.Injective (gridPoint (ι:=ι) m) := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  intro u v huv
  ext i
  have eq := congrFun huv i
  change (m : ℝ)⁻¹*(gridInt u i : ℝ) = (m : ℝ)⁻¹*(gridInt v i : ℝ) at eq
  have h : gridInt u i = gridInt v i := by exact_mod_cast mul_left_cancel₀ (inv_ne_zero hn) eq
  unfold gridInt at h
  omega

theorem gridPoint_lattice {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m) (v : ι → Fin (2*m+1)) :
    gridPoint m v ∈ (m : ℝ)⁻¹ • (↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ)) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  apply BoxIntegral.unitPartition.mem_smul_span_iff.mpr
  intro i
  refine ⟨gridInt v i,?_⟩
  change (gridInt v i : ℝ) = (m : ℝ)*((m : ℝ)⁻¹*(gridInt v i : ℝ))
  rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hm.ne'),one_mul]

theorem lattice_gridPoint {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m) {x : ι → ℝ}
    (hd : x ∈ disk ι) (hx : x ∈ (m : ℝ)⁻¹ • (↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ))) :
    ∃ v : ι → Fin (2*m+1), gridPoint m v = x := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  have hn : 0 < (m : ℝ) := by exact_mod_cast hm
  have hz := BoxIntegral.unitPartition.mem_smul_span_iff.mp hx
  choose z hz using hz
  have zBounds (i : ι) : -(m : ℤ) ≤ z i ∧ z i ≤ (m : ℤ) := by
    obtain ⟨h₁,h₂⟩ := disk_coord hd i
    have eq : (z i : ℝ) = (m : ℝ)*x i := hz i
    constructor
    · exact_mod_cast (show -(m : ℝ) ≤ (z i : ℝ) by
        rw [eq]; nlinarith [mul_nonneg hn.le (show 0 ≤ x i+1 by linarith)])
    · exact_mod_cast (show (z i : ℝ) ≤ (m : ℝ) by
        rw [eq]; nlinarith [mul_nonneg hn.le (sub_nonneg.mpr h₂)])
  let v (i : ι) : Fin (2*m+1) := ⟨(z i+m).toNat,by have := zBounds i; omega⟩
  refine ⟨v,funext fun i => ?_⟩
  have zg : gridInt v i = z i := by
    change (((z i+m).toNat : ℤ)-(m : ℤ))=z i
    have := zBounds i
    omega
  change (m : ℝ)⁻¹*(gridInt v i : ℝ) = x i
  rw [zg,show (z i : ℝ)=(m : ℝ)*x i from hz i,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]

theorem grid_card {ι : Type*} [Fintype ι] {m : ℕ} (hm : 0 < m) {s : Set (ι → ℝ)}
    (hs : s ⊆ disk ι) : (gridIn m s).card =
      Nat.card ↑(s ∩ (m : ℝ)⁻¹ • (↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ))) := by
  classical
  let f (v : gridIn m s) : ↑(s ∩ (m : ℝ)⁻¹ • (↑(Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ))) :=
    ⟨gridPoint m v.val,mem_gridIn.mp v.prop,gridPoint_lattice hm v.val⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      exact Subtype.ext (grid_injective hm (congrArg Subtype.val h))
    · intro x
      obtain ⟨v,hv⟩ := lattice_gridPoint hm (hs x.prop.1) x.prop.2
      refine ⟨⟨v,mem_gridIn.mpr (hv ▸ x.prop.1)⟩,Subtype.ext hv⟩
  simpa using Nat.card_congr (Equiv.ofBijective f hf)

theorem grid_limit {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)} (hs : s ⊆ disk ι)
    (hc : IsClosed s) (hv : Convex ℝ s) :
    Tendsto (fun m : ℕ => ((gridIn m s).card : ℝ)/(m : ℝ)^Fintype.card ι) atTop (𝓝 (volume.real s)) := by
  apply (tendsto_card_div_pow_atTop_volume s ((disk_bounded ι).subset hs)
    hc.measurableSet (hv.addHaar_frontier volume)).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [grid_card hm hs]

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Finset Set MeasureTheory Filter
open scoped Topology

theorem disk_volume_pos (ι : Type*) [Fintype ι] : 0 < volume.real (disk ι) := by
  have hU : IsOpen {w : ι → ℝ | energy w < 1} := isOpen_lt (energy_continuous ι) continuous_const
  have hne : ({w : ι → ℝ | energy w < 1} : Set (ι → ℝ)).Nonempty :=
    ⟨0,by simp [energy]⟩
  have hs : {w : ι → ℝ | energy w < 1} ⊆ disk ι := fun w h => (show energy w ≤ 1 from le_of_lt h)
  exact ENNReal.toReal_pos (lt_of_lt_of_le (hU.measure_pos volume hne) (measure_mono hs)).ne'
    (disk_bounded ι).measure_lt_top.ne

theorem weight_cast {n : ℕ} (u : Edge n → ℤ) (i j : Fin n) :
    weight (fun e => (u e : ℝ)) i j = (weight u i j : ℤ) := by
  unfold weight
  split_ifs <;> simp

theorem cycle_cast {n k : ℕ} (u : Edge n → ℤ) (c : Fin k ↪ Fin n) :
    cycleSum (fun e => (u e : ℝ)) c = (cycleSum u c : ℤ) := by
  simp [cycleSum,weight_cast]

theorem wins_cast {n k : ℕ} (u : Edge n → ℤ) (c : Fin k ↪ Fin n) :
    wins (fun e => (u e : ℝ)) c ↔ wins u c := by
  constructor <;> intro h j hj hn d
  · have H := h j hj hn d
    simp only [nsmul_eq_mul,cycle_cast] at H
    exact_mod_cast H
  · have H := h j hj hn d
    simp only [nsmul_eq_mul] at H
    simp only [nsmul_eq_mul,cycle_cast]
    exact_mod_cast H

theorem grid_disk {n m : ℕ} (hm : 0 < m) : gridIn m (disk (Edge n)) = ball n m := by
  classical
  ext v
  rw [mem_gridIn]
  change energy ((m : ℝ)⁻¹ • fun e => (gridInt v e : ℝ)) ≤ 1 ↔ v ∈ ball n m
  rw [energy_smul]
  have hn : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ)^2 := sq_pos_of_pos hn
  rw [inv_pow,← div_eq_inv_mul,div_le_iff₀ hpos,one_mul]
  simp only [OMA.S_mo_65179.ball,Finset.mem_filter,Finset.mem_univ,true_and]
  change (∑ e, (gridInt v e : ℝ)^2) ≤ (m : ℝ)^2 ↔ (∑ e, (gridInt v e)^2) ≤ (m : ℤ)^2
  exact_mod_cast Iff.rfl

open Classical in
theorem grid_chamber {n k m : ℕ} (hm : 0 < m) (c : Fin k ↪ Fin n) :
    gridIn m (disk (Edge n) ∩ chamber c) = (ball n m).filter (fun v => wins (gridWeight v) c) := by
  classical
  ext v
  rw [mem_gridIn,Finset.mem_filter,← grid_disk hm,mem_gridIn]
  change _ ∧ (m : ℝ)⁻¹ • (fun e => (gridInt v e : ℝ)) ∈ chamber c ↔ _ ∧ wins (gridWeight v) c
  rw [chamber_smul c (inv_pos.mpr (by exact_mod_cast hm))]
  exact and_congr_right fun _ => wins_cast _ _

/-- The finite rational count converges to a Euclidean volume ratio. -/
theorem approximation_limit {n k : ℕ} (hn : k ≤ n) :
    Tendsto (fun m => approximation n k m hn) atTop
      (𝓝 (((n.choose k * (k-1).factorial : ℕ) : ℝ) *
        volume.real (disk (Edge n) ∩ chamber (canonical hn)) / volume.real (disk (Edge n)))) := by
  let c := canonical hn
  have a := grid_limit (s:=disk (Edge n) ∩ chamber c) inter_subset_left
    ((disk_closed _).inter (chamber_closed _)) ((disk_convex _).inter (chamber_convex _))
  have b := grid_limit (s:=disk (Edge n)) (fun _ hx => hx) (disk_closed _) (disk_convex _)
  have hab := a.div b (disk_volume_pos _).ne'
  have h := hab.const_mul (((n.choose k * (k-1).factorial : ℕ) : ℝ))
  rw [mul_div_assoc]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Pi.div_apply]
  rw [grid_chamber hm,grid_disk hm]
  unfold approximation
  dsimp only [c]
  have hpow : (m : ℝ)^Fintype.card (Edge n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm.ne')
  field_simp [hpow]

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def normalProduct (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

noncomputable def densityAt (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹^d * Real.exp (-r/2))

theorem normal_density_value {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (w i)) = densityAt (Fintype.card ι) (energy w) := by
  unfold densityAt energy
  congr 1
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,prod_mul_distrib,
    prod_const,Finset.card_univ,← Real.exp_sum,← sum_div,← sum_neg_distrib]

theorem normal_density (ι : Type*) [Fintype ι] :
    normalProduct ι = (volume : Measure (ι → ℝ)).withDensity (fun w => densityAt (Fintype.card ι) (energy w)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [← normal_density_value]
  have hInt : Integrable (fun w : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (w i))
      (volume : Measure (ι → ℝ)) := Integrable.fintype_prod_dep fun _ => integrable_gaussianPDFReal _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.restrict (ae_of_all _ fun w =>
    prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)]
  change ENNReal.ofReal (∫ w, ∏ i, gaussianPDFReal 0 1 (w i) ∂((Measure.pi fun _ : ι => (volume : Measure ℝ)).restrict (Set.univ.pi s))) = _
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  apply prod_congr rfl
  intro i _
  exact (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

theorem normal_absolutelyContinuous (ι : Type*) [Fintype ι] :
    normalProduct ι ≪ (volume : Measure (ι → ℝ)) := by
  rw [normal_density]
  exact withDensity_absolutelyContinuous _ _

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open Set MeasureTheory
open scoped ENNReal Pointwise

def Homogeneous {ι : Type*} (s : Set (ι → ℝ)) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x, r • x ∈ s ↔ x ∈ s

theorem homogeneous_univ (ι : Type*) : Homogeneous (@Set.univ (ι → ℝ)) := by
  intro r hr x; simp

theorem sliced_disk {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)} (hs : Homogeneous s)
    {r : ℝ} (hr : 0 < r) :
    (energy (ι:=ι) ⁻¹' Iic (r^2)) ∩ s = r • (disk ι ∩ s) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hE,hx⟩ := hx
    change energy x ≤ r^2 at hE
    refine ⟨r⁻¹ • x,⟨?_,(hs r⁻¹ (inv_pos.mpr hr) x).mpr hx⟩,smul_inv_smul₀ hr.ne' x⟩
    change energy (r⁻¹ • x) ≤ 1
    rwa [energy_smul,inv_pow,← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
  · rintro ⟨y,⟨hy,hs'⟩,rfl⟩
    refine ⟨?_,(hs r hr y).mpr hs'⟩
    change energy (r • y) ≤ r^2
    rw [energy_smul]
    simpa using mul_le_mul_of_nonneg_left (show energy y ≤ 1 from hy) (sq_nonneg r)

theorem mass_sublevel {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)} (hs : Homogeneous s)
    {u : ℝ} (hu : 0 < u) :
    volume ((energy (ι:=ι) ⁻¹' Iic u) ∩ s) =
      ENNReal.ofReal ((Real.sqrt u)^Module.finrank ℝ (ι → ℝ)) * volume (disk ι ∩ s) := by
  have h := sliced_disk hs (Real.sqrt_pos.mpr hu)
  rw [Real.sq_sqrt hu.le] at h
  rw [h,Measure.addHaar_smul_of_nonneg _ (Real.sqrt_nonneg _)]

theorem nonpositive_slice {ι : Type*} [Fintype ι] [Nonempty ι] {u : ℝ} (hu : u ≤ 0) :
    volume (energy (ι:=ι) ⁻¹' Iic u) = 0 := by
  apply measure_mono_null (t:=({0} : Set (ι → ℝ))) _ (measure_singleton _)
  intro w hw
  apply mem_singleton_iff.mpr
  funext i
  have hle : (w i)^2 ≤ energy w := Finset.single_le_sum
    (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
  change energy w ≤ u at hw
  change w i=0
  nlinarith [sq_nonneg (w i)]

theorem finite_sublevel {ι : Type*} [Fintype ι] [Nonempty ι] (u : ℝ) :
    volume (energy (ι:=ι) ⁻¹' Iic u) ≠ ⊤ := by
  rcases le_or_gt u 0 with hu | hu
  · simp [nonpositive_slice hu]
  · have h := mass_sublevel (homogeneous_univ ι) hu
    simp only [inter_univ] at h
    rw [h]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (disk_bounded ι).measure_lt_top.ne

theorem cumulative_ext (μ ν : Measure ℝ) (hf : ∀ t, μ (Iic t) ≠ ⊤)
    (h : ∀ t, μ (Iic t) = ν (Iic t)) : μ = ν := by
  apply Measure.ext_of_Ioc'
  · intro a b _
    exact (lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) (lt_top_iff_ne_top.mpr (hf b))).ne
  · intro a b hab
    have hν : ν (Iic a) ≠ ⊤ := h a ▸ hf a
    rw [← Iic_sdiff_Iic,measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hf a),
      measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic hν,h a,h b]

theorem radial_measure {ι : Type*} [Fintype ι] [Nonempty ι] {s : Set (ι → ℝ)} (hs : Homogeneous s) :
    volume (disk ι) • Measure.map energy (volume.restrict s) =
      volume (disk ι ∩ s) • Measure.map (energy (ι:=ι)) volume := by
  have hE := (energy_continuous ι).measurable
  have hDisk : volume (disk ι) ≠ ⊤ := (disk_bounded ι).measure_lt_top.ne
  apply cumulative_ext
  · intro u
    rw [Measure.smul_apply,Measure.map_apply hE measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage hE)]
    exact ENNReal.mul_ne_top hDisk (lt_of_le_of_lt (measure_mono inter_subset_left)
      (lt_top_iff_ne_top.mpr (finite_sublevel (ι:=ι) u))).ne
  · intro u
    simp only [Measure.smul_apply,Measure.map_apply hE measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage hE),smul_eq_mul]
    rcases le_or_gt u 0 with hu | hu
    · have h₀ := nonpositive_slice (ι:=ι) hu
      rw [measure_mono_null inter_subset_left h₀,h₀,mul_zero,mul_zero]
    · have h₁ := mass_sublevel hs hu
      have h₂ := mass_sublevel (homogeneous_univ ι) hu
      simp only [inter_univ] at h₂
      rw [h₁,h₂]
      ac_rfl

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem densityAt_measurable (d : ℕ) : Measurable (densityAt d) := by
  unfold densityAt
  fun_prop

/-- Gaussian mass of a cone is its volume fraction inside the Euclidean unit ball. -/
theorem normal_cone_ratio {ι : Type*} [Fintype ι] [Nonempty ι] {s : Set (ι → ℝ)}
    (hs : Homogeneous s) (hm : MeasurableSet s) :
    (normalProduct ι).real s = volume.real (disk ι ∩ s) / volume.real (disk ι) := by
  let f := densityAt (Fintype.card ι)
  have hf : Measurable f := densityAt_measurable _
  have he := (energy_continuous ι).measurable
  have hmass (t : Set (ι → ℝ)) (ht : MeasurableSet t) :
      (normalProduct ι) t = ∫⁻ w in t, f (energy w) := by
    rw [normal_density,withDensity_apply _ ht]
  have hall : (∫⁻ w : ι → ℝ, f (energy w)) = 1 := by
    rw [← Measure.restrict_univ (μ:=(volume : Measure (ι → ℝ))),← hmass Set.univ MeasurableSet.univ]
    exact measure_univ (μ:=Measure.pi fun _ : ι => gaussianReal 0 1)
  have h := congrArg (fun μ : Measure ℝ => ∫⁻ t, f t ∂μ) (radial_measure hs)
  simp only [lintegral_smul_measure,smul_eq_mul,lintegral_map hf he] at h
  rw [← hmass s hm,hall,mul_one] at h
  have hn := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at hn
  apply (eq_div_iff (disk_volume_pos ι).ne').mpr
  exact (mul_comm _ _).trans hn

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Finset
open Classical

def arc {n k : ℕ} (c : Fin k ↪ Fin n) (u v : Fin n) : Prop :=
  ∃ i, c i=u ∧ c (finRotate k i)=v

theorem rotate_twice_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    finRotate k (finRotate k i) ≠ i := by
  let _ : NeZero k := ⟨by omega⟩
  rw [finRotate_apply,finRotate_apply,add_assoc]
  intro h
  have h' : (1 : Fin k)+1=0 := add_left_cancel (a:=i) (by simpa using h)
  have e := congrArg Fin.val h'
  simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < k by omega),Nat.mod_eq_of_lt (show 2 < k by omega)] at e

theorem arc_asymm {n k : ℕ} (hk : 3 ≤ k) {c : Fin k ↪ Fin n} {u v : Fin n}
    (h : arc c u v) : ¬ arc c v u := by
  obtain ⟨i,rfl,rfl⟩ := h
  rintro ⟨j,hj,hi⟩
  have hj' := c.injective hj
  subst j
  exact rotate_twice_ne hk i (c.injective hi)

noncomputable def directedProbe {n k : ℕ} (c : Fin k ↪ Fin n) (u v : Fin n) : ℝ :=
  if arc c u v then 1 else if arc c v u then -1 else 0

noncomputable def probe {n k : ℕ} (c : Fin k ↪ Fin n) (e : Edge n) : ℝ :=
  directedProbe c e.val.1 e.val.2

theorem directedProbe_swap {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) (u v : Fin n) :
    directedProbe c v u = -directedProbe c u v := by
  by_cases h : arc c u v
  · simp [directedProbe,h,arc_asymm hk h]
  · by_cases h' : arc c v u <;> simp [directedProbe,h,h']

theorem weight_probe {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) (u v : Fin n) :
    weight (probe c) u v = directedProbe c u v := by
  unfold weight
  split_ifs with huv hvu
  · rfl
  · change -directedProbe c v u = _
    rw [directedProbe_swap hk c u v,neg_neg]
  · have he : u=v := le_antisymm (le_of_not_gt hvu) (le_of_not_gt huv)
    subst v
    have h := directedProbe_swap hk c u u
    linarith

theorem cycle_self_probe {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) :
    cycleSum (probe c) c = (k : ℝ) := by
  unfold cycleSum
  have h (i : Fin k) : weight (probe c) (c i) (c (finRotate k i)) = 1 := by
    rw [weight_probe hk,directedProbe,if_pos (show arc c (c i) (c (finRotate k i)) from ⟨i,rfl,rfl⟩)]
  simp only [h,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem probe_detects_arcs {n k : ℕ} (hk : 3 ≤ k) {c d : Fin k ↪ Fin n}
    (he : cycleSum (probe c) d = (k : ℝ)) :
    ∀ i, arc c (d i) (d (finRotate k i)) := by
  let f (i : Fin k) := directedProbe c (d i) (d (finRotate k i))
  have hf (i : Fin k) : f i ≤ 1 := by unfold f directedProbe; split_ifs <;> norm_num
  have hsum : ∑ i, (1-f i) = 0 := by
    rw [sum_sub_distrib]
    have h : ∑ i, f i = (k:ℝ) := by simpa only [cycleSum,weight_probe hk,f] using he
    simp [h]
  have hall := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hf i)).mp hsum
  intro i
  have hi := hall i (mem_univ i)
  by_contra! h
  change 1-(if arc c (d i) (d (finRotate k i)) then 1 else
    if arc c (d (finRotate k i)) (d i) then -1 else 0)=0 at hi
  rw [if_neg h] at hi
  split_ifs at hi <;> norm_num at hi

def rotateEmbedding {n k : ℕ} (c : Fin k ↪ Fin n) (t : Fin k) : Fin k ↪ Fin n :=
  (finCycle t).toEmbedding.trans c

theorem rotateEmbedding_inj {n k : ℕ} [NeZero k] (c : Fin k ↪ Fin n) :
    Function.Injective (rotateEmbedding c) := by
  intro a b h
  have he : c (0+a)=c (0+b) := congrArg (fun f : Fin k ↪ Fin n => f 0) h
  simpa using c.injective he

theorem cycle_rotate {n k : ℕ} {R : Type} [AddCommMonoid R] [Neg R] (w : Edge n → R)
    (c : Fin k ↪ Fin n) (t : Fin k) : cycleSum w (rotateEmbedding c t) = cycleSum w c := by
  have h (i : Fin k) : finCycle t (finRotate k i) = finRotate k (finCycle t i) := by
    let _ := i.neZero
    simp only [finCycle_apply,finRotate_apply]
    ac_rfl
  unfold cycleSum
  change (∑ i, weight w (c (finCycle t i)) (c (finCycle t (finRotate k i)))) = _
  simp_rw [h]
  exact Equiv.sum_comp (finCycle t) (fun i => weight w (c i) (c (finRotate k i)))

theorem identical_form_rotates {n k : ℕ} (hk : 3 ≤ k) {c d : Fin k ↪ Fin n}
    (h : cycleForm c = cycleForm d) : ∃ t, d = rotateEmbedding c t := by
  let _ : NeZero k := ⟨by omega⟩
  have hs := congrArg (fun F : (Edge n → ℝ) →L[ℝ] ℝ => F (probe c)) h
  simp only [cycleForm_apply,cycle_self_probe hk] at hs
  have hA := probe_detects_arcs hk hs.symm
  obtain ⟨t,ht,_⟩ := hA 0
  refine ⟨t,?_⟩
  have follow (q : ℕ) : d ((finRotate k)^[q] 0) = c ((finRotate k)^[q] t) := by
    induction q with
    | zero => exact ht.symm
    | succ q ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      obtain ⟨p,hp,hn⟩ := hA ((finRotate k)^[q] 0)
      rw [← hn,c.injective (hp.trans ih)]
  apply Function.Embedding.ext
  intro i
  have hi := follow i.val
  rw [← finCycle_eq_finRotate_iterate (k:=i)] at hi
  simpa [rotateEmbedding,finCycle_apply,add_comm] using hi

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Set MeasureTheory ProbabilityTheory

def sortedEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  if huv : u < v then ⟨(u,v),huv⟩ else ⟨(v,u),lt_of_le_of_ne (le_of_not_gt huv) h.symm⟩

theorem sortedEdge_swap {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    sortedEdge v u h.symm = sortedEdge u v h := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [sortedEdge,h,not_lt_of_ge h.le]
  · simp [sortedEdge,h,not_lt_of_ge h.le]

def relabelEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  sortedEdge (σ e.val.1) (σ e.val.2) (σ.injective.ne e.prop.ne)

theorem relabel_sorted {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n) (h : u ≠ v) :
    relabelEdge σ (sortedEdge u v h) = sortedEdge (σ u) (σ v) (σ.injective.ne h) := by
  unfold sortedEdge
  split_ifs with huv hσ hσ
  · simp only [relabelEdge,sortedEdge,dif_pos hσ]
  · simp only [relabelEdge,sortedEdge,dif_neg hσ]
  · simp only [relabelEdge,sortedEdge,dif_neg (not_lt_of_ge hσ.le)]
  · have h' : σ v < σ u := lt_of_le_of_ne (le_of_not_gt hσ) (σ.injective.ne h).symm
    simp only [relabelEdge,sortedEdge,dif_pos h']

def edgePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun := relabelEdge σ
  invFun := relabelEdge σ.symm
  left_inv e := by
    change relabelEdge σ.symm (sortedEdge _ _ _) = e
    rw [relabel_sorted]
    rcases e with ⟨⟨u,v⟩,h⟩
    simp [sortedEdge,h]
  right_inv e := by
    change relabelEdge σ (sortedEdge _ _ _) = e
    rw [relabel_sorted]
    rcases e with ⟨⟨u,v⟩,h⟩
    simp [sortedEdge,h]

noncomputable def pullWeights {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Edge n → ℝ) (e : Edge n) : ℝ :=
  weight w (σ e.val.1) (σ e.val.2)

theorem weight_swap {n : ℕ} (w : Edge n → ℝ) (u v : Fin n) : weight w v u = -weight w u v := by
  rcases lt_trichotomy u v with h | rfl | h <;> simp_all [weight,lt_asymm]

theorem weight_pull {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Edge n → ℝ) (u v : Fin n) :
    weight (pullWeights σ w) u v = weight w (σ u) (σ v) := by
  rcases lt_trichotomy u v with h | rfl | h
  · rw [weight,dif_pos h]; rfl
  · simp [weight]
  · rw [weight,dif_neg (not_lt_of_ge h.le),dif_pos h]
    change -weight w (σ v) (σ u) = _
    rw [weight_swap w (σ u) (σ v),neg_neg]

theorem cycle_pull {n k : ℕ} (σ : Equiv.Perm (Fin n)) (w : Edge n → ℝ) (c : Fin k ↪ Fin n) :
    cycleSum (pullWeights σ w) c = cycleSum w (c.trans σ.toEmbedding) := by
  simp only [cycleSum,weight_pull,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]

theorem chamber_pull {n k : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin k ↪ Fin n) :
    pullWeights σ ⁻¹' chamber c = chamber (c.trans σ.toEmbedding) := by
  ext w
  change wins (pullWeights σ w) c ↔ wins w (c.trans σ.toEmbedding)
  constructor
  · intro h j hj hn d
    have H := h j hj hn (d.trans σ.symm.toEmbedding)
    rw [cycle_pull,cycle_pull] at H
    have hd : (d.trans σ.symm.toEmbedding).trans σ.toEmbedding = d := by
      apply Function.Embedding.ext; intro i; exact σ.apply_symm_apply _
    simpa only [hd] using H
  · intro h j hj hn d
    rw [cycle_pull,cycle_pull]
    exact h j hj hn _

theorem pull_preserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (pullWeights σ) (normalProduct (Edge n)) (normalProduct (Edge n)) := by
  let e := edgePerm σ
  let T (w : Edge n → ℝ) (i : Edge n) := w (e i)
  have hT : MeasurePreserving T (normalProduct (Edge n)) (normalProduct (Edge n)) := by
    have h : T = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Edge n => ℝ) e.symm) := by
      funext w i
      change w (e i) = Equiv.piCongrLeft (fun _ : Edge n => ℝ) e.symm w i
      conv_rhs => rw [← e.symm_apply_apply i]
      rw [Equiv.piCongrLeft_apply_apply]
    rw [h]
    exact measurePreserving_piCongrLeft (fun _ : Edge n => gaussianReal 0 1) e.symm
  let F (i : Edge n) (x : ℝ) := if σ i.val.1 < σ i.val.2 then x else -x
  have hF (i : Edge n) : MeasurePreserving (F i) (gaussianReal 0 1) (gaussianReal 0 1) := by
    rcases lt_or_gt_of_ne (σ.injective.ne i.prop.ne) with h | h
    · rw [show F i = id from funext fun x => if_pos h]
      exact MeasurePreserving.id _
    · have hm : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
          ⟨measurable_neg,by rw [gaussianReal_map_neg,neg_zero]⟩
      simpa [F,not_lt_of_ge h.le] using hm
  have H := (measurePreserving_pi _ _ hF).comp hT
  have heq : (fun w i => F i (T w i)) = pullWeights σ := by
    funext w i
    rcases lt_or_gt_of_ne (σ.injective.ne i.prop.ne) with h | h
    · simp [F,T,e,edgePerm,relabelEdge,sortedEdge,pullWeights,weight,h]
    · simp [F,T,e,edgePerm,relabelEdge,sortedEdge,pullWeights,weight,h,not_lt_of_ge h.le]
  rw [← heq]
  exact H

theorem chamber_mass_eq {n k : ℕ} (c d : Fin k ↪ Fin n) :
    (normalProduct (Edge n)) (chamber c) = (normalProduct (Edge n)) (chamber d) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair c d c.injective d.injective
  have hd : c.trans σ.toEmbedding = d := Function.Embedding.ext hσ
  rw [← hd,← chamber_pull]
  exact ((pull_preserving σ).measure_preimage (chamber_closed c).measurableSet.nullMeasurableSet).symm

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Set MeasureTheory Finset Filter
open scoped ENNReal
open Classical

noncomputable def winnerSet (n k : ℕ) : Set (Edge n → ℝ) := ⋃ c : Fin k ↪ Fin n, chamber c

theorem winner_measurable (n k : ℕ) : MeasurableSet (winnerSet n k) :=
  MeasurableSet.iUnion fun c => (chamber_closed c).measurableSet

theorem probability_eq (n k : ℕ) (hk : 3 ≤ k) :
    probability n k = (normalProduct (Edge n)).real (winnerSet n k) := by
  unfold probability winnerSet normalProduct
  congr 1
  ext w
  simp [hk,chamber]

theorem null_ties {n k : ℕ} (c d : Fin k ↪ Fin n) (h : cycleForm c ≠ cycleForm d) :
    (normalProduct (Edge n)) {w | cycleSum w c = cycleSum w d} = 0 := by
  let L := (cycleForm c-cycleForm d).toLinearMap
  have hker : L.ker ≠ ⊤ := by
    intro ht
    apply h
    apply ContinuousLinearMap.ext
    intro w
    have hw : w ∈ L.ker := ht ▸ Submodule.mem_top
    exact sub_eq_zero.mp (show cycleForm c w - cycleForm d w = 0 from hw)
  apply normal_absolutelyContinuous (Edge n)
  have heq : {w | cycleSum w c = cycleSum w d} = (L.ker : Set (Edge n → ℝ)) := by
    ext w
    change _ ↔ cycleForm c w - cycleForm d w = 0
    simp [cycleForm_apply,sub_eq_zero]
  rw [heq]
  exact Measure.addHaar_submodule volume _ hker

theorem distinct_scores_ae (n k : ℕ) :
    ∀ᵐ w ∂normalProduct (Edge n), ∀ c d : Fin k ↪ Fin n,
      cycleSum w c = cycleSum w d → cycleForm c = cycleForm d := by
  apply ae_all_iff.mpr; intro c
  apply ae_all_iff.mpr; intro d
  by_cases h : cycleForm c=cycleForm d
  · exact ae_of_all _ fun _ _ => h
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (null_ties c d h)] with w hw
    exact fun he => False.elim (hw he)

theorem winners_same_score {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) {w : Edge n → ℝ}
    {c d : Fin k ↪ Fin n} (hc : w ∈ chamber c) (hd : w ∈ chamber d) :
    cycleSum w c=cycleSum w d := by
  have h₁ := hc k hk hn d
  have h₂ := hd k hk hn c
  simp only [nsmul_eq_mul] at h₁ h₂
  have hK : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact mul_left_cancel₀ hK (le_antisymm h₂ h₁)

theorem winning_rotation {n k : ℕ} (w : Edge n → ℝ) (c : Fin k ↪ Fin n) (t : Fin k) :
    w ∈ chamber (rotateEmbedding c t) ↔ w ∈ chamber c := by
  simp only [chamber,Set.mem_ofPred_eq,wins,cycle_rotate]

theorem sum_winners_ae (n k : ℕ) (hk : 3 ≤ k) (hn : k ≤ n) :
    ∀ᵐ w ∂normalProduct (Edge n),
      (∑ c : Fin k ↪ Fin n, (chamber c).indicator (fun _ => (1 : ℝ)) w) =
      (k : ℝ)*(winnerSet n k).indicator (fun _ => (1 : ℝ)) w := by
  let _ : NeZero k := ⟨by omega⟩
  filter_upwards [distinct_scores_ae n k] with w hw
  by_cases hh : w ∈ winnerSet n k
  · obtain ⟨c,hc⟩ := mem_iUnion.mp hh
    have eq : Finset.univ.filter (fun d : Fin k ↪ Fin n => w ∈ chamber d) = Finset.univ.image (rotateEmbedding c) := by
      ext d
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · intro hd
        obtain ⟨t,ht⟩ := identical_form_rotates hk (hw c d (winners_same_score hk hn hc hd))
        exact ⟨t,ht.symm⟩
      · rintro ⟨t,rfl⟩
        exact (winning_rotation w c t).mpr hc
    simp only [Set.indicator_apply,Finset.sum_boole,if_pos hh,mul_one]
    rw [eq,Finset.card_image_of_injective _ (rotateEmbedding_inj c),Finset.card_univ,Fintype.card_fin]
  · have hno (c : Fin k ↪ Fin n) : w ∉ chamber c := fun h => hh (mem_iUnion.mpr ⟨c,h⟩)
    simp [hno,hh]

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Set MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

theorem embedding_total (n k : ℕ) (hk : 0 < k) :
    Fintype.card (Fin k ↪ Fin n) = k * (n.choose k*(k-1).factorial) := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.factorial_succ,Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one]
  ring

theorem probability_chamber {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    probability n k = ((n.choose k*(k-1).factorial : ℕ) : ℝ) *
      (normalProduct (Edge n)).real (chamber (canonical hn)) := by
  let μ := normalProduct (Edge n)
  have _ : IsProbabilityMeasure μ := by dsimp [μ,normalProduct]; infer_instance
  have hi := integral_congr_ae (sum_winners_ae n k hk hn)
  change (∫ w, ∑ c : Fin k ↪ Fin n, (chamber c).indicator (fun _ => (1 : ℝ)) w ∂μ) =
    ∫ w, (k : ℝ)*(winnerSet n k).indicator (fun _ => (1 : ℝ)) w ∂μ at hi
  rw [integral_finsetSum _ (fun c _ => (integrable_const (1:ℝ)).indicator (chamber_closed c).measurableSet),
      integral_const_mul,integral_indicator_const (1:ℝ) (winner_measurable n k),smul_eq_mul,mul_one] at hi
  have allmass (c : Fin k ↪ Fin n) : (∫ w, (chamber c).indicator (fun _ => (1 : ℝ)) w ∂μ)
      = μ.real (chamber (canonical hn)) := by
    rw [integral_indicator_const (1:ℝ) (chamber_closed c).measurableSet,smul_eq_mul,mul_one]
    exact congrArg ENNReal.toReal (chamber_mass_eq c (canonical hn))
  simp only [allmass,sum_const,Finset.card_univ,nsmul_eq_mul,embedding_total n k (by omega),
    Nat.cast_mul] at hi
  rw [probability_eq n k hk]
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  apply mul_left_cancel₀ hK
  simpa only [Nat.cast_mul,mul_assoc,μ] using hi.symm

/-- The finite Gaussian winning probability is recovered by the specified rational grid counts. -/
theorem finite_probability {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    Tendsto (fun m => approximation n k m hn) atTop (𝓝 (probability n k)) := by
  have _ : Nonempty (Edge n) :=
    ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by change (0:ℕ) < 1; decide⟩⟩
  rw [probability_chamber hk hn,normal_cone_ratio (fun r hr w => chamber_smul _ hr w)
    (chamber_closed _).measurableSet,← mul_div_assoc]
  exact approximation_limit hn

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Finset MeasureTheory ProbabilityTheory
open scoped NNReal

theorem sortedEdge_eq_cases {n : ℕ} {u v x y : Fin n} (h : u ≠ v) (h' : x ≠ y)
    (e : sortedEdge u v h = sortedEdge x y h') : (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  have h₁ := congrArg (fun e : Edge n => e.val.1) e
  have h₂ := congrArg (fun e : Edge n => e.val.2) e
  by_cases a : u < v <;> by_cases b : x < y <;> simp [sortedEdge,a,b] at h₁ h₂ <;> aesop

theorem consecutive_ne {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) (i : Fin k) :
    c i ≠ c (finRotate k i) := by
  intro e
  have h : arc c (c i) (c i) := ⟨i,rfl,e.symm⟩
  exact arc_asymm hk h h

def cycleEdge {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) : Fin k ↪ Edge n where
  toFun i := sortedEdge (c i) (c (finRotate k i)) (consecutive_ne hk c i)
  inj' := by
    intro i j h
    rcases sortedEdge_eq_cases _ _ h with h | h
    · exact c.injective h.1
    · have h₁ : arc c (c i) (c (finRotate k i)) := ⟨i,rfl,rfl⟩
      exact False.elim (arc_asymm hk h₁ ⟨j,h.2.symm,h.1.symm⟩)

theorem extract_preserving {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι ↪ κ) :
    MeasurePreserving (fun w : κ → ℝ => fun i => w (f i)) (normalProduct κ) (normalProduct ι) := by
  let X (i : κ) (w : κ → ℝ) := w i
  have hI : iIndepFun X (normalProduct κ) :=
    iIndepFun_pi (X:=fun _ : κ => (id : ℝ → ℝ)) (μ:=fun _ => gaussianReal 0 1) (fun _ => aemeasurable_id)
  have hJ := hI.precomp f.injective
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply _),?_⟩
  have hmap := hJ.map_fun_eq_pi_map (fun i => (measurable_pi_apply (f i)).aemeasurable)
  refine hmap.trans (congrArg Measure.pi (funext fun i => ?_))
  exact (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) (f i)).map_eq

theorem cycle_sample_law {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) :
    MeasurePreserving (fun w : Edge n → ℝ => fun i => weight w (c i) (c (finRotate k i)))
      (normalProduct (Edge n)) (normalProduct (Fin k)) := by
  let f (i : Fin k) (z : ℝ) := if c i < c (finRotate k i) then z else -z
  have hf (i : Fin k) : MeasurePreserving (f i) (gaussianReal 0 1) (gaussianReal 0 1) := by
    by_cases h : c i < c (finRotate k i)
    · rw [show f i = id from funext fun _ => if_pos h]
      exact MeasurePreserving.id _
    · rw [show f i = (fun x : ℝ => -x) from funext fun _ => if_neg h]
      exact ⟨measurable_neg,by rw [gaussianReal_map_neg,neg_zero]⟩
  have H := (measurePreserving_pi _ _ hf).comp (extract_preserving (cycleEdge hk c))
  have eq : (fun (w : Edge n → ℝ) i => weight w (c i) (c (finRotate k i))) =
        fun w i => f i (w (cycleEdge hk c i)) := by
    funext w i
    rcases lt_or_gt_of_ne (consecutive_ne hk c i) with h | h
    · simp only [weight,f,cycleEdge,Function.Embedding.coeFn_mk,sortedEdge,dif_pos h,if_pos h]
    · simp only [weight,f,cycleEdge,Function.Embedding.coeFn_mk,sortedEdge,dif_neg (not_lt_of_ge h.le),
        if_neg (not_lt_of_ge h.le),dif_pos h]
  rw [eq]
  exact H

theorem coordinate_sum_law {ι : Type*} [Fintype ι] (s : Finset ι) :
    (normalProduct ι).map (fun w => ∑ i ∈ s, w i) = gaussianReal 0 (s.card : ℝ≥0) := by
  classical
  let X (i : ι) (w : ι → ℝ) := w i
  have hI : iIndepFun X (normalProduct ι) :=
    iIndepFun_pi (X:=fun _ : ι => (id : ℝ → ℝ)) (μ:=fun _ => gaussianReal 0 1) (fun _ => aemeasurable_id)
  rw [show (fun w : ι → ℝ => ∑ i ∈ s, w i) = ∑ i ∈ s, X i by
    funext w; simp [X,Finset.sum_apply]]
  induction s using Finset.induction_on with
  | empty =>
    have _ : IsProbabilityMeasure (normalProduct ι) := by unfold normalProduct; infer_instance
    simp [gaussianReal_zero_var,Pi.zero_def]
  | insert i s hi ih =>
    have H := gaussianReal_add_gaussianReal_of_indepFun
      ((hI.indepFun_finsetSum_of_notMem (fun j => measurable_pi_apply j) hi).symm)
      (hX:=(measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq) ih
    simpa only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,zero_add,
      add_comm (1 : ℝ≥0)] using H

theorem cycle_sum_law {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) :
    (normalProduct (Edge n)).map (fun w => cycleSum w c) = gaussianReal 0 (k : ℝ≥0) := by
  let F (w : Edge n → ℝ) (i : Fin k) := weight w (c i) (c (finRotate k i))
  let Z (x : Fin k → ℝ) := ∑ i, x i
  have h := cycle_sample_law hk c
  change (normalProduct (Edge n)).map (Z ∘ F) = _
  rw [← Measure.map_map (show Measurable Z by dsimp [Z]; fun_prop) h.measurable,h.map_eq]
  simpa [Z] using coordinate_sum_law (Finset.univ : Finset (Fin k))

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Set Finset Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- A one-sided Gaussian density estimate, with the inverse-threshold factor retained. -/
theorem normal_mills {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 (k : ℝ≥0)).real (Ici ((k:ℝ)*t)) ≤ exp (-(k:ℝ)*t^2/2)/t := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hkN : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  let p : ℝ := (sqrt (2*Real.pi*(k:ℝ)))⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by
    have hbase : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hs : 1 ≤ sqrt (2*Real.pi*(k:ℝ)) := by
      apply (Real.one_le_sqrt).mpr
      nlinarith [Real.pi_gt_three,mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three])
        (sub_nonneg.mpr hbase)]
    exact inv_le_one_of_one_le₀ hs
  have major (x : ℝ) : gaussianPDFReal 0 (k : ℝ≥0) x ≤
      (p*exp ((k:ℝ)*t^2/2))*exp ((-t)*x) := by
    rw [gaussianPDFReal]
    change p * exp (-(x-0)^2/(2*(k:ℝ))) ≤ _
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hp
    apply exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity : 0 < 2*(k:ℝ))).mpr
    nlinarith [sq_nonneg (x-(k:ℝ)*t)]
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 hkN,ENNReal.toReal_ofReal
    (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _),integral_Ici_eq_integral_Ioi]
  calc
    _ ≤ ∫ x in Ioi ((k:ℝ)*t), (p*exp ((k:ℝ)*t^2/2))*exp ((-t)*x) :=
      setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) _).const_mul _) measurableSet_Ioi
        (fun x _ => major x)
    _ = p*exp (-(k:ℝ)*t^2/2)/t := by
      rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
      rw [show (p*exp ((k:ℝ)*t^2/2))*(-exp ((-t)*((k:ℝ)*t)) / -t) =
        p*(exp ((k:ℝ)*t^2/2)*exp ((-t)*((k:ℝ)*t)))/t by ring,← exp_add]
      ring_nf
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_left (exp_nonneg _) hp₁

noncomputable def highEvent (n k : ℕ) (t : ℝ) : Set (Edge n → ℝ) :=
  ⋃ c : Fin k ↪ Fin n, {w | (k:ℝ)*t ≤ cycleSum w c}

theorem highEvent_measurable (n k : ℕ) (t : ℝ) : MeasurableSet (highEvent n k t) := by
  apply MeasurableSet.iUnion; intro c
  simpa only [← cycleForm_apply] using (isClosed_le continuous_const (cycleForm c).continuous).measurableSet

theorem highEvent_bound {n k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht : 0 < t) :
    (normalProduct (Edge n)).real (highEvent n k t) ≤ (n.descFactorial k : ℝ)*(exp (-(k:ℝ)*t^2/2)/t) := by
  let μ := normalProduct (Edge n)
  have _ : IsProbabilityMeasure μ := by dsimp [μ,normalProduct]; infer_instance
  have prob (c : Fin k ↪ Fin n) :
      μ.real {w | (k:ℝ)*t ≤ cycleSum w c} ≤ exp (-(k:ℝ)*t^2/2)/t := by
    have hC : Measurable (fun w : Edge n → ℝ => cycleSum w c) := by
      simpa only [← cycleForm_apply] using (cycleForm c).measurable
    have heq := congrArg (fun ν : Measure ℝ => ν (Ici ((k:ℝ)*t))) (cycle_sum_law hk c)
    change (normalProduct (Edge n)).map (fun w => cycleSum w c) (Ici ((k:ℝ)*t)) = _ at heq
    rw [Measure.map_apply hC measurableSet_Ici] at heq
    exact (congrArg ENNReal.toReal heq).le.trans (normal_mills (by omega : 0 < k) ht)
  calc
    _ ≤ ∑ c : Fin k ↪ Fin n, μ.real {w | (k:ℝ)*t ≤ cycleSum w c} :=
      measureReal_iUnion_fintype_le (μ:=μ) _
    _ ≤ ∑ _ : Fin k ↪ Fin n, exp (-(k:ℝ)*t^2/2)/t := sum_le_sum fun i _ => prob i
    _ = _ := by simp [Fintype.card_embedding_eq,nsmul_eq_mul]

noncomputable def level (n : ℕ) : ℝ := sqrt (2*log ((16:ℝ)*n/17))

theorem level_tendsto : Tendsto level atTop atTop := by
  unfold level
  apply Real.tendsto_sqrt_atTop.comp
  apply Filter.Tendsto.const_mul_atTop (by norm_num : 0 < (2:ℝ))
  apply Real.tendsto_log_atTop.comp
  have h : Tendsto (fun n : ℕ => ((16:ℝ)/17)*(n:ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  convert h using 1; ext n; ring

theorem level_exponential {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    exp (-(k:ℝ)*(level n)^2/2) = ((17:ℝ)/(16*n))^k := by
  have hN : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : 1 ≤ (16:ℝ)*n/17 := by linarith
  have hlog := Real.log_nonneg hi
  rw [level,sq_sqrt (by linarith : 0 ≤ 2*log ((16:ℝ)*n/17))]
  rw [show -(k:ℝ)*(2*log ((16:ℝ)*n/17))/2 = k*(-log ((16:ℝ)*n/17)) by ring,
    Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by positivity : 0 < (16:ℝ)*n/17)]
  congr 1
  rw [inv_div]

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Set Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem desc_split (n a b : ℕ) :
    n.descFactorial (a+b) = n.descFactorial a * (n-a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,ih,Nat.sub_sub]
    ring

theorem half_desc_bound (k : ℕ) :
    ((2*k).descFactorial k : ℝ) ≤ (2*(k:ℝ))^k * ((3:ℝ)/4)^(k/2) := by
  let a := k-k/2
  let b := k/2
  have hab : a+b=k := by dsimp [a,b]; omega
  have ha : a ≤ 2*k := by dsimp [a]; omega
  have htail : (((2*k)-a : ℕ) : ℝ) ≤ (2*(k:ℝ))*(3/4) := by
    have H : 2*(2*k-a) ≤ 3*k := by dsimp [a]; omega
    have H' : (2:ℝ)*((2*k-a : ℕ):ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast H
    linarith
  calc
    _ = ((2*k).descFactorial a : ℝ)*((2*k-a).descFactorial b : ℝ) := by
      exact_mod_cast (congrArg ((2*k).descFactorial) hab.symm).trans (desc_split (2*k) a b)
    _ ≤ ((2*(k:ℝ))^a) * ((((2*k-a : ℕ):ℝ))^b) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact_mod_cast Nat.descFactorial_le_pow (2*k) a
      · exact_mod_cast Nat.descFactorial_le_pow (2*k-a) b
    _ ≤ ((2*(k:ℝ))^a) * (((2*(k:ℝ))*(3/4))^b) := by gcongr
    _ = _ := by rw [mul_pow (2*(k:ℝ)) (3/4),← mul_assoc,← pow_add,hab]

theorem high_fixed_estimate {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (ht : 0 < level n) :
    (normalProduct (Edge n)).real (highEvent n k (level n)) ≤ ((17:ℝ)/16)^k / level n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have H := highEvent_bound (n:=n) hk ht
  rw [level_exponential hn] at H
  apply H.trans
  calc
    _ ≤ (n:ℝ)^k * (((17:ℝ)/(16*n))^k / level n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.descFactorial_le_pow n k
    _ = _ := by rw [← mul_div_assoc,← mul_pow]; congr 2; field_simp

theorem high_fixed_tendsto (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun n => (normalProduct (Edge n)).real (highEvent n k (level n))) atTop (𝓝 0) := by
  have H : Tendsto (fun n => ((17:ℝ)/16)^k * (level n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp level_tendsto).const_mul (((17:ℝ)/16)^k)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [eventually_ge_atTop 2,level_tendsto.eventually_gt_atTop 0] with n hn ht
  simpa only [div_eq_mul_inv] using high_fixed_estimate hn hk ht

theorem high_half_estimate {k : ℕ} (hk : 3 ≤ k) (ht : 1 ≤ level (2*k)) :
    (normalProduct (Edge (2*k))).real (highEvent (2*k) k (level (2*k))) ≤
      ((17:ℝ)/16) * ((867:ℝ)/1024)^(k/2) := by
  let n := 2*k
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht' : 0 < level n := lt_of_lt_of_le zero_lt_one ht
  have H := highEvent_bound (n:=n) hk ht'
  rw [level_exponential hn] at H
  have D : (n.descFactorial k : ℝ) ≤ (n:ℝ)^k * ((3:ℝ)/4)^(k/2) := by
    simpa only [n,Nat.cast_mul,Nat.cast_ofNat] using half_desc_bound k
  apply H.trans
  calc
    _ ≤ ((n:ℝ)^k*((3:ℝ)/4)^(k/2)) * ((17:ℝ)/(16*n))^k :=
      mul_le_mul D (div_le_self (by positivity) ht) (by positivity) (by positivity)
    _ = ((17:ℝ)/16)^k * ((3:ℝ)/4)^(k/2) := by
      rw [mul_right_comm,← mul_pow]
      congr 2
      field_simp
    _ ≤ ((17:ℝ)/16)^((k/2)*2+1) * ((3:ℝ)/4)^(k/2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by
      rw [pow_succ,pow_mul']
      rw [mul_right_comm,_root_.mul_comm _ ((17:ℝ)/16),← mul_assoc]
      ring_nf
      rw [← mul_pow]
      norm_num

theorem double_tendsto : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  exact fun b => ⟨b,fun k hk => by omega⟩

theorem high_half_tendsto :
    Tendsto (fun k => (normalProduct (Edge (2*k))).real (highEvent (2*k) k (level (2*k)))) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun k : ℕ => k/2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    exact fun b => ⟨2*b,fun k hk => by omega⟩
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (867:ℝ)/1024 by norm_num) (by norm_num)).comp hdiv
  have H : Tendsto (fun k : ℕ => ((17:ℝ)/16)*((867:ℝ)/1024)^(k/2)) atTop (𝓝 0) := by
    simpa using hpow.const_mul ((17:ℝ)/16)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [eventually_ge_atTop 3,(level_tendsto.comp double_tendsto).eventually_ge_atTop 1]
    with k hk ht
  exact high_half_estimate hk ht

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

theorem energy_translate {ι : Type*} [Fintype ι] (x : ι → ℝ) (u : ℝ) :
    energy (x + fun _ => u) = energy x + 2*u*(∑ i, x i) + (Fintype.card ι:ℝ)*u^2 := by
  unfold energy
  simp only [Pi.add_apply]
  simp_rw [show ∀ z : ℝ, (z+u)^2 = z^2 + (2*u)*z + u^2 by intro z; ring]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  simp

/-- A finite-dimensional normal shift costs at most the exponential tilt determined
by the largest coordinate sum on the untranslated event. -/
theorem normal_translate_lower {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)} (hs : MeasurableSet s)
    {u D : ℝ} (hu : 0 ≤ u) (hD : ∀ x ∈ s, ∑ i, x i ≤ D) :
    exp (-(Fintype.card ι:ℝ)*u^2/2-u*D) * (normalProduct ι).real s ≤
      (normalProduct ι).real ((fun x : ι → ℝ => x + fun _ => u) '' s) := by
  let M := (volume : Measure (ι → ℝ))
  let U : ι → ℝ := fun _ => u
  let T := fun x : ι → ℝ => x+U
  let f := fun x : ι → ℝ => densityAt (Fintype.card ι) (energy x)
  let A := exp (-(Fintype.card ι:ℝ)*u^2/2-u*D)
  have hT : MeasurePreserving T M M := measurePreserving_add_right M U
  have emb : MeasurableEmbedding T := measurableEmbedding_addRight U
  have hm : MeasurableSet (T '' s) := emb.measurableSet_image' hs
  have mass (b : Set (ι → ℝ)) (hb : MeasurableSet b) :
      normalProduct ι b = ∫⁻ x in b, f x ∂M := by rw [normal_density,withDensity_apply _ hb]
  have hA : 0 ≤ A := exp_nonneg _
  have pd (x : ι → ℝ) (hx : x ∈ s) : ENNReal.ofReal A * f x ≤ f (T x) := by
    dsimp only [f,T,U,densityAt]
    rw [← ENNReal.ofReal_mul hA,energy_translate]
    apply ENNReal.ofReal_le_ofReal
    let C := (Real.sqrt (2*Real.pi))⁻¹^(Fintype.card ι)
    change A * (C*exp (-energy x/2)) ≤ C*exp _
    rw [show A*(C*exp (-energy x/2)) = C*(A*exp (-energy x/2)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
    dsimp only [A]
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (hD x hx) hu]
  have h : ENNReal.ofReal A * normalProduct ι s ≤ normalProduct ι (T '' s) := by
    rw [mass s hs,mass _ hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← hT.setLIntegral_comp_emb emb f s]
    exact setLIntegral_mono' hs pd
  have _ : IsProbabilityMeasure (normalProduct ι) := by unfold normalProduct; infer_instance
  change A * ((normalProduct ι) s).toReal ≤ ((normalProduct ι) (T '' s)).toReal
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hA] using
    ENNReal.toReal_mono (measure_ne_top (normalProduct ι) (T '' s)) h

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped NNReal

noncomputable def boxMass : ℝ := (gaussianReal 0 1).real (Icc (-8) 8)

theorem boxMass_lower : (63:ℝ)/64 ≤ boxMass := by
  let μ := gaussianReal 0 1
  have tail : μ.real (Ici 8) ≤ 1/264 := by
    have h := normal_mills (k:=1) (t:=8) (by decide) (by norm_num)
    have hE : 33 ≤ exp 32 := by linarith [Real.add_one_le_exp (32:ℝ)]
    have hpos := exp_pos (32:ℝ)
    norm_num at h
    rw [Real.exp_neg] at h
    change μ.real (Ici 8) ≤ _ at h
    apply h.trans
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<8),inv_le_iff_one_le_mul₀ hpos]
    linarith
  have flip : MeasurePreserving (fun x : ℝ => -x) μ μ :=
    ⟨measurable_neg,by dsimp [μ]; rw [gaussianReal_map_neg,neg_zero]⟩
  have left : μ.real (Iic (-8)) = μ.real (Ici 8) := by
    have eq : Iic (-8:ℝ) = (fun x : ℝ => -x) ⁻¹' Ici 8 := by
      ext x; change x ≤ -8 ↔ 8 ≤ -x; constructor <;> intro q <;> linarith
    rw [eq,measureReal_def,flip.measure_preimage measurableSet_Ici.nullMeasurableSet]
    rfl
  have sub : (Icc (-8:ℝ) 8)ᶜ ⊆ Iic (-8) ∪ Ici 8 := by
    intro x h
    change ¬(-8 ≤ x ∧ x ≤ 8) at h
    change x ≤ -8 ∨ 8 ≤ x
    rcases le_total x (-8) with hx | hx
    · exact Or.inl hx
    · exact Or.inr (le_of_not_ge fun hy => h ⟨hx,hy⟩)
  have h := (measureReal_mono (μ:=μ) sub).trans (measureReal_union_le _ _)
  rw [measureReal_compl measurableSet_Icc,probReal_univ,left] at h
  change 63/64 ≤ μ.real (Icc (-8) 8)
  linarith

def centralBox (r : ℕ) : Set (Fin r → ℝ) := univ.pi fun _ => Icc (-8) 8

theorem centralBox_mass (r : ℕ) : (normalProduct (Fin r)).real (centralBox r) = boxMass^r := by
  unfold centralBox normalProduct boxMass
  simp only [measureReal_def,Measure.pi_pi,prod_const,card_univ,Fintype.card_fin,ENNReal.toReal_pow]

theorem box_sum_bounds {r : ℕ} {x : Fin r → ℝ} (hx : x ∈ centralBox r) :
    -(8*(r:ℝ)) ≤ ∑ i, x i ∧ ∑ i, x i ≤ 8*(r:ℝ) := by
  have h (i : Fin r) := hx i (Set.mem_univ i)
  constructor
  · have q := sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin r => (-8:ℝ)) (g:=x)
      (fun i _ => (h i).1)
    simpa [mul_comm] using q
  · have q := sum_le_sum (s:=Finset.univ) (f:=x) (g:=fun _ : Fin r => (8:ℝ))
      (fun i _ => (h i).2)
    simpa [mul_comm] using q

noncomputable def binIndex (r : ℕ) (t : ℝ) (x : Fin r → ℝ) : ℕ :=
  ⌊t*((∑ i, x i)+8*r)⌋₊
noncomputable def binCount (r : ℕ) (t : ℝ) : ℕ := ⌊t*(16*r)⌋₊+1
noncomputable def binCell (r : ℕ) (t : ℝ) (j : ℕ) : Set (Fin r → ℝ) :=
  centralBox r ∩ (binIndex r t ⁻¹' {j})

theorem binCell_measurable (r : ℕ) (t : ℝ) (j : ℕ) : MeasurableSet (binCell r t j) := by
  apply (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).inter
  apply (measurableSet_singleton j).preimage
  unfold binIndex
  fun_prop

theorem binIndex_lt {r : ℕ} {t : ℝ} (ht : 0 ≤ t) {x : Fin r → ℝ} (hx : x ∈ centralBox r) :
    binIndex r t x < binCount r t := by
  apply Nat.lt_succ_of_le (Nat.floor_le_floor _)
  apply mul_le_mul_of_nonneg_left _ ht
  linarith [(box_sum_bounds hx).2]

theorem heavy_bin (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ j : Fin (binCount r t), boxMass^r/(binCount r t : ℝ) ≤
      (normalProduct (Fin r)).real (binCell r t j) := by
  classical
  let μ := normalProduct (Fin r)
  have _ : IsProbabilityMeasure μ := by dsimp [μ,normalProduct]; infer_instance
  have hj : 0 < binCount r t := Nat.succ_pos _
  have _ : Nonempty (Fin (binCount r t)) := ⟨⟨0,hj⟩⟩
  have sub : centralBox r ⊆ ⋃ j : Fin (binCount r t), binCell r t j := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨binIndex r t x,binIndex_lt ht hx⟩,hx,?_⟩
    rfl
  have h := (measureReal_mono (μ:=μ) sub).trans (measureReal_iUnion_fintype_le _)
  change (normalProduct (Fin r)).real (centralBox r) ≤ _ at h
  rw [centralBox_mass] at h
  by_contra! bad
  have HH := sum_lt_sum_of_nonempty (s:=Finset.univ)
    (f:=fun j : Fin (binCount r t) => μ.real (binCell r t j))
    (g:=fun _ => boxMass^r/(binCount r t : ℝ)) univ_nonempty (fun i _ => bad i)
  have hn : (binCount r t : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at HH
  rw [show (binCount r t : ℝ)*(boxMass^r/(binCount r t : ℝ))=boxMass^r by field_simp] at HH
  exact (not_lt_of_ge h) HH

theorem bin_close {r : ℕ} {t : ℝ} (ht : 0 < t) {j : ℕ} {x y : Fin r → ℝ}
    (hx : x ∈ binCell r t j) (hy : y ∈ binCell r t j) :
    |(∑ i, x i)-(∑ i, y i)| ≤ 1/t := by
  have bx := box_sum_bounds hx.1
  have by' := box_sum_bounds hy.1
  let X := t*((∑ i, x i)+8*r)
  let Y := t*((∑ i, y i)+8*r)
  have hX : 0 ≤ X := mul_nonneg ht.le (by linarith)
  have hY : 0 ≤ Y := mul_nonneg ht.le (by linarith)
  have ex : ⌊X⌋₊ = j := hx.2
  have ey : ⌊Y⌋₊ = j := hy.2
  have xlo := Nat.floor_le hX
  have xhi := Nat.lt_floor_add_one X
  have ylo := Nat.floor_le hY
  have yhi := Nat.lt_floor_add_one Y
  rw [ex] at xlo xhi
  rw [ey] at ylo yhi
  dsimp only [X,Y] at xlo xhi ylo yhi
  apply abs_le.mpr
  constructor
  · rw [← neg_div,div_le_iff₀ ht]
    nlinarith
  · rw [le_div_iff₀ ht]
    nlinarith

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open MeasureTheory ProbabilityTheory Set Finset
open scoped Topology

def splitSample (r : ℕ) (x : Fin (r+r) → ℝ) : (Fin r → ℝ) × (Fin r → ℝ) :=
  (fun i => x (Fin.castAdd r i),fun i => x (Fin.natAdd r i))

theorem splitSample_preserving (r : ℕ) :
    MeasurePreserving (splitSample r) (normalProduct (Fin (r+r)))
      ((normalProduct (Fin r)).prod (normalProduct (Fin r))) := by
  let e : Fin r ⊕ Fin r ≃ Fin (r+r) := finSumFinEquiv
  have h := extract_preserving e.toEmbedding
  have h' := measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => gaussianReal 0 1)
  exact h'.comp h

theorem negSample_preserving (r : ℕ) :
    MeasurePreserving (fun x : Fin r → ℝ => -x) (normalProduct (Fin r)) (normalProduct (Fin r)) := by
  have h : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg,by rw [gaussianReal_map_neg,neg_zero]⟩
  exact measurePreserving_pi _ _ (fun _ : Fin r => h)

noncomputable def centeredSlab (k : ℕ) (D : ℝ) : Set (Fin k → ℝ) :=
  centralBox k ∩ {x | |∑ i, x i| ≤ D}

theorem centeredSlab_measurable (k : ℕ) (D : ℝ) : MeasurableSet (centeredSlab k D) := by
  apply (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).inter
  exact measurableSet_le (by fun_prop) measurable_const

/-- Two independent halves occupying the same heavy sum bin give a thin central slab.
Sign symmetry turns their difference into the coordinate sum of a standard sample. -/
theorem centeredSlab_lower (r : ℕ) {t : ℝ} (ht : 0 < t) :
    (boxMass^r/(binCount r t:ℝ))^2 ≤ (normalProduct (Fin (r+r))).real (centeredSlab (r+r) (1/t)) := by
  let μ := normalProduct (Fin r)
  let ν := normalProduct (Fin (r+r))
  have _ : IsProbabilityMeasure μ := by dsimp [μ,normalProduct]; infer_instance
  have _ : IsProbabilityMeasure ν := by dsimp [ν,normalProduct]; infer_instance
  obtain ⟨j,hj⟩ := heavy_bin r ht.le
  let C := binCell r t j
  let D := (fun x : Fin r → ℝ => -x) ⁻¹' C
  have hC : MeasurableSet C := binCell_measurable _ _ _
  have hD : MeasurableSet D := hC.preimage measurable_neg
  have hneg : μ.real D = μ.real C :=
    congrArg ENNReal.toReal ((negSample_preserving r).measure_preimage hC.nullMeasurableSet)
  have hrectangle : ν.real (splitSample r ⁻¹' (C ×ˢ D)) = (μ.real C)^2 := by
    have heq := (splitSample_preserving r).measure_preimage (hC.prod hD).nullMeasurableSet
    calc
      ν.real (splitSample r ⁻¹' (C ×ˢ D)) = (μ.prod μ).real (C ×ˢ D) := congrArg ENNReal.toReal heq
      _ = _ := by rw [measureReal_prod_prod,hneg,pow_two]
  have sub : splitSample r ⁻¹' (C ×ˢ D) ⊆ centeredSlab (r+r) (1/t) := by
    intro x hx
    have hx₁ : (fun i => x (Fin.castAdd r i)) ∈ binCell r t j := hx.1
    have hx₂ : (fun i => -x (Fin.natAdd r i)) ∈ binCell r t j := hx.2
    refine ⟨?_,?_⟩
    · intro i _
      refine Fin.addCases (fun p => ?_) (fun p => ?_) i
      · exact hx₁.1 p (Set.mem_univ p)
      · have hh := hx₂.1 p (Set.mem_univ p)
        change -8 ≤ -x (Fin.natAdd r p) ∧ -x (Fin.natAdd r p) ≤ 8 at hh
        change -8 ≤ x (Fin.natAdd r p) ∧ x (Fin.natAdd r p) ≤ 8
        constructor <;> linarith
    · have hh := bin_close ht hx₁ hx₂
      change |∑ i, x i| ≤ 1/t
      rw [Fin.sum_univ_add]
      simpa only [sum_neg_distrib,sub_neg_eq_add] using hh
  have hp : 0 ≤ boxMass := measureReal_nonneg
  calc
    _ ≤ (μ.real C)^2 := pow_le_pow_left₀ (by positivity) hj 2
    _ = _ := hrectangle.symm
    _ ≤ _ := measureReal_mono sub

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 MeasureTheory ProbabilityTheory Real Set Finset

noncomputable def goodSample (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  (Set.univ.pi fun _ => Ici (t-8)) ∩ {x | (k:ℝ)*t ≤ ∑ i, x i}

theorem goodSample_measurable (k : ℕ) (t : ℝ) : MeasurableSet (goodSample k t) := by
  apply (MeasurableSet.univ_pi (fun _ => measurableSet_Ici)).inter
  exact measurableSet_le measurable_const (by fun_prop)

noncomputable def cycleSample {n k : ℕ} (c : Fin k ↪ Fin n) (w : Edge n → ℝ) : Fin k → ℝ :=
  fun i => weight w (c i) (c (finRotate k i))

noncomputable def goodCycle {n k : ℕ} (c : Fin k ↪ Fin n) (t : ℝ) : Set (Edge n → ℝ) :=
  cycleSample c ⁻¹' goodSample k t

theorem goodCycle_measurable {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) (t : ℝ) :
    MeasurableSet (goodCycle c t) := (goodSample_measurable _ _).preimage (cycle_sample_law hk c).measurable

theorem goodCycle_mass {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) (t : ℝ) :
    (normalProduct (Edge n)).real (goodCycle c t) = (normalProduct (Fin k)).real (goodSample k t) :=
  congrArg ENNReal.toReal ((cycle_sample_law hk c).measure_preimage (goodSample_measurable _ _).nullMeasurableSet)

theorem tilt_cost {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 1 ≤ t) :
    let u := t + ((k:ℝ)*t)⁻¹
    exp (-4)*exp (-(k:ℝ)*t^2/2) ≤ exp (-(k:ℝ)*u^2/2-u*(1/t)) := by
  let δ := ((k:ℝ)*t)⁻¹
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht' : 0 < t := by linarith
  have hkpos : 0 < (k:ℝ) := by linarith
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hk' ht)
  have H : (k:ℝ)*δ = 1/t := by dsimp [δ]; field_simp
  have Hd : (k:ℝ)*δ ≤ 1 := by rw [H]; exact div_le_one_of_le₀ ht ht'.le
  have H₂ : (k:ℝ)*δ^2 ≤ 1 := by
    rw [pow_two,← mul_assoc]; simpa using mul_le_mul Hd hδ₁ hδ zero_le_one
  have HC : (k:ℝ)*t*δ=1 := by dsimp [δ]; field_simp
  have Hd₂ : (t+δ)*(1/t) ≤ 2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ ht']; linarith
  have hE : (k:ℝ)*(t+δ)^2/2 = (k:ℝ)*t^2/2 + 1 + (k:ℝ)*δ^2/2 := by nlinarith only [HC]
  change exp (-4)*exp (-(k:ℝ)*t^2/2) ≤ exp (-(k:ℝ)*(t+δ)^2/2-(t+δ)*(1/t))
  rw [← exp_add]
  apply exp_le_exp.mpr
  linarith only [hE,H₂,Hd₂]

theorem goodSample_lower {r : ℕ} (hr : 0 < r) {t : ℝ} (ht : 1 ≤ t) :
    exp (-4)*exp (-((r+r:ℕ):ℝ)*t^2/2) * (boxMass^r/(binCount r t:ℝ))^2 ≤
      (normalProduct (Fin (r+r))).real (goodSample (r+r) t) := by
  let k := r+r
  let u := t+((k:ℝ)*t)⁻¹
  let S := centeredSlab k (1/t)
  let T := fun x : Fin k → ℝ => x + fun _ => u
  have hk : 0 < k := by dsimp [k]; omega
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have ht' : 0 < t := by linarith
  have hu : t ≤ u := le_add_of_nonneg_right (by positivity)
  have hkus : (k:ℝ)*u = (k:ℝ)*t+1/t := by dsimp [u]; field_simp
  have sub : T '' S ⊆ goodSample k t := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,?_⟩
    · intro i _
      have hxi := (hx.1 i (Set.mem_univ i)).1
      change -8 ≤ x i at hxi
      change t-8 ≤ x i+u
      linarith
    · have hs := (abs_le.mp (show |∑ i, x i| ≤ 1/t from hx.2)).1
      change (k:ℝ)*t ≤ ∑ i, (x i+u)
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hkus]
      linarith
  have H := normal_translate_lower (centeredSlab_measurable k (1/t)) (ht'.le.trans hu)
    (fun x hx => le_trans (le_abs_self _) hx.2)
  simp only [Fintype.card_fin] at H
  have _ : IsProbabilityMeasure (normalProduct (Fin k)) := by unfold normalProduct; infer_instance
  calc
    _ ≤ exp (-(k:ℝ)*u^2/2-u*(1/t))*(normalProduct (Fin k)).real S :=
      mul_le_mul (tilt_cost hk ht) (centeredSlab_lower r ht') (sq_nonneg _) (exp_nonneg _)
    _ ≤ (normalProduct (Fin k)).real (T '' S) := H
    _ ≤ _ := measureReal_mono sub

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Real Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable def blockSize (n : ℕ) : ℕ := ⌊sqrt (level n)⌋₊
noncomputable def trialLength (n : ℕ) : ℕ := blockSize n + blockSize n

theorem blockSize_tendsto : Tendsto blockSize atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨i,hi⟩ := tendsto_atTop_atTop.mp (Real.tendsto_sqrt_atTop.comp level_tendsto) (b:ℝ)
  exact ⟨i,fun n hn => Nat.le_floor (hi n hn)⟩

theorem blockSize_bounds (n : ℕ) :
    (blockSize n:ℝ)^2 ≤ level n ∧ level n < ((blockSize n:ℝ)+1)^2 := by
  have ht : 0 ≤ level n := sqrt_nonneg _
  have h₁ : (blockSize n:ℝ) ≤ sqrt (level n) := Nat.floor_le (sqrt_nonneg _)
  have h₂ : sqrt (level n) < (blockSize n:ℝ)+1 := Nat.lt_floor_add_one _
  have hS := Real.sq_sqrt ht
  have hr : 0 ≤ (blockSize n:ℝ) := by positivity
  have hq : 0 ≤ sqrt (level n) := sqrt_nonneg _
  constructor
  · exact (sq_le_sq' (by linarith) h₁).trans_eq hS
  · nlinarith [sq_lt_sq' (show -((blockSize n:ℝ)+1) < sqrt (level n) by
      linarith) h₂]

theorem level_sq_le {n : ℕ} (hn : 2 ≤ n) : (level n)^2 ≤ 2*(n:ℝ) := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh : 1 ≤ (16:ℝ)*n/17 := by linarith
  unfold level
  rw [sq_sqrt (mul_nonneg (by norm_num) (log_nonneg hh))]
  linarith [log_le_self (show 0 ≤ (16:ℝ)*n/17 by positivity)]

theorem trialLength_sparse {n : ℕ} (hn : 2 ≤ n) (ht : 16 ≤ level n) :
    2*(trialLength n:ℝ)^2 ≤ n ∧ trialLength n ≤ n := by
  have h := (blockSize_bounds n).1
  have h' := level_sq_le hn
  have hK : (trialLength n:ℝ) = 2*(blockSize n:ℝ) := by simp [trialLength,two_mul]
  have hs : 2*(trialLength n:ℝ)^2 ≤ n := by
    rw [hK]; nlinarith [mul_nonneg (show 0 ≤ level n by linarith) (show 0 ≤ level n-16 by linarith)]
  refine ⟨hs,?_⟩
  by_cases e : trialLength n=0
  · simp [e]
  have hp : (1:ℝ) ≤ (trialLength n:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr e)
  have hp' := mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (trialLength n) (α:=ℝ))
  exact_mod_cast (show (trialLength n:ℝ) ≤ (n:ℝ) by nlinarith)

theorem descFactorial_dense {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (hs : 2*(k:ℝ)^2 ≤ n) :
    (n:ℝ)^k / 2 ≤ (n.descFactorial k:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hfrac : (k:ℝ)/n ≤ 1 := (div_le_one hn').mpr hk'
  have hbern := one_add_mul_le_pow (a:=-((k:ℝ)/n)) (by linarith) k
  have hsum : (1:ℝ)/2 ≤ 1+(k:ℝ)*(-((k:ℝ)/n)) := by
    field_simp; nlinarith
  have hb := hsum.trans hbern
  have hNat := (Nat.pow_le_pow_left (show n-k ≤ n+1-k by omega) k).trans (Nat.pow_sub_le_descFactorial n k)
  calc
    _ = (n:ℝ)^k*(1/2) := by ring
    _ ≤ (n:ℝ)^k*(1+-((k:ℝ)/n))^k := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (((n-k:ℕ):ℝ))^k := by
      rw [← mul_pow,Nat.cast_sub hk]; congr 1; field_simp; ring
    _ ≤ _ := by exact_mod_cast hNat

theorem count_bins_le {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ ((r:ℝ)+1)^2) :
    (binCount r t : ℝ) ≤ 65*(r:ℝ)^3 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hsq : ((r:ℝ)+1)^2 ≤ 4*(r:ℝ)^2 := by nlinarith [sq_nonneg ((r:ℝ)-1)]
  have h3 : 1 ≤ (r:ℝ)^3 := one_le_pow₀ hr'
  have hmul := mul_le_mul_of_nonneg_right (hu.trans hsq) (by positivity : 0 ≤ 16*(r:ℝ))
  unfold binCount
  push_cast
  have hf := Nat.floor_le (show 0 ≤ t*(16*(r:ℝ)) by positivity)
  linarith

noncomputable def meanGood (n k : ℕ) (t : ℝ) : ℝ :=
  (n.descFactorial k:ℝ)*(normalProduct (Fin k)).real (goodSample k t)

theorem meanGood_ge {n : ℕ} (hn : 2 ≤ n) (ht : 16 ≤ level n) (hr : 0 < blockSize n) :
    let r := blockSize n
    let k := trialLength n
    (1/2:ℝ)*exp (-4)*((1071:ℝ)/1024)^r/(65*(r:ℝ)^3)^2 ≤ meanGood n k (level n) := by
  let r := blockSize n
  let k := trialLength n
  let t := level n
  let J := (binCount r t:ℝ)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hJ : 0 < J := by dsimp [J,binCount]; positivity
  have hB : 0 ≤ boxMass := measureReal_nonneg
  have hbase : (1071:ℝ)/1024 ≤ (17/16)*boxMass := by linarith [boxMass_lower]
  have hB₁ : 1 ≤ (17/16)*boxMass := by linarith only [hbase]
  have hpow : ((1071:ℝ)/1024)^r ≤ ((17/16)*boxMass)^k :=
    (pow_le_pow_left₀ (by norm_num) hbase _).trans
      (pow_le_pow_right₀ hB₁ (by dsimp [k,r,trialLength]; omega))
  have hj' : J ≤ 65*(r:ℝ)^3 := count_bins_le hr (by dsimp [t]; linarith) (blockSize_bounds n).2.le
  have hsp := trialLength_sparse hn ht
  have hd := descFactorial_dense (by omega : 0 < n) hsp.2 hsp.1
  have hG := goodSample_lower hr (by dsimp [t]; linarith : 1 ≤ t)
  change exp (-4)*exp (-(k:ℝ)*t^2/2)*(boxMass^r/J)^2 ≤ _ at hG
  have hE : exp (-(k:ℝ)*t^2/2) = ((17:ℝ)/(16*n))^k := level_exponential hn k
  rw [hE] at hG
  change (1/2:ℝ)*exp (-4)*((1071:ℝ)/1024)^r/(65*(r:ℝ)^3)^2 ≤ _
  calc
    _ ≤ (1/2:ℝ)*exp (-4)*((17/16)*boxMass)^k/J^2 := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by positivity)) (sq_pos_of_pos hJ)
      exact pow_le_pow_left₀ hJ.le hj' 2
    _ = ((n:ℝ)^k/2)*(exp (-4)*((17:ℝ)/(16*n))^k*(boxMass^r/J)^2) := by
      have hb : boxMass^k=(boxMass^r)^2 := by dsimp [k,trialLength,r]; rw [pow_add,pow_two]
      have heq : (n:ℝ)^k*((17:ℝ)/(16*n))^k=((17:ℝ)/16)^k := by rw [← mul_pow]; congr 1; field_simp
      rw [mul_pow (17/16:ℝ) boxMass,hb]
      rw [show ((n:ℝ)^k/2)*(exp (-4)*((17:ℝ)/(16*n))^k*(boxMass^r/J)^2) =
        ((1/2:ℝ)*exp (-4))*((n:ℝ)^k*((17:ℝ)/(16*n))^k)*(boxMass^r/J)^2 by ring,heq]
      ring
    _ ≤ meanGood n k t := mul_le_mul hd hG (by positivity) (Nat.cast_nonneg _)

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Finset Set

def edgeSet {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) : Finset (Edge n) :=
  Finset.univ.map (cycleEdge hk c)

noncomputable def sharedVertices {n k : ℕ} (c d : Fin k ↪ Fin n) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => d i ∈ Set.range c)

noncomputable def sharedEdges {n k : ℕ} (hk : 3 ≤ k) (c d : Fin k ↪ Fin n) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => cycleEdge hk d i ∈ edgeSet hk c)

theorem sharedVertex_iff {n k : ℕ} {c d : Fin k ↪ Fin n} {i : Fin k} :
    i ∈ sharedVertices c d ↔ ∃ j, c j = d i := by
  classical
  simp [sharedVertices,Set.mem_range]

theorem sharedEdge_iff {n k : ℕ} {hk : 3 ≤ k} {c d : Fin k ↪ Fin n} {i : Fin k} :
    i ∈ sharedEdges hk c d ↔ ∃ j, cycleEdge hk c j = cycleEdge hk d i := by
  classical
  simp [sharedEdges,edgeSet]

theorem shared_endpoints {n k : ℕ} {hk : 3 ≤ k} {c d : Fin k ↪ Fin n} {i : Fin k}
    (hi : i ∈ sharedEdges hk c d) : i ∈ sharedVertices c d ∧ finRotate k i ∈ sharedVertices c d := by
  obtain ⟨j,hj⟩ := sharedEdge_iff.mp hi
  rcases sortedEdge_eq_cases (consecutive_ne hk c j) (consecutive_ne hk d i) hj with h | h
  · exact ⟨sharedVertex_iff.mpr ⟨j,h.1⟩,sharedVertex_iff.mpr ⟨finRotate k j,h.2⟩⟩
  · exact ⟨sharedVertex_iff.mpr ⟨finRotate k j,h.2⟩,sharedVertex_iff.mpr ⟨j,h.1⟩⟩

theorem shared_edge_count {n k : ℕ} (hk : 3 ≤ k) (c d : Fin k ↪ Fin n) :
    (edgeSet hk c ∪ edgeSet hk d).card + (sharedEdges hk c d).card = 2*k := by
  classical
  have eq : (sharedEdges hk c d).map (cycleEdge hk d) = edgeSet hk c ∩ edgeSet hk d := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
      refine mem_inter.mpr ⟨?_,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
      exact (mem_filter.mp hi).2
    · intro he
      obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_inter.mp he).2
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp he).1⟩,rfl⟩
  have H := card_union_add_card_inter (edgeSet hk c) (edgeSet hk d)
  rw [← eq,card_map] at H
  simpa [edgeSet,two_mul] using H

theorem rotate_closed {k : ℕ} [NeZero k] {s : Finset (Fin k)} (hs : s.Nonempty)
    (H : ∀ i ∈ s, finRotate k i ∈ s) : s=Finset.univ := by
  obtain ⟨a,ha⟩ := hs
  have hit (q : ℕ) : ((finRotate k)^[q]) a ∈ s := by
    induction q with
    | zero => exact ha
    | succ q ih => rw [Function.iterate_succ_apply']; exact H _ ih
  apply Finset.eq_univ_of_forall
  intro j
  have h := hit (j-a).val
  rw [← finCycle_eq_finRotate_iterate (k:=j-a)] at h
  simpa [finCycle_apply,add_comm] using h

theorem shared_arc {n k : ℕ} {hk : 3 ≤ k} {c d : Fin k ↪ Fin n} {t : ℝ} (ht : 8 < t)
    {w : Edge n → ℝ} (hc : w ∈ goodCycle c t) (hd : w ∈ goodCycle d t) {i : Fin k}
    (hi : i ∈ sharedEdges hk c d) : arc c (d i) (d (finRotate k i)) := by
  obtain ⟨j,he⟩ := sharedEdge_iff.mp hi
  rcases sortedEdge_eq_cases (consecutive_ne hk c j) (consecutive_ne hk d i) he with h | h
  · exact ⟨j,h.1,h.2⟩
  · have h1 : t-8 ≤ weight w (c j) (c (finRotate k j)) := hc.1 j (Set.mem_univ j)
    have h2 : t-8 ≤ weight w (d i) (d (finRotate k i)) := hd.1 i (Set.mem_univ i)
    rw [h.1,h.2,weight_swap] at h1
    linarith

theorem arc_inclusion_rotates {n k : ℕ} (hk : 3 ≤ k) {c d : Fin k ↪ Fin n}
    (hA : ∀ i, arc c (d i) (d (finRotate k i))) : ∃ t, d = rotateEmbedding c t := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨t,ht,_⟩ := hA 0
  refine ⟨t,?_⟩
  have follow (q : ℕ) : d ((finRotate k)^[q] 0) = c ((finRotate k)^[q] t) := by
    induction q with
    | zero => exact ht.symm
    | succ q ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      obtain ⟨p,hp,hn⟩ := hA ((finRotate k)^[q] 0)
      rw [← hn,c.injective (hp.trans ih)]
  apply Function.Embedding.ext
  intro i
  have hi := follow i.val
  rw [← finCycle_eq_finRotate_iterate (k:=i)] at hi
  simpa [rotateEmbedding,finCycle_apply,add_comm] using hi

/-- Positive oriented overlap, except for a rotation, uses fewer common edges than vertices. -/
theorem overlap_deficit {n k : ℕ} (hk : 3 ≤ k) {c d : Fin k ↪ Fin n} {t : ℝ} (ht : 8 < t)
    (hit : (sharedEdges hk c d).Nonempty) (nonrot : ¬ ∃ q, d=rotateEmbedding c q)
    {w : Edge n → ℝ} (hc : w ∈ goodCycle c t) (hd : w ∈ goodCycle d t) :
    (sharedEdges hk c d).card < (sharedVertices c d).card := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  have hs : sharedEdges hk c d ⊆ sharedVertices c d := fun _ hi => (shared_endpoints hi).1
  by_contra! hc'
  have eq := eq_of_subset_of_card_le hs hc'
  have hu := rotate_closed (s:=sharedVertices c d) (hit.mono hs)
    (fun i hi => (shared_endpoints (hk:=hk) (eq.symm ▸ hi)).2)
  apply nonrot
  apply arc_inclusion_rotates hk
  intro i
  apply shared_arc ht hc hd (hk:=hk)
  rw [eq,hu]
  exact mem_univ _

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Real Filter MeasureTheory
open scoped Topology

theorem meanGood_positive {n : ℕ} (hn : 2 ≤ n) (ht : 16 ≤ level n) (hr : 0 < blockSize n) :
    0 < meanGood n (trialLength n) (level n) := by
  have h := meanGood_ge hn ht hr
  exact lt_of_lt_of_le (by positivity) h

theorem length_mean_bound {n : ℕ} (hn : 2 ≤ n) (ht : 16 ≤ level n) (hr : 0 < blockSize n) :
    (trialLength n:ℝ)/meanGood n (trialLength n) (level n) ≤
      (2*65^2/((1/2:ℝ)*exp (-4))) * ((blockSize n:ℝ)^7 / ((1071:ℝ)/1024)^(blockSize n)) := by
  let r := blockSize n
  let A := (1/2:ℝ)*exp (-4)
  let b := (1071:ℝ)/1024
  let M := meanGood n (trialLength n) (level n)
  have hA : 0 < A := by dsimp [A]; positivity
  have hb : 0 < b := by dsimp [b]; norm_num
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hM : 0 < M := meanGood_positive hn ht hr
  have lower : A*b^r/(65*(r:ℝ)^3)^2 ≤ M := meanGood_ge hn ht hr
  change (trialLength n:ℝ)/M ≤ (2*65^2/A)*((r:ℝ)^7/b^r)
  apply (div_le_iff₀ hM).mpr
  calc
    _ = (2*65^2/A)*((r:ℝ)^7/b^r)*(A*b^r/(65*(r:ℝ)^3)^2) := by
      change ((r+r:ℕ):ℝ) = _
      push_cast; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

theorem length_mean_tendsto :
    Tendsto (fun n => (trialLength n:ℝ)/meanGood n (trialLength n) (level n)) atTop (𝓝 0) := by
  have H := (tendsto_pow_const_div_const_pow_of_one_lt 7 (by norm_num : (1:ℝ)<1071/1024)).comp blockSize_tendsto
  have hlim : Tendsto (fun n => (2*65^2/((1/2:ℝ)*exp (-4))) *
      ((blockSize n:ℝ)^7/((1071:ℝ)/1024)^(blockSize n))) atTop (𝓝 0) := by
    simpa using H.const_mul (2*65^2/((1/2:ℝ)*exp (-4)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  · filter_upwards [eventually_ge_atTop 2,level_tendsto.eventually_ge_atTop 16,
        blockSize_tendsto.eventually_gt_atTop 0] with n hn ht hr
    exact length_mean_bound hn ht hr

noncomputable def rawError (n k : ℕ) (t : ℝ) : ℝ :=
  (2:ℝ)^k*(k:ℝ)^k*(3*exp (8*t))^(2*k+1)/(n:ℝ)

theorem rawError_bound {n : ℕ} (hn : 2 ≤ n) (ht : 16 ≤ level n) (hr : 200 ≤ blockSize n) :
    rawError n (trialLength n) (level n) ≤ 1/exp (level n) := by
  let t := level n
  let k := trialLength n
  let r := blockSize n
  have ht' : 0 ≤ t := by dsimp [t]; linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr' : 200 ≤ (r:ℝ) := by exact_mod_cast hr
  have hkt : (k:ℝ)=2*(r:ℝ) := by dsimp [k,trialLength,r]; push_cast; ring
  have hsq : (r:ℝ)^2 ≤ t := (blockSize_bounds n).1
  have hlarge : 20*(k:ℝ)+10 ≤ t/2 := by
    rw [hkt]; nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)-200 by linarith) (Nat.cast_nonneg r (α:=ℝ))]
  have h3 : 3 ≤ exp t := by linarith [Real.add_one_le_exp t,show 16 ≤ t from ht]
  have hkE : (k:ℝ) ≤ exp t := by linarith [Real.add_one_le_exp t]
  have ha : 3*exp (8*t) ≤ exp (9*t) := by
    rw [show (9:ℝ)*t=t+8*t by ring,exp_add]; gcongr
  have prod : (2:ℝ)^k*(k:ℝ)^k*(3*exp (8*t))^(2*k+1)*exp t ≤
      (exp t)^k*(exp t)^k*(exp (9*t))^(2*k+1)*exp t := by gcongr <;> linarith
  have hlin : (k:ℝ)*t+(k:ℝ)*t+((2*k+1:ℕ):ℝ)*(9*t)+t ≤ t^2/2 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hlarge ht']
  have hex : exp (t^2/2) ≤ (n:ℝ) := by
    have hh : 1 ≤ (16:ℝ)*n/17 := by
      have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
      linarith
    change exp ((sqrt (2*log ((16:ℝ)*n/17)))^2/2) ≤ (n:ℝ)
    rw [sq_sqrt (mul_nonneg (by norm_num) (log_nonneg hh)),
      show 2*log ((16:ℝ)*n/17)/2 = log ((16:ℝ)*n/17) by ring,exp_log (by positivity)]
    linarith
  change _ / (n:ℝ) ≤ 1/exp t
  apply (div_le_div_iff₀ hn' (exp_pos _)).mpr
  rw [one_mul]
  apply prod.trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add]
  exact (exp_le_exp.mpr hlin).trans hex

theorem rawError_tendsto : Tendsto (fun n => rawError n (trialLength n) (level n)) atTop (𝓝 0) := by
  have H : Tendsto (fun n => 1/exp (level n)) atTop (𝓝 0) := by
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp level_tendsto)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall fun n => by unfold rawError; positivity
  · filter_upwards [eventually_ge_atTop 2,level_tendsto.eventually_ge_atTop 16,
      blockSize_tendsto.eventually_ge_atTop 200] with n hn h ht
    exact rawError_bound hn h ht

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Set Finset Real MeasureTheory ProbabilityTheory

def atCycleEdge {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) (i : Fin k) : edgeSet hk c :=
  ⟨cycleEdge hk c i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

noncomputable def localSample {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n)
    (x : edgeSet hk c → ℝ) (i : Fin k) : ℝ :=
  if c i < c (finRotate k i) then x (atCycleEdge hk c i) else -x (atCycleEdge hk c i)

theorem localSample_measurable {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) :
    Measurable (localSample hk c) := by
  apply measurable_pi_lambda
  intro i
  unfold localSample
  split_ifs <;> fun_prop

theorem cycleSample_eq_local {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) :
    cycleSample c = localSample hk c ∘ (fun w : Edge n → ℝ => fun e : edgeSet hk c => w e.val) := by
  funext w i
  rcases lt_or_gt_of_ne (consecutive_ne hk c i) with h | h
  · simp only [Function.comp_apply,cycleSample,localSample,atCycleEdge,cycleEdge,
      Function.Embedding.coeFn_mk,sortedEdge,weight,dif_pos h,if_pos h]
  · simp only [Function.comp_apply,cycleSample,localSample,atCycleEdge,cycleEdge,
      Function.Embedding.coeFn_mk,sortedEdge,weight,dif_neg (not_lt_of_ge h.le),if_neg (not_lt_of_ge h.le),dif_pos h]

theorem independent_good {n k : ℕ} (hk : 3 ≤ k) {c d : Fin k ↪ Fin n}
    (dis : Disjoint (edgeSet hk c) (edgeSet hk d)) (t : ℝ) :
    (normalProduct (Edge n)).real (goodCycle c t ∩ goodCycle d t) =
      ((normalProduct (Fin k)).real (goodSample k t))^2 := by
  let X (e : Edge n) (w : Edge n → ℝ) := w e
  have hI : iIndepFun X (normalProduct (Edge n)) :=
    iIndepFun_pi (X:=fun _ : Edge n => (id : ℝ → ℝ)) (μ:=fun _ => gaussianReal 0 1) (fun _ => aemeasurable_id)
  have h := hI.indepFun_finset _ _ dis (fun i => measurable_pi_apply i)
  have h' : IndepFun (cycleSample c) (cycleSample d) (normalProduct (Edge n)) := by
    rw [cycleSample_eq_local hk c,cycleSample_eq_local hk d]
    exact h.comp (localSample_measurable hk c) (localSample_measurable hk d)
  have q := h'.measure_inter_preimage_eq_mul _ _ (goodSample_measurable k t) (goodSample_measurable k t)
  calc
    _ = (normalProduct (Edge n)).real (goodCycle c t)*(normalProduct (Edge n)).real (goodCycle d t) := by
      simpa only [goodCycle,measureReal_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal q
    _ = _ := by rw [goodCycle_mass hk c,goodCycle_mass hk d,pow_two]

noncomputable def absTail (a : ℝ) : ℝ := (gaussianReal 0 1).real {x : ℝ | a ≤ |x|}

theorem absTail_bound {n : ℕ} (hn : 2 ≤ n) (ht : 9 ≤ level n) :
    absTail (level n-8) ≤ 3*exp (8*level n)/(n:ℝ) := by
  let t := level n
  let a := t-8
  let μ := gaussianReal 0 1
  have ha : 1 ≤ a := by dsimp [a,t]; linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have flip : MeasurePreserving (fun x : ℝ => -x) μ μ :=
    ⟨measurable_neg,by dsimp [μ]; rw [gaussianReal_map_neg,neg_zero]⟩
  have left : μ.real (Iic (-a)) = μ.real (Ici a) := by
    have eq : Iic (-a) = (fun x : ℝ => -x) ⁻¹' Ici a := by
      ext x; change x ≤ -a ↔ a ≤ -x; constructor <;> intro q <;> linarith
    rw [eq,measureReal_def,flip.measure_preimage measurableSet_Ici.nullMeasurableSet]; rfl
  have sub : {x : ℝ | a ≤ |x|} ⊆ Iic (-a) ∪ Ici a := by
    intro x h
    change x ≤ -a ∨ a ≤ x
    change a ≤ |x| at h
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx] at h; exact Or.inl (by linarith)
    · exact Or.inr (by simpa [abs_of_nonneg hx] using h)
  have one := normal_mills (k:=1) (t:=a) (by decide) (by linarith)
  simp only [Nat.cast_one,one_mul,neg_one_mul] at one
  have pos : μ.real (Ici a) ≤ exp (-a^2/2) := one.trans (div_le_self (exp_nonneg _) ha)
  have exponent : -a^2/2 ≤ -t^2/2+8*t := by dsimp [a]; nlinarith
  have hE : exp (-t^2/2)=(17:ℝ)/(16*n) := by
    simpa only [Nat.cast_one,neg_one_mul,pow_one] using level_exponential hn 1
  calc
    absTail (level n-8) ≤ μ.real (Iic (-a))+μ.real (Ici a) :=
      (measureReal_mono (μ:=μ) sub).trans (measureReal_union_le _ _)
    _ ≤ 2*exp (-a^2/2) := by rw [left]; linarith
    _ ≤ 2*exp (-t^2/2+8*t) := by gcongr
    _ ≤ _ := by
      rw [exp_add,hE]
      change 2*(17/(16*(n:ℝ))*exp (8*t)) ≤ 3*exp (8*t)/(n:ℝ)
      field_simp
      linarith [exp_pos (8*t)]

theorem abs_edge_sample {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) (w : Edge n → ℝ) (i : Fin k) :
    |cycleSample c w i| = |w (cycleEdge hk c i)| := by
  rw [cycleSample_eq_local hk c]
  dsimp only [Function.comp_apply,localSample,atCycleEdge]
  split_ifs <;> simp

theorem raw_union_mass {n : ℕ} (s : Finset (Edge n)) (a : ℝ) :
    (normalProduct (Edge n)).real {w | ∀ e ∈ s, a ≤ |w e|} = (absTail a)^s.card := by
  let f : s ↪ Edge n := ⟨Subtype.val,Subtype.val_injective⟩
  let C := (Set.univ.pi fun _ : s => {x : ℝ | a ≤ |x|})
  have hC : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_le measurable_const measurable_id.abs
  have eq : {w : Edge n → ℝ | ∀ e ∈ s, a ≤ |w e|} = (fun w => fun i : s => w (f i)) ⁻¹' C := by
    ext w
    constructor
    · intro h i _; exact h i i.property
    · intro h i hi; exact h ⟨i,hi⟩ (Set.mem_univ _)
  rw [eq,measureReal_def,(extract_preserving f).measure_preimage hC.nullMeasurableSet]
  unfold normalProduct C absTail
  simp only [Measure.pi_pi,prod_const,card_univ,Fintype.card_coe,ENNReal.toReal_pow,measureReal_def]

theorem share_mass_upper {n k : ℕ} (hk : 3 ≤ k) (c d : Fin k ↪ Fin n) (t : ℝ) :
    (normalProduct (Edge n)).real (goodCycle c t ∩ goodCycle d t) ≤
      (absTail (t-8))^(edgeSet hk c ∪ edgeSet hk d).card := by
  have _ : IsProbabilityMeasure (normalProduct (Edge n)) := by unfold normalProduct; infer_instance
  rw [← raw_union_mass]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  have each (b : Fin k ↪ Fin n) (hg : w ∈ goodCycle b t) (e : Edge n) (he : e ∈ edgeSet hk b) :
      t-8 ≤ |w e| := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    rw [← abs_edge_sample hk b w i]
    exact (show t-8 ≤ cycleSample b w i from hg.1 i (Set.mem_univ i)).trans (le_abs_self _)
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · exact each c hw.1 e h
  · exact each d hw.2 e h

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Finset

/-- Record the first-cycle index at shared positions and the original vertex everywhere
else. This injects every fiber of the shared-position map into an explicit product. -/
theorem shared_pattern_count {n k : ℕ} (c : Fin k ↪ Fin n) (P : Finset (Fin k)) :
    (Finset.univ.filter (fun d : Fin k ↪ Fin n => sharedVertices c d = P)).card ≤
      k^P.card * n^(k-P.card) := by
  classical
  let F := Finset.univ.filter (fun d : Fin k ↪ Fin n => sharedVertices c d = P)
  have hit (d : F) (i : P) : ∃ j, c j=d.val i.val := by
    apply sharedVertex_iff.mp
    rw [(mem_filter.mp d.property).2]
    exact i.property
  let encode (d : F) : (P → Fin k) × ((Pᶜ : Finset (Fin k)) → Fin n) :=
    (fun i => (hit d i).choose,fun i => d.val i.val)
  have inj : Function.Injective encode := by
    intro d e h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    by_cases hi : i ∈ P
    · let j : P := ⟨i,hi⟩
      have heq := congrFun (congrArg Prod.fst h) j
      exact (hit d j).choose_spec.symm.trans ((congrArg c heq).trans (hit e j).choose_spec)
    · exact congrFun (congrArg Prod.snd h) ⟨i,Finset.mem_compl.mpr hi⟩
  have H := Fintype.card_le_of_injective encode inj
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Finset.card_compl,F] using H

theorem overlap_weight_one {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) {A : ℝ} (hA : 1 ≤ A)
    (c : Fin k ↪ Fin n) :
    (∑ d : Fin k ↪ Fin n, (A/(n:ℝ))^(2*k-(sharedVertices c d).card+1)) ≤
      (2:ℝ)^k*(k:ℝ)^k*A^(2*k+1)/(n:ℝ)^(k+1) := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hA' : 0 ≤ A := by linarith
  let weight (P : Finset (Fin k)) := (A/(n:ℝ))^(2*k-P.card+1)
  let bound := (k:ℝ)^k*A^(2*k+1)/(n:ℝ)^(k+1)
  have each (P : Finset (Fin k)) : ∑ d ∈ Finset.univ.filter
      (fun d : Fin k ↪ Fin n => sharedVertices c d=P), weight P ≤ bound := by
    let v := P.card
    have hv : v ≤ k := by simpa only [Fintype.card_fin] using P.card_le_univ
    let e := 2*k-v+1
    have he : e=(k-v)+(k+1) := by dsimp [e]; omega
    have hnPow : (n:ℝ)^e = (n:ℝ)^(k-v)*(n:ℝ)^(k+1) := by rw [← pow_add,← he]
    have cancel : (n:ℝ)^(k-v)*(A/(n:ℝ))^e = A^e/(n:ℝ)^(k+1) := by
      rw [div_pow,hnPow]; field_simp
    rw [sum_const,nsmul_eq_mul]
    change _ * (A/(n:ℝ))^e ≤ _
    calc
      _ ≤ ((k:ℝ)^v*(n:ℝ)^(k-v))*(A/(n:ℝ))^e := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast shared_pattern_count c P
      _ = (k:ℝ)^v*A^e/(n:ℝ)^(k+1) := by rw [mul_assoc,cancel,← mul_div_assoc]
      _ ≤ bound := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (pow_le_pow_right₀ hk' hv)
          (pow_le_pow_right₀ hA (by dsimp [e]; omega)) (by positivity) (by positivity)
  change (∑ d : Fin k ↪ Fin n, weight (sharedVertices c d)) ≤ _
  rw [← sum_fiberwise' Finset.univ (sharedVertices c) weight]
  calc
    _ ≤ ∑ _ : Finset (Fin k), bound := sum_le_sum fun P _ => each P
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,
                  nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]; dsimp [bound]; ring

theorem overlap_weight_all {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) {A : ℝ} (hA : 1 ≤ A) :
    (∑ c : Fin k ↪ Fin n, ∑ d : Fin k ↪ Fin n, (A/(n:ℝ))^(2*k-(sharedVertices c d).card+1)) ≤
      (2:ℝ)^k*(k:ℝ)^k*A^(2*k+1)/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hA' : 0 ≤ A := by linarith
  let B := (2:ℝ)^k*(k:ℝ)^k*A^(2*k+1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ _ : Fin k ↪ Fin n, B/(n:ℝ)^(k+1) := sum_le_sum fun c _ => overlap_weight_one hn hk hA c
    _ = (n.descFactorial k:ℝ)*(B/(n:ℝ)^(k+1)) := by
      simp [Fintype.card_embedding_eq,nsmul_eq_mul]
    _ ≤ (n:ℝ)^k*(B/(n:ℝ)^(k+1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.descFactorial_le_pow n k
    _ = _ := by change _ = B/(n:ℝ); rw [pow_succ]; field_simp

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Finset Set Real MeasureTheory ProbabilityTheory

noncomputable def rotations {n k : ℕ} (c : Fin k ↪ Fin n) : Finset (Fin k ↪ Fin n) := by
  classical
  exact Finset.univ.image (rotateEmbedding c)

theorem rotate_count {n k : ℕ} (c : Fin k ↪ Fin n) : (rotations c).card ≤ k := by
  classical
  exact card_image_le.trans_eq (by simp)

theorem edge_disjoint_of_no_shared {n k : ℕ} {hk : 3 ≤ k} {c d : Fin k ↪ Fin n}
    (h : ¬(sharedEdges hk c d).Nonempty) : Disjoint (edgeSet hk c) (edgeSet hk d) := by
  apply Finset.disjoint_left.mpr
  intro e he hd
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp he
  exact h ⟨i,sharedEdge_iff.mpr ⟨j,hj⟩⟩

theorem pair_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (ht : 9 ≤ level n) (c d : Fin k ↪ Fin n) :
    let t := level n
    let p := (normalProduct (Fin k)).real (goodSample k t)
    (normalProduct (Edge n)).real (goodCycle c t ∩ goodCycle d t) ≤
      p^2 + (if d ∈ rotations c then p else 0) + (3*exp (8*t)/(n:ℝ))^(2*k-(sharedVertices c d).card+1) := by
  classical
  let t := level n
  let p := (normalProduct (Fin k)).real (goodSample k t)
  let μ := normalProduct (Edge n)
  let D := (3*exp (8*t)/(n:ℝ))^(2*k-(sharedVertices c d).card+1)
  have _ : IsProbabilityMeasure μ := by dsimp [μ,normalProduct]; infer_instance
  change μ.real (goodCycle c t ∩ goodCycle d t) ≤ p^2+(if d ∈ rotations c then p else 0)+D
  have hp : 0 ≤ p := measureReal_nonneg
  have hD : 0 ≤ D := by dsimp [D]; positivity
  by_cases rot : d ∈ rotations c
  · rw [if_pos rot]
    have hle := measureReal_mono (μ:=μ) (Set.inter_subset_left (s:=goodCycle c t) (t:=goodCycle d t))
    have hm : μ.real (goodCycle c t)=p := goodCycle_mass hk c t
    linarith [sq_nonneg p]
  rw [if_neg rot,add_zero]
  by_cases share : (sharedEdges hk c d).Nonempty
  · rcases Set.eq_empty_or_nonempty (goodCycle c t ∩ goodCycle d t) with he | he
    · rw [he,measureReal_empty]; linarith [sq_nonneg p]
    obtain ⟨w,hw⟩ := he
    have nonrot : ¬∃ q, d=rotateEmbedding c q := by
      rintro ⟨q,rfl⟩
      exact rot (Finset.mem_image.mpr ⟨q,mem_univ _,rfl⟩)
    have hdiff := overlap_deficit hk (by dsimp [t]; linarith) share nonrot hw.1 hw.2
    have hcard := shared_edge_count hk c d
    have hv : (sharedVertices c d).card ≤ k := by simpa using (sharedVertices c d).card_le_univ
    have ht0 : 0 ≤ absTail (t-8) := measureReal_nonneg
    have ht1 : absTail (t-8) ≤ 1 := by
      rw [← probReal_univ (μ:=gaussianReal 0 1)]
      exact measureReal_mono (Set.subset_univ _)
    have hb := absTail_bound hn ht
    have H : μ.real (goodCycle c t ∩ goodCycle d t) ≤ D := by
      apply (share_mass_upper hk c d t).trans
      exact (pow_le_pow_of_le_one ht0 ht1 (show 2*k-(sharedVertices c d).card+1 ≤
        (edgeSet hk c ∪ edgeSet hk d).card by omega)).trans (pow_le_pow_left₀ ht0 hb _)
    linarith [sq_nonneg p]
  · have he : μ.real (goodCycle c t ∩ goodCycle d t)=p^2 := independent_good hk (edge_disjoint_of_no_shared share) t
    linarith

theorem second_pair_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (ht : 9 ≤ level n) :
    let t := level n
    let M := meanGood n k t
    (∑ c : Fin k ↪ Fin n, ∑ d : Fin k ↪ Fin n,
      (normalProduct (Edge n)).real (goodCycle c t ∩ goodCycle d t)) ≤ M^2+(k:ℝ)*M+rawError n k t := by
  classical
  let t := level n
  let p := (normalProduct (Fin k)).real (goodSample k t)
  let M := meanGood n k t
  let A := 3*exp (8*t)
  let f (c d : Fin k ↪ Fin n) := (A/(n:ℝ))^(2*k-(sharedVertices c d).card+1)
  let μ := normalProduct (Edge n)
  have hp : 0 ≤ p := measureReal_nonneg
  have hA : 1 ≤ A := by
    have h := Real.add_one_le_exp (8*t)
    dsimp [A,t] at *
    linarith
  have hemb : Fintype.card (Fin k ↪ Fin n)=n.descFactorial k := by simp [Fintype.card_embedding_eq]
  have hconst : (∑ _ : Fin k ↪ Fin n, ∑ _ : Fin k ↪ Fin n, p^2) = M^2 := by
    simp only [sum_const,card_univ,hemb,nsmul_eq_mul]
    change _ = ((n.descFactorial k:ℝ)*p)^2
    ring
  have hrot (c : Fin k ↪ Fin n) : (∑ d, if d ∈ rotations c then p else 0) ≤ (k:ℝ)*p := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast rotate_count c) hp
  have hrt : (∑ c : Fin k ↪ Fin n, ∑ d, if d ∈ rotations c then p else 0) ≤ (k:ℝ)*M := by
    calc
      _ ≤ ∑ _ : Fin k ↪ Fin n, (k:ℝ)*p := sum_le_sum fun c _ => hrot c
      _ = _ := by simp only [sum_const,card_univ,hemb,nsmul_eq_mul]; change _ = (k:ℝ)*((n.descFactorial k:ℝ)*p); ring
  have herr : (∑ c, ∑ d, f c d) ≤ rawError n k t := overlap_weight_all (by omega) (by omega) hA
  calc
    _ ≤ ∑ c : Fin k ↪ Fin n, ∑ d, (p^2+(if d ∈ rotations c then p else 0)+f c d) :=
      sum_le_sum fun c _ => sum_le_sum fun d _ => pair_bound hn hk ht c d
    _ ≤ _ := by simp only [sum_add_distrib,hconst]; exact add_le_add (add_le_add le_rfl hrt) herr

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open MeasureTheory Finset Set

noncomputable def ones {Ω : Type*} (S : Set Ω) : Ω → ℝ := S.indicator (fun _ => 1)

noncomputable def hitCount {Ω I : Type*} [Fintype I] (G : I → Set Ω) (w : Ω) : ℝ :=
  ∑ i, ones (G i) w

theorem hit_sq {Ω I : Type*} [Fintype I] (G : I → Set Ω) (w : Ω) :
    hitCount G w ^ 2 = ∑ i, ∑ j, ones (G i ∩ G j) w := by
  classical
  rw [hitCount,pow_two,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hi : w ∈ G i <;> by_cases hj : w ∈ G j <;> simp [ones,Set.indicator,hi,hj]

theorem integrate_ones {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {S : Set Ω}
    (h : MeasurableSet S) : (∫ w, ones S w ∂μ) = μ.real S := by
  rw [ones,integral_indicator_const (1:ℝ) h,smul_eq_mul,mul_one]

theorem first_hit_moment {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : I → Set Ω) (hm : ∀ i, MeasurableSet (G i)) :
    (∫ w, hitCount G w ∂μ) = ∑ i, μ.real (G i) := by
  unfold hitCount
  have hi (i : I) : Integrable (ones (G i)) μ := (integrable_const (1:ℝ)).indicator (hm i)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply sum_congr rfl
  exact fun i _ => integrate_ones μ (hm i)

theorem second_hit_moment {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : I → Set Ω) (hm : ∀ i, MeasurableSet (G i)) :
    (∫ w, (hitCount G w)^2 ∂μ) = ∑ i, ∑ j, μ.real (G i ∩ G j) := by
  have h (i j : I) : Integrable (ones (G i ∩ G j)) μ :=
    (integrable_const (1:ℝ)).indicator ((hm i).inter (hm j))
  simp_rw [hit_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => h i j]
  exact sum_congr rfl fun j _ => integrate_ones μ ((hm i).inter (hm j))

/-- Centering the number of hits controls any measurable set on which every event fails. -/
theorem missing_mass_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : I → Set Ω) (hm : ∀ i, MeasurableSet (G i))
    {S : Set Ω} (hS : MeasurableSet S) (miss : ∀ w ∈ S, ∀ i, w ∉ G i) {M : ℝ}
    (hM : ∑ i, μ.real (G i) = M) :
    M^2*μ.real S ≤ (∑ i, ∑ j, μ.real (G i ∩ G j))-M^2 := by
  classical
  let X := hitCount G
  have hX : Integrable X μ := integrable_finsetSum _ fun i _ => (integrable_const (1:ℝ)).indicator (hm i)
  have hXX : Integrable (fun w => (X w)^2) μ := by
    simp only [X,hit_sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_const (1:ℝ)).indicator ((hm i).inter (hm j))
  have hL : Integrable (fun w => 2*M*X w) μ := hX.const_mul _
  have hP : Integrable (fun w => (X w)^2-2*M*X w) μ := hXX.sub hL
  have hn : ∀ w ∈ S, X w=0 := by
    intro w hw
    apply sum_eq_zero
    exact fun i _ => Set.indicator_of_notMem (miss w hw i) _
  calc
    M^2*μ.real S = ∫ w, M^2*ones S w ∂μ := by rw [integral_const_mul,integrate_ones μ hS]
    _ ≤ ∫ w, (X w)^2 - 2*M*X w + M^2 ∂μ := by
      apply integral_mono (((integrable_const (1:ℝ)).indicator hS).const_mul _)
        (hP.add (integrable_const (M^2)))
      intro w
      change M^2*ones S w ≤ (X w)^2-2*M*X w+M^2
      by_cases hs : w ∈ S
      · simp [ones,Set.indicator_of_mem hs,hn w hs]
      · simp only [ones,Set.indicator_of_notMem hs,mul_zero]
        nlinarith only [sq_nonneg (X w-M)]
    _ = _ := by
      rw [integral_add hP (integrable_const (M^2)),integral_sub hXX hL,
        integral_const_mul,integral_const,probReal_univ,smul_eq_mul,one_mul]
      change (∫ w, (hitCount G w)^2 ∂μ) - 2*M*(∫ w, hitCount G w ∂μ) + M^2 = _
      rw [first_hit_moment μ G hm,hM,second_hit_moment μ G hm]
      ring

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Filter MeasureTheory ProbabilityTheory Finset Set
open scoped Topology

noncomputable def allBelow (n : ℕ) (t : ℝ) : Set (Edge n → ℝ) :=
  {w | ∀ j, 3 ≤ j → j ≤ n → ∀ d : Fin j ↪ Fin n, cycleSum w d < (j:ℝ)*t}

theorem allBelow_measurable (n : ℕ) (t : ℝ) : MeasurableSet (allBelow n t) := by
  classical
  have eq : allBelow n t = ⋂ j : ℕ, if 3 ≤ j ∧ j ≤ n then (highEvent n j t)ᶜ else Set.univ := by
    ext w
    rw [Set.mem_iInter]
    constructor
    · intro h j
      by_cases hj : 3 ≤ j ∧ j ≤ n
      · rw [if_pos hj]
        intro hh
        obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hh
        exact (not_le_of_gt (h j hj.1 hj.2 c)) hc
      · rw [if_neg hj]; exact Set.mem_univ _
    · intro h j hj hn d
      have hh := h j
      rw [if_pos ⟨hj,hn⟩] at hh
      apply lt_of_not_ge
      intro hd
      apply hh
      exact Set.mem_iUnion.mpr ⟨d,hd⟩
  rw [eq]
  apply MeasurableSet.iInter
  intro j
  split_ifs
  · exact (highEvent_measurable _ _ _).compl
  · exact MeasurableSet.univ

theorem missing_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) (ht : 9 ≤ level n) :
    let t := level n
    let M := meanGood n k t
    M^2*(normalProduct (Edge n)).real (allBelow n t) ≤ (k:ℝ)*M+rawError n k t := by
  let t := level n
  let M := meanGood n k t
  let μ := normalProduct (Edge n)
  let G (c : Fin k ↪ Fin n) := goodCycle c t
  have _ : IsProbabilityMeasure μ := by dsimp [μ,normalProduct]; infer_instance
  have hM : ∑ c, μ.real (G c) = M := by
    change (∑ c : Fin k ↪ Fin n, (normalProduct (Edge n)).real (goodCycle c t)) = _
    simp only [goodCycle_mass hk,sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,nsmul_eq_mul]
    rfl
  have dis (w : Edge n → ℝ) (hw : w ∈ allBelow n t) (c : Fin k ↪ Fin n) : w ∉ G c := by
    intro hc
    have hh : (k:ℝ)*t ≤ cycleSum w c := hc.2
    exact (not_le_of_gt (hw k hk hkn c)) hh
  have H := missing_mass_bound μ G (fun c => goodCycle_measurable hk c t) (allBelow_measurable n t) dis hM
  have He := second_pair_bound hn hk ht
  change (∑ c, ∑ d, μ.real (G c ∩ G d)) ≤ M^2 + (k:ℝ)*M + rawError n k t at He
  change M^2*μ.real (allBelow n t) ≤ (k:ℝ)*M+rawError n k t
  linarith

/-- Some simple directed cycle reaches the comparison threshold with probability tending to one. -/
theorem allBelow_tendsto : Tendsto (fun n => (normalProduct (Edge n)).real (allBelow n (level n)))
    atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => (trialLength n:ℝ)/meanGood n (trialLength n) (level n) +
        rawError n (trialLength n) (level n)) atTop (𝓝 0) := by
    simpa only [add_zero] using length_mean_tendsto.add rawError_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [eventually_ge_atTop 2,level_tendsto.eventually_ge_atTop 16,
    blockSize_tendsto.eventually_ge_atTop 2,
    length_mean_tendsto.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn ht hr hratio
  let k := trialLength n
  let t := level n
  let M := meanGood n k t
  let e := rawError n k t
  let p := (normalProduct (Edge n)).real (allBelow n t)
  have hk : 3 ≤ k := by dsimp [k,trialLength]; omega
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < M := meanGood_positive hn ht (by omega)
  change (k:ℝ)/M < 1 at hratio
  have hm : 1 ≤ M := by have q := (div_lt_iff₀ hpos).mp hratio; linarith
  have herr : 0 ≤ e := by dsimp [e,rawError]; positivity
  have H : M^2*p ≤ (k:ℝ)*M+e :=
    missing_bound hn hk (trialLength_sparse hn ht).2 (by linarith)
  change p ≤ (k:ℝ)/M+e
  calc
    _ ≤ ((k:ℝ)*M+e)/M^2 := (le_div_iff₀ (sq_pos_of_pos hpos)).mpr (by linarith)
    _ = (k:ℝ)/M+e/M^2 := by field_simp
    _ ≤ _ := add_le_add le_rfl (div_le_self herr (one_le_pow₀ hm))

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

theorem winning_bound (n k : ℕ) (t : ℝ) :
    probability n k ≤
    (Measure.pi (fun _ : Edge n => gaussianReal 0 1)).real
      {w | ∀ j, 3 ≤ j → j ≤ n → ∀ d : Fin j ↪ Fin n, cycleSum w d < (j:ℝ)*t} +
    (Measure.pi (fun _ : Edge n => gaussianReal 0 1)).real
      (⋃ c : Fin k ↪ Fin n, {w | (k:ℝ)*t ≤ cycleSum w c}) := by
  classical
  let μ := Measure.pi (fun _ : Edge n => gaussianReal 0 1)
  let low : Set (Edge n → ℝ) := {w | ∀ j, 3 ≤ j → j ≤ n → ∀ d : Fin j ↪ Fin n,
    cycleSum w d < (j:ℝ)*t}
  let high : Set (Edge n → ℝ) := ⋃ c : Fin k ↪ Fin n, {w | (k:ℝ)*t ≤ cycleSum w c}
  have _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  apply (measureReal_mono (μ:=μ) (s₂:=low ∪ high) _).trans (measureReal_union_le low high)
  rintro w ⟨hk,c,hw⟩
  by_cases h : w ∈ low
  · exact Or.inl h
  right
  change ¬(∀ j, 3 ≤ j → j ≤ n → ∀ d : Fin j ↪ Fin n, cycleSum w d < (j:ℝ)*t) at h
  push_neg at h
  obtain ⟨j,hj,hn,d,hd⟩ := h
  apply Set.mem_iUnion.mpr
  refine ⟨c,?_⟩
  change (k:ℝ)*t ≤ cycleSum w c
  have hc := hw j hj hn d
  simp only [nsmul_eq_mul] at hc
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  apply le_of_mul_le_mul_left _ hj'
  calc
    (j:ℝ)*((k:ℝ)*t) = (k:ℝ)*((j:ℝ)*t) := by ring
    _ ≤ (k:ℝ)*cycleSum w d := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ ≤ (j:ℝ)*cycleSum w c := hc

end OMA.GaussianCycles

end

open OMA.GaussianCycles OMA.S_mo_65179 Filter MeasureTheory ProbabilityTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_65179.main := by
  refine ⟨fun n k hk hn => finite_probability hk hn,?_,?_⟩
  · intro k hk
    have lim : Tendsto (fun n => (normalProduct (Edge n)).real (allBelow n (level n))+
        (normalProduct (Edge n)).real (highEvent n k (level n))) atTop (𝓝 0) := by
      simpa only [add_zero] using allBelow_tendsto.add (high_fixed_tendsto k hk)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    · exact fun n => measureReal_nonneg
    · exact fun n => winning_bound n k (level n)
  · have lim : Tendsto (fun k => (normalProduct (Edge (2*k))).real (allBelow (2*k) (level (2*k)))+
        (normalProduct (Edge (2*k))).real (highEvent (2*k) k (level (2*k)))) atTop (𝓝 0) := by
      simpa only [add_zero,Function.comp_def] using (allBelow_tendsto.comp double_tendsto).add high_half_tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    · exact fun k => measureReal_nonneg
    · exact fun k => winning_bound (2*k) k (level (2*k))
