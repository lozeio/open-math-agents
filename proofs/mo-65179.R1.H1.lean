import OMAReductions.R_mo_65179_R1
import Mathlib

/-!
# Exact finite Gaussian cycle probabilities from integer lattice counts

For each order and each admissible length the lattice approximation in the supplied
statement converges to the probability that a winning simple cycle has that length.
The argument uses compact convex Jordan-measurable slices, radial Gaussian density,
null ties and vertex relabeling. Rotations account for the exact counting factor.

Source: https://mathoverflow.net/questions/65179. The question is by Ngoc Mai Tran and the formal statement is by @evstki.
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

theorem OMA.solution : OMA.R_mo_65179_R1.H1 := by
  intro n k hk hn
  exact OMA.GaussianCycles.finite_probability hk hn
