import OMAReductions.R_mo_65179_R1
import Mathlib

/-!
# Upper bounds for fixed-length and half-order Gaussian cycles

Every oriented simple cycle uses distinct independent signed Gaussian coordinates.
Its sum has variance equal to its length. A Gaussian tail integral, an embedding
count and the loss from sampling distinct vertices give both asserted limits.
The second estimate has a geometric factor (867/1024) to the power floor(k/2).

Source: https://mathoverflow.net/questions/65179. The question is by Ngoc Mai Tran and the formal statement is by @evstki. The threshold approach was described by @evstki in the project discussion.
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

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open Finset Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def normalProduct (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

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

end OMA.GaussianCycles

end

section

namespace OMA.GaussianCycles
open OMA.S_mo_65179 Set MeasureTheory ProbabilityTheory

def sortedEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  if huv : u < v then ⟨(u,v),huv⟩ else ⟨(v,u),lt_of_le_of_ne (le_of_not_gt huv) h.symm⟩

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

theorem OMA.solution : OMA.R_mo_65179_R1.H2 := by
  exact ⟨OMA.GaussianCycles.high_fixed_tendsto, OMA.GaussianCycles.high_half_tendsto⟩
