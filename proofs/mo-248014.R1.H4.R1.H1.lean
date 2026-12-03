import OMAReductions.R_mo_248014_R1_H4_R1
import Mathlib

/-!
# Comparing a lattice Gaussian projection with binary vector collisions

Source: https://mathoverflow.net/questions/248014, Dierk Bormann.
Related binary Toeplitz collision problem: https://math.stackexchange.com/questions/5129856.

The proof works for every integer matrix. The discrete Gaussian in one
coordinate contains a fixed positive multiple of the fair binary law. In the
l-fold convolution the residual without this component has mass at most d^l.
The product over coordinates then bounds every atom of the projected Gaussian
by a moment of the binary image. Summing the output Gaussian costs one
one-dimensional Gaussian mass per row. A final count by Hamming weight
transfers the collision rate from binary columns to centered sign columns.
-/

section
open Finset Matrix MeasureTheory Filter
open scoped BigOperators Topology

namespace OMA.ThetaCollisionBasics

open OMA.S_mo_248014

/-- The squared Euclidean length of an integer vector. -/
def energy {n : ℕ} (k : Fin n → ℤ) : ℝ := ∑ i, (k i : ℝ) ^ 2
noncomputable def weight (j : ℤ) : ℝ := Real.exp (-(j : ℝ)^2)

theorem summable_weight : Summable weight := by
  have hnat : Summable (fun j : ℕ => Real.exp (-(j : ℝ)^2)) := by
    apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (f := fun j : ℕ => Real.exp (-1) ^ j)
    · intro j
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      cases j with
      | zero => norm_num
      | succ j => push_cast; nlinarith [sq_nonneg (j : ℝ), (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
    · apply summable_geometric_of_lt_one (Real.exp_pos _).le
      simp
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa [weight] using hnat

/-- Finite products of arbitrary nonnegative summable one-dimensional weights. -/
theorem hasSum_words (f : ℤ → ℝ) (hf : Summable f) (hp : ∀ j, 0 ≤ f j) (n : ℕ) :
    HasSum (fun k : Fin n → ℤ => ∏ i, f (k i)) ((∑' j, f j) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => ℤ)
    apply e.hasSum_iff.mp
    let g (x : Fin n → ℤ) : ℝ := ∏ i, f (x i)
    have hg : HasSum g ((∑' j, f j) ^ n) := ih
    have hfg : Summable (fun x : ℤ × (Fin n → ℤ) => f x.1 * g x.2) :=
      hf.mul_of_nonneg hg.summable hp (fun x => Finset.prod_nonneg fun i _ => hp (x i))
    have h := hf.hasSum.mul hg hfg
    simpa [g, e, Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv,
      pow_succ', Fin.cons_zero, Fin.cons_succ] using h

theorem hasSum_energy (n : ℕ) :
    HasSum (fun k : Fin n → ℤ => Real.exp (-energy k)) (a₀ ^ n) := by
  have h := hasSum_words weight summable_weight (fun _ => (Real.exp_pos _).le) n
  simpa [energy, weight, a₀, ← Real.exp_sum, Finset.sum_neg_distrib] using h

def penalty {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℝ) (γ : ℝ) (k : Fin n → ℤ) : ℝ :=
  γ * ∑ i, (V.mulVec (fun j => (k j : ℝ)) i) ^ 2

theorem theta_gram {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℝ) (γ : ℝ) :
    theta (1 + γ • (V.transpose * V)) =
      ∑' k, Real.exp (-energy k - penalty V γ k) := by
  apply tsum_congr
  intro k
  let x : Fin n → ℝ := fun j => k j
  have quad : x ⬝ᵥ ((V.transpose * V).mulVec x) = V.mulVec x ⬝ᵥ V.mulVec x := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  change Real.exp (-(x ⬝ᵥ ((1 + γ • (V.transpose * V)).mulVec x))) = _
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, quad]
  congr 1
  simp [penalty, energy, x, dotProduct, pow_two]
  ring

theorem a₀_pos : 0 < a₀ := by
  have h := summable_weight.le_tsum (0 : ℤ) (fun k _ => (Real.exp_pos _).le)
  have h1 : 1 ≤ a₀ := by simpa [weight, a₀] using h
  linarith

end OMA.ThetaCollisionBasics

end

section
open Finset
open scoped BigOperators NNReal

namespace OMA.ThetaCollision

variable {G : Type*} [AddCommGroup G]

abbrev Law (G : Type*) [AddCommGroup G] := AddMonoidAlgebra ℝ≥0 G

noncomputable def mass : Law G →+* ℝ≥0 :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : Multiplicative G →* ℝ≥0)
    (fun _ _ => Commute.all _ _)

theorem mass_single (g : G) (a : ℝ≥0) : mass (AddMonoidAlgebra.single g a) = a := by
  simp [mass]

theorem mass_sum (F : Law G) : mass F = ∑ g ∈ F.coeff.support, F.coeff g := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
  simp [Finsupp.sum, mass_single]

theorem coeff_product_le {F J : Law G} {q : ℝ≥0} (hf : ∀ x, F.coeff x ≤ q) (x : G) :
    (F*J).coeff x ≤ q*mass J := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum, mass_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hf _) (by positivity)

theorem coeff_pair (F H : Law G) (x y : G) :
    F.coeff x * H.coeff y ≤ (F*H).coeff (x+y) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  by_cases mem : x ∈ F.coeff.support
  · have h := Finset.single_le_sum (f := fun g => F.coeff g * H.coeff (-g+(x+y)))
      (fun _ _ => by positivity) mem
    simpa only [neg_add_cancel_left] using h
  · simp [Finsupp.notMem_support_iff.mp mem]

theorem coeff_power (F : Law G) (x : G) (l : ℕ) : (F.coeff x)^l ≤ (F^l).coeff (l • x) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, pow_succ, succ_nsmul]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (coeff_pair (F^l) F (l • x) x)

private theorem power_split (F B C R : Law G) (h : F=B*C+R) (l : ℕ) :
    ∃ S, F^l=B*S+R^l := by
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨S,hs⟩ := ih
    refine ⟨S*F+R^l*C,?_⟩
    calc
      F^(l+1) = (B*S+R^l)*F := by rw [pow_succ,hs]
      _ = B*(S*F)+R^l*F := by ring
      _ = B*(S*F)+R^l*(B*C+R) := by conv_lhs => rhs; rhs; rw [h]
      _ = _ := by rw [pow_succ]; ring

/-- If a finite law contains a fixed Bernoulli component, enough independent
copies contain a full Bernoulli law up to a factor tending to one. -/
theorem power_dominates (F B C R D : Law G) (h : F=B*C+R)
    (hB : mass B=1) (hF : mass F ≤ 1) (center : 2*B=1+D) (l : ℕ) :
    ∃ J E : Law G, B*J=F^l+E ∧ mass J ≤ 1+(mass R)^l := by
  obtain ⟨S,hs⟩ := power_split F B C R h l
  refine ⟨S+2*R^l,D*R^l,?_,?_⟩
  · calc
      _ = B*S+(2*B)*R^l := by ring
      _ = _ := by rw [center,hs]; ring
  · have two : mass (2 : Law G) = 2 := by
      rw [show (2:Law G)=1+1 by norm_num, map_add, map_one]; norm_num
    have hm := congrArg mass hs
    simp only [map_pow,map_add,map_mul,hB,one_mul] at hm
    calc
      _ = (mass S+(mass R)^l)+(mass R)^l := by simp [two]; ring
      _ = (mass F)^l+(mass R)^l := by rw [← hm]
      _ ≤ _ := add_le_add (pow_le_one₀ (by positivity) hF) le_rfl

private theorem product_dominates {ι : Type*} (s : Finset ι) (W B J E : ι → Law G)
    (h : ∀ i ∈ s, B i*J i = W i+E i) :
    ∃ T : Law G, (∏ i ∈ s, B i)*(∏ i ∈ s, J i)=(∏ i ∈ s, W i)+T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,ht⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨E i*(∏ j ∈ s,W j)+(W i+E i)*T,?_⟩
    simp only [prod_insert hi]
    calc
      _ = (B i*J i)*((∏ j ∈ s,B j)*(∏ j ∈ s,J j)) := by ring
      _ = _ := by rw [h i (mem_insert_self _ _),ht]; ring

theorem word_peak {n : ℕ} (W B : Fin n → Law G) (q V : ℝ≥0) (l : ℕ)
    (hB : ∀ x, (∏ i,B i).coeff x ≤ q)
    (h : ∀ i, ∃ J E : Law G, B i*J=(W i)^l+E ∧ mass J ≤ V) (x : G) :
    ((∏ i,W i).coeff x)^l ≤ q*V^n := by
  classical
  choose J E hsum hm using h
  obtain ⟨T,ht⟩ := product_dominates univ (fun i => W i^l) B J E (fun i _ => hsum i)
  have cap : mass (∏ i,J i) ≤ V^n := by
    rw [map_prod]
    calc
      _ ≤ ∏ _i : Fin n, V := Finset.prod_le_prod' fun i _ => hm i
      _ = _ := by simp
  have lower := coeff_power (∏ i,W i) x l
  rw [← Finset.prod_pow] at lower
  calc
    _ ≤ (∏ i, W i^l).coeff (l • x) := lower
    _ ≤ ((∏ i,B i)*(∏ i,J i)).coeff (l • x) := by rw [ht]; simp
    _ ≤ q*mass (∏ i,J i) := coeff_product_le hB _
    _ ≤ _ := mul_le_mul_of_nonneg_left cap (by positivity)

end OMA.ThetaCollision

end

section
open Finset
open scoped BigOperators NNReal
open OMA.S_mo_248014 OMA.ThetaCollisionBasics AddMonoidAlgebra

namespace OMA.ThetaCollision

noncomputable def rho (z : ℤ) : ℝ≥0 :=
  ⟨weight z / a₀, div_nonneg (Real.exp_pos _).le a₀_pos.le⟩

theorem rho_mass (s : Finset ℤ) : ∑ j ∈ s, rho j ≤ 1 := by
  have m := summable_weight.sum_le_tsum s (fun j _ => (Real.exp_pos _).le)
  change (∑ j ∈ s, weight j) ≤ a₀ at m
  apply NNReal.coe_le_coe.mp
  push_cast
  change (∑ j ∈ s, weight j / a₀) ≤ 1
  rw [← Finset.sum_div, div_le_one a₀_pos]
  exact m

theorem rho_coupling : 0 < rho 1 ∧ rho 1 < 1 ∧ rho 1 ≤ rho 0 := by
  have ha : 1 ≤ a₀ := by
    have h := summable_weight.le_tsum (0:ℤ) (fun j _ => (Real.exp_pos _).le)
    simpa [weight,a₀] using h
  have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  change 0 < weight 1/a₀ ∧ weight 1/a₀ < 1 ∧ weight 1/a₀ ≤ weight 0/a₀
  simp only [weight,Int.cast_one,one_pow,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,neg_zero,Real.exp_zero]
  exact ⟨div_pos (Real.exp_pos _) a₀_pos, (div_lt_one a₀_pos).mpr (h.trans_le ha),
    div_le_div_of_nonneg_right h.le a₀_pos.le⟩

variable {G : Type*} [AddCommGroup G]

noncomputable def binaryColumn (v : G) : Law G := single 0 (1/2) + single v (1/2)

noncomputable def gaussianColumn (s : Finset ℤ) (v : G) : Law G :=
  ∑ t ∈ s, single (t • v) (rho t)

private noncomputable def piece (z : ℤ) : ℝ≥0 := if z=0 ∨ z=1 then rho 1/2 else 0

private theorem piece_le (z : ℤ) : piece z ≤ rho z := by
  have lo : rho 1/2 ≤ rho 1 := div_le_self (by positivity) (by norm_num)
  by_cases h : z = 0 ∨ z=1
  · rw [piece, if_pos h]
    rcases h with rfl | rfl
    · exact lo.trans rho_coupling.2.2
    · exact lo
  · simp [piece,h]

theorem mass_binary (v : G) : mass (binaryColumn v) = 1 := by
  rw [binaryColumn,map_add,mass_single,mass_single]
  norm_num

theorem gaussian_split (s : Finset ℤ) (h0 : 0 ∈ s) (h1 : 1 ∈ s) (v : G) :
    ∃ R : Law G, gaussianColumn s v=binaryColumn v * single 0 (rho 1)+R ∧
      mass R ≤ 1-rho 1 := by
  classical
  let R : Law G := ∑ z ∈ s, single (z • v) (rho z-piece z)
  have sumPiece : (∑ z ∈ s, single (z • v) (piece z) : Law G) =
      single 0 (rho 1/2) + single v (rho 1/2) := by
    have split (z : ℤ) : (single (z • v) (piece z) : Law G) =
        (if z=0 then single 0 (rho 1/2) else 0) + (if z=1 then single v (rho 1/2) else 0) := by
      by_cases h : z=0
      · simp [h,piece]
      by_cases j : z=1 <;> simp [*,piece]
    simp_rw [split]
    rw [sum_add_distrib]
    simp [h0,h1]
  have h : gaussianColumn s v=binaryColumn v * single 0 (rho 1)+R := by
    calc
      _ = ∑ z ∈ s, (single (z • v) (piece z) + single (z • v) (rho z-piece z)) := by
        apply sum_congr rfl
        intro z _
        rw [← single_add, add_tsub_cancel_of_le (piece_le z)]
      _ = (single 0 (rho 1/2)+single v (rho 1/2))+R := by rw [sum_add_distrib,sumPiece]
      _ = _ := by
        dsimp only [binaryColumn]
        rw [add_mul,single_mul_single,single_mul_single,zero_add,add_zero]
        rw [show (1/2 : ℝ≥0)*rho 1 = rho 1/2 by ring]
  refine ⟨R,h,?_⟩
  have total : mass (gaussianColumn s v) ≤ 1 := by simpa [gaussianColumn,mass_single] using rho_mass s
  rw [h,map_add,map_mul,mass_binary,mass_single,one_mul] at total
  exact le_tsub_of_add_le_left total

private theorem double_binary (v : G) : 2*binaryColumn v = 1+single v 1 := by
  rw [two_mul,binaryColumn]
  calc
    _ = (single 0 (1/2)+single 0 (1/2)) + (single v (1/2)+single v (1/2)) := by ac_rfl
    _ = 1+(single v 1 : Law G) := by
      rw [← single_add,← single_add]
      norm_num
      rfl

theorem gaussian_peak {n : ℕ} (v : Fin n → G) (s : Finset ℤ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (q : ℝ≥0) (hq : ∀ x, (∏ i,binaryColumn (v i)).coeff x ≤ q) (l : ℕ) (x : G) :
    ((∏ i, gaussianColumn s (v i)).coeff x)^l ≤ q*(1+(1-rho 1)^l)^n := by
  apply word_peak _ _ _ _ _ hq
  intro i
  obtain ⟨R,he,hR⟩ := gaussian_split s h0 h1 (v i)
  have hw : mass (gaussianColumn s (v i)) ≤ 1 := by
    simpa [gaussianColumn,mass_single] using rho_mass s
  obtain ⟨J,E,eq,cap⟩ := power_dominates _ _ _ _ _ he (mass_binary _) hw (double_binary _) l
  exact ⟨J,E,eq,cap.trans (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) hR l))⟩

end OMA.ThetaCollision

end

section
open Finset Matrix
open scoped BigOperators NNReal
open OMA.S_mo_248014 OMA.ThetaCollisionBasics AddMonoidAlgebra

namespace OMA.ThetaCollision

variable {G : Type*} [AddCommGroup G]

noncomputable def evaluation (g : G → ℝ≥0) : Law G →+ ℝ≥0 :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id _) (fun z : Multiplicative G => g z.toAdd)

theorem evaluation_single (g : G → ℝ≥0) (x : G) (p : ℝ≥0) :
    evaluation g (single x p) = p*g x := by simp [evaluation]

theorem evaluation_support (g : G → ℝ≥0) (F : Law G) :
    evaluation g F = ∑ x ∈ F.coeff.support, F.coeff x * g x := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
  simp [Finsupp.sum,evaluation_single]

def imageWord {n : ℕ} (v : Fin n → G) (k : Fin n → ℤ) : G := ∑ j, k j • v j

theorem gaussian_words {n : ℕ} (s : Finset ℤ) (v : Fin n → G) :
    (∏ i, gaussianColumn s (v i)) =
    ∑ k : Fin n → ↥s, single (imageWord v (fun i => (k i).val)) (∏ i,rho (k i).val) := by
  classical
  have col (i : Fin n) : gaussianColumn s (v i) =
      ∑ z : ↥s, single (z.val • v i) (rho z.val) :=
    (Finset.sum_attach s (fun z => single (z • v i) (rho z))).symm
  simp_rw [col]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro k _
  exact AddMonoidAlgebra.prod_single _ _ _

noncomputable def outWeight {m : ℕ} (y : Fin m → ℤ) : ℝ≥0 :=
  ⟨Real.exp (-energy y),(Real.exp_pos _).le⟩

theorem outWeight_sum {m : ℕ} (s : Finset (Fin m → ℤ)) : (∑ y ∈ s, (outWeight y:ℝ)) ≤ a₀^m := by
  exact (hasSum_energy m).summable.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le) |>.trans_eq (hasSum_energy m).tsum_eq

noncomputable def wordWeight {m n : ℕ} (v : Fin n → Fin m → ℤ) (k : Fin n → ℤ) : ℝ≥0 :=
  (∏ j,rho (k j))*outWeight (imageWord v k)

theorem box_soft {m n : ℕ} (v : Fin n → Fin m → ℤ) (s : Finset ℤ)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) (q U : ℝ≥0) (l : ℕ) (hl : l ≠ 0)
    (hq : ∀ x, (∏ i,binaryColumn (v i)).coeff x ≤ q)
    (hU : q*(1+(1-rho 1)^l)^n ≤ U^l) :
    (∑ k : Fin n → ↥s, (wordWeight v (fun i => (k i).val):ℝ)) ≤ U*a₀^m := by
  classical
  let F := ∏ i, gaussianColumn s (v i)
  have peak (x) : F.coeff x ≤ U :=
    le_of_pow_le_pow_left₀ hl (by positivity) ((gaussian_peak v s h0 h1 q hq l x).trans hU)
  have hword : evaluation outWeight F =
      ∑ k : Fin n → ↥s, wordWeight v (fun i => (k i).val) := by
    dsimp only [F]
    rw [gaussian_words,map_sum]
    simp only [evaluation_single,wordWeight]
  have bound : evaluation outWeight F ≤ U*(∑ y ∈ F.coeff.support, outWeight y) := by
    rw [evaluation_support,Finset.mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (peak x) (by positivity)
  rw [hword] at bound
  have realBound := NNReal.coe_le_coe.mpr bound
  push_cast at realBound
  exact realBound.trans (mul_le_mul_of_nonneg_left (outWeight_sum _) U.2)

/-- The matrix whose integer columns are v. -/
def realColumns {m n : ℕ} (v : Fin n → Fin m → ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (v j i : ℝ)

private theorem cast_imageWord {m n : ℕ} (v : Fin n → Fin m → ℤ) (k : Fin n → ℤ) (i : Fin m) :
    (imageWord v k i : ℝ) = (realColumns v).mulVec (fun j => (k j:ℝ)) i := by
  simp [imageWord,realColumns, Finset.sum_apply,Matrix.mulVec,dotProduct, zsmul_eq_mul, mul_comm]

theorem wordWeight_real {m n : ℕ} (v : Fin n → Fin m → ℤ) (k : Fin n → ℤ) :
    (wordWeight v k : ℝ) = Real.exp (-energy k - penalty (realColumns v) 1 k)/a₀^n := by
  have hprod : (∏ i, (rho (k i):ℝ)) = Real.exp (-energy k)/a₀^n := by
    change (∏ i, weight (k i)/a₀) = _
    rw [Finset.prod_div_distrib]
    simp [weight,energy,← Real.exp_sum,Finset.sum_neg_distrib]
  have pen : energy (imageWord v k) = penalty (realColumns v) 1 k := by
    simp only [energy,penalty,one_mul,cast_imageWord]
  change ((∏ i,rho (k i) : ℝ≥0):ℝ) * Real.exp (-energy (imageWord v k)) = _
  push_cast
  rw [hprod,pen,sub_eq_add_neg,Real.exp_add]
  ring

/-- A bound on the concentration of the binary image controls the full
Gaussian theta sum of an arbitrary integer matrix. -/
theorem soft_from_binary {m n : ℕ} (v : Fin n → Fin m → ℤ) (q U : ℝ≥0)
    (l : ℕ) (hl : l ≠ 0) (hq : ∀ x, (∏ i,binaryColumn (v i)).coeff x ≤ q)
    (hU : q*(1+(1-rho 1)^l)^n ≤ U^l) :
    let M := realColumns v
    theta (1+(1:ℝ) • (M.transpose*M)) ≤ a₀^n*(U*a₀^m) := by
  classical
  dsimp only
  rw [theta_gram, mul_comm (a₀^n)]
  apply (div_le_iff₀ (pow_pos a₀_pos n)).mp
    (by
      rw [← tsum_div_const]
      simp_rw [← wordWeight_real]
      apply Real.tsum_le_of_sum_le (fun k => (wordWeight v k).2)
      intro K
      let s : Finset ℤ := {0,1} ∪ K.biUnion (fun k => univ.image k)
      have h0 : 0 ∈ s := by simp [s]
      have h1 : 1 ∈ s := by simp [s]
      have inc (k : ↥K) (i : Fin n) : k.val i ∈ s :=
        mem_union_right _ (mem_biUnion.mpr ⟨k.val,k.property,mem_image_of_mem _ (mem_univ i)⟩)
      let e (k : ↥K) (i : Fin n) : ↥s := ⟨k.val i,inc k i⟩
      have inj : Function.Injective e := by
        intro a b eq
        apply Subtype.ext
        funext i
        exact congrArg Subtype.val (congrFun eq i)
      let g (k : Fin n → ↥s) : ℝ := wordWeight v (fun i => (k i).val)
      have within : (∑ k ∈ K,(wordWeight v k : ℝ)) ≤ ∑ k, g k := by
        calc
          _ = ∑ k : ↥K, g (e k) := (Finset.sum_attach K (fun k => (wordWeight v k:ℝ))).symm
          _ = ∑ z ∈ univ.image e, g z := (Finset.sum_image (fun _ _ _ _ h => inj h)).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun z _ _ => (wordWeight v _).2)
      exact within.trans (box_soft v s h0 h1 q U l hl hq hU))

end OMA.ThetaCollision

end

section
open Finset Matrix
open scoped BigOperators NNReal
open OMA.S_mo_248014 OMA.ThetaCollisionBasics AddMonoidAlgebra

namespace OMA.ThetaCollision

variable {G : Type*} [AddCommGroup G]

def binaryImage {n : ℕ} (v : Fin n → G) (s : Fin n → Bool) : G :=
  ∑ i, if s i then v i else 0

noncomputable def matchFraction {n : ℕ} (f : (Fin n → Bool) → G) : ℝ≥0 := by
  classical
  exact ((univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) => f p.1=f p.2)).card:ℝ≥0)/(4:ℝ≥0)^n

theorem binary_words {n : ℕ} (v : Fin n → G) :
    (∏ i,binaryColumn (v i)) = ∑ s : Fin n → Bool, single (binaryImage v s) ((1/2:ℝ≥0)^n) := by
  classical
  have col (i : Fin n) : binaryColumn (v i) =
      ∑ z : Bool, single (if z then v i else 0) (1/2:ℝ≥0) := by
    simp [binaryColumn,add_comm]
  simp_rw [col]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  simp [binaryImage,AddMonoidAlgebra.prod_single]

theorem coeff_from_collisions {n : ℕ} (v : Fin n → G) (x : G) :
    ((∏ i,binaryColumn (v i)).coeff x)^2 ≤ matchFraction (binaryImage v) := by
  classical
  let f := binaryImage v
  let fiber := univ.filter (fun s => f s = x)
  let pairs := univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) => f p.1=f p.2)
  have sub : fiber ×ˢ fiber ⊆ pairs := by
    intro p h
    have hp := mem_product.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp.1).2.trans (mem_filter.mp hp.2).2.symm⟩
  have count : (fiber.card:ℝ≥0)^2 ≤ pairs.card := by
    exact_mod_cast (by simpa [pow_two] using card_le_card sub : fiber.card^2 ≤ pairs.card)
  have atom : (∏ i,binaryColumn (v i)).coeff x = (fiber.card:ℝ≥0)/(2:ℝ≥0)^n := by
    rw [binary_words, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    change (∑ s : Fin n → Bool, (single (f s) ((1/2:ℝ≥0)^n) : Law G).coeff x) = _
    simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,one_mul,inv_pow]
    rfl
  rw [atom,div_pow]
  change (fiber.card:ℝ≥0)^2/((2:ℝ≥0)^n)^2 ≤ pairs.card/(4:ℝ≥0)^n
  rw [pow_right_comm (2:ℝ≥0) n 2, show (2:ℝ≥0)^2=4 by norm_num]
  exact div_le_div_of_nonneg_right count (by positivity)

/-- A deterministic moment comparison between lattice theta and the collision
probability of uniformly random binary words under any integer matrix. -/
theorem collision_moment {m n : ℕ} (v : Fin n → Fin m → ℤ) (l : ℕ) (hl : 0 < l) :
    let M := realColumns v
    (theta (1+(1:ℝ) • (M.transpose*M))/a₀^(n+m))^(2*l) ≤
      (1+(1-(rho 1:ℝ))^l)^(2*n)*(matchFraction (binaryImage v):ℝ) := by
  let p := matchFraction (binaryImage v)
  let q := NNReal.sqrt p
  let F : ℝ≥0 := 1+(1-rho 1)^l
  let U : ℝ≥0 := (q*F^n)^((l:ℝ)⁻¹)
  have qsq : q^2 = p := NNReal.sq_sqrt _
  have ul : U^l=q*F^n := NNReal.rpow_inv_natCast_pow _ hl.ne'
  have peak (x) : (∏ i,binaryColumn (v i)).coeff x ≤ q := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [qsq]; exact coeff_from_collisions v x
  have soft := soft_from_binary v q U l hl.ne' peak ul.ge
  dsimp only at soft ⊢
  have bound : theta (1+(1:ℝ) • ((realColumns v).transpose*realColumns v))/a₀^(n+m) ≤ (U:ℝ) := by
    rw [div_le_iff₀ (pow_pos a₀_pos _),pow_add]
    linarith only [soft, show a₀^n*((U:ℝ)*a₀^m) = (U:ℝ)*(a₀^n*a₀^m) by ring]
  have nonneg : 0 ≤ theta (1+(1:ℝ) • ((realColumns v).transpose*realColumns v))/a₀^(n+m) :=
    div_nonneg (tsum_nonneg (fun _ => (Real.exp_pos _).le)) (pow_pos a₀_pos _).le
  apply (pow_le_pow_left₀ nonneg bound (2*l)).trans_eq
  have ur : (U:ℝ)^l=(q:ℝ)*(F:ℝ)^n := by exact_mod_cast ul
  have qr : (q:ℝ)^2=(p:ℝ) := by exact_mod_cast qsq
  have fr : (F:ℝ) = 1+(1-(rho 1:ℝ))^l := by
    dsimp [F]
    rw [NNReal.coe_sub rho_coupling.2.1.le]
    rfl
  rw [Nat.mul_comm 2 l,pow_mul,ur,mul_pow,qr,pow_right_comm (F:ℝ) n 2,← pow_mul,fr,mul_comm]

end OMA.ThetaCollision

end

section
open Finset Matrix
open scoped BigOperators NNReal
open OMA.S_mo_248014 OMA.ThetaCollisionBasics

namespace OMA.ThetaCollision

private theorem bucket_pairs {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset α) (h : α → κ) :
    S.card^2 ≤ Fintype.card κ * (((S ×ˢ S).filter fun p => h p.1=h p.2).card) := by
  classical
  let a (j : κ) := (S.filter (fun x => h x=j)).card
  let P := (S ×ˢ S).filter (fun p => h p.1=h p.2)
  have total : ∑ j, a j = S.card := by
    simpa [a] using sum_card_fiberwise_eq_card_filter S univ h
  have sqs : P.card = ∑ j, (a j)^2 := by
    rw [card_eq_sum_card_fiberwise (f:=fun p : α × α => h p.1) (t:=univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro j _
    have eq : P.filter (fun p => h p.1=j) = (S.filter (fun x => h x=j)) ×ˢ (S.filter (fun x => h x=j)) := by
      ext p
      simp only [P,mem_filter,mem_product]
      grind
    rw [eq,card_product,pow_two]
  have c := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : κ => (1:ℕ)) a
  simp only [one_mul,one_pow,total,← sqs,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Nat.cast_id] at c
  exact c

/-- Refining a label by one of K possible side values loses at most a factor K
in its collision probability. -/
theorem collision_refinement {α β δ κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq β] [DecidableEq δ] (f : α → β) (g : α → δ) (tag : α → κ)
    (h : ∀ x y, f x=f y → tag x=tag y → g x=g y) :
    (univ.filter (fun p : α × α => f p.1=f p.2)).card ≤
    Fintype.card κ * (univ.filter (fun p : α × α => g p.1=g p.2)).card := by
  classical
  let Z := (univ : Finset α).image f
  let S (z : β) := univ.filter (fun x => f x=z)
  let P := univ.filter (fun p : α × α => f p.1=f p.2)
  let R := P.filter (fun p => tag p.1=tag p.2)
  let Q := univ.filter (fun p : α × α => g p.1=g p.2)
  have mapz (p : α × α) : f p.1 ∈ Z := mem_image_of_mem _ (mem_univ _)
  have base (z : β) : P.filter (fun p => f p.1=z) = S z ×ˢ S z := by
    ext p
    simp only [P,S,mem_filter,mem_product,mem_univ,true_and]
    grind
  have refined (z : β) : R.filter (fun p => f p.1=z) = (S z ×ˢ S z).filter (fun p => tag p.1=tag p.2) := by
    rw [← base]
    ext p
    simp only [R,mem_filter]
    grind
  have overlap : R ⊆ Q := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,h _ _ (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2⟩
  change P.card ≤ Fintype.card κ * Q.card
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card overlap))
  rw [card_eq_sum_card_fiberwise (s:=P) (f:=fun p => f p.1) (t:=Z) (fun p _ => mapz p),
    card_eq_sum_card_fiberwise (s:=R) (f:=fun p => f p.1) (t:=Z) (fun p _ => mapz p),Finset.mul_sum]
  apply sum_le_sum
  intro z _
  rw [base,refined,card_product,← pow_two]
  exact bucket_pairs (S z) tag

def centerColumns {m n : ℕ} (v : Fin n → Fin m → ℤ) (i : Fin n) (j : Fin m) : ℤ := 2*v i j - 1

private def selected {n : ℕ} (s : Fin n → Bool) : Fin (n+1) :=
  ⟨(univ.filter (fun i => s i=true)).card, Nat.lt_succ_of_le (by simpa using card_filter_le univ (fun i => s i=true))⟩

private theorem centered_sum {m n : ℕ} (v : Fin n → Fin m → ℤ) (s : Fin n → Bool) (j : Fin m) :
    binaryImage (centerColumns v) s j = 2*binaryImage v s j - (selected s).val := by
  have eval (c : Fin n → Fin m → ℤ) : binaryImage c s j = ∑ i, if s i then c i j else 0 := by
    simp only [binaryImage,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    cases s i <;> simp
  rw [eval,eval]
  have count : ((selected s).val:ℤ) = ∑ i, if s i then (1:ℤ) else 0 := by
    change ((univ.filter (fun i => s i=true)).card:ℤ) = _
    rw [Finset.card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    cases s i <;> simp
  rw [count,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases s i <;> simp [centerColumns]

theorem signed_matches {m n : ℕ} (v : Fin n → Fin m → ℤ) :
    matchFraction (binaryImage (centerColumns v)) ≤ (n+1)*matchFraction (binaryImage v) := by
  classical
  have refineLabel (x y : Fin n → Bool) (he : binaryImage (centerColumns v) x = binaryImage (centerColumns v) y)
      (ht : selected x = selected y) : binaryImage v x=binaryImage v y := by
    funext j
    have eq := congrFun he j
    rw [centered_sum,centered_sum,ht] at eq
    omega
  have hc := collision_refinement _ _ _ refineLabel
  rw [Fintype.card_fin] at hc
  unfold matchFraction
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  convert hc using 1
  all_goals congr 2
  all_goals ext z
  all_goals simp

theorem centered_moment {m n : ℕ} (v : Fin n → Fin m → ℤ) (l : ℕ) (hl : 0 < l) :
    let M := realColumns (centerColumns v)
    (theta (1+(1:ℝ) • (M.transpose*M))/a₀^(n+m))^(2*l) ≤
      ((n:ℝ)+1)*(1+(1-(rho 1:ℝ))^l)^(2*n)*(matchFraction (binaryImage v):ℝ) := by
  have h := collision_moment (centerColumns v) l hl
  dsimp only at h ⊢
  have hc : (matchFraction (binaryImage (centerColumns v)):ℝ) ≤
      ((n:ℝ)+1)*(matchFraction (binaryImage v):ℝ) := by exact_mod_cast signed_matches v
  have p : 0 ≤ (1+(1-(rho 1:ℝ))^l)^(2*n) := by rw [pow_mul]; positivity
  exact h.trans ((mul_le_mul_of_nonneg_left hc p).trans_eq (by ring))

end OMA.ThetaCollision

end

open OMA.S_mo_248014 OMA.ThetaCollision Finset

theorem OMA.solution : OMA.R_mo_248014_R1_H4_R1.H1 := by
  classical
  refine ⟨1-(rho 1:ℝ), sub_pos.mpr (show (rho 1:ℝ)<1 from rho_coupling.2.1),
    sub_lt_self _ (show (0:ℝ)<rho 1 from rho_coupling.1),?_⟩
  intro n m l hl v
  let M : Matrix (Fin m) (Fin n) ℝ := fun i j => ((2*v j i-1:ℤ):ℝ)
  let f (x : Fin n → Bool) : Fin m → ℤ := ∑ j, if x j then v j else 0
  let count := (univ.filter (fun z : (Fin n → Bool) × (Fin n → Bool) => f z.1=f z.2)).card
  have mat : realColumns (centerColumns v) = M := rfl
  have eqp : (matchFraction (binaryImage v):ℝ) = (count:ℝ)/(4:ℝ)^n := by
    unfold matchFraction
    push_cast
    congr 2
    apply congrArg Finset.card
    exact @Finset.filter_congr_decidable _ _ _ _ _
  have h := centered_moment v l hl
  dsimp only at h ⊢
  rw [mat,eqp] at h
  exact h
