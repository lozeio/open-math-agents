import OMAReductions.R_mo_248014_R1
import Mathlib

/-!
# Uniform rotation bounds for sign matrices

Source: https://mathoverflow.net/questions/248014, Dierk Bormann.
Formal statement: @dmooney.

A pigeonhole count on binary projections gives a theta lower bound after
every orthogonal rotation. The low-aspect inequality follows pointwise.
For the rank-one all-ones matrix every rotation has an exponential lower
bound with a polynomial loss, for every fixed coupling.
-/

open Finset Matrix MeasureTheory Filter
open scoped BigOperators Topology

namespace OMA.ThetaRotation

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

/-- The theta series is summable for a nonnegative quadratic penalty. -/
theorem summable_penalty {n : ℕ} (P : (Fin n → ℤ) → ℝ) (hp : ∀ k, 0 ≤ P k) :
    Summable (fun k => Real.exp (-energy k - P k)) := by
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ (hasSum_energy n).summable
  intro k
  exact Real.exp_le_exp.mpr (sub_le_self _ (hp k))

theorem theta_bounds {n : ℕ} (P : (Fin n → ℤ) → ℝ) (hp : ∀ k, 0 ≤ P k) (h0 : P 0 = 0) :
    1 ≤ ∑' k, Real.exp (-energy k - P k) ∧
    ∑' k, Real.exp (-energy k - P k) ≤ a₀ ^ n := by
  have hs := summable_penalty P hp
  constructor
  · simpa [energy, h0] using hs.le_tsum (0 : Fin n → ℤ) (fun k _ => (Real.exp_pos _).le)
  · rw [← (hasSum_energy n).tsum_eq]
    exact hs.tsum_le_tsum (fun k => Real.exp_le_exp.mpr (sub_le_self _ (hp k)))
      (hasSum_energy n).summable

abbrev Cube (n : ℕ) := Fin n → Bool

private def bit : Bool → ℤ
  | false => 0
  | true => 1

def difference {n : ℕ} (p : Cube n × Cube n) (i : Fin n) : ℤ :=
  bit (p.1 i) - bit (p.2 i)

private theorem recover_bits (a b c d : Bool)
    (h : bit a - bit b = bit c - bit d)
    (hz : bit a - bit b = 0 → a = c) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bit] at *

/-- An ordered pair with fixed difference has at most two choices at each zero
coordinate and exactly one at each nonzero coordinate. -/
private theorem difference_fiber {n : ℕ} (s : Finset (Cube n × Cube n)) (k : Fin n → ℤ)
    (he : ∀ p ∈ s, difference p = k) (hne : s.Nonempty) :
    (s.card : ℝ) ≤ Real.exp ((n : ℝ) - energy k) := by
  classical
  let Z := univ.filter (fun i => k i = 0)
  let encode (p : s) (i : Z) := p.val.1 i.val
  have inj : Function.Injective encode := by
    intro p q hpq
    have same (i : Fin n) : p.val.1 i = q.val.1 i ∧ p.val.2 i = q.val.2 i := by
      have ep := congrFun (he p p.property) i
      have eq := congrFun (he q q.property) i
      apply recover_bits _ _ _ _ (ep.trans eq.symm)
      intro hz
      have iz : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ep.symm.trans hz⟩
      exact congrFun hpq ⟨i, iz⟩
    exact Subtype.ext (Prod.ext (funext fun i => (same i).1) (funext fun i => (same i).2))
  have hcard : s.card ≤ 2 ^ Z.card := by
    simpa using Fintype.card_le_of_injective encode inj
  obtain ⟨p,hp⟩ := hne
  have single (a b : Bool) :
      ((bit a - bit b : ℤ) : ℝ)^2 + (if bit a - bit b = 0 then (1 : ℝ) else 0) = 1 := by
    cases a <;> cases b <;> norm_num [bit]
  have every (i : Fin n) : (k i : ℝ)^2 + (if k i = 0 then (1 : ℝ) else 0) = 1 := by
    rw [← he p hp]
    exact single _ _
  have cardZ : (Z.card : ℝ) = ∑ i, if k i = 0 then (1 : ℝ) else 0 := by
    rw [show Z = univ.filter (fun i => k i = 0) from rfl, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : k i = 0 <;> simp [hi]
  have henergy : energy k + Z.card = (n : ℝ) := by
    rw [energy, cardZ, ← Finset.sum_add_distrib]
    simp_rw [every]
    simp
  have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    (s.card : ℝ) ≤ 2 ^ Z.card := by exact_mod_cast hcard
    _ ≤ (Real.exp 1) ^ Z.card := pow_le_pow_left₀ (by norm_num) ht _
    _ = Real.exp ((n : ℝ) - energy k) := by
      rw [← Real.exp_nat_mul]; congr 1; linarith

/-- At least the square of the number of cube points divided by the number
of bins occur as ordered pairs with a common bin. -/
private theorem collision_count {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (tag : Cube n → B) :
    (4:ℝ)^n ≤ Fintype.card B *
      ((univ.filter (fun p : Cube n × Cube n => tag p.1 = tag p.2)).card : ℝ) := by
  classical
  let cells (b : B) := univ.filter (fun x : Cube n => tag x = b)
  let s := univ.filter (fun p : Cube n × Cube n => tag p.1 = tag p.2)
  have total : ∑ b, (cells b).card = 2^n := by
    simpa [cells] using Finset.sum_card_fiberwise_eq_card_filter
      (univ : Finset (Cube n)) (univ : Finset B) tag
  have squares : s.card = ∑ b, (cells b).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Cube n × Cube n => tag p.1)
      (t := univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro b _
    have iden : s.filter (fun p => tag p.1 = b) = cells b ×ˢ cells b := by
      ext p
      simp only [s, cells, mem_product, mem_filter, mem_univ, true_and]
      grind
    rw [iden, card_product, pow_two]
  have ht : ∑ b, ((cells b).card : ℝ) = (2:ℝ)^n := by exact_mod_cast total
  have hs : (s.card : ℝ) = ∑ b, ((cells b).card : ℝ)^2 := by exact_mod_cast squares
  have bound := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : B => (1:ℝ))
    (fun b => ((cells b).card : ℝ))
  simp only [one_mul, one_pow, ht, ← hs, sum_const, nsmul_eq_mul, mul_one,
    card_univ] at bound
  change _ ≤ _ * (s.card : ℝ)
  rw [← pow_mul, Nat.mul_comm, pow_mul] at bound
  norm_num at bound
  exact bound

/-- A binning bound for a theta series with any nonnegative penalty.
It applies to each orientation separately. -/
theorem collision_theta {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (tag : Cube n → B) (P : (Fin n → ℤ) → ℝ) (hp : ∀ k, 0 ≤ P k) (D : ℝ)
    (hD : ∀ x y, tag x = tag y → P (difference (x,y)) ≤ D) :
    (4:ℝ)^n ≤ (Fintype.card B : ℝ) * Real.exp ((n : ℝ)+D) *
      ∑' k, Real.exp (-energy k-P k) := by
  classical
  let s := univ.filter (fun p : Cube n × Cube n => tag p.1 = tag p.2)
  have upper : (s.card : ℝ) ≤ Real.exp ((n:ℝ)+D) * ∑' k, Real.exp (-energy k-P k) := by
    rw [Finset.card_eq_sum_card_image difference s, Nat.cast_sum]
    calc
      _ ≤ ∑ k ∈ s.image difference, Real.exp ((n:ℝ)+D) * Real.exp (-energy k-P k) := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨p, hps, ep⟩ := Finset.mem_image.mp hk
        have mem : p ∈ s.filter (fun p => difference p = k) :=
          mem_filter.mpr ⟨hps,ep⟩
        have hc := difference_fiber _ k (fun q hq => (mem_filter.mp hq).2) ⟨p,mem⟩
        have hpen : P k ≤ D := ep ▸ hD p.1 p.2 (mem_filter.mp hps).2
        rw [← Real.exp_add]
        exact hc.trans (Real.exp_le_exp.mpr (by linarith))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((summable_penalty P hp).sum_le_tsum _
          (fun k _ => (Real.exp_pos _).le)) (Real.exp_pos _).le
  calc
    _ ≤ (Fintype.card B : ℝ) * (s.card : ℝ) := collision_count tag
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left upper (by positivity)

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

theorem theta_gram_bounds {r n : ℕ} (V : Matrix (Fin r) (Fin n) ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    1 ≤ theta (1 + γ • (V.transpose * V)) ∧ theta (1 + γ • (V.transpose * V)) ≤ a₀^n := by
  rw [theta_gram]
  apply theta_bounds
  · intro k
    exact mul_nonneg hγ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · simp [penalty, Matrix.mulVec, dotProduct]

theorem rotate_gram {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℝ) (γ : ℝ) (R : Orthogonal n) :
    R.val.transpose * (1 + γ • (M.transpose * M)) * R.val =
      1 + γ • ((M * R.val).transpose * (M * R.val)) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp R.property,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem row_energy_rotate {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℝ) (R : Orthogonal n)
    (i : Fin r) : ∑ j, ((M * R.val) i j)^2 = ∑ j, (M i j)^2 := by
  have gram : (M * R.val) * (M * R.val).transpose = M * M.transpose := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.val,
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.property, Matrix.one_mul]
  have diag := congrArg (fun A : Matrix (Fin r) (Fin r) ℝ => A i i) gram
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using diag

private def project {n : ℕ} (v : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ j, v j * (bit (x j) : ℝ)

private theorem project_abs {n : ℕ} (v : Fin n → ℝ) (hv : ∑ j, (v j)^2 ≤ n)
    (x : Cube n) : |project v x| ≤ n := by
  have single (a : ℝ) (b : Bool) : |a * (bit b : ℝ)| ≤ (a^2+1)/2 := by
    cases b
    · simp [bit]; positivity
    · simp [bit]; nlinarith [sq_nonneg (|a|-1), sq_abs a]
  calc
    |project v x| ≤ ∑ j, |v j * (bit (x j) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ((v j)^2+1)/2 := Finset.sum_le_sum fun j _ => single _ _
    _ ≤ n := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith

private theorem project_diff {n : ℕ} (v : Fin n → ℝ) (x y : Cube n) :
    (∑ j, v j * (difference (x,y) j : ℝ)) = project v x - project v y := by
  simp [difference, project, mul_sub, Finset.sum_sub_distrib]

/-- A positive integer mesh controls the cardinality of the bins and
the energy error separately. -/
theorem boxed_gram {r n L : ℕ} (V : Matrix (Fin r) (Fin n) ℝ)
    (hV : ∀ i, ∑ j, (V i j)^2 ≤ n) (hL : 0 < L) (γ : ℝ) (hγ : 0 ≤ γ) :
    (4:ℝ)^n ≤ ((2:ℝ) * n * L + 1)^r * Real.exp ((n:ℝ) + γ*r/(L:ℝ)^2) *
      theta (1 + γ • (V.transpose * V)) := by
  classical
  let a : ℤ := (n:ℤ)*L
  let bins := Finset.Icc (-a) a
  let tag (x : Cube n) (i : Fin r) : bins := ⟨⌊(L:ℝ) * project (V i) x⌋, by
    have h := abs_le.mp (project_abs _ (hV i) x)
    have L0 : (0:ℝ) ≤ L := by positivity
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      dsimp [a]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h.1 L0]
    · have hu : (L:ℝ) * project (V i) x ≤ (a:ℝ) := by
        dsimp [a]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left h.2 L0]
      simpa using Int.floor_mono hu⟩
  have small (x y : Cube n) (h : tag x = tag y) (i : Fin r) :
      |project (V i) x - project (V i) y| ≤ 1/(L:ℝ) := by
    have e : ⌊(L:ℝ)*project (V i) x⌋ = ⌊(L:ℝ)*project (V i) y⌋ :=
      congrArg Subtype.val (congrFun h i)
    have cx := Int.floor_le ((L:ℝ)*project (V i) x)
    have dx := Int.lt_floor_add_one ((L:ℝ)*project (V i) x)
    have cy := Int.floor_le ((L:ℝ)*project (V i) y)
    have dy := Int.lt_floor_add_one ((L:ℝ)*project (V i) y)
    rw [e] at cx dx
    apply abs_le.mpr
    have pos : (0:ℝ)<L := by exact_mod_cast hL
    constructor
    · rw [← neg_div, div_le_iff₀ pos]; nlinarith
    · rw [le_div_iff₀ pos]; nlinarith
  have hpen : ∀ x y, tag x = tag y → penalty V γ (difference (x,y)) ≤ γ*r/(L:ℝ)^2 := by
    intro x y h
    have hs : ∑ i, (V.mulVec (fun j => (difference (x,y) j : ℝ)) i)^2 ≤
        ∑ _i : Fin r, (1/(L:ℝ))^2 := by
      apply Finset.sum_le_sum
      intro i _
      change (∑ j, V i j * (difference (x,y) j : ℝ))^2 ≤ _
      rw [project_diff, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (small x y h i) 2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc
      _ ≤ γ * ((r:ℝ)*(1/(L:ℝ))^2) := mul_le_mul_of_nonneg_left hs hγ
      _ = _ := by ring
  have hcard : (Fintype.card (Fin r → bins) : ℝ) = (2*(n:ℝ)*L+1)^r := by
    have hc : bins.card = 2*n*L+1 := by
      rw [show bins = Finset.Icc (-a) a from rfl, Int.card_Icc]
      have eq : a+1- -a = ((2*n*L+1 : ℕ):ℤ) := by dsimp [a]; ring
      rw [eq, Int.toNat_natCast]
    simp [hc]
  rw [theta_gram, ← hcard]
  exact collision_theta tag (penalty V γ)
    (fun k => mul_nonneg hγ (Finset.sum_nonneg fun i _ => sq_nonneg _)) _ hpen

local instance (n : ℕ) : MeasurableSpace (Orthogonal n) := borel _
local instance (n : ℕ) : BorelSpace (Orthogonal n) := ⟨rfl⟩

private theorem compact_orthogonal (n : ℕ) : CompactSpace (Orthogonal n) := by
  change CompactSpace (↥(Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)))
  apply isCompact_iff_compactSpace.mp
  let K : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (-1:ℝ) 1))
  have compact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  apply compact.of_isClosed_subset
  · have he : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
        {A | A*A.transpose = 1} :=
      Set.ext fun _ => Matrix.mem_orthogonalGroup_iff (Fin n) ℝ
    rw [he]
    apply isClosed_eq _ continuous_const
    fun_prop
  · intro A hA i _ j _
    have gram := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) gram
    have hsum : ∑ a, (A i a)^2 = 1 := by
      simpa [Matrix.mul_apply, pow_two] using hi
    have hle : (A i j)^2 ≤ 1 := hsum ▸
      Finset.single_le_sum (f := fun a => (A i a)^2) (fun a _ => sq_nonneg _) (mem_univ j)
    constructor <;> nlinarith [sq_nonneg (A i j + 1), sq_nonneg (A i j - 1)]

/-- The normalized Haar measures required in the conjecture exist in every dimension. -/
theorem normalized_haar :
    ∃ μ : (n : ℕ) → Measure (Orthogonal n),
      ∀ n, (μ n).IsHaarMeasure ∧ IsProbabilityMeasure (μ n) := by
  let (n : ℕ) : CompactSpace (Orthogonal n) := compact_orthogonal n
  let μ (n : ℕ) : Measure (Orthogonal n) :=
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Orthogonal n))
  refine ⟨μ, fun n => ⟨?_, ?_⟩⟩
  · dsimp [μ]; infer_instance
  · constructor
    exact Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Orthogonal n)))

theorem gram_continuous {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous fun R : Orthogonal n => theta (R.val.transpose * (1+γ • (M.transpose*M))*R.val) := by
  simp_rw [rotate_gram, theta_gram]
  refine continuous_tsum (u := fun k => Real.exp (-energy k)) ?_ (hasSum_energy n).summable ?_
  · intro k
    have row (i : Fin r) (j : Fin n) :
        Continuous fun R : Orthogonal n => (M*R.val) i j := by
      change Continuous fun R : Orthogonal n => ∑ l, M i l * R.val l j
      exact continuous_finsetSum _ fun l _ =>
        continuous_const.mul ((continuous_apply_apply l j).comp continuous_subtype_val)
    apply Real.continuous_exp.comp
    apply Continuous.sub continuous_const
    apply Continuous.mul continuous_const
    apply continuous_finsetSum
    intro i _
    change Continuous fun R : Orthogonal n => (∑ j, (M*R.val) i j * (k j:ℝ))^2
    exact (continuous_finsetSum Finset.univ fun j _ =>
      (row i j).mul (continuous_const (y := (k j:ℝ)))).pow 2
  · intro k R
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact sub_le_self _ (mul_nonneg hγ (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- A pointwise lower bound survives normalized averaging. -/
theorem gram_average_lower {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℝ)
    {γ z : ℝ} (hγ : 0 ≤ γ) (μ : Measure (Orthogonal n)) [IsProbabilityMeasure μ]
    (h : ∀ R : Orthogonal n, z ≤ theta (R.val.transpose * (1+γ • (M.transpose*M))*R.val)) :
    z ≤ orthogonalAverage μ (1 + γ • (M.transpose * M)) := by
  let f (R : Orthogonal n) := theta (R.val.transpose * (1+γ • (M.transpose*M))*R.val)
  have bounds (R : Orthogonal n) : 1 ≤ f R ∧ f R ≤ a₀^n := by
    dsimp [f]
    rw [rotate_gram]
    exact theta_gram_bounds _ hγ
  have hf : Integrable f μ := (integrable_const (a₀^n)).mono'
    (gram_continuous M hγ).aestronglyMeasurable (Filter.Eventually.of_forall fun R => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith [(bounds R).1] : 0 ≤ f R)] using (bounds R).2)
  have result := integral_mono (μ := μ) (integrable_const z) hf (show (fun _ => z) ≤ f from h)
  simpa [orthogonalAverage, f] using result

theorem a₀_pos : 0 < a₀ := by
  have h := summable_weight.le_tsum (0 : ℤ) (fun k _ => (Real.exp_pos _).le)
  have h1 : 1 ≤ a₀ := by simpa [weight, a₀] using h
  linarith

private theorem log_factor {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) (G : ℝ) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
      (m:ℝ)*Real.log n ≤ ξ*n →
      (m:ℝ)*(Real.log (2*(n:ℝ)+1)+G) ≤ (ξ+δ)*n := by
  let K := G+Real.log 3
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hlim (ξ*K/δ))
  refine ⟨max N 1, ?_⟩
  intro n m hn band
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have npos : (0:ℝ) < n := by linarith
  have log_bound : Real.log (2*(n:ℝ)+1) ≤ Real.log (n:ℝ)+Real.log 3 := by
    rw [← Real.log_mul npos.ne' (by norm_num : (3:ℝ)≠0)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hcut := hN n (le_trans (le_max_left _ _) hn)
  have hcut' : ξ*K ≤ δ*Real.log n := by
    have hx := (div_le_iff₀ hδ).mp hcut
    linarith
  have mk : (m:ℝ)*K ≤ δ*n := by
    apply le_of_mul_le_mul_left (a := ξ) (by
      calc
        ξ*((m:ℝ)*K) = (m:ℝ)*(ξ*K) := by ring
        _ ≤ (m:ℝ)*(δ*Real.log n) := mul_le_mul_of_nonneg_left hcut' (by positivity)
        _ = δ*((m:ℝ)*Real.log n) := by ring
        _ ≤ δ*(ξ*n) := mul_le_mul_of_nonneg_left band hδ.le
        _ = ξ*(δ*n) := by ring) hξ
  have := mul_le_mul_of_nonneg_left log_bound (show (0:ℝ) ≤ (m:ℝ) from by positivity)
  dsimp [K] at mk
  nlinarith

/-- Throughout this range every sign matrix satisfies the theta inequality, for
every fixed nonnegative coupling and every probability measure on the rotations. -/
theorem low_aspect {ξ : ℝ} (hξ : 0 < ξ) (hcut : ξ < Real.log 4 - 1) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ C < a₀ ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
      (m:ℝ)*Real.log n ≤ ξ*n → ∀ M : Matrix (Fin m) (Fin n) ℝ,
      (∀ i, ∑ j, (M i j)^2 ≤ n) → ∀ μ : Measure (Orthogonal n), IsProbabilityMeasure μ →
      theta (1+γ • (M.transpose*M)) ≤ C^n * orthogonalAverage μ (1+γ • (M.transpose*M)) := by
  let δ := (Real.log 4 - 1 - ξ)/2
  have dpos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N,hN⟩ := log_factor hξ dpos γ
  refine ⟨a₀*Real.exp (-δ), mul_pos a₀_pos (Real.exp_pos _), ?_, N, ?_⟩
  · exact mul_lt_of_lt_one_right a₀_pos (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr dpos))
  intro n m hn band M rows μ hμ
  let _ := hμ
  let K := (2*(n:ℝ)+1)^m*Real.exp ((n:ℝ)+γ*m)
  have Kpos : 0 < K := by dsimp [K]; positivity
  have hs : K*Real.exp ((n:ℝ)*δ) ≤ (4:ℝ)^n := by
    have base : 0 < 2*(n:ℝ)+1 := by positivity
    have poweq : (2*(n:ℝ)+1)^m = Real.exp ((m:ℝ)*Real.log (2*(n:ℝ)+1)) := by
      rw [Real.exp_nat_mul, Real.exp_log base]
    dsimp [K]
    rw [poweq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_log (by norm_num : (0:ℝ)<4),
      ← Real.exp_nat_mul, Real.exp_le_exp]
    have hbound := hN n m hn band
    have identity : (1+ξ+2*δ) = Real.log 4 := by dsimp [δ]; ring
    nlinarith [congrArg (fun y : ℝ => y*(n:ℝ)) identity]
  have low (R : Orthogonal n) : Real.exp ((n:ℝ)*δ) ≤
      theta (R.val.transpose*(1+γ • (M.transpose*M))*R.val) := by
    have hb := boxed_gram (L := 1) (M*R.val)
      (fun i => (row_energy_rotate M R i).le.trans (rows i)) (by decide) γ hγ
    rw [rotate_gram]
    apply le_of_mul_le_mul_left (a := K) _ Kpos
    exact hs.trans (by simpa [K] using hb)
  have av := gram_average_lower M hγ μ low
  have scale : (a₀*Real.exp (-δ))^n * Real.exp ((n:ℝ)*δ) = a₀^n := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    rw [show (n:ℝ)* -δ+(n:ℝ)*δ=0 by ring, Real.exp_zero, mul_one]
  calc
    _ ≤ a₀^n := (theta_gram_bounds M hγ).2
    _ = (a₀*Real.exp (-δ))^n * Real.exp ((n:ℝ)*δ) := scale.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left av (pow_nonneg (mul_nonneg a₀_pos.le (Real.exp_pos _).le) _)

theorem sign_rows {r n : ℕ} (E : Ensemble) (seed : Fin (seedCount E r n) → Bool) :
    ∀ i : Fin r, ∑ j, (signMatrix E seed i j)^2 ≤ n := by
  intro i
  have term (j : Fin n) : (signMatrix E seed i j)^2 = 1 := by
    unfold signMatrix
    split <;> norm_num
  simp_rw [term]
  simp

/-- Every orientation of the all-ones spike obeys this finite lower bound.
The number of rows enters only through a polynomial factor even when it grows. -/
theorem rank_one_lower {m n : ℕ} (hm : m ≤ n) (γ : ℝ) (hγ : 0 ≤ γ) (R : Orthogonal n) :
    let V : Matrix (Fin 1) (Fin n) ℝ := fun _ _ => 1
    (4:ℝ)^n ≤ (2*(n:ℝ)*(n+1)+1)*Real.exp ((n:ℝ)+γ) *
      theta (R.val.transpose*(1+(γ*m) • (V.transpose*V))*R.val) := by
  intro V
  have rows : ∀ i, ∑ j, ((V*R.val) i j)^2 ≤ n := by
    intro i
    rw [row_energy_rotate]; simp [V]
  have hb := boxed_gram (L := n+1) (V*R.val) rows (by omega) (γ*m) (mul_nonneg hγ (by positivity))
  rw [rotate_gram]
  simp only [Nat.cast_add, Nat.cast_one, pow_one, mul_one] at hb
  have frac : γ*(m:ℝ)/((n:ℝ)+1)^2 ≤ γ := by
    rw [div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hγ
    have mn : (m:ℝ) ≤ n := by exact_mod_cast hm
    nlinarith [sq_nonneg (n:ℝ), (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have th := (theta_gram_bounds (V*R.val) (mul_nonneg hγ (show (0:ℝ) ≤ m from by positivity))).1
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)

end OMA.ThetaRotation

open OMA.S_mo_248014 OMA.ThetaRotation

theorem OMA.solution : OMA.R_mo_248014_R1.H1 := by
  obtain ⟨μ,hμ⟩ := normalized_haar
  refine ⟨μ,hμ,?_,?_⟩
  · intro n m γ hγ M
    let _ := (hμ n).2
    apply gram_average_lower M hγ (μ n)
    intro R
    rw [rotate_gram]
    exact (theta_gram_bounds _ hγ).1
  · intro ξ hξ hcut γ hγ
    obtain ⟨B,hB,hBa,N,hN⟩ := low_aspect hξ hcut γ hγ
    exact ⟨B,hB,hBa,N,fun n m hn band E s =>
      hN n m hn band (signMatrix E s) (sign_rows E s) (μ n) (hμ n).2⟩
