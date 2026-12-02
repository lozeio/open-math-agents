import OMAReductions.R_mo_248014_R1
import Mathlib

/-!
# Truncating Toeplitz matrices and conditioning circulant matrices

Source: https://mathoverflow.net/questions/248014, Dierk Bormann.
Formal statement: @dmooney.

Removing square terms increases the theta sum for each lattice vector.
The last r Toeplitz rows use the initial r+n-1 independent seed entries.
Embedding the circulant signs into the longer Toeplitz seed loses a factor
of at most 2^(m-1) in the expected theta sum.
-/

open Finset Matrix MeasureTheory Filter
open scoped BigOperators Topology

namespace OMA.ThetaStructure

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

theorem a₀_pos : 0 < a₀ := by
  have h := summable_weight.le_tsum (0 : ℤ) (fun k _ => (Real.exp_pos _).le)
  have h1 : 1 ≤ a₀ := by simpa [weight, a₀] using h
  linarith

end OMA.ThetaStructure

open Finset Matrix MeasureTheory Filter
open scoped BigOperators Topology

namespace OMA.ThetaStructure

open OMA.S_mo_248014

noncomputable def value {m n : ℕ} (E : Ensemble) (γ : ℝ)
    (seed : Fin (seedCount E m n) → Bool) : ℝ :=
  let M : Matrix (Fin m) (Fin n) ℝ := signMatrix E seed
  theta (1+γ • (M.transpose*M))

noncomputable def ensembleMean (E : Ensemble) (m n : ℕ) (γ : ℝ) : ℝ :=
  (∑ seed, value (m:=m) (n:=n) E γ seed) / (2:ℝ)^(seedCount E m n)

private theorem value_nonneg {m n} (E : Ensemble) {γ : ℝ} (hγ : 0 ≤ γ) (seed) :
    0 ≤ value (m:=m) (n:=n) E γ seed :=
  zero_le_one.trans (theta_gram_bounds (signMatrix E seed) hγ).1

private def seedRestrict {a b : ℕ} (h : a ≤ b) (s : Fin b → Bool) (i : Fin a) : Bool :=
  s ⟨i.val, lt_of_lt_of_le i.isLt h⟩

private def splitSeed (a b : ℕ) : (Fin (a+b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun s := (fun i => s (Fin.castAdd b i), fun j => s (Fin.natAdd a j))
  invFun p := Fin.addCases p.1 p.2
  left_inv s := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv p := by ext <;> simp

private theorem average_restrict {a b : ℕ} (h : a ≤ b) (f : (Fin a → Bool) → ℝ) :
    (∑ s : Fin b → Bool, f (seedRestrict h s))/(2:ℝ)^b =
      (∑ s : Fin a → Bool, f s)/(2:ℝ)^a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have eqf (s : Fin (a+d) → Bool) : seedRestrict h s = ((splitSeed a d) s).1 := rfl
  simp_rw [eqf]
  rw [(splitSeed a d).sum_comp (fun p => f p.1), Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

/-- Restrict a Toeplitz matrix to its final rows. The seed entries used there
form the initial segment of an independent uniform Toeplitz seed. -/
theorem toeplitz_truncate {r m n : ℕ} (hr : r ≤ m) (γ : ℝ) (hγ : 0 ≤ γ) :
    ensembleMean .toeplitz m n γ ≤ ensembleMean .toeplitz r n γ := by
  classical
  have hd : r+n-1 ≤ m+n-1 := by omega
  let e : Fin r ↪ Fin m :=
    ⟨fun i => ⟨m-r+i.val, by omega⟩, fun i j h => Fin.ext (by
      have eq := congrArg Fin.val h
      dsimp at eq; omega)⟩
  have point (s : Fin (m+n-1) → Bool) :
      value (m:=m) (n:=n) .toeplitz γ s ≤
        value (m:=r) (n:=n) .toeplitz γ (seedRestrict hd s) := by
    let A : Matrix (Fin m) (Fin n) ℝ := signMatrix .toeplitz s
    let B : Matrix (Fin r) (Fin n) ℝ := signMatrix .toeplitz (seedRestrict hd s)
    have row (i : Fin r) (j : Fin n) : B i j = A (e i) j := by
      dsimp [A,B,signMatrix,seedIndex,seedRestrict,e]
      congr 2
      apply congrArg s
      apply Fin.ext
      change j.val+(r-1-i.val) = j.val+(m-1-(m-r+i.val))
      omega
    have hp (k : Fin n → ℤ) : penalty B γ k ≤ penalty A γ k := by
      apply mul_le_mul_of_nonneg_left _ hγ
      let f (i : Fin m) := (A.mulVec (fun j => (k j:ℝ)) i)^2
      calc
        _ = ∑ i : Fin r, f (e i) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [f,Matrix.mulVec,dotProduct]
          simp_rw [row]
        _ = ∑ i ∈ univ.map e, f i := (Finset.sum_map univ e f).symm
        _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => sq_nonneg _)
    change theta (1+γ • (A.transpose*A)) ≤ theta (1+γ • (B.transpose*B))
    rw [theta_gram, theta_gram]
    apply (summable_penalty (penalty A γ) (fun _ => mul_nonneg hγ (sum_nonneg fun _ _ => sq_nonneg _))).tsum_le_tsum
    · intro k
      exact Real.exp_le_exp.mpr (sub_le_sub_left (hp k) _)
    · exact summable_penalty (penalty B γ) (fun _ => mul_nonneg hγ (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ (∑ s : Fin (m+n-1) → Bool, value (m:=r) (n:=n) .toeplitz γ (seedRestrict hd s)) /
        (2:ℝ)^(m+n-1) := div_le_div_of_nonneg_right (sum_le_sum fun s _ => point s) (by positivity)
    _ = _ := average_restrict hd _

/-- A circulant seed is a Toeplitz seed conditioned on m-1 repeated signs.
A nonnegative unnormalized sum can only gain when the conditioning is removed. -/
theorem circulant_toeplitz {m n : ℕ} (hm : 0 < m) (hmn : m < n) (γ : ℝ) (hγ : 0 ≤ γ) :
    ensembleMean .circulant m n γ ≤ (2:ℝ)^(m-1)*ensembleMean .toeplitz m n γ := by
  classical
  have hn : 0 < n := by omega
  let embed (s : Fin n → Bool) (j : Fin (m+n-1)) : Bool :=
    s ⟨(j.val+n-(m-1))%n, Nat.mod_lt _ hn⟩
  have inj : Function.Injective embed := by
    intro s u e
    funext j
    let a : Fin (m+n-1) := ⟨j.val+(m-1), by omega⟩
    have h := congrFun e a
    have idx : (⟨(a.val+n-(m-1))%n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
      apply Fin.ext
      dsimp [a]
      rw [show j.val+(m-1)+n-(m-1)=j.val+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    simpa only [embed,idx] using h
  have matrixeq (s : Fin n → Bool) :
      (signMatrix .toeplitz (embed s) : Matrix (Fin m) (Fin n) ℝ) = signMatrix .circulant s := by
    funext i j
    dsimp [signMatrix,seedIndex,embed]
    have hi : i.val%n=i.val := Nat.mod_eq_of_lt (lt_trans i.isLt hmn)
    have hidx : j.val+(m-1-i.val)+n-(m-1) = j.val+n-i.val := by omega
    congr 2
    apply congrArg s
    apply Fin.ext
    dsimp
    rw [hi,hidx]
  let f (s : Fin (m+n-1) → Bool) := value (m:=m) (n:=n) .toeplitz γ s
  have sumBound : (∑ s : Fin n → Bool, value (m:=m) (n:=n) .circulant γ s) ≤ ∑ z, f z := by
    calc
      _ = ∑ s : Fin n → Bool, f (embed s) := by
        apply sum_congr rfl
        intro s _
        dsimp only [f, value]
        rw [matrixeq]
      _ = ∑ z ∈ univ.image embed, f z := (Finset.sum_image (fun x _ y _ h => inj h)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => value_nonneg .toeplitz hγ z)
  change _/(2:ℝ)^n ≤ _*(_/(2:ℝ)^(m+n-1))
  rw [show (2:ℝ)^(m+n-1) = (2:ℝ)^(m-1)*2^n by
    rw [show m+n-1=(m-1)+n by omega, pow_add]]
  have eq (a : ℝ) : (2:ℝ)^(m-1)*(a/((2:ℝ)^(m-1)*2^n))=a/2^n := by field_simp
  rw [eq]
  exact div_le_div_of_nonneg_right sumBound (by positivity)

end OMA.ThetaStructure

open OMA.S_mo_248014 OMA.ThetaStructure Finset

theorem OMA.solution : OMA.R_mo_248014_R1.H3 := by
  intro r m n hm hr hmn γ hγ E hE
  change ensembleMean E m n γ ≤ (2:ℝ)^(m-1)*ensembleMean .toeplitz r n γ
  have cut := toeplitz_truncate (n:=n) hr γ hγ
  cases E with
  | general => exact (hE rfl).elim
  | circulant =>
    exact (circulant_toeplitz hm hmn γ hγ).trans (mul_le_mul_of_nonneg_left cut (by positivity))
  | toeplitz =>
    have hn0 : 0 ≤ ensembleMean .toeplitz r n γ := by
      apply div_nonneg _ (by positivity)
      exact sum_nonneg fun s _ => tsum_nonneg (fun _ => (Real.exp_pos _).le)
    exact cut.trans (le_mul_of_one_le_left hn0 (one_le_pow₀ (by norm_num)))
