import OMAReductions.R_mo_248014_R1
import Mathlib

/-!
# Independent random signs give an exponential saving

Source: https://mathoverflow.net/questions/248014, Dierk Bormann.
Formal statement: @dmooney.

The theta mean factors into independent row weights. For a lattice vector
with s coordinates equal to 1, a binomial concentration estimate bounds
one row weight by sqrt(2) times the one-dimensional Gaussian sum divided
by sqrt(s+1). Exponential tilting bounds the mass of vectors with few
such coordinates. The probability in the question can be taken as one half.
-/

open Finset Matrix MeasureTheory Filter
open scoped BigOperators Topology

namespace OMA.ThetaIndependent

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

end OMA.ThetaIndependent

open Finset Matrix MeasureTheory Filter
open scoped BigOperators Topology

namespace OMA.ThetaIndependent

open OMA.S_mo_248014

/-- An elementary upper bound for the middle binomial coefficient. -/
private theorem central_sq (t : ℕ) :
    (t.centralBinom : ℝ)^2 * ((t:ℝ)+1) ≤ (16:ℝ)^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have step : ((t:ℝ)+1)*((t+1).centralBinom:ℝ) =
        2*(2*(t:ℝ)+1)*t.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ t
    have poly : (2*(2*(t:ℝ)+1))^2*((t:ℝ)+2) ≤ 16*((t:ℝ)+1)^3 := by
      nlinarith [(Nat.cast_nonneg t : 0 ≤ (t:ℝ))]
    push_cast
    apply le_of_mul_le_mul_left (a := ((t:ℝ)+1)^2) _ (by positivity)
    calc
      ((t:ℝ)+1)^2 * (((t+1).centralBinom:ℝ)^2 * ((t:ℝ)+1+1)) =
          (((t:ℝ)+1)*((t+1).centralBinom:ℝ))^2*((t:ℝ)+2) := by ring
      _ = (2*(2*(t:ℝ)+1))^2*((t:ℝ)+2)*(t.centralBinom:ℝ)^2 := by rw [step]; ring
      _ ≤ 16*((t:ℝ)+1)^3*(t.centralBinom:ℝ)^2 :=
        mul_le_mul_of_nonneg_right poly (sq_nonneg _)
      _ = (16*((t:ℝ)+1)^2)*((t.centralBinom:ℝ)^2*((t:ℝ)+1)) := by ring
      _ ≤ (16*((t:ℝ)+1)^2)*(16:ℝ)^t := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- Uniform local bound for a fair binomial distribution of arbitrary order. -/
theorem choose_square_bound (n k : ℕ) :
    (n.choose k : ℝ)^2*((n:ℝ)+1) ≤ 2*(4:ℝ)^n := by
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' n
  · subst n
    have h : ((2*t).choose k:ℝ) ≤ (t.centralBinom:ℝ) := by
      exact_mod_cast Nat.choose_le_centralBinom k t
    push_cast
    rw [pow_mul, show (4:ℝ)^2=16 by norm_num]
    have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ (2*t).choose k from by positivity) h 2
    have h1 := mul_le_mul_of_nonneg_right hsq (show (0:ℝ) ≤ 2*t+1 from by positivity)
    nlinarith [central_sq t, sq_nonneg (t.centralBinom:ℝ)]
  · subst n
    have hmid : (2*t+1).choose k ≤ (2*t+1).choose t := by
      simpa [show (2*t+1)/2 = t by omega] using Nat.choose_le_middle k (2*t+1)
    have hsym : (2*t+1).choose (t+1) = (2*t+1).choose t := by
      have hs := Nat.choose_symm (show t+1 ≤ 2*t+1 by omega)
      simpa [show 2*t+1-(t+1)=t by omega] using hs.symm
    have hcent : (t+1).centralBinom = 2*(2*t+1).choose t := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2*(t+1)=2*t+1+1 by omega,
        Nat.choose_succ_succ, hsym]
      omega
    have hh : 2*((2*t+1).choose k:ℝ) ≤ ((t+1).centralBinom:ℝ) := by
      exact_mod_cast (hcent ▸ (Nat.mul_le_mul_left 2 hmid) :
        2*(2*t+1).choose k ≤ (t+1).centralBinom)
    have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*((2*t+1).choose k:ℝ) from by positivity) hh 2
    have h1 := mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ (t:ℝ)+2 from by positivity)
    have h2 := central_sq (t+1)
    push_cast at h2 ⊢
    rw [pow_succ (4:ℝ) (2*t), pow_mul (4:ℝ) 2 t, show (4:ℝ)^2=16 by norm_num]
    rw [pow_succ (16:ℝ) t] at h2
    nlinarith [sq_nonneg ((2*t+1).choose k:ℝ)]

def signedDot {n : ℕ} (k : Fin n → ℤ) (x : Cube n) : ℤ :=
  ∑ j, if x j then k j else -k j

noncomputable def rowWeight {n : ℕ} (k : Fin n → ℤ) : ℝ :=
  (∑ x : Cube n, weight (signedDot k x)) / (2:ℝ)^n

private def positiveBits {α : Type*} [Fintype α] (s : α → Bool) : Finset α :=
  univ.filter (fun j => s j = true)

private theorem positive_inj {α : Type*} [Fintype α] : Function.Injective (@positiveBits α _) := by
  intro x y h
  funext i
  have eq : (x i = true) ↔ (y i = true) := by
    simpa [positiveBits] using (show i ∈ positiveBits x ↔ i ∈ positiveBits y from h ▸ Iff.rfl)
  exact Bool.eq_iff_iff.mpr eq

/-- Summing a discrete Gaussian along a finite map costs at most its largest fiber. -/
private theorem finite_gaussian {α : Type*} [Fintype α] (f : α → ℤ) (K : ℕ)
    (hf : ∀ z, (univ.filter (fun a => f a = z)).card ≤ K) :
    ∑ a, weight (f a) ≤ K*a₀ := by
  classical
  let I := univ.image f
  have ht : ∑ z ∈ I, ∑ a ∈ univ.filter (fun a => f a = z), weight z = ∑ a, weight (f a) := by
    exact Finset.sum_fiberwise_of_maps_to' (fun a _ => Finset.mem_image_of_mem f (mem_univ a)) _
  rw [← ht]
  calc
    _ ≤ ∑ z ∈ I, K*weight z := by
      apply Finset.sum_le_sum
      intro z _
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf z) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (summable_weight.sum_le_tsum _ (by intros; exact (Real.exp_pos _).le))
        (by positivity)

private theorem unitBlock {α : Type*} [Fintype α] [DecidableEq α] (offset : ℤ) :
    ∑ s : α → Bool, weight ((∑ i, if s i then (1:ℤ) else -1)+offset) ≤
      (Fintype.card α).choose (Fintype.card α/2) * a₀ := by
  classical
  let f (s : α → Bool) := (∑ i, if s i then (1:ℤ) else -1)+offset
  have formula (s : α → Bool) : f s = 2*((positiveBits s).card:ℤ)-Fintype.card α+offset := by
    have each (i : α) : (if s i then (1:ℤ) else -1) =
        2*(if s i = true then (1:ℤ) else 0)-1 := by cases s i <;> decide
    have card : ((positiveBits s).card:ℤ) = ∑ i, if s i = true then (1:ℤ) else 0 := by
      rw [positiveBits, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      cases s i <;> norm_num
    simp only [f, each, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ,
      nsmul_eq_mul, mul_one, card]
  apply finite_gaussian f
  intro z
  let F := univ.filter (fun a => f a = z)
  change F.card ≤ _
  by_cases h : F.Nonempty
  · obtain ⟨s,hs⟩ := h
    let H := (univ : Finset α).powersetCard (positiveBits s).card
    have cardeq (a : F) : (positiveBits a.val).card=(positiveBits s).card := by
      have ea := (Finset.mem_filter.mp a.property).2
      have es := (Finset.mem_filter.mp hs).2
      rw [formula] at ea es
      omega
    let encode (a : F) : H := ⟨positiveBits a.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, cardeq a⟩⟩
    have hi : Function.Injective encode := fun a b e =>
      Subtype.ext (positive_inj (congrArg Subtype.val e))
    have hc := Fintype.card_le_of_injective encode hi
    have ha : F.card ≤ (Fintype.card α).choose (positiveBits s).card := by
      simpa [H,Finset.card_powersetCard] using hc
    exact ha.trans (Nat.choose_le_middle _ _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

def ones {n : ℕ} (k : Fin n → ℤ) : ℕ := (univ.filter (fun i => k i = 1)).card

theorem row_nonneg {n : ℕ} (k : Fin n → ℤ) : 0 ≤ rowWeight k := by
  unfold rowWeight
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem row_le_one {n : ℕ} (k : Fin n → ℤ) : rowWeight k ≤ 1 := by
  unfold rowWeight
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _x : Cube n, (1:ℝ) := Finset.sum_le_sum fun x _ =>
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    _ = _ := by simp [Cube]

private theorem row_peak {n : ℕ} (k : Fin n → ℤ) :
    rowWeight k ≤ ((ones k).choose (ones k/2):ℝ)*a₀ / 2^(ones k) := by
  classical
  let A := {i : Fin n // k i = 1}
  let B := {i : Fin n // k i ≠ 1}
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => k i = 1) (fun _ => Bool)
  let signA (a : A → Bool) : ℤ := ∑ j, if a j then (1:ℤ) else -1
  let signB (b : B → Bool) : ℤ := ∑ j, if b j then k j else -(k j)
  have ha : Fintype.card A = ones k := by simp [A, ones, Fintype.card_subtype]
  have hc : Fintype.card A + Fintype.card B = n := by
    simpa [A,B] using Fintype.sum_subtype_add_sum_subtype (fun i : Fin n => k i = 1)
      (fun _ => (1:ℕ))
  have split (x : Cube n) : signedDot k x = signA (e x).1 + signB (e x).2 := by
    rw [signedDot, ← Fintype.sum_subtype_add_sum_subtype (fun i : Fin n => k i=1)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (if x j.val then k j.val else -k j.val) = (if x j.val then (1:ℤ) else -1)
    rw [j.property]
  have sumBound : (∑ x : Cube n, weight (signedDot k x)) ≤
      (2:ℝ)^(Fintype.card B) * (((ones k).choose (ones k/2):ℝ)*a₀) := by
    calc
      _ = ∑ p : (A → Bool) × (B → Bool), weight (signA p.1 + signB p.2) :=
        Fintype.sum_equiv e _ _ (fun x => congrArg weight (split x))
      _ = ∑ b : B → Bool, ∑ a : A → Bool, weight (signA a + signB b) :=
        Fintype.sum_prod_type_right _
      _ ≤ ∑ _b : B → Bool, (((ones k).choose (ones k/2):ℕ):ℝ)*a₀ := by
        apply Finset.sum_le_sum
        intro b _
        simpa [ha, signA] using unitBlock (α := A) (signB b)
      _ = _ := by simp
  have pw : (2:ℝ)^n = 2^(ones k) * 2^(Fintype.card B) := by
    rw [← pow_add, ← ha, hc]
  rw [rowWeight, pw, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2^(Fintype.card B)*(((ones k).choose (ones k/2):ℝ)*a₀)) * 2^(ones k) :=
      mul_le_mul_of_nonneg_right sumBound (by positivity)
    _ = _ := by ring

/-- A row has inverse-square-root Gaussian mass once the input has many unit entries. -/
theorem row_concentration {n : ℕ} (k : Fin n → ℤ) :
    (rowWeight k)^2*((ones k:ℝ)+1) ≤ 2*a₀^2 := by
  let s := ones k
  let c : ℝ := (s.choose (s/2):ℕ)
  have peak : rowWeight k ≤ c*a₀/(2:ℝ)^s := row_peak k
  have den : (0:ℝ) < (2:ℝ)^s := by positivity
  have cb : c^2*((s:ℝ)+1) ≤ 2*(4:ℝ)^s := choose_square_bound _ _
  have four : (4:ℝ)^s = ((2:ℝ)^s)^2 := by
    rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
  have pq := pow_le_pow_left₀ (row_nonneg k) peak 2
  calc
    _ ≤ (c*a₀/(2:ℝ)^s)^2*((s:ℝ)+1) := mul_le_mul_of_nonneg_right pq (by positivity)
    _ = (a₀^2*(c^2*((s:ℝ)+1))) / ((2:ℝ)^s)^2 := by ring
    _ ≤ 2*a₀^2 := by
      apply (div_le_iff₀ (sq_pos_of_pos den)).mpr
      rw [four] at cb
      linarith [mul_le_mul_of_nonneg_left cb (sq_nonneg a₀)]

private def seedRows (m n : ℕ) : (Fin (m*n) → Bool) ≃ (Fin m → Cube n) where
  toFun f i j := f (finProdFinEquiv (i,j))
  invFun g t := g (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  left_inv f := by
    funext t
    exact congrArg f (finProdFinEquiv.apply_symm_apply t)
  right_inv g := by funext i j; simp

noncomputable def iidMean (m n : ℕ) : ℝ :=
  (∑ seed : Fin (m*n) → Bool,
    theta (1 + (1:ℝ) • ((signMatrix .general seed : Matrix (Fin m) (Fin n) ℝ).transpose *
      signMatrix .general seed))) / (2:ℝ)^(m*n)

private theorem signedDot_cast {m n : ℕ} (seed : Fin (m*n) → Bool) (i : Fin m) (k : Fin n → ℤ) :
    ((signedDot k (seedRows m n seed i)):ℝ) =
      (signMatrix .general seed : Matrix (Fin m) (Fin n) ℝ).mulVec (fun j => (k j:ℝ)) i := by
  dsimp [signedDot, Matrix.mulVec, dotProduct, seedRows, signMatrix, seedIndex]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

/-- Average first over independent rows. The remaining lattice sum has one
factor of the same one-row Gaussian mass for each row. -/
theorem iidMean_eq (m n : ℕ) :
    iidMean m n = ∑' k : Fin n → ℤ, Real.exp (-energy k)*(rowWeight k)^m := by
  let M (seed : Fin (m*n) → Bool) : Matrix (Fin m) (Fin n) ℝ := signMatrix .general seed
  have per (k : Fin n → ℤ) (seed : Fin (m*n) → Bool) :
      Real.exp (-energy k - penalty (M seed) 1 k) =
        Real.exp (-energy k)*∏ i, weight (signedDot k (seedRows m n seed i)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    congr 1
    unfold penalty weight
    rw [one_mul, ← Real.exp_sum, Finset.sum_neg_distrib]
    simp only [signedDot_cast, M]
  have perRow (k : Fin n → ℤ) :
      (∑ seed : Fin (m*n) → Bool, ∏ i, weight (signedDot k (seedRows m n seed i))) =
        (∑ x : Cube n, weight (signedDot k x))^m := by
    rw [(seedRows m n).sum_comp (fun f => ∏ i, weight (signedDot k (f i))),
      ← Fintype.prod_sum (fun (_ : Fin m) (x : Cube n) => weight (signedDot k x))]
    simp
  have swap : (∑ seed : Fin (m*n) → Bool, ∑' k, Real.exp (-energy k - penalty (M seed) 1 k)) =
      ∑' k, ∑ seed : Fin (m*n) → Bool, Real.exp (-energy k - penalty (M seed) 1 k) :=
    (Summable.tsum_finsetSum (fun seed _ => summable_penalty _ (fun k =>
      mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) (sum_nonneg fun i _ => sq_nonneg _)))).symm
  unfold iidMean
  simp_rw [theta_gram]
  change (∑ seed : Fin (m*n) → Bool, ∑' k, Real.exp (-energy k - penalty (M seed) 1 k)) /
    (2:ℝ)^(m*n) = _
  rw [swap, ← tsum_div_const]
  apply tsum_congr
  intro k
  simp_rw [per]
  rw [← Finset.mul_sum, perRow, rowWeight, div_pow, ← pow_mul, Nat.mul_comm n m, mul_div_assoc]

noncomputable def tilted (z : ℤ) : ℝ :=
  weight z * Real.exp (if z=1 then -1 else 0)

private theorem tilted_pos (z : ℤ) : 0 < tilted z :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem tilted_le (z : ℤ) : tilted z ≤ weight z := by
  unfold tilted
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  split <;> simp

private theorem sum_tilted : Summable tilted :=
  Summable.of_nonneg_of_le (fun z => (tilted_pos z).le) tilted_le summable_weight

private theorem tilted_mass : 0 < ∑' z, tilted z ∧ (∑' z, tilted z) < a₀ := by
  constructor
  · exact (tilted_pos 0).trans_le (sum_tilted.le_tsum 0 fun j _ => (tilted_pos j).le)
  · apply sum_tilted.tsum_lt_tsum (i:=1) tilted_le _ summable_weight
    unfold tilted
    change weight 1 * Real.exp (-1) < weight 1
    exact mul_lt_of_lt_one_right (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))

private theorem tilted_product {n : ℕ} (k : Fin n → ℤ) :
    ∏ i, tilted (k i) = Real.exp (-energy k-(ones k:ℝ)) := by
  have card : ((ones k):ℝ) = ∑ i, if k i=1 then (1:ℝ) else 0 := by
    rw [ones, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : k i=1 <;> simp [h]
  have sign (i : Fin n) : (if k i = 1 then (-1:ℝ) else 0) =
      -(if k i=1 then (1:ℝ) else 0) := by split <;> norm_num
  simp only [tilted, weight, ← Real.exp_sum, sign, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Real.exp_add, energy, card, sub_eq_add_neg]

/-- Inputs containing a fixed positive density of unit coordinates yield
exponential damping over n/log n independent rows. -/
private theorem dense_damping (b η : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → η*(n:ℝ) ≤ (m:ℝ)*Real.log n →
      ∀ k : Fin n → ℤ, b*n ≤ (ones k:ℝ) → (rowWeight k)^m ≤ Real.exp (-(η/4)*n) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => Real.exp (Real.log (n:ℝ) / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (ht.atTop_div_const (by norm_num : (0:ℝ)<2))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hu (2*a₀^2/b))
  refine ⟨max N 1, ?_⟩
  intro n m hn band k dense
  have pos : 0 < (n:ℝ) := by exact_mod_cast (le_trans (le_max_right N 1) hn : 1 ≤ n)
  have cutoff : 2*a₀^2 ≤ b*Real.exp (Real.log (n:ℝ)/2) := by
    have hx := (div_le_iff₀ hb).mp (hN n (le_trans (le_max_left _ _) hn))
    linarith
  have transfer : (n:ℝ)*Real.exp (-(Real.log (n:ℝ))/2) = Real.exp (Real.log (n:ℝ)/2) := by
    conv_lhs => lhs; rw [← Real.exp_log pos]
    rw [← Real.exp_add]
    congr 1; ring
  have small : (rowWeight k)^2 ≤ Real.exp (-(Real.log (n:ℝ))/2) := by
    apply le_of_mul_le_mul_left (a := b*n) _ (mul_pos hb pos)
    calc
      _ ≤ (rowWeight k)^2*((ones k:ℝ)+1) := by
        rw [mul_comm (b*(n:ℝ))]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ 2*a₀^2 := row_concentration k
      _ ≤ _ := by rwa [mul_assoc, transfer]
  have sqexp : Real.exp (-(Real.log (n:ℝ))/4)^2 =
      Real.exp (-(Real.log (n:ℝ))/2) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have one : rowWeight k ≤ Real.exp (-(Real.log (n:ℝ))/4) := by
    rw [← sqexp] at small
    nlinarith [Real.exp_pos (-(Real.log (n:ℝ))/4), row_nonneg k]
  calc
    _ ≤ Real.exp (-(Real.log (n:ℝ))/4)^m := pow_le_pow_left₀ (row_nonneg k) one m
    _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; nlinarith

/-- The independently sampled sign ensemble has a strict exponential saving
already before division by the Haar average. -/
theorem iid_mean_saving (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ C < a₀ ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
      η*(n:ℝ) ≤ (m:ℝ)*Real.log n → 2*iidMean m n ≤ C^n := by
  let A : ℝ := ∑' z, tilted z
  obtain ⟨hA,hAa⟩ : 0 < A ∧ A < a₀ := tilted_mass
  let b := (Real.log a₀ - Real.log A)/2
  have logs : Real.log A < Real.log a₀ := Real.log_lt_log hA hAa
  have hb : 0 < b := by dsimp [b]; linarith
  let U := Real.exp b * A
  let V := Real.exp (-(η/4)) * a₀
  have Up : 0 < U := mul_pos (Real.exp_pos _) hA
  have Vp : 0 < V := mul_pos (Real.exp_pos _) a₀_pos
  have Ul : U < a₀ := by
    dsimp [U]
    conv_lhs => rhs; rw [← Real.exp_log hA]
    conv_rhs => rw [← Real.exp_log a₀_pos]
    rw [← Real.exp_add, Real.exp_lt_exp]
    dsimp [b]; linarith
  have Vl : V < a₀ := mul_lt_of_lt_one_left a₀_pos (Real.exp_lt_one_iff.mpr (by linarith))
  let B := max U V
  let C := (a₀+B)/2
  have Bp : 0 < B := Up.trans_le (le_max_left _ _)
  have Bl : B < a₀ := max_lt Ul Vl
  have BC : B < C := by dsimp [C]; linarith
  have Ca : C < a₀ := by dsimp [C]; linarith
  have ratio : 1 < C/B := (one_lt_div Bp).mpr BC
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ratio) (4:ℝ))
  obtain ⟨N₂,hN₂⟩ := dense_damping b η hb
  refine ⟨C, Bp.trans BC, Ca, max N₁ N₂, ?_⟩
  intro n m hn band
  have damping := hN₂ n m (le_trans (le_max_right _ _) hn) band
  let fast (k : Fin n → ℤ) := Real.exp (b*n)*(∏ i, tilted (k i))
  let slow (k : Fin n → ℤ) := Real.exp (-(η/4)*n)*Real.exp (-energy k)
  let w (k : Fin n → ℤ) := Real.exp (-energy k)*(rowWeight k)^m
  have hfast : HasSum fast (U^n) := by
    have h := (hasSum_words tilted sum_tilted (fun i => (tilted_pos i).le) n).mul_left (Real.exp (b*n))
    simpa only [fast, U, A, mul_pow, ← Real.exp_nat_mul, mul_comm b (n:ℝ)] using h
  have hslow : HasSum slow (V^n) := by
    have h := (hasSum_energy n).mul_left (Real.exp (-(η/4)*n))
    simpa only [slow, V, mul_pow, ← Real.exp_nat_mul, mul_comm (-(η/4)) (n:ℝ)] using h
  have hw0 : ∀ k, 0 ≤ w k := fun k => mul_nonneg (Real.exp_pos _).le (pow_nonneg (row_nonneg k) _)
  have dominate (k : Fin n → ℤ) : w k ≤ fast k+slow k := by
    have hf : 0 ≤ fast k := mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => (tilted_pos _).le)
    have hs : 0 ≤ slow k := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    by_cases hd : b*n ≤ (ones k:ℝ)
    · have small := mul_le_mul_of_nonneg_left (damping k hd) (Real.exp_pos (-energy k)).le
      have : w k ≤ slow k := by simpa only [w, slow, mul_comm (Real.exp (-energy k))] using small
      linarith
    · have r : (rowWeight k)^m ≤ 1 := pow_le_one₀ (row_nonneg k) (row_le_one k)
      have u : w k ≤ Real.exp (-energy k) := mul_le_of_le_one_right (Real.exp_pos _).le r
      have t : Real.exp (-energy k) ≤ fast k := by
        dsimp [fast]
        rw [tilted_product, ← Real.exp_add, Real.exp_le_exp]
        linarith
      linarith
  have hboth := hfast.add hslow
  have hw : Summable w := Summable.of_nonneg_of_le hw0 dominate hboth.summable
  have result : iidMean m n ≤ U^n+V^n := by
    rw [iidMean_eq, ← hboth.tsum_eq]
    exact hw.tsum_le_tsum dominate hboth.summable
  have ug : U^n ≤ B^n := pow_le_pow_left₀ Up.le (le_max_left _ _) _
  have vg : V^n ≤ B^n := pow_le_pow_left₀ Vp.le (le_max_right _ _) _
  have cap := hN₁ n (le_trans (le_max_left _ _) hn)
  rw [div_pow, le_div_iff₀ (pow_pos Bp _)] at cap
  linarith

theorem iid_probability (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ C < a₀ ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
      η*(n:ℝ) ≤ (m:ℝ)*Real.log n →
      (1:ℝ)/2 ≤ signProbability (seedCount .general m n) (fun seed =>
        let M : Matrix (Fin m) (Fin n) ℝ := signMatrix .general seed
        theta (1+(1:ℝ) • (M.transpose*M)) ≤ C^n) := by
  classical
  obtain ⟨C,hC,hCa,N,hN⟩ := iid_mean_saving η hη
  refine ⟨C,hC,hCa,N,?_⟩
  intro n m hn band
  let f (seed : Fin (m*n) → Bool) :=
    let M : Matrix (Fin m) (Fin n) ℝ := signMatrix .general seed
    theta (1+(1:ℝ) • (M.transpose*M))
  have pos (seed) : 0 ≤ f seed := by
    exact zero_le_one.trans (theta_gram_bounds (signMatrix .general seed) (show (0:ℝ)≤1 by norm_num)).1
  have hmean := hN n m hn band
  have sumBound : 2*∑ a, f a ≤ (Fintype.card (Fin (m*n) → Bool):ℝ)*C^n := by
    change 2*((∑ a, f a)/(2:ℝ)^(m*n)) ≤ C^n at hmean
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hmean
    simpa [mul_comm (C^n)] using hmean
  exact OMA.R_mo_248014_R1.half_markov f (C^n) (pow_pos hC _) pos sumBound

end OMA.ThetaIndependent

theorem OMA.solution : OMA.R_mo_248014_R1.H2 := OMA.ThetaIndependent.iid_probability
