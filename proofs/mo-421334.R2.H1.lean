import OMAReductions.R_mo_421334_R2
import Mathlib

noncomputable section
open Finset
namespace ToeCoefficients

theorem elementary_zero (s : Multiset ℝ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

theorem elementary_cons (x : ℝ) (s : Multiset ℝ) (i : ℕ) :
    (x ::ₘ s).esymm (i+1) = s.esymm (i+1) + x*s.esymm i := by
  simp [Multiset.esymm, Multiset.map_map, Multiset.sum_map_mul_left]

theorem elementary_nonneg (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) (i : ℕ) :
    0 ≤ s.esymm i := by
  unfold Multiset.esymm
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hx
  exact Multiset.prod_nonneg fun y hy =>
    hs y (Multiset.subset_of_le (Multiset.mem_powersetCard.mp hu).1 hy)

/-- A coefficient of the squared spectrum controls two adjacent coefficients of
the original spectrum. The constant two already occurs in the two-variable case. -/
theorem coefficient_square (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) (i : ℕ) :
    s.esymm (i+1)^2 ≤ (s.map (·^2)).esymm (i+1) + 2*s.esymm i*s.esymm (i+2) := by
  induction s using Multiset.induction generalizing i with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self x s)
    have htail : ∀ y ∈ s, 0 ≤ y := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    cases i with
    | zero =>
      have h := ih htail 0
      simp only [Nat.zero_add, elementary_zero, mul_one] at h
      simp only [Nat.zero_add, Multiset.map_cons, elementary_zero, elementary_cons, mul_one]
      nlinarith
    | succ i =>
      have hi := ih htail i
      have hj := ih htail (i+1)
      have ha := elementary_nonneg s htail i
      have hb := elementary_nonneg s htail (i+3)
      simp only [Multiset.map_cons, elementary_cons]
      nlinarith only [hj, mul_le_mul_of_nonneg_left hi (sq_nonneg x),
        mul_nonneg (mul_nonneg hx ha) hb]

/-- The elementary symmetric coefficient of the first N values of x. -/
def coeff (N : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((range N).val.map x).esymm i

theorem coeff_eq (N : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    coeff N x i = ∑ s ∈ (range N).powersetCard i, ∏ j ∈ s, x j :=
  Finset.esymm_map_val x (range N) i

theorem coeff_nonneg (N : ℕ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) (i : ℕ) :
    0 ≤ coeff N x i := by
  rw [coeff_eq]
  exact Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun j _ => hx j

theorem product_le_leading (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) (hmono : Antitone x)
    (s : Finset ℕ) {i : ℕ} (hs : s.card = i) :
    ∏ j ∈ s, x j ≤ ∏ j ∈ range i, x j := by
  let f := s.orderEmbOfFin hs
  have hpos (v : ℕ) (hv : v < i) : v ≤ f ⟨v, hv⟩ := by
    induction v with
    | zero => exact Nat.zero_le _
    | succ v ih =>
      have hv' : v < i := by omega
      exact Nat.succ_le_of_lt ((ih hv').trans_lt (f.strictMono (show (⟨v,hv'⟩ : Fin i) < ⟨v+1,hv⟩ from Nat.lt_succ_self v)))
  calc
    ∏ j ∈ s, x j = ∏ j : s, x j.val := Finset.prod_coe_sort s x |>.symm
    _ = ∏ j : Fin i, x (f j) := by
      exact ((s.orderIsoOfFin hs).toEquiv.prod_comp (fun j : s => x j.val)).symm
    _ ≤ ∏ j : Fin i, x j.val := Finset.prod_le_prod (fun j _ => hx _) (fun j _ => hmono (hpos j j.isLt))
    _ = ∏ j ∈ range i, x j := Fin.prod_univ_eq_prod_range x i

theorem leading_le_coeff (N i : ℕ) (hi : i ≤ N) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∏ j ∈ range i, x j ≤ coeff N x i := by
  rw [coeff_eq]
  exact Finset.single_le_sum (f := fun s : Finset ℕ => ∏ j ∈ s, x j) (fun s _ => Finset.prod_nonneg fun j _ => hx j)
    (Finset.mem_powersetCard.mpr ⟨Finset.range_mono hi, Finset.card_range i⟩)

theorem leading_bounds (N i : ℕ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hmono : Antitone x) :
    coeff N x (i+1)^2 ≤ (∏ j ∈ range (i+1), x j) * coeff N x (i+1) +
      2*coeff N x i*coeff N x (i+2) := by
  let s := (range N).val.map x
  have hs : ∀ v ∈ s, 0 ≤ v := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hv
    exact hx j
  have h := coefficient_square s hs i
  have hsq : (s.map (·^2)).esymm (i+1) = coeff N (fun j => x j ^ 2) (i+1) := by
    simp [s, coeff, Multiset.map_map]
  rw [hsq] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [coeff_eq, coeff_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  rw [Finset.prod_pow]
  have hu' := (Finset.mem_powersetCard.mp hu).2
  have hle := product_le_leading x hx hmono u hu'
  simpa only [pow_two] using mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun j _ => hx j)

/-- Numerator of the lower estimate for the product of the first k roots. -/
def mass (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => e (i+1)^2 - 2*e i*e (i+2)

def adjacent (e : ℕ → ℝ) (i : ℕ) : ℝ := e i * e (i+1)

def Below (e : ℕ → ℝ) (i : ℕ) (t : ℝ) : Prop :=
  (0 < mass e i ∧ adjacent e i < t * mass e i) ∨ (e (i+1) = 0 ∧ 0 < t)

def Above (e : ℕ → ℝ) (i : ℕ) (t : ℝ) : Prop :=
  0 < adjacent e i ∧ t * adjacent e i < mass e (i+1)

theorem mass_le_leading (N k : ℕ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hmono : Antitone x) : mass (coeff N x) k ≤ (∏ j ∈ range k, x j) * coeff N x k := by
  cases k with
  | zero => simp [mass, coeff, elementary_zero]
  | succ k =>
    have h := leading_bounds N k x hx hmono
    simp only [mass]
    linarith

/-- Two division-free enclosures for each root, also valid at a zero eigenvalue. -/
theorem root_bounds (N k : ℕ) (hk : k < N) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hmono : Antitone x) :
    x k * mass (coeff N x) k ≤ adjacent (coeff N x) k ∧
    mass (coeff N x) (k+1) ≤ x k * adjacent (coeff N x) k := by
  constructor
  · have h := mul_le_mul_of_nonneg_left (mass_le_leading N k x hx hmono) (hx k)
    have g := mul_le_mul_of_nonneg_right (leading_le_coeff N (k+1) hk x hx) (coeff_nonneg N x hx k)
    rw [Finset.prod_range_succ] at g
    unfold adjacent
    nlinarith only [h,g]
  · have h := mass_le_leading N (k+1) x hx hmono
    rw [Finset.prod_range_succ] at h
    have g := mul_le_mul_of_nonneg_right (leading_le_coeff N k hk.le x hx)
      (mul_nonneg (hx k) (coeff_nonneg N x hx (k+1)))
    unfold adjacent
    nlinarith only [h,g]

theorem zero_at_rank (N k : ℕ) (hk : k < N) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hmono : Antitone x) (hzero : coeff N x (k+1) = 0) : x k = 0 := by
  by_contra h
  have hpos := lt_of_le_of_ne (hx k) (Ne.symm h)
  have hprod : 0 < ∏ j ∈ range (k+1), x j :=
    Finset.prod_pos fun j hj => hpos.trans_le (hmono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hle := leading_le_coeff N (k+1) hk x hx
  linarith

theorem below_sound (N k : ℕ) (hk : k < N) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hmono : Antitone x) (t : ℝ) (h : Below (coeff N x) k t) : x k < t := by
  rcases h with ⟨hp,he⟩ | ⟨hz,hp⟩
  · exact (lt_of_mul_lt_mul_right ((root_bounds N k hk x hx hmono).1.trans_lt he) hp.le)
  · rwa [zero_at_rank N k hk x hx hmono hz]

theorem above_sound (N k : ℕ) (hk : k < N) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hmono : Antitone x) (t : ℝ) (h : Above (coeff N x) k t) : t < x k := by
  exact lt_of_mul_lt_mul_right (h.2.trans_le (root_bounds N k hk x hx hmono).2) h.1.le

/-- Consecutive coefficient ratios at most 1/300 enclose the ordered root
within factors 149/150 and 150/149 of the Vieta coefficient quotient. -/
theorem relative_interval (N k : ℕ) (hk : k+1 < N) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hmono : Antitone x)
    (hp : 0 < coeff N x (k+1)) (hq : 0 < coeff N x (k+2))
    (hprev : 300*coeff N x k*coeff N x (k+2) ≤ coeff N x (k+1)^2)
    (hnext : 300*coeff N x (k+1)*coeff N x (k+3) ≤ coeff N x (k+2)^2) :
    (149/150 : ℝ) * (coeff N x (k+2) / coeff N x (k+1)) ≤ x (k+1) ∧
    x (k+1) ≤ (150/149 : ℝ) * (coeff N x (k+2) / coeff N x (k+1)) := by
  obtain ⟨hu, hl⟩ := root_bounds N (k+1) hk x hx hmono
  simp only [mass, adjacent] at hu hl
  constructor
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    apply le_of_mul_le_mul_right _ hq
    nlinarith only [hl, hnext]
  · rw [← mul_div_assoc, le_div_iff₀ hp]
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hu, mul_le_mul_of_nonneg_left hprev (hx (k+1))]

end ToeCoefficients

noncomputable section
open Finset Matrix Polynomial
namespace ToeMatrixBridge
open ToeCoefficients

def extend {N : ℕ} (f : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : j < N then f ⟨j,h⟩ else 0

theorem extend_val {N : ℕ} (f : Fin N → ℝ) (i : Fin N) : extend f i.val = f i := by
  simp [extend, i.isLt]

theorem extend_nonneg {N : ℕ} (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) (j : ℕ) :
    0 ≤ extend f j := by
  unfold extend
  split
  · exact hf _
  · rfl

theorem extend_antitone {N : ℕ} (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) (hm : Antitone f) :
    Antitone (extend f) := by
  intro i j hij
  by_cases hj : j < N
  · have hi : i < N := lt_of_le_of_lt hij hj
    simp only [extend, dif_pos hi, dif_pos hj]
    exact hm (show (⟨i,hi⟩ : Fin N) ≤ ⟨j,hj⟩ from hij)
  · simpa only [extend, dif_neg hj] using (extend_nonneg f hf i)

theorem extend_multiset {N : ℕ} (f : Fin N → ℝ) :
    (range N).val.map (extend f) = (univ : Finset (Fin N)).val.map f := by
  have h : (univ : Finset (Fin N)).map Fin.valEmbedding = range N := by
    ext i
    simp
  rw [← h]
  change (((univ : Finset (Fin N)).val.map Fin.valEmbedding).map (extend f)) = _
  simp [Function.comp_def, extend_val]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

def matrixCoeff (B : Matrix ι ι ℝ) (i : ℕ) : ℝ :=
  if i ≤ Fintype.card ι then (-1:ℝ)^i * B.charpoly.coeff (Fintype.card ι - i) else 0

theorem sorted_nonneg (hB : B.IsHermitian) (hP : B.PosSemidef) (i : Fin (Fintype.card ι)) :
    0 ≤ hB.eigenvalues₀ i := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  simpa [Matrix.IsHermitian.eigenvalues, e] using hP.eigenvalues_nonneg (e i)

theorem roots_eq_range (hB : B.IsHermitian) :
    B.charpoly.roots = (range (Fintype.card ι)).val.map (extend hB.eigenvalues₀) := by
  rw [extend_multiset, hB.roots_charpoly_eq_eigenvalues₀]
  rfl

theorem matrixCoeff_eq (hB : B.IsHermitian) :
    matrixCoeff B = coeff (Fintype.card ι) (extend hB.eigenvalues₀) := by
  funext i
  let N := Fintype.card ι
  by_cases hi : i ≤ N
  · have hdeg : N - (N-i) = i := by omega
    have hh := Polynomial.coeff_eq_esymm_roots_of_splits hB.splits_charpoly
      (k := N-i) (by rw [B.charpoly_natDegree_eq_dim]; exact Nat.sub_le _ _)
    have hnat : B.charpoly.natDegree = N := B.charpoly_natDegree_eq_dim
    rw [hnat, hdeg, B.charpoly_monic.leadingCoeff, one_mul, roots_eq_range hB] at hh
    rw [matrixCoeff, if_pos hi, hh]
    change (-1:ℝ)^i * ((-1:ℝ)^i * _) = _
    rw [← mul_assoc, ← mul_pow]
    simp [ToeCoefficients.coeff]
  · rw [matrixCoeff, if_neg hi, coeff_eq,
        Finset.powersetCard_eq_empty.mpr (by simpa [N] using Nat.lt_of_not_ge hi), Finset.sum_empty]

theorem matrixEval_eq (hB : B.IsHermitian) (t : ℝ) :
    B.charpoly.eval t = ∏ j ∈ range (Fintype.card ι), (t - extend hB.eigenvalues₀ j) := by
  rw [hB.splits_charpoly.eval_eq_prod_roots_of_monic B.charpoly_monic, roots_eq_range hB]
  rw [Multiset.map_map]
  exact Finset.prod_map_val _ _

theorem matrixCoeff_minors (B : Matrix ι ι ℝ) (i : ℕ) :
    matrixCoeff B i = ∑ s ∈ (univ : Finset ι).powersetCard i,
      (B.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  by_cases hi : i ≤ Fintype.card ι
  · rw [matrixCoeff, if_pos hi, B.charpoly_coeff_eq_sum_minors i hi, ← mul_assoc, ← mul_pow]
    simp
  · rw [matrixCoeff, if_neg hi, Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge hi),
        Finset.sum_empty]

end ToeMatrixBridge

noncomputable section
open Finset Matrix ToeCoefficients ToeMatrixBridge

theorem OMA.solution : OMA.R_mo_421334_R2.H1 := by
  intro m B hB hP
  dsimp only
  intro k t
  let N := Fintype.card (Fin m)
  let x := extend hB.eigenvalues₀
  let e (i : ℕ) := ∑ s ∈ (univ : Finset (Fin m)).powersetCard i,
    (B.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det
  change (Below e k.val t → hB.eigenvalues₀ k < t) ∧ (Above e k.val t → t < hB.eigenvalues₀ k)
  have he : e = coeff N x := by
    funext i
    change (∑ s ∈ (univ : Finset (Fin m)).powersetCard i, _) = _
    rw [← matrixCoeff_minors B i, matrixCoeff_eq hB]
  rw [he]
  have hn := sorted_nonneg hB hP
  have hx := extend_nonneg _ hn
  have hm := extend_antitone _ hn hB.eigenvalues₀_antitone
  have hk : x k.val = hB.eigenvalues₀ k := extend_val _ k
  rw [← hk]
  exact ⟨below_sound N k.val k.isLt x hx hm t, above_sound N k.val k.isLt x hx hm t⟩
