import OMAStatements.S_mo_248014
import Mathlib

/-!
# A fixed-density Toeplitz reduction of the theta-function inequality

Source: https://mathoverflow.net/questions/248014, Dierk Bormann's Conjecture 1.
The Lean statement is by @dmooney.

The four steps concern rotation averages at low aspect, independent entries,
a finite comparison of random sign matrices, and one Toeplitz mean at a fixed
row count. Conditioning m-1 signs costs a subexponential factor for
m of order n/log n. An exponential saving in the last mean suffices.
-/

namespace OMA.R_mo_248014_R1

open OMA.S_mo_248014 Finset Matrix MeasureTheory Filter
open scoped BigOperators Topology

local instance (n : ℕ) : MeasurableSpace (Orthogonal n) := borel _

/-- Normalized Haar averages are at least one. Below log 4 minus 1 each
individual sign matrix obeys the ratio inequality for every fixed coupling. -/
def H1 : Prop := ∃ μ : (n : ℕ) → Measure (Orthogonal n),
  (∀ n, (μ n).IsHaarMeasure ∧ IsProbabilityMeasure (μ n)) ∧
  (∀ (n m : ℕ) (γ : ℝ), 0 ≤ γ → ∀ M : Matrix (Fin m) (Fin n) ℝ,
    1 ≤ orthogonalAverage (μ n) (1+γ • (M.transpose*M))) ∧
  ∀ ξ : ℝ, 0 < ξ → ξ < Real.log 4 - 1 → ∀ γ : ℝ, 0 ≤ γ →
  ∃ B : ℝ, 0 < B ∧ B < a₀ ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
    (m:ℝ)*Real.log n ≤ ξ*n → ∀ (E : Ensemble) (s : Fin (seedCount E m n) → Bool),
    let M : Matrix (Fin m) (Fin n) ℝ := signMatrix E s
    let A := 1+γ • (M.transpose*M)
    theta A ≤ B^n*orthogonalAverage (μ n) A

/-- An absolute exponential saving for independent entries. -/
def H2 : Prop := ∀ η : ℝ, 0 < η →
  ∃ C : ℝ, 0 < C ∧ C < a₀ ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
    η*(n:ℝ) ≤ (m:ℝ)*Real.log n →
    (1:ℝ)/2 ≤ signProbability (seedCount .general m n) (fun s =>
      let M : Matrix (Fin m) (Fin n) ℝ := signMatrix .general s
      theta (1+(1:ℝ) • (M.transpose*M)) ≤ C^n)

/-- Finite truncation and conditioning for both structured ensembles. -/
def H3 : Prop := ∀ (r m n : ℕ), 0 < m → r ≤ m → m < n → ∀ γ : ℝ, 0 ≤ γ →
  ∀ E : Ensemble, E ≠ .general →
  let mean (F : Ensemble) (rows : ℕ) :=
    (∑ s : Fin (seedCount F rows n) → Bool,
      let M : Matrix (Fin rows) (Fin n) ℝ := signMatrix F s
      theta (1+γ • (M.transpose*M))) / (2:ℝ)^(seedCount F rows n)
  mean E m ≤ (2:ℝ)^(m-1)*mean .toeplitz r

/-- One unaveraged nonperiodic Toeplitz estimate at one explicit density. -/
def H4 : Prop := ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ C < a₀ ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n →
  let r := max 1 ⌊((Real.log 4-1)/2)*(n:ℝ)/Real.log n⌋₊
  (∑ s : Fin (seedCount .toeplitz r n) → Bool,
    let M : Matrix (Fin r) (Fin n) ℝ := signMatrix .toeplitz s
    theta (1+γ • (M.transpose*M))) / (2:ℝ)^(seedCount .toeplitz r n) ≤ C^n

section Estimates

theorem absorb_seeds (ξ C : ℝ) (hξ : 0 < ξ) (hC : 0 < C) (hCa : C < a₀) :
    ∃ D : ℝ, 0 < D ∧ D < a₀ ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
      (m:ℝ)*Real.log n ≤ ξ*n → (2:ℝ)^m*C^n ≤ D^n := by
  let D := (C+a₀)/2
  have hCD : C < D := by dsimp [D]; linarith
  have hDa : D < a₀ := by dsimp [D]; linarith
  let β := Real.log (D/C)
  have hβ : 0 < β := Real.log_pos ((one_lt_div hC).mpr hCD)
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hlim (ξ*Real.log 2/β))
  refine ⟨D,hC.trans hCD,hDa,N,?_⟩
  intro n m hn band
  have hlog : ξ*Real.log 2 ≤ β*Real.log n := by
    have h := (div_le_iff₀ hβ).mp (hN n hn)
    linarith
  have small : (m:ℝ)*Real.log 2 ≤ β*n := by
    apply le_of_mul_le_mul_left (a := ξ) _ hξ
    calc
      _ = (m:ℝ)*(ξ*Real.log 2) := by ring
      _ ≤ (m:ℝ)*(β*Real.log n) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = β*((m:ℝ)*Real.log n) := by ring
      _ ≤ β*(ξ*n) := mul_le_mul_of_nonneg_left band hβ.le
      _ = _ := by ring
  have hx := Real.exp_le_exp.mpr small
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2), mul_comm β (n:ℝ),
    Real.exp_nat_mul, show Real.exp β = D/C from Real.exp_log (div_pos (hC.trans hCD) hC),
    div_pow, le_div_iff₀ (pow_pos hC _)] at hx
  exact hx

theorem sign_mono {d : ℕ} {p q : (Fin d → Bool) → Prop}
    (h : ∀ s, p s → q s) : signProbability d p ≤ signProbability d q := by
  classical
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : univ.filter p ⊆ univ.filter q := by
    intro s hs
    exact mem_filter.mpr ⟨mem_univ _, h s (mem_filter.mp hs).2⟩
  exact_mod_cast Finset.card_le_card sub

theorem sign_all {d : ℕ} {p : (Fin d → Bool) → Prop}
    (hp : ∀ s, p s) : signProbability d p = 1 := by
  classical
  simp [signProbability, Finset.filter_true_of_mem (fun s _ => hp s)]

theorem half_markov {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (T : ℝ) (hT : 0 < T) (hf : ∀ a, 0 ≤ f a)
    (hm : 2*∑ a, f a ≤ (Fintype.card α:ℝ)*T) :
    (1:ℝ)/2 ≤ ((univ.filter (fun a => f a ≤ T)).card : ℝ)/Fintype.card α := by
  classical
  let good := univ.filter (fun a => f a ≤ T)
  let bad := univ.filter (fun a => T < f a)
  have total : good.card + bad.card = Fintype.card α := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun a => f a ≤ T) (fun _ => (1:ℕ))
    simpa [good,bad,Fintype.card_subtype,not_le] using h
  have mx : (bad.card:ℝ)*T ≤ ∑ a, f a := by
    calc
      _ = ∑ _a ∈ bad, T := by simp
      _ ≤ ∑ a ∈ bad, f a := Finset.sum_le_sum fun a ha => ((mem_filter.mp ha).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hf a)
  have tc : (good.card:ℝ) + bad.card = Fintype.card α := by exact_mod_cast total
  have bd : (bad.card:ℝ) ≤ good.card := by
    apply le_of_mul_le_mul_right (a := T) _ hT
    nlinarith [congrArg (fun y : ℝ => y*T) tc]
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card α)]
  change _ ≤ (good.card:ℝ)
  linarith

end Estimates

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_248014.main := by
  classical
  intro rotations iid compare toeplitz
  obtain ⟨μ,hμ,one,lowAspect⟩ := rotations
  refine ⟨μ,hμ,?_⟩
  intro η ξ hη hηξ E m n _ _ band
  have interval (t : ℕ) : η*(n t : ℝ) ≤ (m t : ℝ)*Real.log (n t) ∧
      (m t : ℝ)*Real.log (n t) ≤ ξ*n t := by
    have pos : (0:ℝ) < n t := by exact_mod_cast (Nat.zero_lt_of_lt (band t).1)
    exact ⟨(le_div_iff₀ pos).mp (band t).2.1,(div_le_iff₀ pos).mp (band t).2.2⟩
  by_cases he : E = .general
  · subst E
    obtain ⟨C,hC,hCa,N,hN⟩ := iid η hη
    refine ⟨1,C,1/2,by norm_num,hC,hCa,by norm_num,by norm_num,N,?_⟩
    intro t ht
    refine (hN (n t) (m t) ht (interval t).1).trans (sign_mono fun s h => h.trans ?_)
    exact le_mul_of_one_le_right (pow_nonneg hC.le _) (one _ _ 1 (by norm_num) (signMatrix .general s))
  · obtain ⟨γ,C,hγ,hC,hCa,N₁,hN₁⟩ := toeplitz
    obtain ⟨D,hD,hDa,N₂,hN₂⟩ := absorb_seeds ξ C (hη.trans hηξ) hC hCa
    let rate := (Real.log 4 - 1)/2
    have hl := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<4)).mpr
      (Real.exp_one_lt_three.trans (show (3:ℝ)<4 by norm_num))
    have hr : 0 < rate ∧ rate < Real.log 4-1 := by dsimp [rate]; constructor <;> linarith
    obtain ⟨B,hB,hBa,N₃,hN₃⟩ := lowAspect rate hr.1 hr.2 γ hγ.le
    refine ⟨γ,max B D,1/2,hγ,hB.trans_le (le_max_left _ _),max_lt hBa hDa,
      by norm_num,by norm_num,max (max N₁ N₂) (max N₃ 2),?_⟩
    intro t ht
    let rows := m t
    let cols := n t
    let A (s : Fin (seedCount E rows cols) → Bool) :=
      let M : Matrix (Fin rows) (Fin cols) ℝ := signMatrix E s
      1+γ • (M.transpose*M)
    let f (s : Fin (seedCount E rows cols) → Bool) := theta (A s)
    let av (s : Fin (seedCount E rows cols) → Bool) := orthogonalAverage (μ cols) (A s)
    have av1 (s) : 1 ≤ av s := one _ _ γ hγ.le (signMatrix E s)
    change (1:ℝ)/2 ≤ signProbability _ (fun s => f s ≤ (max B D)^cols*av s)
    have hn : 2 ≤ cols := by dsimp [cols]; omega
    have N1 : N₁ ≤ cols := by dsimp [cols]; omega
    have N2 : N₂ ≤ cols := by dsimp [cols]; omega
    have N3 : N₃ ≤ cols := by dsimp [cols]; omega
    have hnR : (1:ℝ) < cols := by exact_mod_cast (show 1 < cols by omega)
    have hlog := Real.log_pos hnR
    by_cases low : (rows:ℝ)*Real.log cols ≤ rate*cols
    · have hall (s) : f s ≤ (max B D)^cols*av s := by
        have h : f s ≤ B^cols*av s := hN₃ cols rows N3 low E s
        exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le (le_max_left _ _) _)
          (zero_le_one.trans (av1 s)))
      rw [sign_all hall]
      norm_num
    · have hm : 0 < rows := by
        by_contra! hz
        have eq : rows=0 := by omega
        have pos : 0 < rate*(cols:ℝ) := mul_pos hr.1 (by positivity)
        simp [eq] at low
        linarith
      let r := max 1 ⌊rate*(cols:ℝ)/Real.log cols⌋₊
      have hrm : r ≤ rows := by
        apply max_le (by omega)
        apply Nat.floor_le_of_le
        exact (div_le_iff₀ hlog).mpr (le_of_lt (lt_of_not_ge low))
      have cmp := compare r rows cols hm hrm (band t).1 γ hγ.le E he
      have toe := hN₁ cols N1
      let mean (F : Ensemble) (j : ℕ) :=
        (∑ s : Fin (seedCount F j cols) → Bool,
          let M : Matrix (Fin j) (Fin cols) ℝ := signMatrix F s
          theta (1+γ • (M.transpose*M))) / (2:ℝ)^(seedCount F j cols)
      change mean E rows ≤ (2:ℝ)^(rows-1)*mean .toeplitz r at cmp
      change mean .toeplitz r ≤ C^cols at toe
      have scale := hN₂ cols rows N2 (interval t).2
      have cap : 2*mean E rows ≤ D^cols := calc
        _ ≤ 2*((2:ℝ)^(rows-1)*C^cols) := mul_le_mul_of_nonneg_left
          (cmp.trans (mul_le_mul_of_nonneg_left toe (by positivity))) (by norm_num)
        _ = (2:ℝ)^rows*C^cols := by
          rw [← mul_assoc, mul_comm (2:ℝ), ← pow_succ, show rows-1+1=rows by omega]
        _ ≤ _ := scale
      change 2*((∑ s, f s)/(2:ℝ)^(seedCount E rows cols)) ≤ D^cols at cap
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at cap
      have bound : 2*∑ a, f a ≤ (Fintype.card (Fin (seedCount E rows cols) → Bool):ℝ)*D^cols := by
        simpa [mul_comm (D^cols)] using cap
      have fpos (s) : 0 ≤ f s := tsum_nonneg (fun _ => (Real.exp_pos _).le)
      have mark := half_markov f (D^cols) (pow_pos hD _) fpos bound
      exact mark.trans (sign_mono fun s good => good.trans
        ((pow_le_pow_left₀ hD.le (le_max_right B D) cols).trans
        (le_mul_of_one_le_right (pow_nonneg (hB.trans_le (le_max_left _ _)).le _) (av1 s))))

end OMA.R_mo_248014_R1
