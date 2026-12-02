import OMAStatements.S_mo_208020
import Mathlib

/-!
# A spectral criterion for consecutive zero cyclic correlations

Source: https://mathoverflow.net/questions/208020. The initial Lean statement
is due to Sudharsan Rajendiran. Notes #944562 and #963006 use consecutive
differences modulo two. Here the integer differences are retained. Each
block uses independent seed bits and shares a single Fourier character
with the other blocks. Its averaged Fourier factor is denoted by F.
-/

namespace OMA.R_mo_208020_R1

open Finset OMA.S_mo_208020
open scoped BigOperators

/-- Independent blocks of 3h consecutive sign bits control the full cyclic event. -/
def H1 : Prop := ∀ n : ℕ, 64 ≤ n →
  let h := ⌊(n:ℝ)/Real.logb 2 n⌋₊
  let t := n/(3*h)
  let G := Fin h → ZMod (2^(n+1))
  let v (s : Fin (3*h) → Bool) (j : Fin (2*h)) (i : Fin h) : ZMod (2^(n+1)) :=
    (if s ⟨i.val+j.val+1,by have := i.isLt; have := j.isLt; omega⟩ then 1 else 0) -
    (if s ⟨i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩ then 1 else 0)
  let F (χ : AddChar G ℂ) : ℝ := (∑ s : Fin (3*h) → Bool,
    ∏ j : Fin (2*h), (1+(χ (v s j)).re)/2)/(2:ℝ)^(3*h)
  (∀ χ, 0 ≤ F χ ∧ F χ ≤ 1) ∧ n ≤ 6*h*t ∧
    prob n ≤ (∑ χ : AddChar G ℂ, (F χ)^t)/(Fintype.card (AddChar G ℂ):ℝ)

open Classical in
/-- Exponentially few frequencies have a block factor above exp(-δh). -/
def H2 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  let h := ⌊(n:ℝ)/Real.logb 2 n⌋₊
  let t := n/(3*h)
  let G := Fin h → ZMod (2^(n+1))
  let v (s : Fin (3*h) → Bool) (j : Fin (2*h)) (i : Fin h) : ZMod (2^(n+1)) :=
    (if s ⟨i.val+j.val+1,by have := i.isLt; have := j.isLt; omega⟩ then 1 else 0) -
    (if s ⟨i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩ then 1 else 0)
  let F (χ : AddChar G ℂ) : ℝ := (∑ s : Fin (3*h) → Bool,
    ∏ j : Fin (2*h), (1+(χ (v s j)).re)/2)/(2:ℝ)^(3*h)
  ((univ.filter fun χ : AddChar G ℂ => Real.exp (-δ*h) < F χ).card:ℝ) /
    (Fintype.card (AddChar G ℂ):ℝ) ≤ Real.exp (-δ*n)

theorem moment_split {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (x : ℝ) (hx : 0 ≤ x) (t : ℕ) :
    (∑ a, (f a)^t)/(Fintype.card α:ℝ) ≤
    ((univ.filter fun a => x < f a).card:ℝ)/(Fintype.card α:ℝ)+x^t := by
  classical
  have step (a : α) : (f a)^t ≤ (if x < f a then (1:ℝ) else 0)+x^t := by
    split
    · exact (pow_le_one₀ (hf a).1 (hf a).2).trans (by linarith [pow_nonneg hx t])
    · rename_i hh
      simpa using pow_le_pow_left₀ (hf a).1 (le_of_not_gt hh) t
  have hs := sum_le_sum (s:=univ) (fun a _ => step a)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have stars : (∑ a, if x < f a then (1:ℝ) else 0) =
      ((univ.filter fun a => x < f a).card:ℝ) := by
    simp
  rw [stars] at hs
  have cardpos : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ cardpos).mpr
  convert hs using 1
  field_simp

theorem absorb {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.exp (-δ*n) + Real.exp (-δ*n/6) ≤ (2:ℝ)^(-(n:ℝ)/c) := by
  let c := 1+12/δ
  have c1 : 1 ≤ c := by dsimp [c]; linarith [div_pos (by norm_num : (0:ℝ)<12) hδ]
  have cp : 0 < c := by linarith
  obtain ⟨N,hN⟩ := exists_nat_ge (12/δ)
  refine ⟨c,c1,N,?_⟩
  intro n hn
  have nr : 12/δ ≤ (n:ℝ) := hN.trans (by exact_mod_cast hn)
  have nδ := (div_le_iff₀ hδ).mp nr
  have pos : 0 ≤ δ*n := by positivity
  have e : (2:ℝ)≤Real.exp (δ*n/12) := by
    have eb : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    exact eb.trans (Real.exp_le_exp.mpr (by linarith [mul_comm δ (n:ℝ)]))
  have lg : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have rate : Real.log 2 / c ≤ δ/12 := by
    apply (div_le_iff₀ cp).mpr
    dsimp [c]
    field_simp
    nlinarith
  calc
    _ ≤ 2*Real.exp (-δ*n/6) := by
      have e1 : Real.exp (-δ*n) ≤ Real.exp (-δ*n/6) := Real.exp_le_exp.mpr (by linarith)
      linarith
    _ ≤ Real.exp (δ*n/12) * Real.exp (-δ*n/6) := mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
    _ = Real.exp (-δ*n/12) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      linarith only [show Real.log 2 * (-(n:ℝ)/c) = -(Real.log 2/c*(n:ℝ)) by ring, this]

theorem main : H1 → H2 → type_of% @OMA.S_mo_208020.main := by
  classical
  intro bound
  rintro ⟨δ,hδ,N,hN⟩
  obtain ⟨c,hc,L,hL⟩ := absorb hδ
  refine ⟨c,hc,max 64 (max N L),?_⟩
  intro n hn
  let h := ⌊(n:ℝ)/Real.logb 2 n⌋₊
  let t := n/(3*h)
  let G := Fin h → ZMod (2^(n+1))
  let v (s : Fin (3*h) → Bool) (j : Fin (2*h)) (i : Fin h) : ZMod (2^(n+1)) :=
    (if s ⟨i.val+j.val+1,by have := i.isLt; have := j.isLt; omega⟩ then 1 else 0) -
    (if s ⟨i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩ then 1 else 0)
  let F (χ : AddChar G ℂ) : ℝ := (∑ s : Fin (3*h) → Bool,
    ∏ j : Fin (2*h), (1+(χ (v s j)).re)/2)/(2:ℝ)^(3*h)
  obtain ⟨hF,ht,hp⟩ := bound n (by omega)
  change ∀ χ, 0 ≤ F χ ∧ F χ ≤ 1 at hF
  change n ≤ 6*h*t at ht
  change prob n ≤ (∑ χ, (F χ)^t)/(Fintype.card (AddChar G ℂ):ℝ) at hp
  have rare := hN n (by omega)
  change ((univ.filter fun χ => Real.exp (-δ*h) < F χ).card:ℝ) /
    (Fintype.card (AddChar G ℂ):ℝ) ≤ Real.exp (-δ*n) at rare
  have dec : (Real.exp (-δ*h))^t ≤ Real.exp (-δ*n/6) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hh : (n:ℝ) ≤ 6*(h:ℝ)*t := by exact_mod_cast ht
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hh)]
  exact hp.trans ((moment_split F hF _ (Real.exp_pos _).le t).trans
    ((add_le_add rare dec).trans (hL n (by omega))))

end OMA.R_mo_208020_R1
