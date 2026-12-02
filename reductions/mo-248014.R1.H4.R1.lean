import OMAReductions.R_mo_248014_R1
import Mathlib

/-!
# From Toeplitz theta to binary convolution collisions

Source: https://mathoverflow.net/questions/248014, Dierk Bormann.
A closely related collision question was posed by Simd on 23 March 2026:
https://math.stackexchange.com/questions/5129856.

The analytic step is a finite moment inequality for every integer matrix.
The remaining step asks about the probability that a random binary Toeplitz
matrix maps two fair, independently sampled binary vectors to the same integer
vector. It involves no theta series, orthogonal groups or Haar integration.
-/

namespace OMA.R_mo_248014_R1_H4_R1

open OMA.S_mo_248014 Finset Matrix Filter
open scoped BigOperators Topology

/-- A deterministic comparison valid for any integer matrix and every positive moment order. -/
def H1 : Prop := ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ (n m l : ℕ), 0 < l →
  ∀ v : Fin n → Fin m → ℤ,
  let M : Matrix (Fin m) (Fin n) ℝ := fun i j => ((2*v j i-1 : ℤ):ℝ)
  let f (x : Fin n → Bool) : Fin m → ℤ := ∑ j, if x j then v j else 0
  let c := (univ.filter (fun z : (Fin n → Bool) × (Fin n → Bool) => f z.1=f z.2)).card
  (theta (1+(1:ℝ) • (M.transpose*M))/a₀^(n+m))^(2*l) ≤
    ((n:ℝ)+1)*(1+d^l)^(2*n)*((c:ℝ)/(4:ℝ)^n)

/-- Exponentially small average collision probability for ordinary binary
Toeplitz convolution at one fixed row count. All products are over the integers. -/
def H2 : Prop := ∃ B : ℝ, 0 < B ∧ B < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  let m := max 1 ⌊((Real.log 4-1)/2)*(n:ℝ)/Real.log n⌋₊
  let v (s : Fin (seedCount .toeplitz m n) → Bool) (j : Fin n) (i : Fin m) : ℤ :=
    if s (seedIndex .toeplitz i j) then 1 else 0
  let f (s : Fin (seedCount .toeplitz m n) → Bool) (x : Fin n → Bool) : Fin m → ℤ :=
    ∑ j, if x j then v s j else 0
  let c (s : Fin (seedCount .toeplitz m n) → Bool) :=
    (univ.filter (fun z : (Fin n → Bool) × (Fin n → Bool) => f s z.1=f s z.2)).card
  (∑ s, (c s:ℝ)/(4:ℝ)^n)/(2:ℝ)^(seedCount .toeplitz m n) ≤ B^n

section Estimates

theorem power_mean {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    ((∑ i, f i)/(Fintype.card α:ℝ))^k ≤ (∑ i,(f i)^k)/(Fintype.card α:ℝ) := by
  let w := (Fintype.card α:ℝ)⁻¹
  have hN : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _i : α, w = 1 := by simp [w,hN.ne']
  have j := (convexOn_pow (𝕜:=ℝ) k).map_sum_le (t:=univ) (w:=fun _ : α => w)
    (p:=f) (fun i _ => inv_nonneg.mpr hN.le) hw (fun i _ => hf i)
  simpa only [smul_eq_mul, ← Finset.mul_sum, w, div_eq_inv_mul] using j

theorem polynomial_factor {K : ℝ} (hK : 0 < K) (hK1 : K < 1) :
    ∃ Y : ℝ, 0 < Y ∧ Y < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((n:ℝ)+1)*K^n ≤ Y^n := by
  let Y := (1+K)/2
  have hKY : K < Y := by dsimp [Y]; linarith
  have hY := hK.trans hKY
  have r0 : 0 ≤ K/Y := (div_pos hK hY).le
  have r1 : K/Y < 1 := (div_lt_one hY).mpr hKY
  have hlim := (tendsto_self_mul_const_pow_of_lt_one r0 r1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1)
  have hlim' : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(K/Y)^n) atTop (nhds 0) := by
    simpa only [add_mul,one_mul,zero_add] using hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim'.eventually_lt_const (show (0:ℝ)<1 by norm_num))
  refine ⟨Y,hY,by dsimp [Y]; linarith,N,?_⟩
  intro n hn
  have hh := (hN n hn).le
  rwa [div_pow,← mul_div_assoc,div_le_one (pow_pos hY n)] at hh

theorem constant_pos : 0 < a₀ := by
  have hn : Summable (fun j : ℕ => Real.exp (-(j:ℝ)^2)) := by
    apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (f:=fun j : ℕ => Real.exp (-1)^j)
    · intro j
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      cases j with
      | zero => norm_num
      | succ j => push_cast; nlinarith [sq_nonneg (j:ℝ),(Nat.cast_nonneg j : (0:ℝ)≤j)]
    · exact summable_geometric_of_lt_one (Real.exp_pos _).le (by simp)
  have hz : Summable (fun j : ℤ => Real.exp (-(j:ℝ)^2)) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hn,by simpa using hn⟩
  have h := hz.le_tsum (0:ℤ) (fun j _ => (Real.exp_pos _).le)
  change _ ≤ a₀ at h
  norm_num at h
  linarith

theorem fixed_row_band (n : ℕ) (hn : 2 ≤ n) :
    let c := (Real.log 4-1)/2
    let m := max 1 ⌊c*(n:ℝ)/Real.log n⌋₊
    (m:ℝ)*Real.log n ≤ (1+|c|)*n := by
  intro c m
  have nr : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have lg := Real.log_pos nr
  have c0 : 0 ≤ c := by
    have h := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<4)).mpr
      (Real.exp_one_lt_three.trans (show (3:ℝ)<4 by norm_num))
    dsimp [c]; linarith
  rw [show (m:ℝ) = max 1 (⌊c*(n:ℝ)/Real.log n⌋₊:ℝ) by simp [m],max_mul_of_nonneg _ _ lg.le]
  apply max_le
  · have h := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ) by linarith)
    nlinarith [mul_nonneg (abs_nonneg c) (Nat.cast_nonneg n : (0:ℝ)≤n)]
  · have hf := Nat.floor_le (div_nonneg (mul_nonneg c0 (by positivity)) lg.le)
    have hw := (le_div_iff₀ lg).mp hf
    rw [abs_of_nonneg c0]
    linarith

end Estimates

theorem main : H1 → H2 → OMA.R_mo_248014_R1.H4 := by
  classical
  rintro ⟨d,hd,hd1,transfer⟩ ⟨B,hB,hB1,N₀,hN₀⟩
  have lim : Tendsto (fun l : ℕ => (1+d^l)^2*B) atTop (nhds B) := by
    simpa using (((tendsto_const_nhds (x:=1)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd1)).pow 2).mul_const B
  obtain ⟨L,hL⟩ := eventually_atTop.mp (lim.eventually_lt_const hB1)
  let l := max 1 L
  have hl : 0 < l := by dsimp [l]; omega
  let K := (1+d^l)^2*B
  have K0 : 0 < K := by dsimp [K]; positivity
  have K1 : K < 1 := hL l (le_max_right _ _)
  obtain ⟨Y,hY,hY1,N₁,hN₁⟩ := polynomial_factor K0 K1
  let k := 2*l
  have hk : k ≠ 0 := by dsimp [k]; omega
  let U := Y^((k:ℝ)⁻¹)
  have U0 : 0 < U := Real.rpow_pos_of_pos hY _
  have U1 : U < 1 := Real.rpow_lt_one hY.le hY1 (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)))
  have Uk : U^k=Y := Real.rpow_inv_natCast_pow hY.le hk
  let C := a₀*U
  have C0 := mul_pos constant_pos U0
  have Ca : C < a₀ := mul_lt_of_lt_one_right constant_pos U1
  obtain ⟨s,hs⟩ := (Filter.tendsto_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)) (a₀+1)).exists
  let S := s+1
  have s0 : 0 < S := by dsimp [S]; omega
  have asub : a₀ ≤ (2:ℝ)^S := by
    have hm := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show s ≤ S from Nat.le_succ s)
    linarith
  let c := (Real.log 4-1)/2
  let ξ := (S:ℝ)*(1+|c|)
  have ξ0 : 0 < ξ := mul_pos (Nat.cast_pos.mpr s0) (by positivity)
  obtain ⟨D,hD,hDa,N₂,hN₂⟩ := OMA.R_mo_248014_R1.absorb_seeds ξ C ξ0 C0 Ca
  refine ⟨1,D,by norm_num,hD,hDa,max (max N₀ N₁) (max N₂ 2),?_⟩
  intro n hn
  let m := max 1 ⌊c*(n:ℝ)/Real.log n⌋₊
  let v (s : Fin (seedCount .toeplitz m n) → Bool) (j : Fin n) (i : Fin m) : ℤ :=
    if s (seedIndex .toeplitz i j) then 1 else 0
  let f (s : Fin (seedCount .toeplitz m n) → Bool) (x : Fin n → Bool) : Fin m → ℤ :=
    ∑ j, if x j then v s j else 0
  let p (s : Fin (seedCount .toeplitz m n) → Bool) :=
    ((univ.filter (fun z : (Fin n → Bool) × (Fin n → Bool) => f s z.1=f s z.2)).card:ℝ)/(4:ℝ)^n
  let A (s : Fin (seedCount .toeplitz m n) → Bool) :=
    let M : Matrix (Fin m) (Fin n) ℝ := signMatrix .toeplitz s
    1+(1:ℝ) • (M.transpose*M)
  let V := a₀^(n+m)
  let w (s : Fin (seedCount .toeplitz m n) → Bool) := theta (A s)/V
  let normalizer := (2:ℝ)^(seedCount .toeplitz m n)
  have norm0 : 0 < normalizer := by dsimp [normalizer]; positivity
  have vp : 0 < V := pow_pos constant_pos _
  have zeron (s) : 0 ≤ w s := div_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) vp.le
  have freq := hN₀ n (by omega)
  change (∑ s,p s)/normalizer ≤ B^n at freq
  have point (s) : w s ^ k ≤ ((n:ℝ)+1)*(1+d^l)^(2*n)*p s := by
    have he (i : Fin m) (j : Fin n) : ((2*v s j i-1:ℤ):ℝ) = signMatrix .toeplitz s i j := by
      dsimp [v,signMatrix]; split <;> norm_num
    have mat : (fun i j => ((2*v s j i-1:ℤ):ℝ)) = (signMatrix .toeplitz s : Matrix (Fin m) (Fin n) ℝ) :=
      funext fun i => funext fun j => he i j
    have h := transfer n m l hl (v s)
    dsimp only at h
    rw [mat] at h
    exact h
  have jens := power_mean w zeron k
  have card : (Fintype.card (Fin (seedCount .toeplitz m n) → Bool):ℝ) = normalizer := by simp [normalizer]
  rw [card] at jens
  have meanBound : ((∑ s,w s)/normalizer)^k ≤ Y^n := by
    calc
      _ ≤ (∑ s,w s^k)/normalizer := jens
      _ ≤ (∑ s,((n:ℝ)+1)*(1+d^l)^(2*n)*p s)/normalizer :=
        div_le_div_of_nonneg_right (sum_le_sum fun s _ => point s) norm0.le
      _ = ((n:ℝ)+1)*(1+d^l)^(2*n)*((∑ s,p s)/normalizer) := by rw [← Finset.mul_sum]; ring
      _ ≤ ((n:ℝ)+1)*(1+d^l)^(2*n)*B^n := mul_le_mul_of_nonneg_left freq (by positivity)
      _ = ((n:ℝ)+1)*K^n := by dsimp [K]; rw [mul_pow,pow_mul]; ring
      _ ≤ _ := hN₁ n (by omega)
  have pw : (U^n)^k=Y^n := by rw [pow_right_comm,Uk]
  have meanSmall : (∑ s,w s)/normalizer ≤ U^n :=
    le_of_pow_le_pow_left₀ hk (pow_nonneg U0.le _) (meanBound.trans_eq pw.symm)
  have rel : (∑ s,theta (A s))/normalizer ≤ U^n * V := by
    apply (div_le_iff₀ vp).mp
    simpa only [w,Finset.sum_div,div_div, mul_comm V normalizer] using meanSmall
  have bnd := fixed_row_band n (by omega)
  change (m:ℝ)*Real.log n ≤ (1+|c|)*n at bnd
  have sb : ((S*m:ℕ):ℝ)*Real.log n ≤ ξ*n := by
    push_cast; dsimp [ξ]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left bnd (Nat.cast_nonneg S : (0:ℝ) ≤ S)
  have last := hN₂ n (S*m) (by omega) sb
  change (∑ s,theta (A s))/normalizer ≤ D^n
  apply rel.trans
  calc
    U^n*V = a₀^m*C^n := by dsimp [V,C]; rw [pow_add,mul_pow]; ring
    _ ≤ (2:ℝ)^(S*m)*C^n := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ constant_pos.le asub m) (pow_nonneg C0.le _)
    _ ≤ _ := last

end OMA.R_mo_248014_R1_H4_R1
