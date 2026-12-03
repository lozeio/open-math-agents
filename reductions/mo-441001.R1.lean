import OMAStatements.S_mo_441001
import Mathlib

/-!
# Records of prime-free Fibonacci prefixes

For a cutoff K consider the least admissible shift b(K) for which none of the
first K differences is prime. H1 proves that such shifts exist for every K.
In fact every admissible arithmetic progression of shifts contains an entire
subprogression on which all these differences have any prescribed number of
distinct prime divisors. This follows by lifting all Fibonacci states modulo
the product of the squared seed differences.

H2 gives positive witnesses throughout the verified range, using Lucas
primality certificates. H3 checks the intervening composite prefixes by
proper divisors or violations of Fermat's congruence. They locate b(K)
exactly through K=467. H4 asks for advances of the record beyond this point.
A bounded nondecreasing sequence of records would stabilize at a genuine
counterexample. Conversely a counterexample bounds every record.

The source question is https://mathoverflow.net/questions/441001 .
Earlier project contributors @jwiedeman, @vick33 and @zhoubobby proved the
m≤30 range in Lean, recurrence and covering lemmas, and computed witnesses
in wider finite ranges. See https://lefttosolve.com/p/mo-441001 .
-/

namespace OMA.R_mo_441001_R1

def H1 : Prop := ∀ K : ℕ, ∃ m : ℕ, (4 < m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m) ∧
    ∀ n : ℕ, 0 < n → n ≤ K → ¬ (Nat.fib (m+n)-Nat.fib n).Prime

def H2 : Prop := ∀ m : ℕ, m < 167 → 4 < m → ¬ 2 ∣ m → ¬ 3 ∣ m →
    let limit := if m < 7 then 1 else if m < 11 then 3 else if m < 13 then 4 else
      if m < 19 then 5 else if m < 23 then 6 else if m < 31 then 12 else
      if m < 89 then 56 else if m < 119 then 90 else 108
    ∃ n : ℕ, 0 < n ∧ n ≤ limit ∧ (Nat.fib (m+n)-Nat.fib n).Prime

def H3 : Prop := ∀ s K : ℕ,
    (s,K) ∈ ([(5,0),(7,2),(11,3),(13,4),(19,5),(23,11),(31,55),(89,89),(119,107),
      (167,467),(191,639)] : List (ℕ × ℕ)) →
    ∀ n : ℕ, 0 < n → n ≤ K → ¬ (Nat.fib (s+n)-Nat.fib n).Prime

def H4 : Prop :=
    let bad (K m : ℕ) := (4 < m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m) ∧
      ∀ n : ℕ, 0 < n → n ≤ K → ¬ (Nat.fib (m+n)-Nat.fib n).Prime
    ∀ b : ℕ → ℕ, (∀ K, bad K (b K) ∧ ∀ m, bad K m → b K ≤ m) →
      ∀ K, 467 ≤ K → 167 ≤ b K → ∃ L, K < L ∧ b K < b L

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_441001.main := by
  classical
  intro h1 h2 h3 h4
  let bad (K m : ℕ) := (4 < m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m) ∧
    ∀ n : ℕ, 0 < n → n ≤ K → ¬ (Nat.fib (m+n)-Nat.fib n).Prime
  have exists_bad (K : ℕ) : ∃ m, bad K m := h1 K
  let b (K : ℕ) := Nat.find (exists_bad K)
  have hb (K : ℕ) : bad K (b K) ∧ ∀ m, bad K m → b K ≤ m :=
    ⟨Nat.find_spec (exists_bad K), fun _ hm => Nat.find_min' _ hm⟩
  have h167 : bad 467 167 := by
    refine ⟨by decide, h3 167 467 (by decide)⟩
  have initial : b 467 = 167 := by
    apply Nat.le_antisymm ((hb _).2 _ h167)
    by_contra! h
    obtain ⟨⟨h4',h2',h3'⟩,hbad⟩ := (hb 467).1
    obtain ⟨n,hn,hlim,hprime⟩ := h2 _ h h4' h2' h3'
    have hn467 : n ≤ 467 := by
      repeat' split at hlim
      all_goals omega
    exact hbad n hn hn467 hprime
  have grows (r : ℕ) : ∃ K, 467 ≤ K ∧ 167+r ≤ b K := by
    induction r with
    | zero => exact ⟨467,le_rfl,by omega⟩
    | succ r ih =>
      obtain ⟨K,hK,hr⟩ := ih
      obtain ⟨L,hL,hbL⟩ := h4 b hb K hK (by omega)
      exact ⟨L,by omega,by omega⟩
  intro m hm h2m h3m
  by_contra! hnone
  obtain ⟨K,_,hlen⟩ := grows (m+1)
  have hmbad : bad K m := ⟨⟨hm,h2m,h3m⟩,fun n hn _ => hnone n hn⟩
  have := (hb K).2 m hmbad
  omega

/-- The ten exact plateaus of the least admissible prime-free shift through K=467. -/
theorem first_records (pos : H2) (neg : H3) (s lo hi K : ℕ)
    (row : (s,lo,hi) ∈ ([(5,0,0),(7,1,2),(11,3,3),(13,4,4),(19,5,5),(23,6,11),
      (31,12,55),(89,56,89),(119,90,107),(167,108,467)] : List (ℕ × ℕ × ℕ)))
    (hl : lo ≤ K) (hh : K ≤ hi) :
    ((4 < s ∧ ¬ 2 ∣ s ∧ ¬ 3 ∣ s) ∧ ∀ n : ℕ, 0 < n → n ≤ K →
      ¬ (Nat.fib (s+n)-Nat.fib n).Prime) ∧
    ∀ m : ℕ, 4 < m → ¬ 2 ∣ m → ¬ 3 ∣ m →
      (∀ n : ℕ, 0 < n → n ≤ K → ¬ (Nat.fib (m+n)-Nat.fib n).Prime) → s ≤ m := by
  let deadline (m : ℕ) := if m < 7 then 1 else if m < 11 then 3 else if m < 13 then 4 else
    if m < 19 then 5 else if m < 23 then 6 else if m < 31 then 12 else if m < 89 then 56 else
    if m < 119 then 90 else 108
  let rows : List (ℕ × ℕ × ℕ) := [(5,0,0),(7,1,2),(11,3,3),(13,4,4),(19,5,5),(23,6,11),
    (31,12,55),(89,56,89),(119,90,107),(167,108,467)]
  let ends : List (ℕ × ℕ) := [(5,0),(7,2),(11,3),(13,4),(19,5),(23,11),(31,55),(89,89),
    (119,107),(167,467),(191,639)]
  let good (u : ℕ × ℕ × ℕ) := decide ((4 < u.1 ∧ ¬ 2 ∣ u.1 ∧ ¬ 3 ∣ u.1) ∧
    u.1 ≤ 167 ∧ (u.1,u.2.2) ∈ ends) && (List.range u.1).all
      (fun m => decide (4 < m → deadline m ≤ u.2.1))
  have checked : rows.all good = true := by decide +kernel
  have h := List.all_eq_true.mp checked (s,lo,hi) row
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨had,hs,he⟩ := of_decide_eq_true hp
  refine ⟨⟨had,fun n hn hnk => neg s hi he n hn (hnk.trans hh)⟩,?_⟩
  intro m hm h2 h3 hbad
  by_contra! hms
  obtain ⟨n,hn,hlim,hprime⟩ := pos m (hms.trans_le hs) hm h2 h3
  have hml : deadline m ≤ lo := (of_decide_eq_true (List.all_eq_true.mp ht m (List.mem_range.mpr hms))) hm
  exact hbad n hn (hlim.trans (hml.trans hl)) hprime

/-- The conjecture implies record advancement. Together with main and the
checked initial data this proves that H4 is equivalent to the original target. -/
theorem advance_of_conjecture (h : type_of% @OMA.S_mo_441001.main) : H4 := by
  classical
  intro b hb K _ _
  let A (m : ℕ) := 4 < m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m
  have witness (m : ℕ) (hm : A m) := h m hm.1 hm.2.1 hm.2.2
  let first (m : ℕ) := if hm : A m then (witness m hm).choose else 0
  let U := (Finset.range (b K+1)).sup first
  let L := K+1+U
  have hKL : K < L := by dsimp [L]; omega
  refine ⟨L,hKL,?_⟩
  by_contra! hle
  have hL := (hb L).1
  have hm : A (b L) := hL.1
  have hf := (witness (b L) hm).choose_spec
  have hin : b L ∈ Finset.range (b K+1) := Finset.mem_range.mpr (by omega)
  have hs : first (b L) ≤ U := Finset.le_sup hin
  simp only [first, dif_pos hm] at hs
  have hUL : U ≤ L := by dsimp [L]; omega
  exact hL.2 _ hf.1 (hs.trans hUL) hf.2

end OMA.R_mo_441001_R1
