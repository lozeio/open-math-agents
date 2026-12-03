import OMAReductions.R_mo_441001_R1
import Mathlib

/-! The shared Lucas certificate verifier is adapted from the Apache-2.0 project
file reductions/oeis-a304916.R2.lean, contributed by @AndrewG179, which credits
@connoranderson's OeisA245211.conjecture.R3.H1. The certificates and the
Fibonacci witness tables below are specific to this problem.
https://github.com/lefttosolve2/open-math-agents/blob/5944580668901f05890813d961f9bf7d36df96f3/reductions/oeis-a304916.R2.lean
-/
namespace FibonacciLucas
theorem bounded_pow_mod (p a k e : ℕ) (hk : e < 2^k) :
    (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
      (fun _ f t => (f (t/2)^2*(if t%2=0 then 1 else a))%p) k e) = a^e%p := by
  induction k generalizing e with
  | zero =>
    have : e=0 := by simpa using hk
    subst e
    simp
  | succ k ih =>
    have h : e/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by simpa [pow_succ] using hk)
    change ((_ : ℕ)^2*(if e%2=0 then 1 else a))%p = a^e%p
    rw [ih _ h]
    have he : e = e/2*2 + e%2 := by omega
    conv_rhs => rw [he,pow_add,pow_mul]
    have ha : (if e%2=0 then 1 else a) = a^(e%2) := by
      split <;> rename_i hbit
      · simp [hbit]
      · simp [show e%2=1 by omega]
    rw [ha]
    exact ((Nat.mod_modEq _ _).pow 2).mul_right _

end FibonacciLucas

namespace FibonacciComposite

def powerMod (p a e : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
    (fun _ f t => (f (t/2)^2*(if t%2=0 then 1 else a))%p) (p.log2+1) e

/-- A small proper divisor or a violated Fermat congruence certifies compositeness. -/
def rejects (p a : ℕ) : Bool :=
  (decide (1<a ∧ a<p)) && ((p%a == 0) || (powerMod p a (p-1) != 1))

theorem rejects_sound (p a : ℕ) (h : rejects p a = true) : ¬ p.Prime := by
  intro hp
  have ht := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,halt⟩ := of_decide_eq_true ht.1
  rcases Bool.or_eq_true_iff.mp ht.2 with hdiv | hfermat
  · have hd : a ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
    rcases (Nat.dvd_prime hp).mp hd with h1 | he <;> omega
  · have hc : a.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) halt)).symm
    have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
    have hbound : p-1 < 2^(p.log2+1) := (Nat.sub_le _ _).trans_lt Nat.lt_log2_self
    have he : powerMod p a (p-1) = 1 := by
      rw [powerMod,FibonacciLucas.bounded_pow_mod p a _ _ hbound]
      exact Eq.trans (show a^(p-1)%p=1%p from hf) (Nat.mod_eq_of_lt hp.one_lt)
    simp [he] at hfermat

theorem interval (m lo len : ℕ) (w : List ℕ)
    (h : (List.range len).all (fun i => rejects
      (Nat.fastFib (m+(lo+i))-Nat.fastFib (lo+i)) (w[i]?.getD 0)) = true)
    (n : ℕ) (hl : lo ≤ n) (hr : n < lo+len) : ¬ (Nat.fib (m+n)-Nat.fib n).Prime := by
  have hi : n-lo < len := by omega
  have hs := List.all_eq_true.mp h (n-lo) (List.mem_range.mpr hi)
  have h' := rejects_sound _ _ hs
  simpa only [Nat.fastFib_eq, show lo+(n-lo)=n by omega] using h'

end FibonacciComposite

namespace FibonacciCompositeTable
open FibonacciComposite

theorem prefix_5 (n : ℕ) (hn : 0<n) (hK : n≤0) : ¬ (Nat.fib (5+n)-Nat.fib n).Prime := by
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_7_1 (n : ℕ) (hl : 1≤n) (hr : n<3) :
    ¬ (Nat.fib (7+n)-Nat.fib n).Prime :=
  interval 7 1 2 [2, 3] (by decide +kernel) n hl hr

theorem prefix_7 (n : ℕ) (hn : 0<n) (hK : n≤2) : ¬ (Nat.fib (7+n)-Nat.fib n).Prime := by
  exact block_7_1 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_11_1 (n : ℕ) (hl : 1≤n) (hr : n<4) :
    ¬ (Nat.fib (11+n)-Nat.fib n).Prime :=
  interval 11 1 3 [11, 2, 3] (by decide +kernel) n hl hr

theorem prefix_11 (n : ℕ) (hn : 0<n) (hK : n≤3) : ¬ (Nat.fib (11+n)-Nat.fib n).Prime := by
  exact block_11_1 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_13_1 (n : ℕ) (hl : 1≤n) (hr : n<5) :
    ¬ (Nat.fib (13+n)-Nat.fib n).Prime :=
  interval 13 1 4 [2, 3, 5, 2] (by decide +kernel) n hl hr

theorem prefix_13 (n : ℕ) (hn : 0<n) (hK : n≤4) : ¬ (Nat.fib (13+n)-Nat.fib n).Prime := by
  exact block_13_1 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_19_1 (n : ℕ) (hl : 1≤n) (hr : n<6) :
    ¬ (Nat.fib (19+n)-Nat.fib n).Prime :=
  interval 19 1 5 [2, 5, 3, 2, 71] (by decide +kernel) n hl hr

theorem prefix_19 (n : ℕ) (hn : 0<n) (hK : n≤5) : ¬ (Nat.fib (19+n)-Nat.fib n).Prime := by
  exact block_19_1 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_23_1 (n : ℕ) (hl : 1≤n) (hr : n<12) :
    ¬ (Nat.fib (23+n)-Nat.fib n).Prime :=
  interval 23 1 11 [199, 2, 19, 5, 2, 3, 7, 2, 5, 3, 2] (by decide +kernel) n hl hr

theorem prefix_23 (n : ℕ) (hn : 0<n) (hK : n≤11) : ¬ (Nat.fib (23+n)-Nat.fib n).Prime := by
  exact block_23_1 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_31_1 (n : ℕ) (hl : 1≤n) (hr : n<25) :
    ¬ (Nat.fib (31+n)-Nat.fib n).Prime :=
  interval 31 1 24 [2, 3, 5, 2, 67, 3, 2, 5, 179, 2, 11, 4153, 2, 3, 907, 2, 59, 3, 2, 13, 11, 2, 5, 1931] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_31_25 (n : ℕ) (hl : 25≤n) (hr : n<49) :
    ¬ (Nat.fib (31+n)-Nat.fib n).Prime :=
  interval 31 25 24 [2, 3, 13, 2, 2, 3, 2, 4337, 5, 2, 1597, 83, 2, 3, 131, 2, 11, 3, 2, 19, 631, 2, 29167, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_31_49 (n : ℕ) (hl : 49≤n) (hr : n<56) :
    ¬ (Nat.fib (31+n)-Nat.fib n).Prime :=
  interval 31 49 7 [2, 3, 11, 2, 5, 3, 2] (by decide +kernel) n hl hr

theorem prefix_31 (n : ℕ) (hn : 0<n) (hK : n≤55) : ¬ (Nat.fib (31+n)-Nat.fib n).Prime := by
  by_cases h1 : n < 25
  · exact block_31_1 n (by omega) h1
  by_cases h25 : n < 49
  · exact block_31_25 n (by omega) h25
  exact block_31_49 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_89_1 (n : ℕ) (hl : 1≤n) (hr : n<25) :
    ¬ (Nat.fib (89+n)-Nat.fib n).Prime :=
  interval 89 1 24 [3, 2, 2, 5, 2, 7, 2, 2, 3, 353, 2, 11, 3, 2, 37, 2, 2, 53201, 5, 2, 3, 7, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_89_25 (n : ℕ) (hl : 25≤n) (hr : n<49) :
    ¬ (Nat.fib (89+n)-Nat.fib n).Prime :=
  interval 89 25 24 [3, 2, 241, 293, 2, 7, 2, 2, 3, 5, 2, 2, 3, 2, 5, 331, 2, 11, 56659, 2, 3, 7, 2, 139] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_89_49 (n : ℕ) (hl : 49≤n) (hr : n<73) :
    ¬ (Nat.fib (89+n)-Nat.fib n).Prime :=
  interval 89 49 24 [3, 2, 2, 11, 2, 5, 2, 2, 3, 2, 2, 587, 3, 2, 103, 5, 2, 197, 89, 2, 3, 7, 2, 11] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_89_73 (n : ℕ) (hl : 73≤n) (hr : n<90) :
    ¬ (Nat.fib (89+n)-Nat.fib n).Prime :=
  interval 89 73 17 [3, 2, 59, 2, 2, 7, 5, 2, 3, 11, 2, 5, 3, 2, 32983, 2, 2] (by decide +kernel) n hl hr

theorem prefix_89 (n : ℕ) (hn : 0<n) (hK : n≤89) : ¬ (Nat.fib (89+n)-Nat.fib n).Prime := by
  by_cases h1 : n < 25
  · exact block_89_1 n (by omega) h1
  by_cases h25 : n < 49
  · exact block_89_25 n (by omega) h25
  by_cases h49 : n < 73
  · exact block_89_49 n (by omega) h49
  exact block_89_73 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_119_1 (n : ℕ) (hl : 1≤n) (hr : n<25) :
    ¬ (Nat.fib (119+n)-Nat.fib n).Prime :=
  interval 119 1 24 [709, 2, 293, 37, 2, 3, 5, 2, 53, 3, 2, 5, 4663, 2, 7, 43, 2, 3, 2, 2, 13, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_119_25 (n : ℕ) (hl : 25≤n) (hr : n<49) :
    ¬ (Nat.fib (119+n)-Nat.fib n).Prime :=
  interval 119 25 24 [97, 2, 5, 13, 2, 3, 7, 2, 19, 3, 2, 53, 5, 2, 7, 229, 2, 3, 71, 2, 1553, 3, 2, 103] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_119_49 (n : ℕ) (hl : 49≤n) (hr : n<73) :
    ¬ (Nat.fib (119+n)-Nat.fib n).Prime :=
  interval 119 49 24 [13, 2, 19, 5, 2, 3, 7, 2, 5, 3, 2, 43, 37, 2, 7, 2, 2, 3, 5, 2, 19, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_119_73 (n : ℕ) (hl : 73≤n) (hr : n<97) :
    ¬ (Nat.fib (119+n)-Nat.fib n).Prime :=
  interval 119 73 24 [3733, 2, 51829, 2, 2, 3, 7, 2, 331, 3, 2, 13, 1597, 2, 5, 2, 2, 3, 13, 2, 2, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_119_97 (n : ℕ) (hl : 97≤n) (hr : n<108) :
    ¬ (Nat.fib (119+n)-Nat.fib n).Prime :=
  interval 119 97 11 [5, 2, 37, 3499, 2, 3, 7, 2, 13, 3, 2] (by decide +kernel) n hl hr

theorem prefix_119 (n : ℕ) (hn : 0<n) (hK : n≤107) : ¬ (Nat.fib (119+n)-Nat.fib n).Prime := by
  by_cases h1 : n < 25
  · exact block_119_1 n (by omega) h1
  by_cases h25 : n < 49
  · exact block_119_25 n (by omega) h25
  by_cases h49 : n < 73
  · exact block_119_49 n (by omega) h49
  by_cases h73 : n < 97
  · exact block_119_73 n (by omega) h73
  exact block_119_97 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_1 (n : ℕ) (hl : 1≤n) (hr : n<25) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 1 24 [5, 2, 19, 31, 2, 3, 7, 2, 13, 3, 2, 11, 373, 2, 7, 5, 2, 3, 173, 2, 5, 3, 2, 1039] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_25 (n : ℕ) (hl : 25≤n) (hr : n<49) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 25 24 [2, 2, 2, 2, 2, 3, 5, 2, 191, 3, 2, 5, 13, 2, 7, 2789, 2, 3, 28019, 2, 2, 3, 2, 59] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_49 (n : ℕ) (hl : 49≤n) (hr : n<73) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 49 24 [19597, 2, 5, 11, 2, 3, 7, 2, 19, 3, 2, 179, 5, 2, 7, 31, 2, 3, 2, 2, 131, 3, 2, 11] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_73 (n : ℕ) (hl : 73≤n) (hr : n<97) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 73 24 [67, 2, 19, 5, 2, 3, 7, 2, 5, 3, 2, 2, 127, 2, 7, 227, 2, 3, 5, 2, 13, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_97 (n : ℕ) (hl : 97≤n) (hr : n<121) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 97 24 [269, 2, 2, 13, 2, 3, 7, 2, 3919, 3, 2, 79, 2, 2, 5, 11, 2, 3, 2, 2, 157, 3, 2, 1597] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_121 (n : ℕ) (hl : 121≤n) (hr : n<145) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 121 24 [5, 2, 2, 31, 2, 3, 7, 2, 19, 3, 2, 11, 5701, 2, 7, 5, 2, 3, 2, 2, 5, 3, 2, 35869] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_145 (n : ℕ) (hl : 145≤n) (hr : n<169) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 145 24 [409, 2, 19, 71, 2, 3, 5, 2, 4931, 3, 2, 5, 1951, 2, 7, 2, 2, 3, 13, 2, 19, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_169 (n : ℕ) (hl : 169≤n) (hr : n<193) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 169 24 [1051, 2, 5, 11, 2, 3, 7, 2, 13, 3, 2, 101, 5, 2, 7, 13, 2, 3, 87211, 2, 2, 3, 2, 11] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_193 (n : ℕ) (hl : 193≤n) (hr : n<217) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 193 24 [173, 2, 467, 5, 2, 3, 7, 2, 5, 3, 2, 2789, 13, 2, 7, 4283, 2, 3, 5, 2, 127, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_217 (n : ℕ) (hl : 217≤n) (hr : n<241) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 217 24 [60509, 2, 13, 2, 2, 3, 7, 2, 13553, 3, 2, 69739, 2, 2, 5, 11, 2, 3, 43, 2, 19, 3, 2, 13] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_241 (n : ℕ) (hl : 241≤n) (hr : n<265) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 241 24 [5, 2, 2, 31, 2, 3, 7, 2, 2, 3, 2, 11, 257, 2, 7, 5, 2, 3, 2503, 2, 5, 3, 2, 79] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_265 (n : ℕ) (hl : 265≤n) (hr : n<289) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 265 24 [1459, 2, 1319, 13, 2, 3, 5, 2, 19, 3, 2, 5, 67, 2, 7, 59, 2, 3, 2, 2, 2, 3, 2, 71] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_289 (n : ℕ) (hl : 289≤n) (hr : n<313) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 289 24 [13, 2, 5, 11, 2, 3, 7, 2, 2, 3, 2, 2, 5, 2, 7, 31, 2, 3, 317, 2, 19, 3, 2, 11] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_313 (n : ℕ) (hl : 313≤n) (hr : n<337) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 313 24 [2, 2, 2, 5, 2, 3, 7, 2, 5, 3, 2, 13, 881, 2, 7, 3613, 2, 3, 5, 2, 1567, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_337 (n : ℕ) (hl : 337≤n) (hr : n<361) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 337 24 [2, 2, 2, 2, 2, 3, 7, 2, 13, 3, 2, 7829, 409, 2, 5, 11, 2, 3, 193, 2, 9103, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_361 (n : ℕ) (hl : 361≤n) (hr : n<385) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 361 24 [5, 2, 19, 31, 2, 3, 7, 2, 2, 3, 2, 11, 13, 2, 7, 5, 2, 3, 4799, 2, 5, 3, 2, 379] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_385 (n : ℕ) (hl : 385≤n) (hr : n<409) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 385 24 [2, 2, 13, 2, 2, 3, 5, 2, 2, 3, 2, 5, 17911, 2, 7, 4649, 2, 3, 419, 2, 1367, 3, 2, 13] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_409 (n : ℕ) (hl : 409≤n) (hr : n<433) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 409 24 [1597, 2, 5, 11, 2, 3, 7, 2, 19, 3, 2, 79, 5, 2, 7, 31, 2, 3, 83003, 2, 13, 3, 2, 11] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_433 (n : ℕ) (hl : 433≤n) (hr : n<457) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 433 24 [157, 2, 19, 5, 2, 3, 7, 2, 5, 3, 2, 857, 619, 2, 7, 97081, 2, 3, 5, 2, 19, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_167_457 (n : ℕ) (hl : 457≤n) (hr : n<468) :
    ¬ (Nat.fib (167+n)-Nat.fib n).Prime :=
  interval 167 457 11 [13, 2, 131, 1597, 2, 3, 7, 2, 2, 3, 2] (by decide +kernel) n hl hr

theorem prefix_167 (n : ℕ) (hn : 0<n) (hK : n≤467) : ¬ (Nat.fib (167+n)-Nat.fib n).Prime := by
  by_cases h1 : n < 25
  · exact block_167_1 n (by omega) h1
  by_cases h25 : n < 49
  · exact block_167_25 n (by omega) h25
  by_cases h49 : n < 73
  · exact block_167_49 n (by omega) h49
  by_cases h73 : n < 97
  · exact block_167_73 n (by omega) h73
  by_cases h97 : n < 121
  · exact block_167_97 n (by omega) h97
  by_cases h121 : n < 145
  · exact block_167_121 n (by omega) h121
  by_cases h145 : n < 169
  · exact block_167_145 n (by omega) h145
  by_cases h169 : n < 193
  · exact block_167_169 n (by omega) h169
  by_cases h193 : n < 217
  · exact block_167_193 n (by omega) h193
  by_cases h217 : n < 241
  · exact block_167_217 n (by omega) h217
  by_cases h241 : n < 265
  · exact block_167_241 n (by omega) h241
  by_cases h265 : n < 289
  · exact block_167_265 n (by omega) h265
  by_cases h289 : n < 313
  · exact block_167_289 n (by omega) h289
  by_cases h313 : n < 337
  · exact block_167_313 n (by omega) h313
  by_cases h337 : n < 361
  · exact block_167_337 n (by omega) h337
  by_cases h361 : n < 385
  · exact block_167_361 n (by omega) h361
  by_cases h385 : n < 409
  · exact block_167_385 n (by omega) h385
  by_cases h409 : n < 433
  · exact block_167_409 n (by omega) h409
  by_cases h433 : n < 457
  · exact block_167_433 n (by omega) h433
  exact block_167_457 n (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_1 (n : ℕ) (hl : 1≤n) (hr : n<25) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 1 24 [11, 2, 5, 2, 2, 3, 53, 2, 3257, 3, 2, 1123, 5, 2, 19, 2, 2, 3, 2, 2, 11, 3, 2, 71] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_25 (n : ℕ) (hl : 25≤n) (hr : n<49) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 25 24 [3833, 2, 83, 5, 2, 3, 11, 2, 5, 3, 2, 37, 719, 2, 9349, 127, 2, 3, 5, 2, 8539, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_49 (n : ℕ) (hl : 49≤n) (hr : n<73) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 49 24 [347, 2, 11, 5233, 2, 3, 37, 2, 149, 3, 2, 2, 11, 2, 5, 2, 2, 3, 2, 2, 19, 3, 2, 3109] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_73 (n : ℕ) (hl : 73≤n) (hr : n<97) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 73 24 [5, 2, 37643, 2, 2, 3, 2, 2, 11, 3, 2, 68659, 457, 2, 19, 5, 2, 3, 11, 2, 5, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_97 (n : ℕ) (hl : 97≤n) (hr : n<121) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 97 24 [139, 2, 103, 2, 2, 3, 5, 2, 19, 3, 2, 5, 2, 2, 11, 37, 2, 3, 53, 2, 683, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_121 (n : ℕ) (hl : 121≤n) (hr : n<145) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 121 24 [11, 2, 5, 4027, 2, 3, 359, 2, 2, 3, 2, 2, 5, 2, 2, 2, 2, 3, 643, 2, 11, 3, 2, 3727] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_145 (n : ℕ) (hl : 145≤n) (hr : n<169) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 145 24 [1409, 2, 2, 5, 2, 3, 11, 2, 5, 3, 2, 2, 2, 2, 19, 499, 2, 3, 5, 2, 43, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_169 (n : ℕ) (hl : 169≤n) (hr : n<193) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 169 24 [37, 2, 11, 54679, 2, 3, 439, 2, 19, 3, 2, 75167, 11, 2, 5, 1993, 2, 3, 2, 2, 139, 3, 2, 73] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_193 (n : ℕ) (hl : 193≤n) (hr : n<217) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 193 24 [5, 2, 19, 53, 2, 3, 30931, 2, 11, 3, 2, 577, 149, 2, 37, 5, 2, 3, 11, 2, 5, 3, 2, 71741] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_217 (n : ℕ) (hl : 217≤n) (hr : n<241) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 217 24 [331, 2, 863, 197, 2, 3, 5, 2, 131, 3, 2, 5, 73, 2, 11, 2, 2, 3, 139, 2, 2, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_241 (n : ℕ) (hl : 241≤n) (hr : n<265) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 241 24 [11, 2, 5, 2, 2, 3, 1733, 2, 19, 3, 2, 1151, 5, 2, 1087, 2, 2, 3, 2, 2, 11, 3, 2, 37] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_265 (n : ℕ) (hl : 265≤n) (hr : n<289) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 265 24 [2, 2, 19, 5, 2, 3, 11, 2, 5, 3, 2, 509, 53, 2, 83, 2, 2, 3, 5, 2, 19, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_289 (n : ℕ) (hl : 289≤n) (hr : n<313) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 289 24 [2, 2, 11, 193, 2, 3, 51151, 2, 43, 3, 2, 4421, 11, 2, 5, 53, 2, 3, 103, 2, 1307, 3, 2, 2111] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_313 (n : ℕ) (hl : 313≤n) (hr : n<337) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 313 24 [5, 2, 1487, 149, 2, 3, 197, 2, 11, 3, 2, 2, 3803, 2, 139, 5, 2, 3, 11, 2, 5, 3, 2, 1187] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_337 (n : ℕ) (hl : 337≤n) (hr : n<361) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 337 24 [97, 2, 19, 37, 2, 3, 5, 2, 2, 3, 2, 5, 10477, 2, 11, 4049, 2, 3, 131, 2, 19, 3, 2, 2903] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_361 (n : ℕ) (hl : 361≤n) (hr : n<385) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 361 24 [11, 2, 5, 673, 2, 3, 34301, 2, 22751, 3, 2, 2, 5, 2, 19, 2, 2, 3, 2, 2, 11, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_385 (n : ℕ) (hl : 385≤n) (hr : n<409) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 385 24 [43, 2, 2, 5, 2, 3, 11, 2, 5, 3, 2, 2, 37, 2, 2, 2, 2, 3, 5, 2, 787, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_409 (n : ℕ) (hl : 409≤n) (hr : n<433) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 409 24 [2, 2, 11, 53, 2, 3, 2, 2, 743, 3, 2, 29837, 11, 2, 5, 127, 2, 3, 149, 2, 19, 3, 2, 1049] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_433 (n : ℕ) (hl : 433≤n) (hr : n<457) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 433 24 [5, 2, 37, 6833, 2, 3, 53, 2, 11, 3, 2, 71, 2, 2, 19, 5, 2, 3, 11, 2, 5, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_457 (n : ℕ) (hl : 457≤n) (hr : n<481) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 457 24 [9349, 2, 2, 59, 2, 3, 5, 2, 19, 3, 2, 5, 2, 2, 11, 607, 2, 3, 659, 2, 2, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_481 (n : ℕ) (hl : 481≤n) (hr : n<505) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 481 24 [11, 2, 5, 97, 2, 3, 2, 2, 2, 3, 2, 37, 5, 2, 907, 2, 2, 3, 2, 2, 11, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_505 (n : ℕ) (hl : 505≤n) (hr : n<529) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 505 24 [2, 2, 32869, 5, 2, 3, 11, 2, 5, 3, 2, 2, 43, 2, 19, 53, 2, 3, 5, 2, 73, 3, 2, 5] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_529 (n : ℕ) (hl : 529≤n) (hr : n<553) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 529 24 [25703, 2, 11, 631, 2, 3, 1439, 2, 19, 3, 2, 6719, 11, 2, 5, 2, 2, 3, 53, 2, 37, 3, 2, 127] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_553 (n : ℕ) (hl : 553≤n) (hr : n<577) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 553 24 [5, 2, 19, 2, 2, 3, 97387, 2, 11, 3, 2, 91459, 4649, 2, 2503, 5, 2, 3, 11, 2, 5, 3, 2, 59] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_577 (n : ℕ) (hl : 577≤n) (hr : n<601) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 577 24 [33503, 2, 5081, 2, 2, 3, 5, 2, 599, 3, 2, 5, 2, 2, 11, 2, 2, 3, 857, 2, 16931, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_601 (n : ℕ) (hl : 601≤n) (hr : n<625) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 601 24 [11, 2, 5, 22741, 2, 3, 157, 2, 19, 3, 2, 149, 5, 2, 83, 197, 2, 3, 103, 2, 11, 3, 2, 2] (by decide +kernel) n hl hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem block_191_625 (n : ℕ) (hl : 625≤n) (hr : n<640) :
    ¬ (Nat.fib (191+n)-Nat.fib n).Prime :=
  interval 191 625 15 [37, 2, 19, 5, 2, 3, 11, 2, 5, 3, 2, 73, 2, 2, 283] (by decide +kernel) n hl hr

theorem prefix_191 (n : ℕ) (hn : 0<n) (hK : n≤639) : ¬ (Nat.fib (191+n)-Nat.fib n).Prime := by
  by_cases h1 : n < 25
  · exact block_191_1 n (by omega) h1
  by_cases h25 : n < 49
  · exact block_191_25 n (by omega) h25
  by_cases h49 : n < 73
  · exact block_191_49 n (by omega) h49
  by_cases h73 : n < 97
  · exact block_191_73 n (by omega) h73
  by_cases h97 : n < 121
  · exact block_191_97 n (by omega) h97
  by_cases h121 : n < 145
  · exact block_191_121 n (by omega) h121
  by_cases h145 : n < 169
  · exact block_191_145 n (by omega) h145
  by_cases h169 : n < 193
  · exact block_191_169 n (by omega) h169
  by_cases h193 : n < 217
  · exact block_191_193 n (by omega) h193
  by_cases h217 : n < 241
  · exact block_191_217 n (by omega) h217
  by_cases h241 : n < 265
  · exact block_191_241 n (by omega) h241
  by_cases h265 : n < 289
  · exact block_191_265 n (by omega) h265
  by_cases h289 : n < 313
  · exact block_191_289 n (by omega) h289
  by_cases h313 : n < 337
  · exact block_191_313 n (by omega) h313
  by_cases h337 : n < 361
  · exact block_191_337 n (by omega) h337
  by_cases h361 : n < 385
  · exact block_191_361 n (by omega) h361
  by_cases h385 : n < 409
  · exact block_191_385 n (by omega) h385
  by_cases h409 : n < 433
  · exact block_191_409 n (by omega) h409
  by_cases h433 : n < 457
  · exact block_191_433 n (by omega) h433
  by_cases h457 : n < 481
  · exact block_191_457 n (by omega) h457
  by_cases h481 : n < 505
  · exact block_191_481 n (by omega) h481
  by_cases h505 : n < 529
  · exact block_191_505 n (by omega) h505
  by_cases h529 : n < 553
  · exact block_191_529 n (by omega) h529
  by_cases h553 : n < 577
  · exact block_191_553 n (by omega) h553
  by_cases h577 : n < 601
  · exact block_191_577 n (by omega) h577
  by_cases h601 : n < 625
  · exact block_191_601 n (by omega) h601
  exact block_191_625 n (by omega) (by omega)

end FibonacciCompositeTable

theorem OMA.solution : OMA.R_mo_441001_R1.H3 := by
  intro s K h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact FibonacciCompositeTable.prefix_5
  · exact FibonacciCompositeTable.prefix_7
  · exact FibonacciCompositeTable.prefix_11
  · exact FibonacciCompositeTable.prefix_13
  · exact FibonacciCompositeTable.prefix_19
  · exact FibonacciCompositeTable.prefix_23
  · exact FibonacciCompositeTable.prefix_31
  · exact FibonacciCompositeTable.prefix_89
  · exact FibonacciCompositeTable.prefix_119
  · exact FibonacciCompositeTable.prefix_167
  · exact FibonacciCompositeTable.prefix_191
