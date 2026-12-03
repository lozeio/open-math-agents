import OMAReductions.R_mo_441001_R1
import Mathlib

noncomputable section
open Finset
namespace FibonacciPrimeShifts

def difference (s n : ℕ) := Nat.fib (s+n) - Nat.fib n

theorem difference_gt_one {s : ℕ} (hs : 4 < s) (n : ℕ) : 1 < difference s n := by
  have h1 := Nat.fib_mono (show n ≤ n+2 by omega)
  have h2 := Nat.fib_mono (show 3 ≤ n+3 by omega)
  have h3 := Nat.fib_mono (show n+4 ≤ s+n by omega)
  rw [show n+4=(n+2)+2 by omega, Nat.fib_add_two] at h3
  change Nat.fib (n+2) + Nat.fib (n+3) ≤ Nat.fib (s+n) at h3
  norm_num at h2
  unfold difference
  omega

theorem difference_lt {a b : ℕ} (ha : 4 < a) (hab : a < b) (n : ℕ) :
    difference a n < difference b n := by
  have h := (Nat.fib_lt_fib (show 2 ≤ a+n by omega)).mpr (show a+n < b+n by omega)
  have h' := Nat.fib_mono (show n ≤ a+n by omega)
  unfold difference
  omega

/-- The Fibonacci state transition is invertible modulo every positive modulus. -/
theorem periodic (M : ℕ) (hM : 0 < M) :
    ∃ P : ℕ, 0 < P ∧ ∀ n t : ℕ, Nat.fib n ≡ Nat.fib (n+t*P) [MOD M] := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let e : Equiv.Perm (ZMod M × ZMod M) :=
    { toFun := fun u => (u.2,u.1+u.2)
      invFun := fun u => (u.2-u.1,u.1)
      left_inv := by intro u; ext <;> simp
      right_inv := by intro u; ext <;> simp }
  let z : ZMod M × ZMod M := (0,1)
  have state (n : ℕ) : (e^n) z = ((Nat.fib n : ZMod M),(Nat.fib (n+1) : ZMod M)) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change ((Nat.fib (n+1) : ZMod M), (Nat.fib n : ZMod M) + (Nat.fib (n+1) : ZMod M)) =
        ((Nat.fib (n+1) : ZMod M),(Nat.fib (n+2) : ZMod M))
      rw [Nat.fib_add_two, Nat.cast_add]
  refine ⟨orderOf e, orderOf_pos e, ?_⟩
  intro n t
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have he : e^(n+t*orderOf e) = e^n := by
    rw [pow_add, Nat.mul_comm t, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
  have hh := congrArg Prod.fst (show (e^n) z = (e^(n+t*orderOf e)) z by rw [he])
  simpa only [state] using hh

/-- A strictly larger integer congruent to a modulo a² has a new prime divisor. -/
theorem gains_factor {a b : ℕ} (ha : 0 < a) (hab : a < b) (hm : a ≡ b [MOD a^2]) :
    a.primeFactors.card < b.primeFactors.card := by
  obtain ⟨c,hc⟩ := hm.dvd'
  have hbc : b = a*(1+a*c) := by
    have hsum : a+(b-a) = b := by omega
    rw [hc] at hsum
    nlinarith
  have hc' : c ≠ 0 := by
    rintro rfl
    simp at hbc
    omega
  have hbig : 1 < 1+a*c := by
    have := Nat.mul_pos ha (Nat.pos_of_ne_zero hc')
    omega
  have hcop : a.Coprime (1+a*c) := by simp
  have hnon : (1+a*c).primeFactors.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : 1+a*c ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  rw [hbc, Nat.primeFactors_mul ha.ne' (by omega), Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
  exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr hnon)

/-- Every positive move along the chosen progression increases the number of
distinct prime factors at every index of the finite set at once. -/
theorem simultaneous_lift (s d : ℕ) (hs : 4 < s) (hd : 0 < d) (S : Finset ℕ) :
    ∃ P : ℕ, 0 < P ∧ d ∣ P ∧ ∀ t : ℕ, 0 < t → ∀ n ∈ S,
      (difference s n).primeFactors.card < (difference (s+t*P) n).primeFactors.card := by
  let M := ∏ n ∈ S, (difference s n)^2
  have hM : 0 < M := Finset.prod_pos fun n _ => pow_pos (by have := difference_gt_one hs n; omega) _
  obtain ⟨Q,hQ,per⟩ := periodic M hM
  refine ⟨d*Q,Nat.mul_pos hd hQ, dvd_mul_right d Q, ?_⟩
  intro t ht n hn
  have hstep : 0 < t*(d*Q) := Nat.mul_pos ht (Nat.mul_pos hd hQ)
  have hlarger : s < s+t*(d*Q) := by omega
  apply gains_factor (by have := difference_gt_one hs n; omega) (difference_lt hs hlarger n)
  have hcong := per (s+n) (t*d)
  have heq : s+n+t*d*Q = s+t*(d*Q)+n := by ring
  rw [heq] at hcong
  have hs1 := Nat.fib_mono (show n ≤ s+n by omega)
  have hs2 := Nat.fib_mono (show n ≤ s+t*(d*Q)+n by omega)
  have hsub : difference s n ≡ difference (s+t*(d*Q)) n [MOD M] :=
    Nat.ModEq.sub' (iff_of_true hs1 hs2) hcong Nat.ModEq.rfl
  exact hsub.of_dvd (Finset.dvd_prod_of_mem (fun i => (difference s i)^2) hn)

/-- Arbitrarily many distinct divisors can be prescribed at all these indices,
within the progression of shifts s modulo d. -/
theorem many_at_seed (s d : ℕ) (hs : 4 < s) (hd : 0 < d) (S : Finset ℕ) (r : ℕ) :
    ∃ b : ℕ, s ≤ b ∧ b ≡ s [MOD d] ∧ ∀ n ∈ S, r ≤ (difference b n).primeFactors.card := by
  induction r with
  | zero => exact ⟨s,le_rfl,Nat.ModEq.rfl,fun _ _ => Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨b,hsb,hcong,hb⟩ := ih
    obtain ⟨P,hP,hdP,h⟩ := simultaneous_lift b d (by omega) hd S
    refine ⟨b+P,by omega,?_,?_⟩
    · exact (show b+P ≡ b+0 [MOD d] from Nat.ModEq.rfl.add (Nat.modEq_zero_iff_dvd.mpr hdP)).trans hcong
    · intro n hn
      have grow := h 1 (by decide) n hn
      simp only [one_mul] at grow
      exact (hb n hn).trans_lt grow

/-- Every admissible progression of shifts contains an entire later progression
on which any prescribed finite set of terms has at least r distinct prime
divisors in each term. The new step is a multiple of the prescribed step. -/
theorem many_on_progression (s d : ℕ) (hs : 4 < s) (hd : 0 < d)
    (S : Finset ℕ) (r L : ℕ) :
    ∃ b P : ℕ, L ≤ b ∧ s ≤ b ∧ 0 < P ∧ d ∣ P ∧ b ≡ s [MOD d] ∧
      ∀ t n : ℕ, n ∈ S → r ≤ (difference (b+t*P) n).primeFactors.card := by
  obtain ⟨a,hsa,ha,hr⟩ := many_at_seed s d hs hd S r
  obtain ⟨P,hP,hdP,grow⟩ := simultaneous_lift a d (by omega) hd S
  let b := a+(L+1)*P
  have hLb : L ≤ b := by
    dsimp [b]
    have := Nat.le_mul_of_pos_right (L+1) hP
    omega
  have hab : a ≤ b := Nat.le_add_right _ _
  have hdb : d ∣ (L+1)*P := dvd_mul_of_dvd_right hdP _
  have hc : b ≡ s [MOD d] :=
    (show b ≡ a+0 [MOD d] from Nat.ModEq.rfl.add (Nat.modEq_zero_iff_dvd.mpr hdb)).trans ha
  refine ⟨b,P,hLb,hsa.trans hab,hP,hdP,hc,?_⟩
  intro t n hn
  have h := grow (L+1+t) (by omega) n hn
  have he : b+t*P = a+(L+1+t)*P := by dsimp [b]; ring
  rw [he]
  exact (hr n hn).trans h.le

theorem prime_free_progression (S : Finset ℕ) (L : ℕ) :
    ∃ b P : ℕ, L ≤ b ∧ 4 < b ∧ 0 < P ∧ 6 ∣ P ∧ b ≡ 5 [MOD 6] ∧
      ∀ t n : ℕ, n ∈ S → ¬ (difference (b+t*P) n).Prime := by
  obtain ⟨b,P,hL,hb,hP,h6,hmod,h⟩ := many_on_progression 5 6 (by decide) (by decide) S 2 L
  refine ⟨b,P,hL,by omega,hP,h6,hmod,?_⟩
  intro t n hn hprime
  have hh := h t n hn
  rw [Nat.Prime.primeFactors hprime, Finset.card_singleton] at hh
  omega

end FibonacciPrimeShifts

theorem OMA.solution : OMA.R_mo_441001_R1.H1 := by
  intro K
  obtain ⟨b,P,_,hb,_,_,hc,h⟩ := FibonacciPrimeShifts.prime_free_progression (Finset.range (K+1)) 0
  have hmod : b%6=5 := by simpa only [Nat.ModEq, Nat.reduceMod] using hc
  refine ⟨b,⟨hb,by omega,by omega⟩,?_⟩
  intro n _ hn
  have hh := h 0 n (Finset.mem_range.mpr (by omega))
  simpa only [Nat.zero_mul,Nat.add_zero,FibonacciPrimeShifts.difference] using hh
