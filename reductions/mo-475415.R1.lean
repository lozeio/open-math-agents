import OMAStatements.S_mo_475415
import Mathlib

/-!
# Prime values of recurrences and modular returns on progressions

Richard Stanley's question is at https://mathoverflow.net/questions/475415.
The original formal statement is by @JeremyDevs. This reduction separates the
Noetherian constraint on constant arithmetic progressions, the descent to integer
coefficients, first-order recurrences, and the remaining higher-order case.
-/

namespace OMA.R_mo_475415_R1
open Finset

/-- P-recursive integer sequences have only finitely many constant values on full progressions. -/
def H1 : Prop := ∀ (f : ℕ → ℤ) (d : ℕ) (P : Fin (d+1) → Polynomial ℝ),
  P (Fin.last d) ≠ 0 → (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℝ)*(f (n+i):ℝ) = 0) → (({c : ℤ | ∃ m t : ℕ, 0<t ∧ ∀ j : ℕ, f (m+t*j)=c} : Set ℤ)).Finite

/-- Descent of the real polynomial coefficients to the integers, preserving the order. -/
def H2 : Prop := ∀ (f : ℕ → ℤ) (d : ℕ) (P : Fin (d+1) → Polynomial ℝ),
  P (Fin.last d) ≠ 0 → (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℝ)*(f (n+i):ℝ) = 0) →
  ∃ Q : Fin (d+1) → Polynomial ℤ, Q (Fin.last d) ≠ 0 ∧ (∀ n : ℕ, ∑ i : Fin (d+1), (Q i).eval (n:ℤ)*f (n+i) = 0)

/-- The claim for all integer polynomial recurrences of order at most one. -/
def H3 : Prop := ∀ (f : ℕ → ℤ) (d : ℕ), d ≤ 1 → ∀ P : Fin (d+1) → Polynomial ℤ,
  P (Fin.last d) ≠ 0 → (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℤ)*f (n+i) = 0) → (∀ B : ℕ, ∃ n, B < (f n).natAbs) → (({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ)).Infinite

/-- The higher-order case restricted to sequences with an obstruction to modular return. -/
def H4 : Prop := ∀ (f : ℕ → ℤ) (d : ℕ), 2 ≤ d → ∀ P : Fin (d+1) → Polynomial ℤ,
  P (Fin.last d) ≠ 0 → (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℤ)*f (n+i) = 0) → (∀ B : ℕ, ∃ n, B < (f n).natAbs) → ¬(∀ B N : ℕ, ∃ m : ℕ, N ≤ m ∧ B < (f m).natAbs ∧ ∃ t : ℕ, 0<t ∧
    ∀ j : ℕ, (f m : ZMod ((f m).natAbs^2)) = (f (m+t*j) : ℤ)) → (({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ)).Infinite

theorem equal_of_prime_residue (x y : ℤ) (hx : 2<x.natAbs)
    (hy : y.natAbs ≤ 1 ∨ y.natAbs.Prime) (hz : (x : ZMod (x.natAbs^2)) = y) : x=y := by
  let p := x.natAbs
  have sq : ((p^2 : ℕ):ℤ) ∣ y-x := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz
  have pd : (p:ℤ) ∣ y-x := (show (p:ℤ) ∣ ((p^2:ℕ):ℤ) by exact_mod_cast (dvd_pow_self p (by decide : 2≠0))).trans sq
  have px : (p:ℤ) ∣ x := Int.natCast_dvd.mpr (dvd_refl _)
  have divides : p ∣ y.natAbs := Int.natCast_dvd.mp (by simpa using dvd_add pd px)
  have small : y.natAbs ≤ p := by
    rcases hy with low | prime
    · dsimp [p]; omega
    · rcases (Nat.dvd_prime prime).mp divides with e|e
      · dsimp [p] at e; omega
      · omega
  have distance : (y-x).natAbs < ((p^2:ℕ):ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    apply (Int.natAbs_sub_le y x).trans_lt
    change y.natAbs+p < p^2
    have pos : 3≤p := hx
    nlinarith [Nat.mul_le_mul_left p pos]
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs sq distance)).symm

theorem composites_of_returns {f : ℕ → ℤ} (finite : (({c : ℤ | ∃ m t : ℕ, 0<t ∧ ∀ j : ℕ, f (m+t*j)=c} : Set ℤ)).Finite) (freq : (∀ B N : ℕ, ∃ m : ℕ, N ≤ m ∧ B < (f m).natAbs ∧ ∃ t : ℕ, 0<t ∧
    ∀ j : ℕ, (f m : ZMod ((f m).natAbs^2)) = (f (m+t*j) : ℤ))) :
    (({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ)).Infinite := by
  classical
  by_contra bad
  have finit : (({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ)).Finite := Set.not_infinite.mp bad
  obtain ⟨N,hN⟩ := finit.bddAbove
  obtain ⟨B,hB⟩ := (finite.image Int.natAbs).bddAbove
  obtain ⟨m,hm,high,t,ht,hr⟩ := freq (max B 2) (N+1)
  have xbig : 2<(f m).natAbs := (le_max_right _ _).trans_lt high
  have all (j : ℕ) : f (m+t*j)=f m := by
    have beyond : N < m+t*j := by omega
    have good : (f (m+t*j)).natAbs ≤ 1 ∨ (f (m+t*j)).natAbs.Prime := by
      by_contra! both
      exact (not_le_of_gt beyond) (hN (show m+t*j ∈ ({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ) from ⟨both.1,both.2⟩))
    exact (equal_of_prime_residue _ _ xbig good (hr j)).symm
  have on : f m ∈ ({c : ℤ | ∃ m t : ℕ, 0<t ∧ ∀ j : ℕ, f (m+t*j)=c} : Set ℤ) := ⟨m,t,ht,all⟩
  exact (not_le_of_gt ((le_max_left _ _).trans_lt high)) (hB ⟨f m,on,rfl⟩)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_475415.main := by
  intro finite descent first higher f d P hl rec ub
  obtain ⟨Q,hQ,q⟩ := descent f d P hl rec
  by_cases small : d≤1
  · exact first f d small Q hQ q ub
  by_cases freq : (∀ B N : ℕ, ∃ m : ℕ, N ≤ m ∧ B < (f m).natAbs ∧ ∃ t : ℕ, 0<t ∧
    ∀ j : ℕ, (f m : ZMod ((f m).natAbs^2)) = (f (m+t*j) : ℤ))
  · exact composites_of_returns (finite f d P hl rec) freq
  · exact higher f d (by omega) Q hQ q ub freq

end OMA.R_mo_475415_R1
