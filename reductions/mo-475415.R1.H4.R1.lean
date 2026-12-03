import OMAReductions.R_mo_475415_R1
import Mathlib

/-!
# Exceptional prime divisors of both-end recurrence data

For Richard Stanley's question (MathOverflow 475415, original statement by @JeremyDevs),
Peter Taylor proposed tracking recurrence states modulo a prime. Tracking the clock and
using both endpoint coefficients gives a period from the initial index modulo the prime
square. The residual case requires a singular residue for *every* recurrence of the orbit.
-/

namespace OMA.R_mo_475415_R1_H4_R1
open Finset

/-- A recurrence with both endpoints invertible modulo a prime returns on a full
progression modulo the square of that prime, starting at any prescribed index. -/
def H1 : Prop := ∀ (f : ℕ → ℤ) (d p : ℕ), 0 < d → p.Prime →
  ∀ P : Fin (d+1) → Polynomial ℤ, (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℤ)*f (n+i.val) = 0) →
    (∀ n : ℕ, ¬(p:ℤ) ∣ (P 0).eval (n:ℤ)) →
    (∀ n : ℕ, ¬(p:ℤ) ∣ (P (Fin.last d)).eval (n:ℤ)) →
    ∃ t : ℕ, 0 < t ∧ ∀ m j : ℕ, (f m : ZMod (p^2)) = (f (m+t*j) : ℤ)

/-- The remaining case has a singular residue for every alternative annihilating
recurrence, at each sufficiently large prime value that occurs sufficiently late. -/
def H2 : Prop := ∀ (f : ℕ → ℤ) (d : ℕ), 2 ≤ d → ∀ P : Fin (d+1) → Polynomial ℤ,
    P (Fin.last d) ≠ 0 → (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℤ)*f (n+i.val) = 0) →
    (∀ B : ℕ, ∃ n, B < (f n).natAbs) →
    (∃ B N : ℕ, ∀ m : ℕ, N ≤ m → B < (f m).natAbs → (f m).natAbs.Prime →
      ∀ e : ℕ, 0 < e → ∀ Q : Fin (e+1) → Polynomial ℤ, (∀ n : ℕ, ∑ i : Fin (e+1), (Q i).eval (n:ℤ)*f (n+i.val) = 0) →
        ∃ n : ℕ, (((f m).natAbs : ℕ) : ℤ) ∣ (Q 0).eval (n:ℤ) ∨
          (((f m).natAbs : ℕ) : ℤ) ∣ (Q (Fin.last e)).eval (n:ℤ)) →
    ({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ).Infinite

theorem main : H1 → H2 → OMA.R_mo_475415_R1.H4 := by
  intro periodic residual f d hd P hl rec ub obstruction
  apply residual f d hd P hl rec ub
  obtain ⟨B,hB⟩ := Classical.not_forall.mp obstruction
  obtain ⟨N,hN⟩ := Classical.not_forall.mp hB
  refine ⟨B,N,fun m hm high prime e he Q eq => ?_⟩
  by_contra clean
  have first (n : ℕ) : ¬((f m).natAbs:ℤ) ∣ (Q 0).eval (n:ℤ) := fun h => clean ⟨n,Or.inl h⟩
  have last (n : ℕ) : ¬((f m).natAbs:ℤ) ∣ (Q (Fin.last e)).eval (n:ℤ) := fun h => clean ⟨n,Or.inr h⟩
  obtain ⟨t,ht,returns⟩ := periodic f e (f m).natAbs he prime Q eq first last
  exact hN ⟨m,hm,high,t,ht,returns m⟩

end OMA.R_mo_475415_R1_H4_R1
