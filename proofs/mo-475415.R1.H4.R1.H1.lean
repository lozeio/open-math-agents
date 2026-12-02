import OMAReductions.R_mo_475415_R1_H4_R1
import Mathlib

/-!
# Modular periods of polynomial recurrences

Source: Richard Stanley, https://mathoverflow.net/questions/475415. The original
statement is by @JeremyDevs. Peter Taylor proposed the finite-state method in the
source discussion. The proof tracks the independent variable and both endpoint
coefficients to obtain periods beginning at every index, over arbitrary moduli.
-/

section

namespace OMA.PrimeRecurrences.Reversible
open Finset Polynomial

/-- Reversible evolution on a finite set is periodic from the initial time. -/
theorem finite_period {S : Type*} [Finite S] (x : ℕ → S)
    (forward : ∀ i j, x i = x j → x (i+1) = x (j+1))
    (backward : ∀ i j, x (i+1) = x (j+1) → x i = x j) :
    ∃ t : ℕ, 0 < t ∧ ∀ m k : ℕ, x m = x (m+t*k) := by
  obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite x
  have ordered : ∃ i j : ℕ, i < j ∧ x i = x j := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨a,b,h,eq⟩
    · exact ⟨b,a,h,eq.symm⟩
  obtain ⟨i,j,lt,hit⟩ := ordered
  let t := j-i
  have cancel (k u v : ℕ) (eq : x (u+k) = x (v+k)) : x u = x v := by
    induction k with
    | zero => simpa using eq
    | succ k ih => exact ih (backward _ _ eq)
  have shift (k u v : ℕ) (eq : x u = x v) : x (u+k) = x (v+k) := by
    induction k with
    | zero => simpa using eq
    | succ k ih => exact forward _ _ ih
  have base : x 0 = x t := by
    apply cancel i
    simpa only [Nat.zero_add,show t+i=j by dsimp [t]; omega] using hit
  have step (u : ℕ) : x u = x (u+t) := by
    simpa only [Nat.zero_add,Nat.add_comm t u] using shift u 0 t base
  refine ⟨t,by dsimp [t]; omega,fun m k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih => simpa only [Nat.mul_succ,← Nat.add_assoc] using ih.trans (step (m+t*k))

def window (q d : ℕ) (f : ℕ → ℤ) (n : ℕ) : ZMod q × (Fin d → ZMod q) :=
  ((n : ZMod q),fun i => (f (n+i.val) : ZMod q))

/-- With unit trailing and leading coefficients the entire clocked window returns
simultaneously at every index, even for nonconstant intervening coefficients. -/
theorem window_period {q d : ℕ} [NeZero q] (f : ℕ → ℤ) (P : Fin (d+1) → Polynomial ℤ)
    (rec : ∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℤ)*f (n+i.val) = 0)
    (first : ∀ n : ℕ, IsUnit (((P 0).eval (n:ℤ) : ℤ) : ZMod q))
    (last : ∀ n : ℕ, IsUnit (((P (Fin.last d)).eval (n:ℤ) : ℤ) : ZMod q)) :
    ∃ t : ℕ, 0 < t ∧ ∀ m k : ℕ, window q d f m = window q d f (m+t*k) := by
  let c (i : Fin (d+1)) (n : ℕ) : ZMod q := ((P i).eval (n:ℤ) : ℤ)
  let y (n : ℕ) : ZMod q := (f n : ZMod q)
  have equation (n : ℕ) : ∑ i : Fin (d+1), c i n * y (n+i.val) = 0 := by
    simpa only [c,y,map_sum,map_mul,map_zero,Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod q)) (rec n)
  have coeff {n m : ℕ} (clock : (n : ZMod q) = (m : ZMod q)) (i : Fin (d+1)) : c i n = c i m := by
    have a := (P i).eval_intCast_map (Int.castRingHom (ZMod q)) (n:ℤ)
    have b := (P i).eval_intCast_map (Int.castRingHom (ZMod q)) (m:ℤ)
    simp only [Int.cast_natCast,Int.coe_castRingHom] at a b
    dsimp only [c]
    rw [← a,← b,clock]
  apply finite_period
  · intro n m h
    have clock : (n : ZMod q) = (m : ZMod q) := congrArg Prod.fst h
    have overlap (i : Fin d) : y (n+i.val) = y (m+i.val) := congrFun (congrArg Prod.snd h) i
    have tail : y (n+d) = y (m+d) := by
      have l := equation n
      have r := equation m
      rw [Fin.sum_univ_castSucc] at l r
      simp only [Fin.val_castSucc,Fin.val_last] at l r
      simp_rw [coeff clock,overlap] at l
      exact (last m).mul_left_cancel (add_left_cancel (l.trans r.symm))
    apply Prod.ext
    · change ((n+1 : ℕ) : ZMod q) = ((m+1 : ℕ) : ZMod q)
      simp only [Nat.cast_add,Nat.cast_one,clock]
    · funext i
      change y (n+1+i.val) = y (m+1+i.val)
      by_cases inside : i.val+1 < d
      · simpa only [Nat.add_right_comm n 1 i.val,Nat.add_right_comm m 1 i.val,Nat.add_assoc] using overlap ⟨i.val+1,inside⟩
      · have edge : i.val+1 = d := by have := i.isLt; omega
        simpa only [show n+1+i.val=n+d by omega,show m+1+i.val=m+d by omega] using tail
  · intro n m h
    have nextClock : ((n+1 : ℕ) : ZMod q) = ((m+1 : ℕ) : ZMod q) := congrArg Prod.fst h
    simp only [Nat.cast_add,Nat.cast_one,add_left_inj] at nextClock
    have overlap (i : Fin d) : y (n+(i.val+1)) = y (m+(i.val+1)) := by
      have hit := congrFun (congrArg Prod.snd h) i
      change y (n+1+i.val) = y (m+1+i.val) at hit
      convert hit using 2 <;> omega
    have head : y n = y m := by
      have l := equation n
      have r := equation m
      rw [Fin.sum_univ_succ] at l r
      simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero] at l r
      simp_rw [coeff nextClock,overlap] at l
      exact (first m).mul_left_cancel (add_right_cancel (l.trans r.symm))
    exact Prod.ext nextClock (funext fun i => by
      change y (n+i.val) = y (m+i.val)
      cases hi : i.val with
      | zero => simpa using head
      | succ j => exact overlap ⟨j,by have := i.isLt; omega⟩)

end OMA.PrimeRecurrences.Reversible
end

section

namespace OMA.PrimeRecurrences.Reversible
open Finset Polynomial

theorem unit_of_not_dvd {p : ℕ} (hp : p.Prime) (x : ℤ) (hx : ¬(p:ℤ) ∣ x) :
    IsUnit (x : ZMod (p^2)) := by
  have u : IsUnit (x.natAbs : ZMod (p^2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr (fun h => hx (Int.natCast_dvd.mpr h))
  rcases Int.natAbs_eq x with e | e
  · have eq := congrArg (Int.castRingHom (ZMod (p^2))) e
    simp only [Int.coe_castRingHom,Int.cast_natCast] at eq
    rw [eq]
    exact u
  · have eq := congrArg (Int.castRingHom (ZMod (p^2))) e
    simp only [map_neg,Int.coe_castRingHom,Int.cast_natCast] at eq
    rw [eq]
    exact u.neg

theorem scalar_period (f : ℕ → ℤ) {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (P : Fin (d+1) → Polynomial ℤ)
    (rec : ∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℤ)*f (n+i.val) = 0)
    (first : ∀ n : ℕ, ¬(p:ℤ) ∣ (P 0).eval (n:ℤ))
    (last : ∀ n : ℕ, ¬(p:ℤ) ∣ (P (Fin.last d)).eval (n:ℤ)) :
    ∃ t : ℕ, 0 < t ∧ ∀ m j : ℕ, (f m : ZMod (p^2)) = (f (m+t*j) : ℤ) := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨t,ht,all⟩ := window_period (q:=p^2) f P rec
    (fun n => unit_of_not_dvd hp _ (first n)) (fun n => unit_of_not_dvd hp _ (last n))
  refine ⟨t,ht,fun m j => ?_⟩
  simpa only [window,Nat.add_zero] using congrFun (congrArg Prod.snd (all m j)) (⟨0,hd⟩ : Fin d)

/-- Constant nonzero endpoints suffice, even with nonconstant interior coefficients.
The finite-progression-value hypothesis is provided for every P-recursive integer
sequence by the independently checked first step of the parent reduction. -/
theorem constant_end_composites (f : ℕ → ℤ) {d : ℕ} (hd : 0 < d)
    (P : Fin (d+1) → Polynomial ℤ) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (start : P 0 = C a) (finish : P (Fin.last d) = C b)
    (rec : ∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℤ)*f (n+i.val) = 0)
    (unbounded : ∀ B : ℕ, ∃ n, B < (f n).natAbs)
    (finite : ({c : ℤ | ∃ m t : ℕ, 0 < t ∧ ∀ j : ℕ, f (m+t*j)=c} : Set ℤ).Finite) :
    ({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ).Infinite := by
  classical
  by_contra bad
  obtain ⟨N,hN⟩ := (Set.not_infinite.mp bad).bddAbove
  apply bad (OMA.R_mo_475415_R1.composites_of_returns finite ?_)
  intro B K
  let L := max (N+1) K
  let M := max (max a.natAbs b.natAbs) (max B 1)
  let W := (range L).sup fun n => (f n).natAbs
  obtain ⟨m,hm⟩ := unbounded (max M W)
  have high : M < (f m).natAbs := (le_max_left _ _).trans_lt hm
  have late : L ≤ m := by
    by_contra! early
    exact (not_le_of_gt ((le_max_right _ _).trans_lt hm))
      (le_sup (f:=fun n => (f n).natAbs) (mem_range.mpr early))
  have prime : (f m).natAbs.Prime := by
    by_contra false
    have mem : m ∈ ({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ) :=
      ⟨by dsimp [M] at high; omega,false⟩
    have := hN mem
    dsimp [L] at late
    omega
  have first : ¬((f m).natAbs:ℤ) ∣ a := by
    intro h
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp h)
    dsimp [M] at high
    omega
  have last : ¬((f m).natAbs:ℤ) ∣ b := by
    intro h
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natCast_dvd.mp h)
    dsimp [M] at high
    omega
  obtain ⟨t,ht,hit⟩ := scalar_period f hd prime P rec
    (fun n => by simpa only [start,eval_C] using first)
    (fun n => by simpa only [finish,eval_C] using last)
  exact ⟨m,(le_max_right _ _).trans late,by dsimp [M] at high; omega,t,ht,hit m⟩


/-- With constant coefficients the first nonzero coefficient can occur at any
position. Dropping a zero endpoint shifts the orbit by one and lowers the order. -/
theorem constant_coefficients (d : ℕ) (f : ℕ → ℤ) (A : Fin (d+1) → ℤ)
    (hl : A (Fin.last d) ≠ 0)
    (rec : ∀ n : ℕ, ∑ i : Fin (d+1), A i*f (n+i.val) = 0)
    (unbounded : ∀ B : ℕ, ∃ n, B < (f n).natAbs)
    (finite : ({c : ℤ | ∃ m t : ℕ, 0 < t ∧ ∀ j : ℕ, f (m+t*j)=c} : Set ℤ).Finite) :
    ({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ).Infinite := by
  induction d generalizing f with
  | zero =>
    obtain ⟨n,large⟩ := unbounded 0
    have eq : A (Fin.last 0)*f n = 0 := by simpa using rec n
    have z := (mul_eq_zero.mp eq).resolve_left hl
    simp [z] at large
  | succ d ih =>
    by_cases zero : A 0 = 0
    · let g (n : ℕ) := f (n+1)
      have eq (n : ℕ) : ∑ i : Fin (d+1), A i.succ*g (n+i.val) = 0 := by
        have v := rec n
        rw [Fin.sum_univ_succ] at v
        simpa only [zero,zero_mul,zero_add,Fin.val_succ,Nat.add_assoc,g] using v
      have ub : ∀ B : ℕ, ∃ n, B < (g n).natAbs := by
        intro B
        obtain ⟨n,v⟩ := unbounded (max B (f 0).natAbs)
        cases n with
        | zero => omega
        | succ n => exact ⟨n,(le_max_left _ _).trans_lt v⟩
      have fin : ({c : ℤ | ∃ m t : ℕ, 0 < t ∧ ∀ j : ℕ, g (m+t*j)=c} : Set ℤ).Finite := by
        apply finite.subset
        rintro c ⟨m,t,ht,all⟩
        exact ⟨m+1,t,ht,fun j => by simpa only [g,show m+1+t*j=m+t*j+1 by omega] using all j⟩
      have many := ih g (fun i => A i.succ) hl eq ub fin
      apply (many.image (show Set.InjOn (fun n : ℕ => n+1) _ from fun _ _ _ _ h => Nat.add_right_cancel h)).mono
      rintro n ⟨i,hi,rfl⟩
      exact hi
    · apply constant_end_composites f (Nat.succ_pos _) (fun i => C (A i)) (A 0) (A (Fin.last (d+1)))
        zero hl rfl rfl _ unbounded finite
      simpa using rec

end OMA.PrimeRecurrences.Reversible
end

theorem OMA.solution : OMA.R_mo_475415_R1_H4_R1.H1 := by
  intro f d p hd hp P rec first last
  exact OMA.PrimeRecurrences.Reversible.scalar_period f hd hp P rec first last
