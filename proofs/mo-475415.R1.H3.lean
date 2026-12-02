import OMAReductions.R_mo_475415_R1
import Mathlib

/-!
# Infinitely many composite values for unbounded order-one recurrences

Source: Richard Stanley, https://mathoverflow.net/questions/475415. The original statement is by @JeremyDevs.
-/

section

namespace OMA.PrimeRecurrences
open Finset Polynomial

theorem large_late {f : ℕ → ℤ} (inf : ∀ B : ℕ, ∃ n, B < (f n).natAbs) (B N : ℕ) :
    ∃ m, N ≤ m ∧ B < (f m).natAbs := by
  let C := (range N).sup (fun n => (f n).natAbs)
  obtain ⟨m,hm⟩ := inf (max B C)
  refine ⟨m,?_,(le_max_left _ _).trans_lt hm⟩
  by_contra! low
  exact (not_le_of_gt ((le_max_right _ _).trans_lt hm)) (le_sup (f:=fun n => (f n).natAbs) (mem_range.mpr low))

theorem eventual_nonroot (P : Polynomial ℤ) (hp : P ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P.eval (n:ℤ) ≠ 0 := by
  obtain ⟨v,hv⟩ := P.exists_max_root hp
  obtain ⟨N,hN⟩ := exists_nat_gt v
  exact ⟨N,fun n hn ne => (not_le_of_gt (hN.trans_le (by exact_mod_cast hn))) (hv _ ne)⟩

theorem eval_residue (P : Polynomial ℤ) {n m q : ℕ} (eq : n ≡ m [MOD q]) :
    ((P.eval (n:ℤ) : ℤ) : ZMod q) = (P.eval (m:ℤ) : ℤ) := by
  have he := (ZMod.natCast_eq_natCast_iff n m q).mpr eq
  have a := P.eval_intCast_map (Int.castRingHom (ZMod q)) (n:ℤ)
  have b := P.eval_intCast_map (Int.castRingHom (ZMod q)) (m:ℤ)
  simp only [Int.cast_natCast,Int.coe_castRingHom] at a b
  rw [←a,←b,he]

theorem eval_dvd_transfer {q n m : ℕ} (P : Polynomial ℤ) (eq : n ≡ m [MOD q]) :
    (q:ℤ) ∣ P.eval (n:ℤ) ↔ (q:ℤ) ∣ P.eval (m:ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,eval_residue P eq]

theorem cancel_coprime_factor {p k : ℕ} (hp : p.Prime) {a b : ℤ} (cop : ¬(p:ℤ) ∣ b)
    (h : ((p^k : ℕ):ℤ) ∣ a*b) : ((p^k : ℕ):ℤ) ∣ a := by
  rw [Int.natCast_dvd,Int.natAbs_mul] at h
  rw [Int.natCast_dvd] at cop ⊢
  exact ((hp.coprime_iff_not_dvd.mpr cop).pow_left k).dvd_of_dvd_mul_right h

/-- A prime dividing an isolated numerator value is forced along a progression of prime-power stride. -/
theorem forced_prime_progression (A B : Polynomial ℤ) (f : ℕ → ℤ)
    (rec : ∀ n : ℕ, A.eval (n:ℤ)*f n + B.eval (n:ℤ)*f (n+1)=0)
    (m p : ℕ) (hp : p.Prime) (hA : A.eval (m:ℤ) ≠ 0)
    (divides : (p:ℤ) ∣ f m) (clean : ¬(p:ℤ) ∣ f (m+1)) :
    ∃ k : ℕ, ∀ n : ℕ, n ≡ m [MOD p^k] → (p:ℤ) ∣ f n := by
  let t := (A.eval (m:ℤ)).natAbs.factorization p
  let q := p^(t+1)
  have divA : ((p^t:ℕ):ℤ) ∣ A.eval (m:ℤ) :=
    Int.natCast_dvd.mpr (Nat.ordProj_dvd _ _)
  have miss : ¬(q:ℤ) ∣ A.eval (m:ℤ) :=
    fun h => Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr hA) hp (Int.natCast_dvd.mp h)
  have balance (n : ℕ) : B.eval (n:ℤ)*f (n+1) = -(A.eval (n:ℤ)*f n) := by linarith only [rec n]
  have dB : (q:ℤ) ∣ B.eval (m:ℤ) := by
    apply cancel_coprime_factor hp clean
    rw [balance,dvd_neg]
    simpa only [q,pow_succ,Nat.cast_mul] using mul_dvd_mul divA divides
  refine ⟨t+1,fun n he => ?_⟩
  have dBn : (q:ℤ) ∣ B.eval (n:ℤ) := (eval_dvd_transfer B he).mpr dB
  have missn : ¬(q:ℤ) ∣ A.eval (n:ℤ) := fun yes => miss ((eval_dvd_transfer A he).mp yes)
  by_contra no
  apply missn (cancel_coprime_factor hp no ?_)
  have dh : (q:ℤ) ∣ B.eval (n:ℤ)*f (n+1) := dvd_mul_of_dvd_left dBn _
  rwa [balance,dvd_neg] at dh

/-- Two such primes can be forced simultaneously at an arbitrarily late index. -/
theorem combine_progressions {p q a b k l N : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ∃ n : ℕ, N ≤ n ∧ n ≡ a [MOD p^k] ∧ n ≡ b [MOD q^l] := by
  let P := p^k
  let Q := q^l
  let x := Nat.chineseRemainder (Nat.coprime_pow_primes k l hp hq hne) a b
  let M := N*(P*Q)
  have big : N ≤ M := Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hp.pos k) (pow_pos hq.pos l))
  have zp : M ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right P Q) N)
  have zq : M ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_left Q P) N)
  refine ⟨M+x.val,by omega,?_,?_⟩
  · have e : M+x.val ≡ x.val [MOD P] := by simpa using zp.add_right x.val
    exact e.trans x.property.1
  · have e : M+x.val ≡ x.val [MOD Q] := by simpa using zq.add_right x.val
    exact e.trans x.property.2

end OMA.PrimeRecurrences
end

section

namespace OMA.PrimeRecurrences
open Polynomial Finset

theorem tail_cannot_be_constant {f : ℕ → ℤ}
    (ub : ∀ B : ℕ, ∃ n, B < (f n).natAbs) (N : ℕ)
    (step : ∀ n ≥ N, (f (n+1)).natAbs = (f n).natAbs) : False := by
  obtain ⟨m,hm,high⟩ := large_late ub (f N).natAbs N
  have same : ∀ n ≥ N, (f n).natAbs=(f N).natAbs := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (step n hn).trans ih
  rw [same m hm] at high
  exact (lt_irrefl _ high)

/-- Unbounded order-one recurrences have nonzero, unequal consecutive magnitudes beyond a cutoff. -/
theorem separated_tail (f : ℕ → ℤ) (A B : Polynomial ℤ) (hB : B ≠ 0)
    (rec : ∀ n : ℕ, A.eval (n:ℤ)*f n + B.eval (n:ℤ)*f (n+1)=0)
    (ub : ∀ C : ℕ, ∃ n, C < (f n).natAbs) :
    ∃ N : ℕ, ∀ n ≥ N, f n ≠ 0 ∧ A.eval (n:ℤ) ≠ 0 ∧ (f n).natAbs ≠ (f (n+1)).natAbs := by
  obtain ⟨L,nonB⟩ := eventual_nonroot B hB
  have nonf (m : ℕ) (hm : L ≤ m) : f m ≠ 0 := by
    intro z
    have onward : ∀ n ≥ m, f n=0 := by
      intro n hn
      induction n,hn using Nat.le_induction with
      | base => exact z
      | succ n hn ih =>
        have eq := rec n
        rw [ih,mul_zero,zero_add] at eq
        exact (mul_eq_zero.mp eq).resolve_left (nonB _ (by omega))
    obtain ⟨n,hn,high⟩ := large_late ub 0 m
    simp [onward n hn] at high
  have nonA (m : ℕ) (hm : L ≤ m) : A.eval (m:ℤ) ≠ 0 := by
    intro z
    have eq := rec m
    rw [z,zero_mul,zero_add] at eq
    exact (mul_ne_zero (nonB _ hm) (nonf _ (by omega))) eq
  have distinct (s : ℤ) (hs : s=1 ∨ s= -1) : A+C s*B ≠ 0 := by
    intro z
    apply tail_cannot_be_constant ub L
    intro n hn
    have ev := congrArg (Polynomial.eval (n:ℤ)) z
    simp only [eval_add,eval_mul,eval_C,eval_zero] at ev
    have prod : B.eval (n:ℤ)*(f (n+1)-s*f n)=0 := by
      linear_combination (rec n) - (f n)*ev
    have next := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (nonB _ hn))
    rcases hs with rfl | rfl <;> simp [next]
  obtain ⟨L₁,p1⟩ := eventual_nonroot (A+C 1*B) (distinct 1 (Or.inl rfl))
  obtain ⟨L₂,p2⟩ := eventual_nonroot (A+C (-1)*B) (distinct (-1) (Or.inr rfl))
  refine ⟨max L (max L₁ L₂),?_⟩
  intro n hn
  have hL : L ≤ n := by omega
  refine ⟨nonf n hL,nonA n hL,?_⟩
  intro same
  rcases Int.natAbs_eq_natAbs_iff.mp same with plus | minus
  · have ann : (A.eval (n:ℤ)+B.eval (n:ℤ))*f n=0 := by
      rw [add_mul,plus]; simpa only [← plus] using rec n
    have zero := (mul_eq_zero.mp ann).resolve_right (nonf n hL)
    exact p1 n (by omega) (by simpa using zero)
  · have opp : f (n+1) = -f n := by omega
    have ann : (A.eval (n:ℤ)-B.eval (n:ℤ))*f n=0 := by
      simpa only [opp,mul_neg,← sub_eq_add_neg,← sub_mul] using rec n
    have zero := (mul_eq_zero.mp ann).resolve_right (nonf n hL)
    exact p2 n (by omega) (by simpa [sub_eq_add_neg] using zero)

/-- Every unbounded integer hypergeometric sequence with a polynomial recurrence of order one
has infinitely many terms whose absolute values are composite. -/
theorem first_order (f : ℕ → ℤ) (A B : Polynomial ℤ) (hB : B ≠ 0)
    (rec : ∀ n : ℕ, A.eval (n:ℤ)*f n + B.eval (n:ℤ)*f (n+1)=0)
    (ub : ∀ C : ℕ, ∃ n, C < (f n).natAbs) :
    ({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ).Infinite := by
  classical
  by_contra no
  obtain ⟨C,hC⟩ := (Set.not_infinite.mp no).bddAbove
  obtain ⟨L,tail⟩ := separated_tail f A B hB rec ub
  let N := max (C+1) L
  have options (n : ℕ) (hn : N ≤ n) : (f n).natAbs ≤ 1 ∨ (f n).natAbs.Prime := by
    by_contra! h
    have bad : n ≤ C := hC ⟨h.1,h.2⟩
    dsimp [N] at hn
    omega
  have force (m : ℕ) (hm : N ≤ m) (high : 1 < (f m).natAbs) :
      (f m).natAbs.Prime ∧ ∃ k : ℕ, ∀ n : ℕ, n ≡ m [MOD (f m).natAbs^k] → ((f m).natAbs:ℤ) ∣ f n := by
    let p := (f m).natAbs
    have hp : p.Prime := (options m hm).resolve_left (not_le_of_gt high)
    have lm : L ≤ m := (le_max_right (C+1) L).trans hm
    have nx : ¬(p:ℤ) ∣ f (m+1) := by
      rw [Int.natCast_dvd]
      intro dv
      rcases options (m+1) (by omega) with small | prime
      · have pos := Int.natAbs_pos.mpr (tail (m+1) (by omega)).1
        have le := Nat.le_of_dvd pos dv
        dsimp [p] at le
        omega
      · rcases (Nat.dvd_prime prime).mp dv with one | eq
        · exact hp.ne_one one
        · exact (tail m lm).2.2 eq
    exact ⟨hp,forced_prime_progression A B f rec m p hp (tail m lm).2.1
      (Int.natCast_dvd.mpr (dvd_refl _)) nx⟩
  obtain ⟨m,hm,hm1⟩ := large_late ub 1 N
  obtain ⟨a,ha,ha1⟩ := large_late ub (f m).natAbs N
  obtain ⟨hp,k,hk⟩ := force m hm hm1
  obtain ⟨hq,l,hl⟩ := force a ha (hm1.trans ha1)
  obtain ⟨n,hn,x,y⟩ := combine_progressions (a:=m) (b:=a) (k:=k) (l:=l) (N:=N) hp hq ha1.ne
  have d1 := Int.natCast_dvd.mp (hk n x)
  have d2 := Int.natCast_dvd.mp (hl n y)
  have pos := Int.natAbs_pos.mpr (tail n ((le_max_right _ _).trans hn)).1
  rcases options n hn with small | np
  · exact (not_le_of_gt hm1) ((Nat.le_of_dvd pos d1).trans small)
  · exact ha1.ne ((Nat.prime_dvd_prime_iff_eq hp np).mp d1 |>.trans ((Nat.prime_dvd_prime_iff_eq hq np).mp d2).symm)

theorem order_one_case : ∀ (f : ℕ → ℤ) (d : ℕ), d ≤ 1 → ∀ P : Fin (d+1) → Polynomial ℤ,
    P (Fin.last d) ≠ 0 → (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℤ)*f (n+i)=0) →
    (∀ C : ℕ, ∃ n, C < (f n).natAbs) →
    ({n : ℕ | 1 < (f n).natAbs ∧ ¬(f n).natAbs.Prime} : Set ℕ).Infinite := by
  intro f d small P hP rec ub
  interval_cases d
  · obtain ⟨N,clean⟩ := eventual_nonroot (P 0) hP
    obtain ⟨n,hn,high⟩ := large_late ub 0 N
    have eq : (P 0).eval (n:ℤ)*f n = 0 := by simpa using rec n
    exact False.elim ((Int.natAbs_pos.mp high) ((mul_eq_zero.mp eq).resolve_left (clean n hn)))
  · apply first_order f (P 0) (P 1) hP _ ub
    intro n
    simpa [Fin.sum_univ_two] using rec n

end OMA.PrimeRecurrences
end

section

namespace OMA.PrimeRecurrences
open Polynomial Finset

theorem eventual_sign (D : Polynomial ℤ) :
    ∃ N : ℕ, (∀ n : ℕ, N ≤ n → D.eval (n:ℤ) ≤ 0) ∨ (∀ n : ℕ, N ≤ n → 0 < D.eval (n:ℤ)) := by
  let Q := D.map (Int.castRingHom ℝ)
  have ev (n : ℕ) : Q.eval (n:ℝ) = ((D.eval (n:ℤ):ℤ):ℝ) := by
    simpa only [Q,Int.cast_natCast,Int.coe_castRingHom] using D.eval_intCast_map (Int.castRingHom ℝ) (n:ℤ)
  by_cases h : Q=0
  · refine ⟨0,Or.inl fun n _ => ?_⟩
    have v := ev n
    rw [h,eval_zero] at v
    exact_mod_cast v.symm.le
  obtain ⟨u,hu⟩ := Q.exists_max_root h
  obtain ⟨N,hN⟩ := exists_nat_gt u
  have past (n : ℕ) (hn : N ≤ n) (y : ℝ) (hy : Q.IsRoot y) : y < (n:ℝ) :=
    (hu y hy).trans_lt (hN.trans_le (by exact_mod_cast hn))
  by_cases sign : 0 ≤ Q.leadingCoeff
  · refine ⟨N,Or.inr fun n hn => ?_⟩
    have val := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (past n hn) sign
    rw [ev] at val
    exact_mod_cast val
  · refine ⟨N,Or.inl fun n hn => ?_⟩
    have val := (eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos (past n hn) (le_of_not_ge sign)).le
    rw [ev] at val
    exact_mod_cast val

theorem eventual_growth (f : ℕ → ℤ) (A B : Polynomial ℤ) (hB : B ≠ 0)
    (rec : ∀ n : ℕ, A.eval (n:ℤ)*f n + B.eval (n:ℤ)*f (n+1)=0)
    (ub : ∀ M : ℕ, ∃ n, M < (f n).natAbs) :
    ∃ N : ℕ, ∀ n ≥ N, (f n).natAbs < (f (n+1)).natAbs := by
  obtain ⟨L,hL⟩ := separated_tail f A B hB rec ub
  obtain ⟨J,hJ⟩ := eventual_nonroot B hB
  obtain ⟨K,hK⟩ := eventual_sign (A^2-B^2)
  let N := max L (max J K)
  have equality (n : ℕ) : (B.eval (n:ℤ)).natAbs*(f (n+1)).natAbs =
      (A.eval (n:ℤ)).natAbs*(f n).natAbs := by
    have eq : B.eval (n:ℤ)*f (n+1) = -(A.eval (n:ℤ)*f n) := by linarith only [rec n]
    simpa only [Int.natAbs_mul,Int.natAbs_neg] using congrArg Int.natAbs eq
  rcases hK with neg | pos
  · have step (n : ℕ) (hn : N ≤ n) : (f (n+1)).natAbs ≤ (f n).natAbs := by
      have a := neg n (show K≤n by dsimp [N] at hn; omega)
      simp only [eval_sub,eval_pow,sub_nonpos] at a
      have order := Int.natAbs_le_iff_sq_le.mpr a
      have bp := Int.natAbs_pos.mpr (hJ n (by dsimp [N] at hn; omega))
      exact le_of_mul_le_mul_left ((equality n).le.trans (Nat.mul_le_mul_right _ order)) bp
    obtain ⟨m,hm,hi⟩ := large_late ub (f N).natAbs N
    have bounded : ∀ n ≥ N, (f n).natAbs ≤ (f N).natAbs := by
      intro n hn
      induction n,hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact (step n hn).trans ih
    exact False.elim ((not_le_of_gt hi) (bounded m hm))
  · refine ⟨N,fun n hn => ?_⟩
    have a := pos n (show K≤n by dsimp [N] at hn; omega)
    simp only [eval_sub,eval_pow,sub_pos] at a
    have order := Int.natAbs_lt_iff_sq_lt.mpr a
    have fp := Int.natAbs_pos.mpr (hL n (by dsimp [N] at hn; omega)).1
    have strict := Nat.mul_lt_mul_of_pos_right order fp
    rw [← equality n] at strict
    exact Nat.lt_of_mul_lt_mul_left strict

theorem recurring_prime {f : ℕ → ℤ} (A B : Polynomial ℤ)
    (rec : ∀ n : ℕ, A.eval (n:ℤ)*f n + B.eval (n:ℤ)*f (n+1)=0)
    (p m : ℕ) (hp : p.Prime) (start : (p:ℤ) ∣ f m) (regular : ∀ n ≥ m, A.eval (n:ℤ) ≠ 0) :
    ∃ r t : ℕ, 0 < t ∧ ∀ j : ℕ, (p:ℤ) ∣ f (r+t*j) := by
  by_cases exits : ∃ k, m ≤ k ∧ (p:ℤ) ∣ f k ∧ ¬(p:ℤ) ∣ f (k+1)
  · obtain ⟨k,km,yes,no⟩ := exits
    obtain ⟨a,force⟩ := forced_prime_progression A B f rec k p hp (regular k km) yes no
    refine ⟨k,p^a,pow_pos hp.pos a,fun j => force _ ?_⟩
    change (k+p^a*j)%(p^a)=k%(p^a)
    simp
  · refine ⟨m,1,by decide,fun j => ?_⟩
    simp only [one_mul]
    induction j with
    | zero => simpa using start
    | succ j ih =>
      by_contra bad
      exact exits ⟨m+j,by omega,ih,bad⟩

/-- Every unbounded integral first-order polynomial recurrence contains a full arithmetic
progression on which the absolute values are composite and have a common prime divisor. -/
theorem composite_progression (f : ℕ → ℤ) (A B : Polynomial ℤ) (hB : B ≠ 0)
    (rec : ∀ n : ℕ, A.eval (n:ℤ)*f n + B.eval (n:ℤ)*f (n+1)=0)
    (ub : ∀ M : ℕ, ∃ n, M < (f n).natAbs) :
    ∃ p r t : ℕ, p.Prime ∧ 0<t ∧ ∀ j : ℕ,
      p < (f (r+t*j)).natAbs ∧ p ∣ (f (r+t*j)).natAbs ∧ ¬(f (r+t*j)).natAbs.Prime := by
  obtain ⟨V,hV⟩ := separated_tail f A B hB rec ub
  obtain ⟨G,hG⟩ := eventual_growth f A B hB rec ub
  obtain ⟨m,hm,hv⟩ := large_late ub 1 V
  let p := (f m).natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : (p:ℤ) ∣ f m := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
  obtain ⟨r,t,ht,hd⟩ := recurring_prime A B rec p m hp pd (fun n hn => (hV n (hm.trans hn)).2.1)
  obtain ⟨K,hK,big⟩ := large_late ub p G
  have tail (n : ℕ) (hn : K ≤ n) : p < (f n).natAbs := by
    induction n,hn using Nat.le_induction with
    | base => exact big
    | succ n hn ih => exact ih.trans (hG n (hK.trans hn))
  refine ⟨p,r+t*K,t,hp,ht,fun j => ?_⟩
  have beyond : K ≤ r+t*K+t*j := by have := Nat.le_mul_of_pos_left K ht; omega
  have val := tail _ beyond
  have div := Int.natCast_dvd.mp (hd (K+j))
  rw [Nat.mul_add,← Nat.add_assoc] at div
  exact ⟨val,div,fun prime => val.ne ((Nat.prime_dvd_prime_iff_eq hp prime).mp div)⟩

end OMA.PrimeRecurrences
end

theorem OMA.solution : OMA.R_mo_475415_R1.H3 := by
  exact OMA.PrimeRecurrences.order_one_case
