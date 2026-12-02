import OMAReductions.R_mo_326138_R1
import Mathlib

/-!
# Uniform bounds and periodicity on all fixed edge bands

Source: https://mathoverflow.net/questions/326138/modified-pascals-triangle. The original
formal statement is by @MBMMurad. Aaron Meyerowitz described the periodic-forcing
argument for fixed bands in the source discussion.
-/

section

namespace OMA.PascalBands
open OMA.S_mo_326138 Finset

theorem part_le (n : ℕ) : sqfPart n ≤ n := Nat.div_le_self _ _

@[simp] theorem part_zero : sqfPart 0 = 0 := by simp [sqfPart]

theorem part_positive {n : ℕ} (hn : 0 < n) : 0 < sqfPart n := by
  let k := Nat.findGreatest (fun d => d*d ∣ n) n
  have one : 1 ≤ k := Nat.le_findGreatest (P:=fun d => d*d ∣ n) hn (by simp)
  have dvd : k*k ∣ n := Nat.findGreatest_spec (P:=fun d => d*d ∣ n) hn (by simp)
  exact Nat.div_pos (by simpa [pow_two] using Nat.le_of_dvd hn dvd) (pow_pos one 2)

theorem part_small (n : ℕ) (h : 2 ≤ Nat.findGreatest (fun d => d*d ∣ n) n) :
    4*sqfPart n ≤ n := by
  let k := Nat.findGreatest (fun d => d*d ∣ n) n
  have four : 4 ≤ k^2 := by change 2 ≤ k at h; nlinarith
  exact (Nat.mul_le_mul_right (sqfPart n) four).trans (by
    simpa only [sqfPart,k,Nat.mul_comm] using Nat.div_mul_le_self n (k^2))

/-- At each step either the input is unchanged or at least a factor of four is removed. -/
theorem part_dichotomy (n : ℕ) : 4*sqfPart n ≤ n ∨ sqfPart n = n := by
  by_cases h : 2 ≤ Nat.findGreatest (fun d => d*d ∣ n) n
  · exact Or.inl (part_small n h)
  cases n with
  | zero => simp
  | succ n =>
    have one : 1 ≤ Nat.findGreatest (fun d => d*d ∣ (n+1)) (n+1) :=
      Nat.le_findGreatest (by omega) (by simp)
    have eq : Nat.findGreatest (fun d => d*d ∣ (n+1)) (n+1) = 1 := by omega
    exact Or.inr (by simp [sqfPart,eq])

theorem part_of_square_dvd {q n : ℕ} (hq : 2 ≤ q) (dvd : q^2 ∣ n) : 4*sqfPart n ≤ n := by
  by_cases z : n=0
  · simp [z]
  have le : q^2 ≤ n := Nat.le_of_dvd (by omega) dvd
  have qle : q ≤ n := by nlinarith
  exact part_small n (hq.trans (Nat.le_findGreatest (P:=fun d => d*d ∣ n) qle (by simpa [pow_two] using dvd)))

theorem phase {g : ℕ → ℕ} {T : ℕ} (per : ∀ n, g (n+T) = g n) (k i : ℕ) :
    g (k*T+i) = g i := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [Nat.succ_mul,show k*T+T+i=(k*T+i)+T by omega,per] using ih

theorem sum_periods {g : ℕ → ℕ} {T : ℕ} (per : ∀ n, g (n+T) = g n) (k : ℕ) :
    ∑ i ∈ range (k*T), g i = k * ∑ i ∈ range T, g i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,Nat.succ_mul]; simp only [phase per]

theorem entry_le_sum {g : ℕ → ℕ} {T : ℕ} (ht : 0 < T) (per : ∀ n, g (n+T) = g n) (i : ℕ) :
    g i ≤ ∑ j ∈ range T, g j := by
  have e := phase per (i/T) (i%T)
  rw [Nat.div_add_mod'] at e
  rw [e]
  exact single_le_sum (f:=g) (fun j _ => Nat.zero_le _) (mem_range.mpr (Nat.mod_lt _ ht))

theorem free_growth {y g : ℕ → ℕ} (step : ∀ n, y (n+1)=sqfPart (y n)+g n)
    {D : ℕ} (hD : ∀ i, g i ≤ D) (n j : ℕ) : y (n+j) ≤ y n+j*D := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n+(j+1)=(n+j)+1 by omega,step,Nat.succ_mul]
    have hn := part_le (y (n+j))
    have hg := hD (n+j)
    omega

/-- Over a bounded number of full forcing periods there must be a genuine square
division, or a zero entry. The square (1+D)^2 is coprime to the period sum D. -/
theorem compulsory_division (y g : ℕ → ℕ) (T : ℕ) (ht : 0 < T) (per : ∀ n, g (n+T)=g n)
    (step : ∀ n, y (n+1)=sqfPart (y n)+g n) (D : ℕ) (sum : D = ∑ i ∈ range T,g i)
    (pos : 0 < D) :
    ∃ i < (D+1)^2*T, 4*sqfPart (y i) ≤ y i := by
  let q := D+1
  let H := q^2*T
  by_contra no
  have uncut (i : ℕ) (hi : i < H) : sqfPart (y i)=y i :=
    (part_dichotomy _).resolve_left (fun h => no ⟨i,hi,h⟩)
  have initial (k : ℕ) (hk : k ≤ H) : y k = y 0 + ∑ i ∈ range k,g i := by
    induction k with
    | zero => simp
    | succ k ih => rw [step,uncut k (by omega),ih (by omega),sum_range_succ,Nat.add_assoc]
  let j := (y 0*(D+2)) % q^2
  have jl : j < q^2 := Nat.mod_lt _ (by dsimp [q]; positivity)
  have ji : j*T < H := Nat.mul_lt_mul_of_pos_right jl ht
  have exactValue : y (j*T)=y 0+j*D := by rw [initial _ ji.le,sum_periods per,← sum]
  have congr : j ≡ y 0*(D+2) [MOD q^2] := Nat.mod_modEq _ _
  have zero : (y 0+y 0*(D+2)*D) ≡ 0 [MOD q^2] := by
    rw [show y 0+y 0*(D+2)*D=y 0*q^2 by dsimp [q]; ring]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have dvd : q^2 ∣ y (j*T) := by
    rw [exactValue]
    exact Nat.modEq_zero_iff_dvd.mp (((congr.mul_right D).add_left (y 0)).trans zero)
  exact no ⟨j*T,ji,part_of_square_dvd (by dsimp [q]; omega) dvd⟩

end OMA.PascalBands
end

section

namespace OMA.PascalBands
open OMA.S_mo_326138 Finset

/-- Crossing a block costs at most its forcing mass and removes three quarters of
one of its entries. This gives a bound after the block independent of its phase. -/
theorem one_block (y g : ℕ → ℕ) (T D : ℕ) (ht : 0 < T) (per : ∀ n, g (n+T)=g n)
    (step : ∀ n, y (n+1)=sqfPart (y n)+g n) (sum : D = ∑ i ∈ range T,g i) (pos : 0 < D) :
    let H := (D+1)^2*T
    4*y H ≤ y 0+5*(H*D) := by
  let H := (D+1)^2*T
  change 4*y H ≤ y 0+5*(H*D)
  have bound (i : ℕ) : g i ≤ D := sum ▸ entry_le_sum ht per i
  obtain ⟨i,hi,cut⟩ := compulsory_division y g T ht per step D sum pos
  change i < H at hi
  have before : y i ≤ y 0+H*D := by
    have a := free_growth step bound 0 i
    simp only [Nat.zero_add] at a
    exact a.trans (Nat.add_le_add_left (Nat.mul_le_mul_right D hi.le) _)
  let j := H-(i+1)
  have restore : i+1+j = H := by dsimp [j]; omega
  have remaining : (j+1)*D ≤ H*D := Nat.mul_le_mul_right D (by dsimp [j]; omega)
  have after := free_growth step bound (i+1) j
  rw [restore,step] at after
  rw [Nat.succ_mul] at remaining
  have gi := bound i
  omega

/-- The eventual bound depends on the forcing period and its sum, and is
independent of the initial value. A positive forcing sum is essential here. -/
theorem absorbed (y g : ℕ → ℕ) (T D : ℕ) (ht : 0 < T) (per : ∀ n, g (n+T)=g n)
    (step : ∀ n, y (n+1)=sqfPart (y n)+g n) (sum : D = ∑ i ∈ range T,g i) (pos : 0 < D) :
    let H := (D+1)^2*T
    ∀ n ≥ y 0*H, y n ≤ 3*(H*D) := by
  let H := (D+1)^2*T
  have hH : 0 < H := Nat.mul_pos (by positivity) ht
  change ∀ n ≥ y 0*H, y n ≤ 3*(H*D)
  have period (k i : ℕ) : g (k*H+i) = g i := by
    rw [show k*H = (k*(D+1)^2)*T by dsimp [H]; ring]
    exact phase per (k*(D+1)^2) i
  have block (k : ℕ) : 4*y ((k+1)*H) ≤ y (k*H)+5*(H*D) := by
    have recurrence (i : ℕ) : y (k*H+(i+1))=sqfPart (y (k*H+i))+g i := by
      rw [← Nat.add_assoc,step,period]
    simpa only [Nat.add_zero,Nat.succ_mul] using one_block (fun i => y (k*H+i)) g T D ht per recurrence sum pos
  let K := 2*(H*D)
  have decay (k : ℕ) : y (k*H) ≤ max K (y 0-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := block k
      dsimp [K] at *
      omega
  intro n hn
  let k := n/H
  let j := n%H
  have kk : y 0 ≤ k := (Nat.le_div_iff_mul_le hH).mpr hn
  have first : y (k*H) ≤ K := by simpa only [Nat.sub_eq_zero_of_le kk,Nat.max_zero] using decay k
  have rem := free_growth step (fun i => sum ▸ entry_le_sum ht per i) (k*H) j
  have id : k*H+j = n := Nat.div_add_mod' _ _
  rw [id] at rem
  have small : j*D ≤ H*D := Nat.mul_le_mul_right D (Nat.mod_lt _ hH).le
  dsimp [K] at first
  omega

/-- Boundedness also holds with a zero forcing sum, for every starting value. -/
theorem forcing_bounded (y g : ℕ → ℕ) (T : ℕ) (ht : 0 < T) (per : ∀ n, g (n+T)=g n)
    (step : ∀ n, y (n+1)=sqfPart (y n)+g n) : ∃ B : ℕ, ∀ n, y n ≤ B := by
  let D := ∑ i ∈ range T,g i
  have bound (i : ℕ) : g i ≤ D := entry_le_sum ht per i
  by_cases z : D=0
  · refine ⟨y 0,fun n => ?_⟩
    have h := free_growth step bound 0 n
    simpa [z] using h
  · let H := (D+1)^2*T
    let N := y 0*H
    let B := 3*(H*D)
    refine ⟨max B ((range N).sup y),fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (absorbed y g T D ht per step rfl (by omega) n hn).trans (le_max_left _ _)
    · exact (le_sup (f:=y) (mem_range.mpr (Nat.lt_of_not_ge hn))).trans (le_max_right _ _)

end OMA.PascalBands
end

section

namespace OMA.PascalBands
open OMA.S_mo_326138

theorem multiple_period {α : Type*} {y : ℕ → α} {N t u : ℕ}
    (period : ∀ n ≥ N, y (n+t)=y n) (mult : t ∣ u) : ∀ n ≥ N, y (n+u)=y n := by
  obtain ⟨v,rfl⟩ := mult
  intro n hn
  induction v with
  | zero => simp
  | succ v ih => rw [Nat.mul_succ,← Nat.add_assoc,period _ (by omega),ih]

/-- A single factorial works for all bounded orbits with the given forcing
period and range. The transient can depend on the orbit. -/
theorem bounded_period (y g : ℕ → ℕ) (T B : ℕ) (ht : 0 < T) (per : ∀ n, g (n+T)=g n)
    (step : ∀ n, y (n+1)=sqfPart (y n)+g n) (bound : ∀ n, y n ≤ B) :
    ∃ N : ℕ, N ≤ T*(B+1) ∧ ∀ n ≥ N, y (n+(T*(B+1)).factorial)=y n := by
  let S := T*(B+1)
  let F (i : Fin (S+1)) : Fin T × Fin (B+1) :=
    (⟨i.val%T,Nat.mod_lt _ ht⟩,⟨y i.val,Nat.lt_succ_of_le (bound _)⟩)
  obtain ⟨a,b,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simp [S])
  have order : ∃ i j : Fin (S+1), i < j ∧ F i = F j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a,b,h,e⟩
    · exact ⟨b,a,h,e.symm⟩
  obtain ⟨i,j,lt,fe⟩ := order
  have clock : i.val ≡ j.val [MOD T] := congrArg (fun z : Fin T × Fin (B+1) => z.1.val) fe
  have value : y i.val = y j.val := congrArg (fun z : Fin T × Fin (B+1) => z.2.val) fe
  have phase_eq (a b : ℕ) (h : a ≡ b [MOD T]) : g a = g b := by
    have l := phase per (a/T) (a%T)
    have r := phase per (b/T) (b%T)
    rw [Nat.div_add_mod'] at l r
    exact l.trans ((congrArg g h).trans r.symm)
  have orbit (k : ℕ) : y (i.val+k)=y (j.val+k) := by
    induction k with
    | zero => simpa using value
    | succ k ih => rw [← Nat.add_assoc,← Nat.add_assoc,step,step,ih,phase_eq _ _ (clock.add_right k)]
  let t := j.val-i.val
  have l : i.val < j.val := lt
  have tpos : 0 < t := by dsimp [t]; omega
  have small : t ≤ S := by have := j.isLt; dsimp [t]; omega
  refine ⟨i.val,by have := i.isLt; omega,multiple_period (t:=t) ?_ (Nat.dvd_factorial tpos small)⟩
  intro n hn
  have hit := orbit (n-i.val)
  rw [show i.val+(n-i.val)=n by omega,show j.val+(n-i.val)=n+t by dsimp [t]; omega] at hit
  exact hit.symm

end OMA.PascalBands
end

section

namespace OMA.PascalBands
open OMA.S_mo_326138

theorem zip_get (a b : List ℕ) (eq : a.length = b.length) (j : ℕ) :
    (List.zipWith (·+·) a b).getD j 0 = a.getD j 0 + b.getD j 0 := by
  induction a generalizing b j with
  | nil =>
    have : b=[] := List.length_eq_zero_iff.mp (by simpa using eq.symm)
    subst b
    simp
  | cons a as ih =>
    cases b with
    | nil => simp at eq
    | cons b bs =>
      have len : as.length = bs.length := by simpa using eq
      cases j with
      | zero => simp
      | succ j => simpa using ih bs len j

theorem append_zero_get (a : List ℕ) (j : ℕ) : (a++[0]).getD j 0 = a.getD j 0 := by
  induction a generalizing j with
  | nil => cases j <;> simp
  | cons x xs ih => cases j with
    | zero => simp
    | succ j => simpa using ih j

theorem map_get (xs : List ℕ) (i : ℕ) :
    (xs.map sqfPart).getD i 0 = sqfPart (xs.getD i 0) := by
  simpa only [part_zero] using List.getD_map xs 0 (n:=i) sqfPart

theorem next_length (xs : List ℕ) : (nextRow xs).length = xs.length+1 := by simp [nextRow]

theorem next_zero (xs : List ℕ) : (nextRow xs).getD 0 0 = sqfPart (xs.getD 0 0) := by
  unfold nextRow
  rw [zip_get _ _ (by simp),append_zero_get,map_get]
  simp

theorem next_succ (xs : List ℕ) (i : ℕ) :
    (nextRow xs).getD (i+1) 0 = sqfPart (xs.getD (i+1) 0)+sqfPart (xs.getD i 0) := by
  unfold nextRow
  rw [zip_get _ _ (by simp),append_zero_get,List.getD_cons_succ,map_get,map_get,Nat.add_comm]

theorem next_reverse (xs : List ℕ) : (nextRow xs).reverse = nextRow xs.reverse := by
  unfold nextRow
  rw [List.reverse_zipWith (by simp)]
  simp only [List.reverse_cons,List.reverse_append,List.map_reverse]
  exact List.zipWith_comm_of_comm Nat.add_comm

theorem row_reverse (xs : List ℕ) (r : ℕ) : (row xs r).reverse = row xs.reverse r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [row,next_reverse,ih]

theorem row_length (xs : List ℕ) (r : ℕ) : (row xs r).length = xs.length+r := by
  induction r with
  | zero => simp [row]
  | succ r ih => simp only [row,next_length,ih,Nat.add_assoc]

def cell (xs : List ℕ) (r i : ℕ) : ℕ := (row xs r).getD i 0

theorem row_recurrence (xs : List ℕ) (r i : ℕ) :
    cell xs (r+1) (i+1) = sqfPart (cell xs r (i+1))+sqfPart (cell xs r i) := next_succ _ _

theorem at_edge (xs : List ℕ) (r : ℕ) : cell xs (r+1) 0 = sqfPart (cell xs r 0) := next_zero _

theorem positive_row {xs : List ℕ} (ne : xs ≠ []) (pos : ∀ a ∈ xs, 0 < a) :
    ∀ r, ∀ a ∈ row xs r, 0 < a := by
  intro r
  induction r with
  | zero => exact pos
  | succ r ih =>
    intro a ha
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ha
    have v : (row xs (r+1)).getD i 0 = a := by simpa only [List.getD_eq_getElem _ _ hi] using eq
    rw [← v]
    cases i with
    | zero =>
      rw [row,next_zero]
      apply part_positive
      have len : 0 < (row xs r).length := by rw [row_length]; have := List.length_pos_iff.mpr ne; omega
      simpa only [List.getD_eq_getElem _ _ len] using ih _ (List.getElem_mem len)
    | succ j =>
      rw [row,next_succ]
      have len : j < (row xs r).length := by rw [row,next_length] at hi; omega
      have positive : 0 < (row xs r).getD j 0 := by
        simpa only [List.getD_eq_getElem _ _ len] using ih _ (List.getElem_mem len)
      exact Nat.add_pos_right _ (part_positive positive)

end OMA.PascalBands
end

section

namespace OMA.PascalBands
open Finset OMA.S_mo_326138

/-- For a prescribed edge width and bound on the first seed entry, there is a
single eventual bound and a single positive period for every positive seed,
regardless of its length and all of its other entries. -/
theorem uniform_prefix (A k : ℕ) :
    ∃ B T : ℕ, 0 < T ∧ ∀ xs : List ℕ, xs ≠ [] → (∀ x ∈ xs, 0 < x) → xs.getD 0 0 ≤ A →
      ∃ N : ℕ, ∀ n ≥ N, ∀ i ≤ k, cell xs n i ≤ B ∧ cell xs (n+T) i = cell xs n i := by
  induction k with
  | zero =>
    refine ⟨A,(1*(A+1)).factorial,Nat.factorial_pos _,fun xs ne pos small => ?_⟩
    let y (n : ℕ) := cell xs n 0
    have recurrence (n : ℕ) : y (n+1) = sqfPart (y n)+0 := by simpa [y] using at_edge xs n
    have bound (n : ℕ) : y n ≤ A := by
      induction n with
      | zero => exact small
      | succ n ih => rw [recurrence,Nat.add_zero]; exact (part_le _).trans ih
    obtain ⟨N,_,period⟩ := bounded_period y (fun _ => 0) 1 A (by decide) (by simp) recurrence bound
    refine ⟨N,fun n hn i hi => ?_⟩
    have eq : i = 0 := by omega
    subst i
    exact ⟨bound n,period n hn⟩
  | succ k ih =>
    obtain ⟨B,T,ht,prev⟩ := ih
    let M := T*B
    let Y := max B (3*((M+1)^2*T*M))
    let U := (T*(Y+1)).factorial
    refine ⟨Y,U,Nat.factorial_pos _,fun xs ne pos small => ?_⟩
    obtain ⟨n₀,base⟩ := prev xs ne pos small
    let n₁ := max n₀ (k+1)
    let y (j : ℕ) := cell xs (n₁+j) (k+1)
    let g (j : ℕ) := sqfPart (cell xs (n₁+j) k)
    have older (j : ℕ) : n₀ ≤ n₁+j := by dsimp [n₁]; omega
    have gp (j : ℕ) : g (j+T)=g j := by
      dsimp only [g]
      rw [← Nat.add_assoc,(base _ (older j) k le_rfl).2]
    have recurrence (j : ℕ) : y (j+1)=sqfPart (y j)+g j := by
      dsimp only [y,g]
      rw [← Nat.add_assoc,row_recurrence]
    have gbound (j : ℕ) : g j ≤ B := (part_le _).trans (base _ (older j) k le_rfl).1
    let D := ∑ j ∈ range T,g j
    have hD : D ≤ M := by
      calc D ≤ ∑ _j ∈ range T,B := sum_le_sum fun j _ => gbound j
           _ = M := by simp [M]
    have gpos : 0 < g 0 := by
      apply part_positive
      change 0 < (row xs (n₁+0)).getD k 0
      have valid : k < (row xs (n₁+0)).length := by rw [row_length]; dsimp [n₁]; omega
      rw [List.getD_eq_getElem _ _ valid]
      exact positive_row ne pos _ _ (List.getElem_mem valid)
    have dpos : 0 < D := gpos.trans_le (single_le_sum (f:=g) (fun j _ => Nat.zero_le _) (mem_range.mpr ht))
    let H := (D+1)^2*T
    let J := y 0*H
    have limit : 3*(H*D) ≤ Y := by
      apply le_trans _ (le_max_right _ _)
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul _ hD
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_left (by omega) _
    have tail (j : ℕ) : y (J+j) ≤ Y :=
      (absorbed y g T D ht gp recurrence rfl dpos _ (by dsimp [J,H]; omega)).trans limit
    have lateRec (j : ℕ) : y (J+(j+1))=sqfPart (y (J+j))+g (J+j) := by rw [← Nat.add_assoc,recurrence]
    have latePer (j : ℕ) : g (J+(j+T))=g (J+j) := by rw [← Nat.add_assoc,gp]
    obtain ⟨L,_,cycle⟩ := bounded_period (fun j => y (J+j)) (fun j => g (J+j)) T Y ht latePer lateRec tail
    have divides : T ∣ U := Nat.dvd_factorial ht (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨n₁+J+L,fun n hn i hi => ?_⟩
    by_cases old : i ≤ k
    · have valid : n₀ ≤ n := by dsimp [n₁] at hn; omega
      exact ⟨(base n valid i old).1.trans (le_max_left _ _),
        multiple_period (y:=fun m => cell xs m i) (fun m hm => (base m hm i old).2) divides n valid⟩
    · have ei : i=k+1 := by omega
      subst i
      let j := n-(n₁+J)
      have enough : L ≤ j := by dsimp [j]; omega
      have restore : n₁+(J+j)=n := by dsimp [j]; omega
      have bound := tail j
      have same := cycle j enough
      change cell xs (n₁+(J+j)) (k+1) ≤ Y at bound
      change cell xs (n₁+(J+(j+U))) (k+1) = cell xs (n₁+(J+j)) (k+1) at same
      rw [show n₁+(J+(j+U)) = n+U by omega,restore] at same
      rw [restore] at bound
      exact ⟨bound,same⟩

end OMA.PascalBands
end

section

namespace OMA.PascalBands
open Finset OMA.S_mo_326138

theorem equal_prefix (xs ys : List ℕ) (k : ℕ)
    (same : ∀ i ≤ k, xs.getD i 0=ys.getD i 0) (n i : ℕ) (hi : i ≤ k) :
    cell xs n i=cell ys n i := by
  induction n generalizing i with
  | zero => exact same i hi
  | succ n ih =>
    cases i with
    | zero => rw [at_edge,at_edge,ih 0 (Nat.zero_le _)]
    | succ i => rw [row_recurrence,row_recurrence,ih (i+1) hi,ih i (by omega)]

/-- If the starting entries in the chosen prefix have a common height bound, a
single transient, bound, and period work for all such seeds and all seed lengths. -/
theorem common_transient (A k : ℕ) :
    ∃ N B T : ℕ, 0 < T ∧ ∀ xs : List ℕ, xs ≠ [] → (∀ a ∈ xs, 0 < a) →
      (∀ i ≤ k, xs.getD i 0 ≤ A) → ∀ n ≥ N, ∀ i ≤ k,
        cell xs n i ≤ B ∧ cell xs (n+T) i = cell xs n i := by
  classical
  obtain ⟨B,T,ht,all⟩ := uniform_prefix A k
  let S := Fin (k+1) → Fin (A+1)
  let matchSeed (v : S) (xs : List ℕ) : Prop := ∀ i : Fin (k+1), xs.getD i.val 0 = (v i).val
  have class_rule (v : S) : ∃ N : ℕ, ∀ xs : List ℕ, xs ≠ [] → (∀ a ∈ xs, 0 < a) → matchSeed v xs → ∀ n ≥ N, ∀ i ≤ k,
      cell xs n i ≤ B ∧ cell xs (n+T) i = cell xs n i := by
    by_cases nonempty : ∃ ys : List ℕ, ys ≠ [] ∧ (∀ a ∈ ys, 0 < a) ∧ matchSeed v ys
    · obtain ⟨ys,ne,pos,represent⟩ := nonempty
      have hA : ys.getD 0 0 ≤ A := by
        have z := represent (⟨0,by omega⟩ : Fin (k+1))
        exact z.le.trans (Nat.le_of_lt_succ (v ⟨0,by omega⟩).isLt)
      obtain ⟨N,period⟩ := all ys ne pos hA
      refine ⟨N,fun xs _ _ matchX n hn i hi => ?_⟩
      have same (j : ℕ) (hj : j ≤ k) : xs.getD j 0 = ys.getD j 0 :=
        (matchX ⟨j,by omega⟩).trans (represent ⟨j,by omega⟩).symm
      simpa only [equal_prefix xs ys k same n i hi,equal_prefix xs ys k same (n+T) i hi] using period n hn i hi
    · exact ⟨0,fun xs ne pos matchX => False.elim (nonempty ⟨xs,ne,pos,matchX⟩)⟩
  choose start rule using class_rule
  let N := univ.sup start
  refine ⟨N,B,T,ht,fun xs ne pos bounded n hn i hi => ?_⟩
  let v (j : Fin (k+1)) : Fin (A+1) := ⟨xs.getD j.val 0,Nat.lt_succ_of_le (bounded j.val (by omega))⟩
  exact rule v xs ne pos (fun _ => rfl) n ((le_sup (f:=start) (mem_univ v)).trans hn) i hi

end OMA.PascalBands
end

section

namespace OMA.PascalBands
open Finset OMA.S_mo_326138

theorem get_below_max (xs : List ℕ) (i : ℕ) : xs.getD i 0 ≤ xs.toFinset.sup id := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact le_sup (f:=id) (List.mem_toFinset.mpr (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

/-- Every fixed-width band at either edge is bounded at all times, including
the finite transient before the common period starts. -/
theorem bounded_edges (xs : List ℕ) (ne : xs ≠ []) (pos : ∀ a ∈ xs, 0 < a) (k : ℕ) :
    ∃ W : ℕ, ∀ r j : ℕ, j < (row xs r).length →
      (j < k ∨ (row xs r).length ≤ j+k) → cell xs r j ≤ W := by
  let A := max (xs.getD 0 0) (xs.reverse.getD 0 0)
  obtain ⟨B,T,ht,all⟩ := uniform_prefix A k
  obtain ⟨L,left⟩ := all xs ne pos (le_max_left _ _)
  obtain ⟨R,right⟩ := all xs.reverse (by simpa using ne) (fun x hx => pos x (by simpa using hx)) (le_max_right _ _)
  let N := max L R
  let V := (range N).sup fun r => (row xs r).toFinset.sup id
  refine ⟨max B V,fun r j valid side => ?_⟩
  by_cases long : N ≤ r
  · apply le_trans _ (le_max_left _ _)
    rcases side with l | h
    · exact (left r ((le_max_left _ _).trans long) j l.le).1
    · let z := (row xs r).length-1-j
      have bound : z ≤ k := by dsimp [z]; omega
      have v := (right r ((le_max_right _ _).trans long) z bound).1
      dsimp only [cell] at v ⊢
      rw [← row_reverse] at v
      have rev := congrFun (List.getD_reverse (l:=row xs r) z (by dsimp [z]; omega)) 0
      have origin : (row xs r).length-1-z=j := by dsimp [z]; omega
      rwa [rev,origin] at v
  · exact ((get_below_max (row xs r) j).trans (le_sup (f:=fun i => (row xs i).toFinset.sup id)
      (mem_range.mpr (Nat.lt_of_not_ge long)))).trans (le_max_right _ _)

end OMA.PascalBands
end

theorem OMA.solution : OMA.R_mo_326138_R1.H1 := by
  exact OMA.PascalBands.bounded_edges
