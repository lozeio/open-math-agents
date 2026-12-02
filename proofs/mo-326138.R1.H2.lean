import OMAReductions.R_mo_326138_R1
import Mathlib

/-!
# Squarefree cells and path imbalance in an unbounded triangle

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

/-- A positive element is unchanged exactly when it is squarefree. -/
theorem part_fixed_iff {n : ℕ} (hn : 0 < n) : sqfPart n = n ↔ Squarefree n := by
  constructor
  · intro fixed
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp dvd
    have h := part_of_square_dvd hp.two_le (by simpa only [pow_two] using dvd)
    rw [fixed] at h
    omega
  · intro free
    let k := Nat.findGreatest (fun d => d*d ∣ n) n
    have kv : k*k ∣ n := Nat.findGreatest_spec (P:=fun d => d*d ∣ n) hn (by simp)
    have unit : IsUnit k := free k kv
    have eq : k=1 := Nat.isUnit_iff.mp unit
    change n/k^2=n
    simp [eq]

def retained (xs : List ℕ) (u : ℕ → ℕ) (r : ℕ) : ℕ :=
  ((range r).filter fun s => sqfPart (cell xs s (u s)) = cell xs s (u s)).card

theorem retained_le (xs : List ℕ) (u : ℕ → ℕ) (r : ℕ) : retained xs u r ≤ r := by
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem dominant_parent (xs : List ℕ) (ne : xs ≠ []) (r j : ℕ) (inside : j < (row xs (r+1)).length) :
    ∃ k < (row xs r).length, (j=k ∨ j=k+1) ∧ cell xs (r+1) j ≤ 2*sqfPart (cell xs r k) := by
  have next : (row xs (r+1)).length = (row xs r).length+1 := next_length _
  cases j with
  | zero =>
    have nonempty : 0 < (row xs r).length := by rw [row_length]; have := List.length_pos_iff.mpr ne; omega
    exact ⟨0,nonempty,Or.inl rfl,by rw [at_edge]; omega⟩
  | succ j =>
    have valid : j < (row xs r).length := by omega
    rw [row_recurrence]
    by_cases endp : j+1 < (row xs r).length
    · by_cases less : sqfPart (cell xs r j) ≤ sqfPart (cell xs r (j+1))
      · exact ⟨j+1,endp,Or.inl rfl,by omega⟩
      · exact ⟨j,valid,Or.inr rfl,by omega⟩
    · have zero : cell xs r (j+1)=0 := List.getD_eq_default _ _ (by omega)
      exact ⟨j,valid,Or.inr rfl,by rw [zero,part_zero]; omega⟩

/-- On some path from the seed to a prescribed cell, losing a square divisor
costs at least one factor of two even after adding the other parent. -/
theorem path_control (xs : List ℕ) (ne : xs ≠ []) (r j : ℕ) (inside : j < (row xs r).length) :
    ∃ u : ℕ → ℕ, u r=j ∧ (∀ s ≤ r, u s < (row xs s).length) ∧
      (∀ s < r, u (s+1)=u s ∨ u (s+1)=u s+1) ∧
      cell xs r j*2^(r-retained xs u r) ≤ xs.getD (u 0) 0*2^(retained xs u r) := by
  induction r generalizing j with
  | zero =>
    refine ⟨fun _ => j,rfl,?_,fun s hs => by omega,by simp [retained,cell,row]⟩
    intro s hs
    have eq : s = 0 := by omega
    simpa only [eq] using inside
  | succ r ih =>
    obtain ⟨k,hk,adj,dom⟩ := dominant_parent xs ne r j inside
    obtain ⟨u,edge,valid,step,energy⟩ := ih k hk
    let v (s : ℕ) := if s ≤ r then u s else j
    have earlier (s : ℕ) (hs : s ≤ r) : v s=u s := if_pos hs
    have endp : v (r+1)=j := if_neg (by omega)
    have good (s : ℕ) (hs : s < r) : v (s+1)=v s ∨ v (s+1)=v s+1 := by
      simpa only [earlier _ (by omega : s+1 ≤ r),earlier _ hs.le] using step s hs
    have valid' (s : ℕ) (hs : s ≤ r+1) : v s < (row xs s).length := by
      by_cases old : s ≤ r
      · rw [earlier _ old]; exact valid s old
      · have e : s = r+1 := by omega
        simpa only [e,endp] using inside
    refine ⟨v,endp,valid',fun s hs => ?_,?_⟩
    · by_cases old : s < r
      · exact good s old
      · have e : s=r := by omega
        simpa only [e,endp,earlier _ le_rfl,edge] using adj
    have oldcount : retained xs v r = retained xs u r := by
      unfold retained
      congr 1
      apply filter_congr
      intro s hs
      rw [earlier _ (mem_range.mp hs).le]
    have vr : v r=k := (earlier _ le_rfl).trans edge
    have v0 : v 0=u 0 := earlier _ (Nat.zero_le _)
    let G := retained xs u r
    have gl : G ≤ r := retained_le _ _ _
    have count : retained xs v (r+1) = if sqfPart (cell xs r k)=cell xs r k then G+1 else G := by
      dsimp [retained] at oldcount ⊢
      rw [range_add_one,filter_insert]
      by_cases fixed : sqfPart (cell xs r k)=cell xs r k
      · simp only [vr,fixed,if_true]
        rw [card_insert_of_notMem (by simp),oldcount]
        rfl
      · simp only [vr,fixed,if_false,oldcount]
        rfl
    rw [v0,count]
    change cell xs r k*2^(r-G) ≤ xs.getD (u 0) 0*2^G at energy
    by_cases fixed : sqfPart (cell xs r k)=cell xs r k
    · rw [if_pos fixed,show (r+1)-(G+1)=r-G by omega,pow_succ]
      rw [fixed] at dom
      calc cell xs (r+1) j * 2^(r-G) ≤ (2*cell xs r k)*2^(r-G) := Nat.mul_le_mul_right _ dom
           _ = 2*(cell xs r k*2^(r-G)) := by ring
           _ ≤ 2*(xs.getD (u 0) 0*2^G) := Nat.mul_le_mul_left 2 energy
           _ = xs.getD (u 0) 0*(2^G*2) := by ring
    · rw [if_neg fixed,show (r+1)-G=(r-G)+1 by omega,pow_succ]
      have loss := (part_dichotomy (cell xs r k)).resolve_right fixed
      have twice : 2*cell xs (r+1) j ≤ cell xs r k := by omega
      calc cell xs (r+1) j*(2^(r-G)*2) = (2*cell xs (r+1) j)*2^(r-G) := by ring
           _ ≤ cell xs r k*2^(r-G) := Nat.mul_le_mul_right _ twice
           _ ≤ xs.getD (u 0) 0*2^G := energy

end OMA.PascalBands
end

section

namespace OMA.PascalBands
open OMA.S_mo_326138

theorem seed_bound (xs : List ℕ) (i : ℕ) : xs.getD i 0 ≤ xs.toFinset.sup id := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact Finset.le_sup (f:=id) (List.mem_toFinset.mpr (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

/-- Bounded squarefree entries imply a bound on the entire triangle: a parent
that loses a square contributes at most one quarter of its old value. -/
theorem bounded_of_fixed (xs : List ℕ) (ne : xs ≠ []) (B : ℕ)
    (hyp : ∀ r j : ℕ, j < (row xs r).length → sqfPart (cell xs r j)=cell xs r j → cell xs r j ≤ B) :
    ∀ r j : ℕ, j < (row xs r).length → cell xs r j ≤ max (xs.toFinset.sup id) (2*B) := by
  intro r
  induction r with
  | zero => intro j _; exact (seed_bound xs j).trans (le_max_left _ _)
  | succ r ih =>
    intro j valid
    obtain ⟨k,hk,_,le⟩ := dominant_parent xs ne r j valid
    by_cases fixed : sqfPart (cell xs r k)=cell xs r k
    · rw [fixed] at le
      exact (le.trans (Nat.mul_le_mul_left 2 (hyp r k hk fixed))).trans (le_max_right _ _)
    · have cut := (part_dichotomy (cell xs r k)).resolve_right fixed
      have old := ih k hk
      omega

/-- Unboundedness forces arbitrarily large squarefree cells with arbitrarily
large excess of squarefree entries on an ancestral path over the other entries. -/
theorem large_witnesses (xs : List ℕ) (ne : xs ≠ []) (_pos : ∀ x ∈ xs, 0 < x)
    (unbounded : ∀ B : ℕ, ∃ r j : ℕ, j < (row xs r).length ∧ B < cell xs r j) (k B : ℕ) :
    ∃ r j : ℕ, j < (row xs r).length ∧ B < cell xs r j ∧ Squarefree (cell xs r j) ∧
      ∃ u : ℕ → ℕ, u r=j ∧ (∀ s ≤ r, u s < (row xs s).length) ∧
        (∀ s < r, u (s+1)=u s ∨ u (s+1)=u s+1) ∧
        r-retained xs u r+k < retained xs u r := by
  let W := xs.toFinset.sup id
  let C := max B (W*2^k)
  have witness : ∃ r j : ℕ, j < (row xs r).length ∧ C < cell xs r j ∧ sqfPart (cell xs r j)=cell xs r j := by
    by_contra bad
    have all (r j : ℕ) (valid : j < (row xs r).length) (fixed : sqfPart (cell xs r j)=cell xs r j) :
        cell xs r j ≤ C := le_of_not_gt (fun h => bad ⟨r,j,valid,h,fixed⟩)
    obtain ⟨r,j,valid,high⟩ := unbounded (max W (2*C))
    exact (not_le_of_gt high) (bounded_of_fixed xs ne C all r j valid)
  obtain ⟨r,j,valid,high,fixed⟩ := witness
  have big : W*2^k < cell xs r j := (le_max_right _ _).trans_lt high
  obtain ⟨u,edge,bounds,adj,energy⟩ := path_control xs ne r j valid
  have square : Squarefree (cell xs r j) := (part_fixed_iff (by omega)).mp fixed
  refine ⟨r,j,valid,(le_max_left _ _).trans_lt high,square,u,edge,bounds,adj,?_⟩
  let g := retained xs u r
  change r-g+k < g
  by_contra! low
  have power : (2:ℕ)^g ≤ 2^(r-g+k) := Nat.pow_le_pow_right (by decide) low
  have upper := energy.trans (Nat.mul_le_mul (seed_bound xs (u 0)) power)
  rw [pow_add] at upper
  have strict := Nat.mul_lt_mul_of_pos_right big (by positivity : 0 < (2:ℕ)^(r-g))
  change cell xs r j*2^(r-g) ≤ W*(2^(r-g)*2^k) at upper
  rw [show W*(2^(r-g)*2^k)=(W*2^k)*2^(r-g) by ring] at upper
  exact (not_le_of_gt strict) upper

end OMA.PascalBands
end

theorem OMA.solution : OMA.R_mo_326138_R1.H2 := by
  exact OMA.PascalBands.large_witnesses
