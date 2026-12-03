import OMAReductions.R_mo_475415_R1
import Mathlib

/-!
# Constant values on progressions of a P-recursive sequence

Source: Richard Stanley, https://mathoverflow.net/questions/475415. The original statement is by @JeremyDevs.
-/

section

namespace OMA.PrimeRecurrences

open MvPolynomial Set

/-- The integer values that occur constantly on an infinite arithmetic progression. -/
def constantValues (f : ℕ → ℤ) : Set ℤ :=
  {c | ∃ m t : ℕ, 0<t ∧ ∀ j : ℕ, f (m+t*j)=c}

/-- The ideal of polynomials vanishing on every sampled state with stride k. -/
def vanished {d : ℕ} (x : ℕ → Fin d → ℝ) (k : ℕ) : Ideal (MvPolynomial (Fin d) ℝ) where
  carrier := {P | ∀ j : ℕ, eval (x (k*j)) P=0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb j; rw [map_add,ha j,hb j,add_zero]
  smul_mem' := by intro a b hb j; rw [smul_eq_mul,map_mul,hb j,mul_zero]

theorem vanished_mono {d : ℕ} (x : ℕ → Fin d → ℝ) (k t : ℕ) :
    vanished x k ≤ vanished x (k*t) := by
  intro P h j
  simpa only [Nat.mul_assoc] using h (t*j)

theorem stable_stride {d : ℕ} (x : ℕ → Fin d → ℝ) :
    ∃ k : ℕ, 0<k ∧ ∀ t : ℕ, 0<t → vanished x (k*t) = vanished x k := by
  let R := MvPolynomial (Fin d) ℝ
  let C : Set (Ideal R) := {I | ∃ k : ℕ, 0<k ∧ vanished x k=I}
  have ne : C.Nonempty := ⟨vanished x 1,1,by decide,rfl⟩
  obtain ⟨I,hI,hi⟩ := (set_has_maximal_iff_noetherian (R:=R) (M:=R)).mpr inferInstance C ne
  obtain ⟨k,hk,rfl⟩ := hI
  refine ⟨k,hk,?_⟩
  intro t ht
  exact (eq_of_le_of_not_lt (vanished_mono x k t) (hi _ ⟨k*t,Nat.mul_pos hk ht,rfl⟩)).symm

theorem uniform_stride {d : ℕ} (x : ℕ → Fin d → ℝ) (f : ℕ → ℤ)
    (test : ∀ a c, ∃ P : MvPolynomial (Fin d) ℝ, ∀ j, eval (x j) P = 0 ↔ f (a+j)=c) :
    ∃ k : ℕ, 0<k ∧ ∀ (m t : ℕ) (c : ℤ), 0<t → (∀ j, f (m+t*j)=c) → ∀ j, f (m+k*j)=c := by
  obtain ⟨k,hk,stable⟩ := stable_stride x
  refine ⟨k,hk,?_⟩
  intro m t c ht many
  obtain ⟨P,hP⟩ := test m c
  have van : P ∈ vanished x (k*t) := by
    intro j
    apply (hP _).mpr
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using many (k*j)
  rw [stable t ht] at van
  exact fun j => (hP _).mp (van j)

theorem finite_constantValues_of_stride (f : ℕ → ℤ) {k : ℕ} (hk : 0<k)
    (extend : ∀ (m t : ℕ) (c : ℤ), 0<t → (∀ j, f (m+t*j)=c) → ∀ j, f (m+k*j)=c) :
    (constantValues f).Finite := by
  classical
  let S := constantValues f
  have start (v : S) : ∃ m : ℕ, ∀ j, f (m+k*j)=v.val := by
    obtain ⟨m,t,ht,hm⟩ := v.property
    exact ⟨m,extend m t v ht hm⟩
  choose m hm using start
  let residue (v : S) : Fin k := ⟨m v % k,Nat.mod_lt _ hk⟩
  have inj : Function.Injective residue := by
    intro a b eq
    have rem : m a % k = m b % k := congrArg Fin.val eq
    have ma := Nat.mod_add_div (m a) k
    have mb := Nat.mod_add_div (m b) k
    have align : m a+k*(m b/k) = m b+k*(m a/k) := by omega
    apply Subtype.ext
    exact (hm a (m b/k)).symm.trans ((congrArg f align).trans (hm b (m a/k)))
  have : Finite S := Finite.of_injective residue inj
  exact Set.toFinite S

theorem finite_constantValues {d : ℕ} (x : ℕ → Fin d → ℝ) (f : ℕ → ℤ)
    (test : ∀ a c, ∃ P : MvPolynomial (Fin d) ℝ, ∀ j, eval (x j) P = 0 ↔ f (a+j)=c) :
    (constantValues f).Finite := by
  obtain ⟨k,hk,h⟩ := uniform_stride x f test
  exact finite_constantValues_of_stride f hk h

end OMA.PrimeRecurrences
end

section

namespace OMA.PrimeRecurrences
open MvPolynomial Finset

/-- A ratio of polynomial observables whose denominator is nonzero on the whole orbit. -/
def represented {d : ℕ} (x : ℕ → Fin d → ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ A B : MvPolynomial (Fin d) ℝ, ∀ j, eval (x j) A = g j*eval (x j) B ∧ eval (x j) B ≠ 0

theorem represented_poly {d : ℕ} (x : ℕ → Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    represented x (fun j => eval (x j) P) :=
  ⟨P,1,fun _ => by simp⟩

theorem represented_add {d : ℕ} {x : ℕ → Fin d → ℝ} {g h : ℕ → ℝ}
    (a : represented x g) (b : represented x h) : represented x (fun j => g j+h j) := by
  obtain ⟨A,B,p⟩ := a
  obtain ⟨C,D,q⟩ := b
  refine ⟨A*D+C*B,B*D,fun j => ?_⟩
  simp only [map_mul,map_add,(p j).1,(q j).1]
  exact ⟨by ring,mul_ne_zero (p j).2 (q j).2⟩

theorem represented_mul {d : ℕ} {x : ℕ → Fin d → ℝ} {g h : ℕ → ℝ}
    (a : represented x g) (b : represented x h) : represented x (fun j => g j*h j) := by
  obtain ⟨A,B,p⟩ := a
  obtain ⟨C,D,q⟩ := b
  refine ⟨A*C,B*D,fun j => ?_⟩
  simp only [map_mul,(p j).1,(q j).1]
  exact ⟨by ring,mul_ne_zero (p j).2 (q j).2⟩

theorem represented_neg {d : ℕ} {x : ℕ → Fin d → ℝ} {g : ℕ → ℝ}
    (a : represented x g) : represented x (fun j => -g j) := by
  obtain ⟨A,B,p⟩ := a
  exact ⟨-A,B,fun j => ⟨by rw [map_neg,(p j).1,neg_mul],(p j).2⟩⟩

theorem represented_inv {d : ℕ} {x : ℕ → Fin d → ℝ} {g : ℕ → ℝ}
    (a : represented x g) (nz : ∀ j, g j ≠ 0) : represented x (fun j => (g j)⁻¹) := by
  obtain ⟨A,B,p⟩ := a
  refine ⟨B,A,fun j => ?_⟩
  rw [(p j).1]
  exact ⟨by field_simp [nz j],mul_ne_zero (nz j) (p j).2⟩

theorem represented_sum {d : ℕ} {x : ℕ → Fin d → ℝ} {ι : Type*}
    (S : Finset ι) (g : ι → ℕ → ℝ) (hs : ∀ i ∈ S, represented x (g i)) :
    represented x (fun j => ∑ i ∈ S,g i j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using represented_poly x 0
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact represented_add (hs a (mem_insert_self _ _)) (ih (fun i hi => hs i (mem_insert_of_mem hi)))

noncomputable def state {d : ℕ} (f : ℕ → ℤ) (N j : ℕ) : Fin (d+1) → ℝ :=
  Fin.cases ((N+j:ℕ):ℝ) (fun i : Fin d => (f (N+j+i.val):ℝ))

theorem coefficient_rep {d : ℕ} (f : ℕ → ℤ) (N t : ℕ) (P : Polynomial ℝ) :
    represented (state (d:=d) f N) (fun j => P.eval ((N+j+t:ℕ):ℝ)) := by
  let Q : MvPolynomial (Fin (d+1)) ℝ := P.eval₂ MvPolynomial.C (X 0 + MvPolynomial.C (t:ℝ))
  have h (j : ℕ) : eval (state (d:=d) f N j) Q = P.eval ((N+j+t:ℕ):ℝ) := by
    dsimp only [Q]
    rw [Polynomial.hom_eval₂]
    have idc : (eval (state (d:=d) f N j)).comp MvPolynomial.C = RingHom.id ℝ := by
      ext a
      simp
    rw [idc,Polynomial.eval₂_id]
    simp [state]
  simpa only [h] using represented_poly (state (d:=d) f N) Q

theorem shift_rep {d : ℕ} (f : ℕ → ℤ) (P : Fin (d+1) → Polynomial ℝ) (N : ℕ)
    (hn : ∀ u : ℕ, N≤u → (P (Fin.last d)).eval (u:ℝ) ≠ 0)
    (rec : ∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℝ)*(f (n+i):ℝ)=0) (k : ℕ) :
    represented (state (d:=d) f N) (fun j => (f (N+j+k):ℝ)) := by
  induction k using Nat.strong_induction_on with
  | h k prev =>
    by_cases hk : k<d
    · let i : Fin d := ⟨k,hk⟩
      simpa [state,i] using represented_poly (state (d:=d) f N) (X i.succ)
    let t := k-d
    have tk : t+d=k := by dsimp [t]; omega
    let g (i : Fin d) (j : ℕ) := (P i.castSucc).eval ((N+j+t:ℕ):ℝ) * (f (N+j+(t+i.val)):ℝ)
    have rep (i : Fin d) : represented (state (d:=d) f N) (g i) :=
      represented_mul (coefficient_rep f N t (P i.castSucc)) (prev (t+i.val) (by have := i.isLt; omega))
    have sumrep := represented_sum univ g (fun i _ => rep i)
    have nz (j : ℕ) : (P (Fin.last d)).eval ((N+j+t:ℕ):ℝ) ≠ 0 := hn _ (by omega)
    have frac := represented_mul (represented_neg sumrep)
      (represented_inv (coefficient_rep (d:=d) f N t (P (Fin.last d))) nz)
    have value (j : ℕ) :
        -(∑ i,g i j) * ((P (Fin.last d)).eval ((N+j+t:ℕ):ℝ))⁻¹ = (f (N+j+k):ℝ) := by
      rw [←div_eq_mul_inv,div_eq_iff (nz j)]
      have eq := rec (N+j+t)
      rw [Fin.sum_univ_castSucc] at eq
      simp only [Fin.val_castSucc,Fin.val_last,Nat.add_assoc,tk] at eq
      dsimp [g]
      simp only [Nat.add_assoc]
      convert (neg_eq_iff_add_eq_zero.mpr ?_) using 1
      linear_combination eq
    simpa only [value] using frac

theorem prec_finite_values {d : ℕ} (f : ℕ → ℤ) (P : Fin (d+1) → Polynomial ℝ)
    (hl : P (Fin.last d) ≠ 0)
    (rec : ∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n:ℝ)*(f (n+i):ℝ)=0) :
    (constantValues f).Finite := by
  obtain ⟨u,hu⟩ := Polynomial.exists_max_root _ hl
  obtain ⟨N,hN⟩ := exists_nat_gt u
  have clean (j : ℕ) (hj : N≤j) : (P (Fin.last d)).eval (j:ℝ) ≠ 0 := by
    intro h
    have le := hu _ h
    exact (not_le_of_gt (hN.trans_le (by exact_mod_cast hj))) le
  let F (j : ℕ) := f (N+j)
  have finite : (constantValues F).Finite := by
    apply finite_constantValues (state (d:=d) f N)
    intro a c
    obtain ⟨A,B,rep⟩ := shift_rep f P N clean rec a
    refine ⟨A-MvPolynomial.C (c:ℝ)*B,fun j => ?_⟩
    simp only [map_sub,map_mul,eval_C,(rep j).1,← sub_mul,mul_eq_zero,(rep j).2,or_false,sub_eq_zero]
    dsimp [F]
    rw [show N+j+a=N+(a+j) by omega]
    exact_mod_cast Iff.rfl
  apply finite.subset
  rintro c ⟨m,t,ht,all⟩
  have big : N ≤ m+t*N := (Nat.le_mul_of_pos_left N ht).trans (Nat.le_add_left _ _)
  refine ⟨m+t*N-N,t,ht,fun j => ?_⟩
  change f (N+(m+t*N-N+t*j))=c
  rw [show N+(m+t*N-N+t*j)=m+t*(N+j) by rw [Nat.mul_add]; omega]
  exact all _

end OMA.PrimeRecurrences
end

theorem OMA.solution : OMA.R_mo_475415_R1.H1 := by
  intro f d P hl rec
  exact OMA.PrimeRecurrences.prec_finite_values f P hl rec
