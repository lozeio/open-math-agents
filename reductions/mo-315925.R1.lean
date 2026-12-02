import OMAStatements.S_mo_315925
import Mathlib

/-!
# Signed sums at prime roots of unity

Source: https://mathoverflow.net/questions/315925/lower-bound-for-some-sums-of-roots-of-unity.
The original question is by shurtados and the existing Lean statement credits Sudharsan
Rajendiran. A counterexample family would have to satisfy all four restrictions below,
including an isolated small word at an order growing exponentially with the prescribed rate.
-/

namespace OMA.R_mo_315925_R1
open OMA.S_mo_315925 Finset Polynomial Complex
open scoped symmDiff

/-- A uniform bound on the number of exceptionally small primitive conjugates of one word. -/
def H1 : Prop := ∀ n : ℕ, n.Prime → ∀ a : Fin n → ℤ, (∀ i, a i=1 ∨ a i = -1) →
  signSum n a ≠ 0 → ∀ c : ℝ, 0<c → ∀ T : Finset ℂ, T ⊆ primitiveRoots n ℂ →
  (∀ y ∈ T, ‖∑ i : Fin n, (a i:ℂ)*y^(i:ℕ)‖ < Real.exp (-(c*(n:ℝ)))) →
  c*(T.card:ℝ) ≤ Real.log n

/-- Uniform exponential separation for bounded cyclic variation and for sums of a bounded
number of geometric progressions with independently varying lengths and steps. -/
def H2 : Prop := ∀ B : ℕ, ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, n.Prime → ∀ a : Fin n → ℤ,
  (∀ i, a i=1 ∨ a i = -1) → signSum n a ≠ 0 →
  ((∃ q : Fin n, 0 < q.val ∧ (Finset.univ.filter (fun i => a i ≠ a (i-q))).card ≤ B) ∨
      ∃ m : ℕ, m ≤ B ∧ ∃ b d L : Fin m → ℕ, ∃ v : Fin m → ℤ,
        (∀ j, ‖(v j:ℂ)‖ ≤ 2) ∧ (∀ j, ¬ n ∣ d j) ∧
        let z := Complex.exp (2*Real.pi*Complex.I/n)
        signSum n a = ∑ j, (v j:ℂ)*z^(b j)*(∑ l ∈ Finset.range (L j), (z^(d j))^l)) →
  Real.exp (-(c*(n:ℝ))) ≤ ‖signSum n a‖

/-- The global Parseval bound and separation in Hamming distance at a prescribed radius. -/
def H3 : Prop :=
  (∀ n : ℕ, n.Prime → 5≤n → ∀ a : Fin n → ℤ, (∀ i, a i=1 ∨ a i = -1) → signSum n a ≠ 0 →
    Real.exp (-((n:ℝ)*Real.log n/4)) ≤ ‖signSum n a‖) ∧
  (∀ n r : ℕ, n.Prime → 0<r → 2*r<n → ∀ U V : Finset (Fin n),
    let χ := fun (W : Finset (Fin n)) (i : Fin n) => if i ∈ W then (1:ℤ) else -1
    let ρ := Real.exp (-(Real.log (2*(r:ℝ))*(n:ℝ)))
    ‖signSum n (χ U)‖ < ρ → ‖signSum n (χ V)‖ < ρ → (U ∆ V).card ≤ 2*r → U=V)

/-- Exclude a family with unbounded exponential rate, unbounded structural complexity,
few comparable conjugates and no second small word anywhere in the whole Hamming neighborhood. -/
def H4 : Prop := ¬(∀ k : ℕ, 0<k → ∃ n : ℕ, n.Prime ∧ 4*(k:ℝ)<Real.log n ∧
  ∃ U : Finset (Fin n),
    let χ := fun (W : Finset (Fin n)) (i : Fin n) => if i ∈ W then (1:ℤ) else -1
    let a := χ U
    signSum n a ≠ 0 ∧ ‖signSum n a‖ < Real.exp (-((k:ℝ)*n)) ∧
    (∀ T : Finset ℂ, T ⊆ primitiveRoots n ℂ →
      (∀ y ∈ T, ‖∑ i : Fin n, (a i:ℂ)*y^(i:ℕ)‖ ≤ ‖signSum n a‖) →
      (k:ℝ)*(T.card:ℝ) ≤ Real.log n) ∧
    ¬((∃ q : Fin n, 0 < q.val ∧ (Finset.univ.filter (fun i => a i ≠ a (i-q))).card ≤ k) ∨
      ∃ m : ℕ, m ≤ k ∧ ∃ b d L : Fin m → ℕ, ∃ v : Fin m → ℤ,
        (∀ j, ‖(v j:ℂ)‖ ≤ 2) ∧ (∀ j, ¬ n ∣ d j) ∧
        let z := Complex.exp (2*Real.pi*Complex.I/n)
        signSum n a = ∑ j, (v j:ℂ)*z^(b j)*(∑ l ∈ Finset.range (L j), (z^(d j))^l)) ∧
    ∀ V : Finset (Fin n), (U ∆ V).card ≤ 2*k → V ≠ U →
      Real.exp (-(Real.log (2*(k:ℝ))*(n:ℝ))) ≤ ‖signSum n (χ V)‖)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_315925.main := by
  classical
  intro exceptional structured analytic residual
  by_contra bad
  apply residual
  intro k hk
  let B := 2*k+5
  obtain ⟨cb,hcb,bounds⟩ := structured B
  let d := max cb (max (k:ℝ) (Real.log (2*(k:ℝ))))
  have hcb' : cb ≤ d := le_max_left _ _
  have hk' : (k:ℝ) ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hrad : Real.log (2*(k:ℝ)) ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have hd : 0<d := hcb.trans_le hcb'
  have ex : ∃ n : ℕ, n.Prime ∧ ∃ a : Fin n → ℤ, (∀ i, a i=1 ∨ a i = -1) ∧
      signSum n a ≠ 0 ∧ ‖signSum n a‖ < Real.exp (-(d*(n:ℝ))) := by
    by_contra! missing
    exact bad ⟨d,hd,fun n hn a ha he => missing n hn a ha he⟩
  obtain ⟨n,hn,a,hs,hne,small⟩ := ex
  have lower_rate (c : ℝ) (hc : c≤d) : ‖signSum n a‖ < Real.exp (-(c*(n:ℝ))) :=
    small.trans_le (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))))
  have outside : ¬((∃ q : Fin n, 0 < q.val ∧ (Finset.univ.filter (fun i => a i ≠ a (i-q))).card ≤ B) ∨
      ∃ m : ℕ, m ≤ B ∧ ∃ b d L : Fin m → ℕ, ∃ v : Fin m → ℤ,
        (∀ j, ‖(v j:ℂ)‖ ≤ 2) ∧ (∀ j, ¬ n ∣ d j) ∧
        let z := Complex.exp (2*Real.pi*Complex.I/n)
        signSum n a = ∑ j, (v j:ℂ)*z^(b j)*(∑ l ∈ Finset.range (L j), (z^(d j))^l)) :=
    fun h => (not_lt_of_ge (bounds n hn a hs hne h)) (lower_rate cb hcb')
  have bn : B<n := by
    by_contra! hh
    apply outside
    let q : Fin n := ⟨1,hn.one_lt⟩
    left
    refine ⟨q,show 0 < (1:ℕ) by decide,?_⟩
    apply le_trans _ hh
    simpa only [Fintype.card_fin] using Finset.card_le_univ
      (Finset.univ.filter (fun i : Fin n => a i ≠ a (i-q)))
  have hn5 : 5≤n := by dsimp [B] at bn; omega
  have hn2 : 2*k<n := by dsimp [B] at bn; omega
  have hkB : k ≤ B := by dsimp [B]; omega
  have loglarge : 4*(k:ℝ)<Real.log n := by
    by_contra! h
    have hg := analytic.1 n hn hn5 a hs hne
    have hmul := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    have hscale : Real.exp (-((k:ℝ)*n)) ≤ Real.exp (-((n:ℝ)*Real.log n/4)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hmul])
    exact (not_lt_of_ge (hscale.trans hg)) (lower_rate k hk')
  let χ := fun (W : Finset (Fin n)) (i : Fin n) => if i ∈ W then (1:ℤ) else -1
  let U := Finset.univ.filter (fun i => a i=1)
  have repr : χ U=a := by
    funext i
    rcases hs i with h | h <;> simp [χ,U,h]
  refine ⟨n,hn,loglarge,U,?_⟩
  change signSum n (χ U) ≠ 0 ∧ _
  dsimp only
  simp only [repr,
    show ∀ i : Fin n, (if i ∈ U then (1:ℤ) else -1)=a i from fun i => congrFun repr i]
  refine ⟨hne,lower_rate k hk',?_,?_,?_⟩
  · intro T hT hV
    exact exceptional n hn a hs hne k (by exact_mod_cast hk) T hT
      (fun y hy => (hV y hy).trans_lt (lower_rate k hk'))
  · rintro (⟨q,hq,h⟩ | ⟨m,hm,data⟩)
    · exact outside (Or.inl ⟨q,hq,h.trans hkB⟩)
    · exact outside (Or.inr ⟨m,hm.trans hkB,data⟩)
  · intro V hv hne'
    by_contra! H
    have Hsmall : ‖signSum n (χ U)‖ < Real.exp (-(Real.log (2*(k:ℝ))*(n:ℝ))) := by
      rw [repr]; exact lower_rate _ hrad
    exact hne' (analytic.2 n k hn hk hn2 U V Hsmall H hv).symm

end OMA.R_mo_315925_R1
