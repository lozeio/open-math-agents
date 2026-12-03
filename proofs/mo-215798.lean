import OMAStatements.S_mo_215798

/-!
The domination order on germs is the directed colimit of uniform domination
on closed tails. The signed-ratio criterion includes points at which the
denominator vanishes. Positive functions already exhibit incomparability.
-/

namespace GrowthAtInfinity

open OMA.S_mo_215798 Filter Asymptotics
open scoped Topology

private theorem continuous_extension (f : ℝ → ℝ) (s : ℝ) (hf : ContinuousOn f (Set.Ioi s)) :
    ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  let g : FunctionRep := ⟨fun x => f (max (n : ℝ) x),
    hf.comp_continuous (continuous_const.max continuous_id)
      (fun x => lt_of_lt_of_le hn (le_max_left _ _))⟩
  exact ⟨g, n, fun x hx => by change f (max _ _) = _; rw [max_eq_right hx]⟩

private theorem le_iff_bigO (i : Option ℕ) (f g : FunctionRep) :
    ofFunction i f ≤ ofFunction i g ↔ (f : ℝ → ℝ) =O[tailFilter i] (g : ℝ → ℝ) := Iff.rfl

private theorem ratio_bounds {a b c : ℝ} (hc : 0 ≤ c) :
    |a| ≤ c * |b| ↔ ((-c : ℝ) : EReal) ≤ ratio a b ∧ ratio a b ≤ (c : EReal) := by
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      simp [ratio, hc]
    · simp [ratio, ha]
  · simp only [ratio, hb, false_and, if_false, EReal.coe_le_coe_iff]
    rw [← abs_le, abs_div, div_le_iff₀ (abs_pos.mpr hb)]

private theorem bounds_iff_limits (f g : FunctionRep) :
    ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g := by
  rw [le_iff_bigO]
  change ((f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ)) ↔ _
  constructor
  · intro h
    obtain ⟨c, hc, hh⟩ := h.exists_nonneg
    have hb : ∀ᶠ x : ℝ in atTop, ((-c : ℝ) : EReal) ≤ ratio (f x) (g x) ∧
        ratio (f x) (g x) ≤ (c : EReal) := by
      filter_upwards [hh.bound] with x hx
      exact (ratio_bounds hc).mp (by simpa [Real.norm_eq_abs] using hx)
    exact ⟨(EReal.bot_lt_coe _).trans_le (le_liminf_of_le (h := hb.mono fun _ v => v.1)),
      (limsup_le_of_le (h := hb.mono fun _ v => v.2)).trans_lt (EReal.coe_lt_top _)⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨l, _, hl⟩ := EReal.exists_between_coe_real hl
    obtain ⟨u, hu, _⟩ := EReal.exists_between_coe_real hu
    let c := max |l| |u|
    have hc : 0 ≤ c := (abs_nonneg l).trans (le_max_left _ _)
    refine isBigO_iff.mpr ⟨c, ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf hl, eventually_lt_of_limsup_lt hu] with x hx hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    apply (ratio_bounds hc).mpr
    constructor
    · exact (EReal.coe_le_coe_iff.mpr (by dsimp [c]; exact
        (neg_le_neg (le_max_left _ _)).trans (neg_abs_le l))).trans hx.le
    · exact hy.le.trans (EReal.coe_le_coe_iff.mpr ((le_abs_self u).trans (le_max_right _ _)))

private noncomputable def oscillating (sign : ℝ) : FunctionRep :=
  ⟨fun x => 1 + |x * (1 + sign * Real.cos (x * Real.pi))|, by fun_prop⟩

private theorem incomparable :
    ∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
      ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f := by
  refine ⟨oscillating 1, oscillating (-1), fun x => ⟨by dsimp [oscillating]; positivity,
    by dsimp [oscillating]; positivity⟩, ?_, ?_⟩
  · rw [le_iff_bigO]
    intro h
    obtain ⟨C, hC⟩ := isBigO_iff.mp h
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hC
    obtain ⟨n, hn⟩ := exists_nat_gt (max x₀ C)
    have h₁ := (le_max_left x₀ C).trans_lt hn
    have h₂ := (le_max_right x₀ C).trans_lt hn
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hx := hx₀ (2 * n) (by linarith)
    have hcos : Real.cos (2 * (n : ℝ) * Real.pi) = 1 := by
      rw [show 2 * (n : ℝ) * Real.pi = n * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi]
    simp [oscillating, Real.norm_eq_abs, hcos, abs_of_nonneg hn₀] at hx
    have hbound := (le_abs_self _).trans hx
    norm_num at hbound
    linarith
  · rw [le_iff_bigO]
    intro h
    obtain ⟨C, hC⟩ := isBigO_iff.mp h
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hC
    obtain ⟨n, hn⟩ := exists_nat_gt (max x₀ C)
    have h₁ := (le_max_left x₀ C).trans_lt hn
    have h₂ := (le_max_right x₀ C).trans_lt hn
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hx := hx₀ (2 * n + 1) (by linarith)
    have hcos : Real.cos ((2 * (n : ℝ) + 1) * Real.pi) = -1 := by
      rw [show (2 * (n : ℝ) + 1) * Real.pi = n * (2 * Real.pi) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_nat_mul_two_pi]
    have hx₀' : 0 ≤ 2 * (n : ℝ) + 1 := by positivity
    simp [oscillating, Real.norm_eq_abs, hcos, abs_of_nonneg hx₀'] at hx
    have hbound := (le_abs_self _).trans hx
    norm_num at hbound
    linarith

private theorem eventual_stage {f g : FunctionRep} (h : ofFunction none f ≤ ofFunction none g) :
    ∃ n : ℕ, ofFunction (some n) f ≤ ofFunction (some n) g := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp ((le_iff_bigO none f g).mp h)
  obtain ⟨a, ha⟩ := eventually_atTop.mp hc
  obtain ⟨n, hn⟩ := exists_nat_ge a
  refine ⟨n, (le_iff_bigO _ f g).mpr (isBigO_iff.mpr ⟨c, ?_⟩)⟩
  exact Filter.eventually_principal.mpr fun x hx => ha x (hn.trans hx)

private theorem universal {P : Type*} [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P)
    (comp : ∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)),
      F m (transition n m h x) = F n x) :
    ∃! v : Stage none →o P, ∀ n x, v (inclusion n x) = F n x := by
  have compatible (n : ℕ) (f : FunctionRep) :
      F n (ofFunction (some n) f) = F 0 (ofFunction (some 0) f) :=
    comp 0 n (Nat.zero_le n) (ofFunction (some 0) f)
  have mono (f g : FunctionRep) (h : ofFunction none f ≤ ofFunction none g) :
      F 0 (ofFunction (some 0) f) ≤ F 0 (ofFunction (some 0) g) := by
    obtain ⟨n, hn⟩ := eventual_stage h
    rw [← compatible n f, ← compatible n g]
    exact (F n).monotone hn
  let value : Stage none → P := Quotient.lift
    (fun x : Representative none => F 0 (ofFunction (some 0) x.val))
    (fun a b h => le_antisymm (mono a.val b.val h.1) (mono b.val a.val h.2))
  let v : Stage none →o P := ⟨value, by
    intro x y
    exact Quotient.inductionOn₂ x y fun a b h => mono a.val b.val h⟩
  have hv (n : ℕ) (x : Stage (some n)) : v (inclusion n x) = F n x := by
    induction x using Quotient.inductionOn with
    | _ a => exact (compatible n a.val).symm
  refine ⟨v, hv, ?_⟩
  intro y hy
  apply OrderHom.ext
  funext x
  induction x using Quotient.inductionOn with
  | _ a => exact hy 0 (ofFunction (some 0) a.val)

end GrowthAtInfinity

open OMA.S_mo_215798

theorem OMA.solution : type_of% @OMA.S_mo_215798.main := by
  refine ⟨GrowthAtInfinity.continuous_extension, GrowthAtInfinity.bounds_iff_limits,
    GrowthAtInfinity.incomparable, ?_, fun _ _ F h => GrowthAtInfinity.universal F h⟩
  intro n m h x
  induction x using Quotient.inductionOn with
  | _ a => rfl
