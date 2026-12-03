import OMAReductions.R_mo_222250_R1
import Mathlib

/-!
# Quantitative bounds for the two prime covers

A finite set of even losing positions forces density 1/4. More generally the same conclusion
holds whenever the even count times the prime density tends to zero. The original conjecture
would therefore require at least logarithmically many even losing positions.

The four prime differences 2, 3, 5, 7 give a clique. Its polynomial, multiplied by two
alternating geometric sums, gives the rectangle of losing positions 0, 10, 25, 35. Every prime
forces a vacant clique at one of thirteen shifts and gives a prime-counting correction to the
one-quarter upper bound.

Sources: https://mathoverflow.net/questions/222250 and https://oeis.org/A025043
-/

namespace OMA.PrimeNim
open OMA.S_mo_222250 Finset

theorem rules (n : ℕ) : isP n = true ↔ ∀ p ≤ n, Nat.Prime p → isP (n-p)=false := by
  rw [isP]
  simp
  constructor
  · intro h p hp hpr; exact (h p hp).resolve_left (not_not_intro hpr)
  · intro h p hp; by_cases hpr : p.Prime
    · exact Or.inr (h p hp hpr)
    · exact Or.inl hpr

theorem prime_shift {a p : ℕ} (ha : isP a = true) (hp : Nat.Prime p) : isP (a+p)=false := by
  cases h : isP (a+p) with
  | false => rfl
  | true =>
    have h' := (rules _).mp h p (by omega) hp
    simpa [ha] using h'

theorem winning_move {n : ℕ} (hn : isP n = false) :
    ∃ a p : ℕ, a+p=n ∧ Nat.Prime p ∧ isP a=true := by
  have hh : ¬ (∀ p ≤ n, Nat.Prime p → isP (n-p)=false) := by
    intro h; have := (rules n).mpr h; simp_all
  push_neg at hh
  obtain ⟨p,hp,hpr,h⟩ := hh
  exact ⟨n-p,p,by omega,hpr, by simpa using h⟩

def bit (n : ℕ) : ℕ := if isP n = true then 1 else 0
def positions (N : ℕ) := (range N).filter (fun n => isP n = true)
def side (N r : ℕ) := (positions N).filter (fun n => n%2=r)
def primesBelow (N : ℕ) := (range N).filter Nat.Prime
def oppositeMove (n : ℕ) : Prop := ∃ a p : ℕ, a+p=n ∧ Nat.Prime p ∧ p≠2 ∧ isP a=true
noncomputable def uncovered (N r : ℕ) : Finset ℕ := by
  classical exact (range N).filter fun n => n%2=r ∧ ¬oppositeMove n

theorem bit_le_one (n : ℕ) : bit n ≤ 1 := by unfold bit; split <;> omega

theorem bit_prime (a p : ℕ) (hp : Nat.Prime p) : bit a + bit (a+p) ≤ 1 := by
  cases ha : isP a
  · simpa [bit,ha] using bit_le_one (a+p)
  · simp [bit,ha,prime_shift ha hp]

theorem mem_positions {n N : ℕ} : n ∈ positions N ↔ n < N ∧ isP n=true := by simp [positions]
theorem mem_side {n N r : ℕ} : n ∈ side N r ↔ (n < N ∧ isP n=true) ∧ n%2=r := by
  simp [side,mem_positions]
theorem mem_uncovered {n N r : ℕ} :
    n ∈ uncovered N r ↔ n < N ∧ n%2=r ∧ ¬oppositeMove n := by
  classical simp [uncovered]
theorem mem_primes {n N : ℕ} : n ∈ primesBelow N ↔ n<N ∧ Nat.Prime n := by
  simp [primesBelow]

theorem primes_card (N : ℕ) : (primesBelow N).card = Nat.primeCounting' N :=
  (Nat.count_eq_card_filter_range Nat.Prime N).symm

theorem no_move_of_losing {n : ℕ} (hn : isP n=true) : ¬oppositeMove n := by
  rintro ⟨a,p,rfl,hp,_,ha⟩
  have := prime_shift ha hp
  simp_all

theorem positions_partition (N : ℕ) : (positions N).card = (side N 0).card + (side N 1).card := by
  have union : side N 0 ∪ side N 1 = positions N := by
    ext n
    simp only [Finset.mem_union,mem_side,mem_positions]
    have := Nat.mod_two_eq_zero_or_one n
    tauto
  have dis : Disjoint (side N 0) (side N 1) := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have := (mem_side.mp h0).2; have := (mem_side.mp h1).2
    omega
  rw [← union,card_union_of_disjoint dis]

theorem side_coverage (N r : ℕ) :
    (side N r).card ≤ (uncovered N r).card ∧ (uncovered N r).card ≤ 2 * (side N r).card := by
  classical
  constructor
  · apply card_le_card
    intro n hn
    obtain ⟨⟨hr,hl⟩,hpar⟩ := mem_side.mp hn
    exact mem_uncovered.mpr ⟨hr,hpar,no_move_of_losing hl⟩
  · have incl : uncovered N r ⊆ side N r ∪ (side N r).image (·+2) := by
      intro n hn
      obtain ⟨hr,hpar,hnc⟩ := mem_uncovered.mp hn
      cases h : isP n
      · apply mem_union.mpr; right
        obtain ⟨a,p,he,hp,ha⟩ := winning_move h
        have h2 : p=2 := by by_contra hne; exact hnc ⟨a,p,he,hp,hne,ha⟩
        subst p
        exact mem_image.mpr ⟨a,mem_side.mpr ⟨⟨by omega,ha⟩,by omega⟩,he⟩
      · exact mem_union.mpr (Or.inl (mem_side.mpr ⟨⟨hr,h⟩,hpar⟩))
    calc
      _ ≤ _ := card_le_card incl
      _ ≤ _ := card_union_le _ _
      _ ≤ 2*(side N r).card := by have h := card_image_le (s:=side N r) (f:=fun n : ℕ => n+2); omega

theorem bit_sum (N : ℕ) : ∑ i ∈ range N, bit i = (positions N).card := by
  simp [bit,positions]

end OMA.PrimeNim

namespace OMA.PrimeNim
open OMA.S_mo_222250 Finset

def paritySlots (N r : ℕ) := (range N).filter fun n => n%2=r

theorem odd_slots (N : ℕ) : (paritySlots N 1).card = N/2 := by
  induction N with
  | zero => simp [paritySlots]
  | succ N ih =>
    unfold paritySlots at *
    rw [range_add_one,filter_insert]
    split_ifs with hh
    · rw [card_insert_of_notMem,ih]
      · omega
      · simp
    · omega

theorem slot_cover (N r : ℕ) :
    (paritySlots N r).card ≤ (uncovered N r).card + (side N (1-r)).card * (primesBelow N).card := by
  classical
  let reps := ((side N (1-r)) ×ˢ (primesBelow N)).image fun u : ℕ × ℕ => u.1 + u.2
  have incl : paritySlots N r ⊆ uncovered N r ∪ reps := by
    intro n hn
    obtain ⟨hnN,hr⟩ : n<N ∧ n%2=r := by simpa [paritySlots] using hn
    by_cases hh : oppositeMove n
    · obtain ⟨a,p,rfl,hp,hp2,ha⟩ := hh
      have hodd := hp.eq_two_or_odd.resolve_left hp2
      have hmem : a ∈ side N (1-r) := mem_side.mpr ⟨⟨by omega,ha⟩,by omega⟩
      exact mem_union.mpr <| Or.inr <| mem_image.mpr
        ⟨(a,p),mem_product.mpr ⟨hmem,mem_primes.mpr ⟨by omega,hp⟩⟩,rfl⟩
    · exact mem_union.mpr <| Or.inl <| mem_uncovered.mpr ⟨hnN,hr,hh⟩
  have hd : reps.card ≤ (side N (1-r)).card * (primesBelow N).card := by
    exact card_product .. ▸ card_image_le
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left hd _

theorem odd_count_bound (N : ℕ) :
    N / 2 ≤ 2*(side N 1).card + (side N 0).card * Nat.primeCounting' N := by
  have h := slot_cover N 1
  rw [odd_slots,show 1-1=0 by decide,primes_card] at h
  exact h.trans (Nat.add_le_add_right (side_coverage N 1).2 _)

theorem even_parity_obstruction (N : ℕ) :
    N ≤ 4*(positions N).card + 2*((side N 0).card * Nat.primeCounting' N) + 1 := by
  have h := odd_count_bound N
  have h' := positions_partition N
  omega

end OMA.PrimeNim

namespace OMA.PrimeNim
open OMA.S_mo_222250 Finset

/-- The four translates form a clique at the prime distances 2,3,5,7. -/
def occupied (n : ℕ) := bit n + bit (n+2) + bit (n+5) + bit (n+7)
def gap (n : ℕ) := 1 - occupied n
def gaps (N : ℕ) := (range N).filter fun n => gap n=1

theorem occupied_le (n : ℕ) : occupied n ≤ 1 := by
  have a := bit_prime n 2 (by decide)
  have b := bit_prime n 5 (by decide)
  have c := bit_prime n 7 (by decide)
  have d := bit_prime (n+2) 3 (by decide)
  have e := bit_prime (n+2) 5 (by decide)
  have f := bit_prime (n+5) 2 (by decide)
  simp only [Nat.add_assoc] at d e f
  norm_num at d e f
  unfold occupied
  omega

theorem gap_plus (n : ℕ) : gap n + occupied n = 1 := by
  unfold gap
  exact Nat.sub_add_cancel (occupied_le n)

theorem pos_card_le (N : ℕ) : (positions N).card ≤ N := by
  simpa [positions] using (card_filter_le (range N) (fun i => isP i=true))

theorem translate_lower (N d : ℕ) :
    (positions N).card ≤ (∑ i ∈ range N, bit (i+d)) + d := by
  have h : positions N ⊆ positions (d+N) := by
    intro n hn
    obtain ⟨hn,hp⟩ := mem_positions.mp hn
    exact mem_positions.mpr ⟨by omega,hp⟩
  have hh := card_le_card h
  rw [← bit_sum (d+N),sum_range_add,bit_sum d] at hh
  simp_rw [Nat.add_comm d] at hh
  have := pos_card_le d
  omega

theorem total_packing (N : ℕ) : 4 * (positions N).card + (gaps N).card ≤ N + 14 := by
  have hgap : ∑ i ∈ range N, gap i = (gaps N).card := by
    have convertGap (i : ℕ) : gap i = if gap i=1 then 1 else 0 := by
      have := gap_plus i
      split <;> omega
    calc
      _ = ∑ i ∈ range N, (if gap i=1 then 1 else 0) := sum_congr rfl (fun i _ => convertGap i)
      _ = _ := sum_boole _ _
  have he := Finset.sum_congr (s₁:=range N) rfl (fun i _ => gap_plus i)
  simp only [occupied, sum_add_distrib,card_range,sum_const,smul_eq_mul,mul_one,hgap,bit_sum] at he
  have h2 := translate_lower N 2
  have h5 := translate_lower N 5
  have h7 := translate_lower N 7
  omega

def early : Finset ℕ := {0,1,9,10,25,34,35}

private theorem small_table : ∀ n : Fin 36, n.val∈early ↔
    ∀ p : Fin 36, p.val≤n.val → p.val.Prime → n.val-p.val ∉ early := by decide +kernel

theorem early_exact (n : ℕ) (h : n<36) : isP n = true ↔ n∈early := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have cert := small_table ⟨n,h⟩
    rw [rules]
    constructor
    · intro hh
      apply cert.mpr
      intro p hp hpr he
      change p.val ≤ n at hp
      change n-p.val∈early at he
      have hp' := hpr.two_le
      have hl := (ih (n-p.val) (by omega) (by omega)).mpr he
      have := hh p.val hp hpr
      simp_all
    · intro hh p hp hpr
      have hp' := hpr.two_le
      have he := cert.mp hh ⟨p,by omega⟩ hp hpr
      cases hv : isP (n-p)
      · rfl
      · exact False.elim (he ((ih (n-p) (by omega) (by omega)).mp hv))

end OMA.PrimeNim

namespace OMA.PrimeNim
open OMA.S_mo_222250 Finset

/-- Positive and negative exponents in
`(1-X²+X⁴-X⁶+X⁸)(1-X⁵+X¹⁰-X¹⁵+X²⁰)`. -/
def positiveShifts : Finset ℕ := {0,4,7,8,10,11,14,17,18,20,21,24,28}
def negativeShifts : Finset ℕ := {2,5,6,9,12,13,15,16,19,22,23,26}

theorem gap_cast (n : ℕ) : (gap n : ℤ) =
    1 - bit n - bit (n+2) - bit (n+5) - bit (n+7) := by
  have hh : (gap n:ℤ) + occupied n = 1 := by exact_mod_cast gap_plus n
  unfold occupied at hh
  push_cast at hh
  linarith

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
theorem rectangle_identity (n : ℕ) :
    (∑ s ∈ positiveShifts, (gap (n+s):ℤ)) + bit n + bit (n+10) + bit (n+25) + bit (n+35) =
    1 + (∑ s ∈ negativeShifts, (gap (n+s):ℤ)) := by
  norm_num [positiveShifts,negativeShifts,Finset.sum_insert,gap_cast,Nat.add_assoc]
  <;> ring

theorem prime_forces_gap {p : ℕ} (hp : Nat.Prime p) : ∃ s ∈ positiveShifts, gap (p+s) = 1 := by
  have vanish (a : ℕ) (ha : a∈early) (h : a<36) : bit (p+a) = 0 := by
    rw [Nat.add_comm]
    simp [bit,prime_shift ((early_exact a h).mpr ha) hp]
  have h0 := vanish 0 (by decide) (by decide)
  have h10 := vanish 10 (by decide) (by decide)
  have h25 := vanish 25 (by decide) (by decide)
  have h35 := vanish 35 (by decide) (by decide)
  simp only [Nat.add_zero] at h0
  have he := rectangle_identity p
  rw [h0,h10,h25,h35] at he
  by_contra hn
  push Not at hn
  have hz : (∑ s ∈ positiveShifts, (gap (p+s):ℤ)) = 0 := by
    apply sum_eq_zero
    intro s hs
    have ha := hn s hs
    have hb := gap_plus (p+s)
    have : gap (p+s)=0 := by omega
    simp [this]
  rw [hz] at he
  have hb : 0 ≤ ∑ s ∈ negativeShifts, (gap (p+s):ℤ) := sum_nonneg (fun _ _ => by positivity)
  omega

theorem prime_gap_count (N : ℕ) : Nat.primeCounting' N ≤ 13*(gaps (N+28)).card := by
  let cover := ((gaps (N+28)) ×ˢ positiveShifts).image (fun u : ℕ × ℕ => u.1-u.2)
  have incl : primesBelow N ⊆ cover := by
    intro p hp
    obtain ⟨hlt,hpr⟩ := mem_primes.mp hp
    obtain ⟨s,hs,hg⟩ := prime_forces_gap hpr
    have hs28 : s≤28 := by
      have hx : ∀ s ∈ positiveShifts, s≤28 := by decide +kernel
      exact hx _ hs
    have hmem : p+s ∈ gaps (N+28) := by simp [gaps,hg,show p+s<N+28 by omega]
    exact mem_image.mpr ⟨(p+s,s),mem_product.mpr ⟨hmem,hs⟩,by simp⟩
  have h := card_le_card incl
  have bound : cover.card ≤ (gaps (N+28)).card * positiveShifts.card := card_product .. ▸ card_image_le
  have count : positiveShifts.card=13 := by decide
  rw [count] at bound
  rw [← primes_card, Nat.mul_comm 13]
  exact h.trans bound

theorem strict_packing (N : ℕ) :
    52*(positions (N+28)).card + Nat.primeCounting' N ≤ 13*(N+42) := by
  have h := total_packing (N+28)
  have g := prime_gap_count N
  omega

end OMA.PrimeNim

namespace OMA.PrimeNim
open OMA.S_mo_222250 Finset Filter Real
open scoped Topology

noncomputable def density (N : ℕ) : ℝ := ((positions (N+1)).card:ℝ) / ((N:ℝ)+1)
noncomputable def primeDensity (N : ℕ) : ℝ := (Nat.primeCounting' (N+1):ℝ) / ((N:ℝ)+1)
noncomputable def evenLoad (N : ℕ) : ℝ := (side (N+1) 0).card * primeDensity N

theorem primeDensity_nonneg (N : ℕ) : 0 ≤ primeDensity N := by unfold primeDensity; positivity

theorem primeDensity_zero : Tendsto primeDensity atTop (𝓝 0) := by
  let K : ℝ := Real.log 4+1
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ => K / Real.log (n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=K)).mul ht.inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall primeDensity_nonneg)
  have hbound := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (Chebyshev.eventually_primeCounting_le (ε:=1) zero_lt_one)
  filter_upwards [hbound,eventually_ge_atTop 2] with n h hn
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hc : (Nat.primeCounting n:ℝ) ≤ K*(n:ℝ)/Real.log (n:ℝ) := by simpa [K] using h
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change (Nat.primeCounting n:ℝ)/((n:ℝ)+1) ≤ K / Real.log n
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  calc
    _ ≤ K*(n:ℝ)/Real.log n := hc
    _ = K/Real.log n*(n:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hK hlog.le)

theorem density_window (N : ℕ) :
    (1 - 2*evenLoad N - 1/((N:ℝ)+1))/4 ≤ density N ∧
    density N ≤ (1 + 14*(1/((N:ℝ)+1)))/4 := by
  have hge := even_parity_obstruction (N+1)
  have hle := total_packing (N+1)
  have lower : (N:ℝ)+1 ≤ 4*((positions (N+1)).card:ℝ) +
      2*((side (N+1) 0).card * (Nat.primeCounting' (N+1):ℝ)) + 1 := by exact_mod_cast hge
  have upper : 4*((positions (N+1)).card:ℝ) ≤ (N:ℝ)+1+14 := by
    exact_mod_cast (show 4*(positions (N+1)).card ≤ N+1+14 by omega)
  have hpos : 0 < (N:ℝ)+1 := by positivity
  unfold density evenLoad primeDensity
  constructor <;> field_simp <;> linarith

theorem quarter_of_sparse_even (he : Tendsto evenLoad atTop (𝓝 0)) :
    Tendsto density atTop (𝓝 (1/4)) := by
  have hi := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hl := (((tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul he)).sub hi).div_const 4
  have hu := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (14:ℝ))).mul hi)).div_const 4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _ (fun N => (density_window N).1) (fun N => (density_window N).2)
  · simpa using hl
  · simpa using hu

theorem quarter_of_finite_even (hf : {n : ℕ | n%2=0 ∧ isP n=true}.Finite) :
    Tendsto density atTop (𝓝 (1/4)) := by
  apply quarter_of_sparse_even
  have hb (N : ℕ) : (side N 0).card ≤ hf.toFinset.card := by
    apply card_le_card
    intro n hn
    obtain ⟨⟨_,hp⟩,hm⟩ := mem_side.mp hn
    exact hf.mem_toFinset.mpr ⟨hm,hp⟩
  have hu := (tendsto_const_nhds (x := (hf.toFinset.card:ℝ))).mul primeDensity_zero
  have hul : Tendsto (fun n => (hf.toFinset.card:ℝ)*primeDensity n) atTop (𝓝 0) := by simpa using hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x:=(0:ℝ))) hul ?_ ?_
  · intro n; unfold evenLoad; exact mul_nonneg (by positivity) (primeDensity_nonneg _)
  · intro n
    have hh : ((side (n+1) 0).card:ℝ) ≤ (hf.toFinset.card:ℝ) := by exact_mod_cast hb (n+1)
    exact mul_le_mul_of_nonneg_right hh (primeDensity_nonneg _)

theorem even_load_of_zero_density (hz : Tendsto density atTop (𝓝 0)) {c : ℝ} (hc : c<1/2) :
    ∀ᶠ N in atTop, c < evenLoad N := by
  have ht := ((tendsto_const_nhds (x:=(4:ℝ))).mul hz).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  simp only [mul_zero,zero_add] at ht
  filter_upwards [(tendsto_order.mp ht).2 (1-2*c) (by linarith)] with N hN
  have hh := (density_window N).1
  linarith

theorem infinitely_many_even_of_zero_density (hz : Tendsto density atTop (𝓝 0)) :
    {n : ℕ | n%2=0 ∧ isP n=true}.Infinite := by
  intro hf
  have := tendsto_nhds_unique hz (quarter_of_finite_even hf)
  norm_num at this

end OMA.PrimeNim

open OMA.PrimeNim

theorem OMA.solution : OMA.R_mo_222250_R1.H1 := by
  intro N
  change (positions N).card ≤ (uncovered N 0).card + (uncovered N 1).card ∧
    (uncovered N 0).card + (uncovered N 1).card ≤ 2*(positions N).card
  have he := side_coverage N 0
  have ho := side_coverage N 1
  have h := positions_partition N
  omega
