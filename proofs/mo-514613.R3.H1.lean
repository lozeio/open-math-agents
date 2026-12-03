import OMAReductions.R_mo_514613_R3
import Mathlib

/-!
# Regular sections of a symmetric Toeplitz matrix in characteristic two

For a symbol whose even entries vanish except at distances two, the argument
below bounds gaps between invertible leading sections. It builds on the
qualitative normal-index argument recorded by @zhoubobby in project note 876403.
-/

namespace OMA.PrimeDiff
open Finset
abbrev F := ZMod 2
abbrev Vec := ℤ →₀ F

def Inside (n : ℕ) (v : Vec) : Prop :=
  ∀ j ∈ v.support, 0 ≤ j ∧ j < (n : ℤ)

def ev (a : ℤ → F) (v : Vec) (i : ℤ) : F :=
  ∑ j ∈ v.support, v j * a (i-j)

def Good (a : ℤ → F) (n : ℕ) : Prop :=
  ∀ v : Vec, Inside n v → (∀ i : ℤ, 0 ≤ i → i < n → ev a v i = 0) → v = 0

private def mirrorPerm (h : ℤ) : ℤ ≃ ℤ :=
  ⟨fun j => h-j, fun j => h-j, by intro j; dsimp; omega, by intro j; dsimp; omega⟩

private def shiftPerm (h : ℤ) : ℤ ≃ ℤ :=
  ⟨fun j => j+h, fun j => j-h, by intro j; dsimp; omega, by intro j; dsimp; omega⟩

def mirror (h : ℤ) (v : Vec) : Vec := v.equivMapDomain (mirrorPerm h)
def shift (h : ℤ) (v : Vec) : Vec := v.equivMapDomain (shiftPerm h)

@[simp] theorem mirror_apply (h : ℤ) (v : Vec) (j : ℤ) : mirror h v j = v (h-j) := rfl
@[simp] theorem shift_apply (h : ℤ) (v : Vec) (j : ℤ) : shift h v j = v (j-h) := rfl

theorem ev_shift (a : ℤ → F) (h i : ℤ) (v : Vec) :
    ev a (shift h v) i = ev a v (i-h) := by
  unfold ev
  change (∑ j ∈ v.support.map (shiftPerm h).toEmbedding, _) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  change v (j+h-h) * a (i-(j+h)) = v j * a (i-h-j)
  rw [show j+h-h=j by omega, show i-(j+h)=i-h-j by omega]

theorem ev_mirror {a : ℤ → F} (symm : ∀ i, a (-i) = a i) (h i : ℤ) (v : Vec) :
    ev a (mirror h v) i = ev a v (h-i) := by
  unfold ev
  change (∑ j ∈ v.support.map (mirrorPerm h).toEmbedding, _) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  change v (h-(h-j)) * a (i-(h-j)) = v j * a (h-i-j)
  rw [show h-(h-j)=j by omega, show i-(h-j)= -(h-i-j) by omega, symm]

theorem ev_add (a : ℤ → F) (v w : Vec) (i : ℤ) :
    ev a (v+w) i = ev a v i + ev a w i := by
  change (v+w).sum (fun j x => x * a (i-j)) =
    v.sum (fun j x => x * a (i-j)) + w.sum (fun j x => x * a (i-j))
  exact Finsupp.sum_add_index' (fun j => zero_mul _) (fun j x y => add_mul x y _)

theorem inside_of_vanish {n : ℕ} {v : Vec}
    (h : ∀ j : ℤ, (j < 0 ∨ (n : ℤ) ≤ j) → v j = 0) : Inside n v := by
  intro j hj
  have hv := Finsupp.mem_support_iff.mp hj
  constructor <;> by_contra! hh
  · exact hv (h j (Or.inl hh))
  · exact hv (h j (Or.inr hh))

theorem vanish_of_inside {n : ℕ} {v : Vec} (h : Inside n v) {j : ℤ}
    (hj : j < 0 ∨ (n : ℤ) ≤ j) : v j = 0 := by
  by_contra hv
  have := h j (Finsupp.mem_support_iff.mpr hv)
  omega

theorem inside_mirror {n : ℕ} {v : Vec} (h : Inside n v) :
    Inside n (mirror ((n:ℤ)-1) v) := by
  apply inside_of_vanish
  intro j hj
  exact vanish_of_inside h (j := (n:ℤ)-1-j) (by omega)

theorem reciprocity {a : ℤ → F} (symm : ∀ i, a (-i) = a i) (u v : Vec) :
    ∑ i ∈ u.support, u i * ev a v i = ∑ j ∈ v.support, v j * ev a u j := by
  simp only [ev, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [show j-i = -(i-j) by omega, symm]
  ring

private theorem f_add_self (x : F) : x+x=0 := by fin_cases x <;> decide

private theorem f_unit {x : F} (h : x ≠ 0) : x = 1 :=
  (by decide : ∀ y : ZMod 2, y ≠ 0 → y = 1) x h

/-- Cancellation of the two orientations of every off-diagonal pair. -/
theorem double_diagonal (s : Finset ℤ) (f : ℤ → ℤ → F) (hf : ∀ i j, f i j = f j i) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = ∑ i ∈ s, f i i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    simp only [Finset.sum_insert hu, Finset.sum_add_distrib, ih]
    have he : ∑ j ∈ s, f j u = ∑ j ∈ s, f u j := Finset.sum_congr rfl (fun j _ => hf j u)
    rw [he]
    have hz := f_add_self (∑ j ∈ s, f u j)
    linear_combination hz

/-- Attaching one row to an invertible section gives a unique normalized
null vector whenever the extended section is singular. -/
theorem null_mirror {a : ℤ → F} (symm : ∀ i, a (-i) = a i)
    {k : ℕ} (g : Good a k) {v : Vec} (hv : Inside (k+1) v) (nz : v ≠ 0)
    (ker : ∀ i : ℤ, 0 ≤ i → i < (k+1:ℕ) → ev a v i = 0) :
    v k = 1 ∧ mirror k v = v := by
  have kill (w : Vec) (hw : Inside (k+1) w) (last : w k = 0)
      (hker : ∀ i : ℤ, 0 ≤ i → i < (k:ℤ) → ev a w i=0) : w=0 := by
    apply g w _ hker
    apply inside_of_vanish
    intro j hj
    by_cases he : j=(k:ℤ)
    · simpa [he] using last
    · exact vanish_of_inside hw (by push_cast; omega)
  have top (w : Vec) (hw : Inside (k+1) w) (hne : w ≠ 0)
      (hker : ∀ i : ℤ, 0 ≤ i → i < (k:ℤ) → ev a w i=0) : w k=1 :=
    f_unit (fun h => hne (kill w hw h hker))
  have vk := top v hv nz (fun i h hi => ker i h (by push_cast; omega))
  have mir : Inside (k+1) (mirror k v) := by
    simpa using inside_mirror hv
  have mk (i : ℤ) (hi : 0 ≤ i) (hi' : i < (k:ℤ)) : ev a (mirror k v) i=0 := by
    rw [ev_mirror symm]
    apply ker <;> push_cast <;> omega
  have mn : mirror k v ≠ 0 := by
    intro hz
    have eq := DFunLike.congr_fun hz (0:ℤ)
    simp [vk] at eq
  have mr := top _ mir mn mk
  have killSum : mirror k v + v = 0 := by
    apply kill
    · apply inside_of_vanish
      intro j hj
      simp [vanish_of_inside mir hj,vanish_of_inside hv hj]
    · simp [mr,vk]; decide
    · intro i hi hi'
      rw [ev_add,mk i hi hi',ker i hi (by push_cast; omega),zero_add]
  refine ⟨vk,?_⟩
  ext i
  have hh := DFunLike.congr_fun killSum i
  change mirror k v i + v i = 0 at hh
  exact add_right_cancel (hh.trans (f_add_self (v i)).symm)

end OMA.PrimeDiff

namespace OMA.PrimeDiff
open Finset

/-- The even part of the symbol detects the top coefficient of a binary filter.
The proof is the Frobenius identity for a finite convolution. -/
theorem endpoint_detect {a : ℤ → F} (two : a 2 = 1)
    (tail : ∀ z : ℤ, 1 < z → a (2*z)=0) {k : ℕ} {v : Vec}
    (hv : Inside (k+1) v) (vk : v k = 1) :
    ∃ d : ℕ, 0 < d ∧ d ≤ k+2 ∧ ev a v ((k:ℤ)+d) ≠ 0 := by
  let p : ℤ := 2*((k:ℤ)+1)
  let f (i j : ℤ) : F := v i * (v j * a (p-i-j))
  have symf (i j : ℤ) : f i j = f j i := by
    dsimp [f]
    rw [show p-i-j=p-j-i by omega]
    ring
  have diag : ∑ i ∈ v.support, f i i = 1 := by
    rw [Finset.sum_eq_single (k:ℤ)]
    · simp [f,p,vk,show 2*((k:ℤ)+1)-k-k=2 by omega,two]
    · intro i hi hne
      have pos := hv i hi
      push_cast at pos
      have h : 1 < (k:ℤ)+1-i := by omega
      simp [f,p,show 2*((k:ℤ)+1)-i-i=2*((k:ℤ)+1-i) by omega,tail _ h]
    · intro hk
      have hz : v (k:ℤ)=0 := Finsupp.notMem_support_iff.mp hk
      simp [hz] at vk
  have one : ∑ i ∈ v.support, v i * ev a v (p-i) = 1 := by
    simpa only [ev,Finset.mul_sum,f] using (double_diagonal v.support f symf).trans diag
  by_contra hn
  have hz : ∑ i ∈ v.support, v i * ev a v (p-i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have pos := hv i hi
    push_cast at pos
    let d := ((k:ℤ)+2-i).toNat
    have hd : (d:ℤ)=(k:ℤ)+2-i := Int.toNat_of_nonneg (by omega)
    have zero : ev a v ((k:ℤ)+d)=0 := by
      by_contra hh
      exact hn ⟨d,by omega,by omega,hh⟩
    rw [show p-i=(k:ℤ)+d by dsimp [p]; omega,zero,mul_zero]
  exact zero_ne_one (hz.symm.trans one)

/-- A vector annihilated on the extended square must vanish on its final
`d` positions. Testing against a translate of the short kernel vector isolates
the largest nonzero coordinate. -/
theorem tail_zero {a : ℤ → F} (symm : ∀ i, a (-i)=a i) {k d : ℕ}
    {q v : Vec} (hq : Inside (k+1) q) (hv : Inside (k+2*d) v)
    (localZero : ∀ i : ℤ, -(d:ℤ) < i → i < (k:ℤ)+d → ev a q i=0)
    (endNonzero : ev a q ((k:ℤ)+d) ≠ 0)
    (ker : ∀ i : ℤ, 0 ≤ i → i < (k+2*d:ℕ) → ev a v i=0) :
    ∀ j : ℤ, (k:ℤ)+d ≤ j → v j=0 := by
  intro j hj
  by_contra hjnz
  have js := Finsupp.mem_support_iff.mpr hjnz
  let M := v.support.max' ⟨j,js⟩
  have ms : M ∈ v.support := Finset.max'_mem _ _
  have maxj : j ≤ M := Finset.le_max' _ _ js
  have mb := hv M ms
  push_cast at mb
  let h := M-((k:ℤ)+d)
  have h0 : 0 ≤ h := by dsimp [h]; omega
  have hd : h < (d:ℤ) := by dsimp [h]; omega
  let w := shift h q
  have first : ∑ i ∈ w.support, w i * ev a v i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hw : w i ≠ 0 := Finsupp.mem_support_iff.mp hi
    change q (i-h) ≠ 0 at hw
    have hs := hq (i-h) (Finsupp.mem_support_iff.mpr hw)
    push_cast at hs
    rw [ker i (by omega) (by push_cast; omega),mul_zero]
  have hvM : v M ≠ 0 := Finsupp.mem_support_iff.mp ms
  have las : (∑ i ∈ v.support, v i * ev a w i) = v M * ev a q ((k:ℤ)+d) := by
    rw [Finset.sum_eq_single M]
    · rw [show ev a w M=ev a q (M-h) from ev_shift a h M q,
        show M-h=(k:ℤ)+d by dsimp [h]; omega]
    · intro i hi hne
      have ile := Finset.le_max' _ _ hi
      change i ≤ M at ile
      have hp := hv i hi
      push_cast at hp
      rw [show ev a w i=ev a q (i-h) from ev_shift a h i q,
        localZero _ (by omega) (by dsimp [h]; omega),mul_zero]
    · exact fun hh => False.elim (hh ms)
  exact (mul_ne_zero hvM endNonzero) (las.symm.trans ((reciprocity symm w v).symm.trans first))

/-- A bound on the first nonzero residual gives a bound on the next
invertible section. Reflected null vectors force the two outer strips to vanish. -/
theorem next_from_detector {a : ℤ → F} (symm : ∀ i, a (-i)=a i) {k B : ℕ}
    (g : Good a k) (bp : 0 < B)
    (detect : ∀ q : Vec, Inside (k+1) q → q k=1 → mirror k q=q →
      (∀ i : ℤ, 0 ≤ i → i < (k+1:ℕ) → ev a q i=0) →
      ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ ev a q ((k:ℤ)+d) ≠ 0) :
    ∃ n : ℕ, k < n ∧ n ≤ k+2*B ∧ Good a n := by
  classical
  by_cases easy : Good a (k+1)
  · exact ⟨k+1,by omega,by omega,easy⟩
  unfold Good at easy
  push Not at easy
  obtain ⟨q,hq,ker,nz⟩ := easy
  obtain ⟨qk,reflq⟩ := null_mirror symm g hq nz ker
  have ex := detect q hq qk reflq ker
  let P (d : ℕ) := 0 < d ∧ d ≤ B ∧ ev a q ((k:ℤ)+d) ≠ 0
  have hex : ∃ i, P i := ex
  let d := Nat.find hex
  obtain ⟨dp,db,det⟩ := Nat.find_spec hex
  change 0 < d at dp
  change d ≤ B at db
  change ev a q ((k:ℤ)+d) ≠ 0 at det
  have right (i : ℤ) (hi : 0 ≤ i) (hi' : i < (k:ℤ)+d) : ev a q i=0 := by
    by_cases le : i ≤ (k:ℤ)
    · exact ker i hi (by push_cast; omega)
    let s := (i-k).toNat
    have hs : (s:ℤ)=i-k := Int.toNat_of_nonneg (by omega)
    by_contra bad
    have hP : P s := ⟨by omega,by omega,by simpa only [show (k:ℤ)+s=i by omega] using bad⟩
    have := Nat.find_min' hex hP
    change d ≤ s at this
    omega
  have window (i : ℤ) (hi : -(d:ℤ) < i) (hi' : i < (k:ℤ)+d) : ev a q i=0 := by
    by_cases hz : 0 ≤ i
    · exact right i hz hi'
    rw [← reflq,ev_mirror symm]
    exact right _ (by omega) (by omega)
  refine ⟨k+2*d,by omega,by omega,?_⟩
  intro v hv hker
  have cut := tail_zero symm hq hv window det hker
  let m : ℤ := (k:ℤ)+2*d-1
  have mir : Inside (k+2*d) (mirror m v) := by
    simpa [m] using inside_mirror hv
  have mker (i : ℤ) (hi : 0 ≤ i) (hi' : i < (k+2*d:ℕ)) : ev a (mirror m v) i=0 := by
    rw [ev_mirror symm]
    apply hker <;> dsimp [m] <;> push_cast at * <;> omega
  have cut' := tail_zero symm hq mir window det mker
  have lo (i : ℤ) (hi : i < (d:ℤ)) : v i = 0 := by
    have hw := cut' (m-i) (by dsimp [m]; omega)
    simpa using hw
  let u := shift (-(d:ℤ)) v
  have hu : Inside k u := by
    apply inside_of_vanish
    intro j hj
    change v (j- -(d:ℤ))=0
    rcases hj with hj|hj
    · exact lo _ (by omega)
    · exact cut _ (by omega)
  have ku (i : ℤ) (hi : 0 ≤ i) (hix : i < (k:ℤ)) : ev a u i=0 := by
    rw [show ev a u i=ev a v (i- -(d:ℤ)) from ev_shift ..]
    apply hker <;> push_cast <;> omega
  have zu := g u hu ku
  ext i
  have hh := DFunLike.congr_fun zu (i-d)
  change v (i-(d:ℤ)- -(d:ℤ))=0 at hh
  simpa using hh

/-- The next regular leading section is at most three times the current
order plus four. No hypothesis is needed on the odd-distance entries. -/
theorem next_regular {a : ℤ → F} (symm : ∀ i, a (-i)=a i) (two : a 2=1)
    (tail : ∀ z : ℤ, 1 < z → a (2*z)=0) {k : ℕ} (g : Good a k) :
    ∃ n : ℕ, k < n ∧ n ≤ 3*k+4 ∧ Good a n := by
  obtain ⟨n,hn,hb,gn⟩ := next_from_detector (B := k+2) symm g (by omega)
    (fun q hq qk _ _ => endpoint_detect two tail hq qk)
  exact ⟨n,hn,by omega,gn⟩

theorem regular_in_window {a : ℤ → F} (symm : ∀ i, a (-i)=a i) (two : a 2=1)
    (tail : ∀ z : ℤ, 1 < z → a (2*z)=0) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n ≤ 3*N+1 ∧ Good a n := by
  induction N with
  | zero =>
    refine ⟨0,le_rfl,by decide,?_⟩
    intro v hv _
    ext i
    exact vanish_of_inside hv (by push_cast; omega)
  | succ N ih =>
    obtain ⟨k,hk,hK,g⟩ := ih
    by_cases h : N+1 ≤ k
    · exact ⟨k,h,by omega,g⟩
    have hk' : k=N := by omega
    obtain ⟨n,hn,hn',gn⟩ := next_regular symm two tail g
    exact ⟨n,by omega,by omega,gn⟩

end OMA.PrimeDiff

namespace OMA.PrimeDiff
open Finset

/-- The only nonzero even lags are the two immediate off-diagonals at
distances two. -/
def EvenPart (a : ℤ → F) : Prop :=
  ∀ z : ℤ, a (2*z) = if z=1 ∨ z=(-1) then 1 else 0

theorem binary_square_test {a : ℤ → F} (even : EvenPart a) (q : Vec) (u : ℤ) :
    (∑ i ∈ q.support, q i * ev a q (2*u-i)) = q (u-1) + q (u+1) := by
  let f (i j : ℤ) := q i * (q j * a (2*u-i-j))
  have sf (i j : ℤ) : f i j=f j i := by
    dsimp [f]
    rw [show 2*u-i-j=2*u-j-i by omega]
    ring
  have diag (i : ℤ) : f i i =
      (if i=u-1 then q i else 0) + (if i=u+1 then q i else 0) := by
    dsimp [f]
    rw [show 2*u-i-i=2*(u-i) by ring,even]
    have sq : q i * q i = q i := (by decide : ∀ x : F, x*x=x) (q i)
    by_cases h₁ : i=u-1
    · have h₂ : i ≠ u+1 := by omega
      simp only [if_pos h₁,if_neg h₂,if_pos (Or.inl (show u-i=1 by omega)),
        mul_one,sq,add_zero]
    by_cases h₂ : i=u+1
    · simp only [if_neg h₁,if_pos h₂,if_pos (Or.inr (show u-i=(-1) by omega)),
        mul_one,sq,zero_add]
    simp [h₁,h₂,show u-i ≠ 1 by omega,show u-i ≠ -1 by omega]
  have sel (j : ℤ) : (∑ i ∈ q.support, if i=j then q i else 0) = q j := by
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h).symm
  calc
    _ = ∑ i ∈ q.support, ∑ j ∈ q.support, f i j := by simp only [f,ev,Finset.mul_sum]
    _ = ∑ i ∈ q.support, f i i := double_diagonal _ f sf
    _ = _ := by simp only [diag,Finset.sum_add_distrib,sel]

/-- One of the next `k` rows detects the normalized null filter. If they
all vanished, the square test would force its coefficients to alternate
between one and zero. Applying the original filter at row zero then gives one. -/
theorem sharp_detect {a : ℤ → F} (symm : ∀ z, a (-z)=a z) (even : EvenPart a)
    {k : ℕ} (hk : 2 ≤ k) {q : Vec} (hq : Inside (k+1) q)
    (qk : q k=1) (mir : mirror k q=q)
    (ker : ∀ i : ℤ, 0 ≤ i → i < (k+1:ℕ) → ev a q i=0) :
    ∃ d : ℕ, 0 < d ∧ d ≤ k ∧ ev a q ((k:ℤ)+d) ≠ 0 := by
  classical
  by_contra no
  have zr (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ 2*(k:ℤ)) : ev a q i=0 := by
    by_cases h : i ≤ (k:ℤ)
    · exact ker i lo (by push_cast; omega)
    by_contra nn
    let d := (i-k).toNat
    have hd : (d:ℤ)=i-k := Int.toNat_of_nonneg (by omega)
    exact no ⟨d,by omega,by omega,by simpa only [show (k:ℤ)+d=i by omega] using nn⟩
  have win (i : ℤ) (lo : -(k:ℤ) ≤ i) (hi : i ≤ 2*(k:ℤ)) : ev a q i=0 := by
    by_cases h : 0 ≤ i
    · exact zr i h hi
    rw [← mir,ev_mirror symm]
    apply zr <;> omega
  have period (u : ℤ) (h0 : 0 ≤ u) (h1 : u ≤ k) : q (u+1) = q (u-1) := by
    have hz : (∑ i ∈ q.support, q i * ev a q (2*u-i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hp := hq i hi
      push_cast at hp
      simp [win _ (by omega : -(k:ℤ) ≤ 2*u-i) (by omega : 2*u-i ≤ 2*(k:ℤ))]
    rw [binary_square_test even] at hz
    have self : q (u-1) + q (u-1) = 0 := (by decide : ∀ x : F, x+x=0) _
    exact add_left_cancel (hz.trans self.symm)
  have q0 : q 0=1 := by
    have hm := DFunLike.congr_fun mir (0:ℤ)
    simpa [qk] using hm.symm
  have q1 : q 1=0 := by
    have pp := period 0 (by omega) (by omega)
    simpa using pp.trans (vanish_of_inside hq (j := (0:ℤ)-1) (by omega))
  have coeffs (j : ℕ) : j ≤ k → q j = if j%2=0 then 1 else 0 := by
    induction j using Nat.twoStepInduction with
    | zero => simp [q0]
    | one => simp [q1]
    | more j h _ =>
      intro hj
      have pp := period ((j:ℤ)+1) (by omega) (by omega)
      rw [show (j:ℤ)+1+1=(j+2:ℕ) by push_cast; ring,
        show (j:ℤ)+1-1=j by omega] at pp
      simpa only [show (j+2)%2=j%2 by omega] using pp.trans (h (by omega))
  have q2 : q 2=1 := by simpa using coeffs 2 hk
  have a2 : a (-2)=1 := by simpa using even (-1)
  have z : ev a q 0=1 := by
    unfold ev
    rw [Finset.sum_eq_single (2:ℤ)]
    · simp [q2,a2]
    · intro i hi hi2
      have hv := hq i hi
      push_cast at hv
      have ni := Int.toNat_of_nonneg hv.1
      have hc := coeffs i.toNat (by omega)
      rw [ni] at hc
      have nz := Finsupp.mem_support_iff.mp hi
      by_cases he : i.toNat%2=0
      · let j : ℤ := -((i.toNat/2:ℕ):ℤ)
        have je : 0-i=2*j := by dsimp [j]; omega
        have jne : j ≠ 1 ∧ j ≠ -1 := by dsimp [j]; omega
        rw [je,even j,if_neg (by simp [jne.1,jne.2]),mul_zero]
      · simp [he] at hc
        exact (nz hc).elim
    · intro hh
      have := Finsupp.notMem_support_iff.mp hh
      simp [q2] at this
  exact zero_ne_one ((ker 0 (by omega) (by push_cast; omega)).symm.trans z)

theorem next_regular_sharp {a : ℤ → F} (symm : ∀ z, a (-z)=a z) (even : EvenPart a)
    {k : ℕ} (hk : 2 ≤ k) (g : Good a k) :
    ∃ n : ℕ, k < n ∧ n ≤ 3*k ∧ Good a n := by
  obtain ⟨n,hn,hb,gn⟩ := next_from_detector (B := k) symm g (by omega)
    (fun q hq qk mr kr => sharp_detect symm even hk hq qk mr kr)
  exact ⟨n,hn,by omega,gn⟩

/-- Each order strictly inside the residual gap has an explicit null vector. -/
theorem bad_inside_gap {a : ℤ → F} {k d m : ℕ} (hm : 0 < m) (hd : m < 2*d)
    {q : Vec} (hq : Inside (k+1) q) (qk : q k=1)
    (window : ∀ i : ℤ, -(d:ℤ) < i → i < (k:ℤ)+d → ev a q i=0) :
    ¬ Good a (k+m) := by
  intro g
  let s := m-d
  have hs : s < d := by dsimp [s]; omega
  have hsm : s < m := by dsimp [s]; omega
  have hw : Inside (k+m) (shift s q) := by
    apply inside_of_vanish
    intro i hi
    exact vanish_of_inside hq (j := i-s) (by push_cast at *; omega)
  have hk (i : ℤ) (hi : 0 ≤ i) (him : i < (k+m:ℕ)) : ev a (shift s q) i=0 := by
    rw [ev_shift]
    apply window <;> dsimp [s] at * <;> omega
  have zz := DFunLike.congr_fun (g _ hw hk) ((k:ℤ)+s)
  simp [qk] at zz

end OMA.PrimeDiff

namespace OMA.PrimeDiff
open Finset

theorem coarse_window_sharp {a : ℤ → F} (symm : ∀ z, a (-z)=a z) (even : EvenPart a)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ n ≤ max 7 (3*(N-1)) ∧ Good a n := by
  induction N, hN using Nat.le_induction with
  | base =>
    have two : a 2=1 := by simpa using even 1
    have tail (z : ℤ) (hz : 1 < z) : a (2*z)=0 := by rw [even]; simp [show z ≠ 1 by omega,show z ≠ -1 by omega]
    obtain ⟨n,hn,hb,g⟩ := regular_in_window symm two tail 2
    exact ⟨n,hn,by omega,g⟩
  | succ N hN ih =>
    obtain ⟨k,kl,ku,g⟩ := ih
    by_cases h : N+1 ≤ k
    · exact ⟨k,h,by omega,g⟩
    obtain ⟨n,hn,hu,gn⟩ := next_regular_sharp symm even (by omega : 2 ≤ k) g
    exact ⟨n,by omega,by omega,gn⟩

private def delta (c j : ℤ) : F := if j=c then 1 else 0

private theorem delta_ev (c i : ℤ) (v : Vec) : ev (delta c) v i = v (i-c) := by
  unfold ev delta
  calc
    _ = ∑ j ∈ v.support, if j=i-c then v j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : j=i-c
      · simp [e]
      · simp [e,show i-j ≠ c by omega]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem ev_plus (a b : ℤ → F) (v : Vec) (i : ℤ) :
    ev (a+b) v i = ev a v i + ev b v i := by simp only [ev,Pi.add_apply,mul_add,Finset.sum_add_distrib]

/-- A six-diagonal symbol that realizes the factor three at every even
scale `k ≥ 4`. -/
def extremalSymbol (k : ℕ) : ℤ → F :=
  delta 2 + delta (-2) + delta ((k:ℤ)-1) + delta (1-(k:ℤ)) +
    delta ((k:ℤ)+3) + delta (-((k:ℤ)+3))

private noncomputable def box (k : ℕ) : Vec where
  support := Finset.Icc 0 (k:ℤ)
  toFun i := if 0 ≤ i ∧ i ≤ (k:ℤ) then 1 else 0
  mem_support_toFun := by
    intro i
    by_cases h : 0 ≤ i ∧ i ≤ (k:ℤ) <;> simp [h]

private theorem box_apply (k : ℕ) (i : ℤ) :
    box k i = if 0 ≤ i ∧ i ≤ (k:ℤ) then 1 else 0 := rfl

private theorem extremal_symm (k : ℕ) (z : ℤ) : extremalSymbol k (-z)=extremalSymbol k z := by
  simp only [extremalSymbol,Pi.add_apply,delta]
  have move (m : ℤ) : (-z=m) ↔ z=(-m) := by omega
  simp only [move,neg_neg,show -((k:ℤ)-1)=1-(k:ℤ) by omega,
    show -(1-(k:ℤ))=(k:ℤ)-1 by omega]
  ac_rfl

private theorem extremal_even {k : ℕ} (parity : Even k) : EvenPart (extremalSymbol k) := by
  obtain ⟨l, rfl⟩ := parity
  intro z
  simp only [extremalSymbol,Pi.add_apply,delta,Nat.cast_add]
  have h₁ : 2*z ≠ (l:ℤ)+l-1 := by omega
  have h₂ : 2*z ≠ 1-((l:ℤ)+l) := by omega
  have h₃ : 2*z ≠ (l:ℤ)+l+3 := by omega
  have h₄ : 2*z ≠ -((l:ℤ)+l+3) := by omega
  simp only [h₁,h₂,h₃,h₄,if_false,add_zero]
  split_ifs <;> first | omega | decide

private theorem box_window {k : ℕ} (hk : 4 ≤ k) (i : ℤ)
    (lo : -(k:ℤ) < i) (hi : i < 2*(k:ℤ)) : ev (extremalSymbol k) (box k) i=0 := by
  simp only [extremalSymbol,ev_plus,delta_ev,box_apply]
  split_ifs <;> first | omega | decide

/-- Both ends of this gap are nonsingular, and every strictly intermediate
section is singular. The upper factor three is universal and optimal for the
class with the same even entries as the prime-difference symbol. -/
theorem extreme_gap (k : ℕ) (hk : 4 ≤ k) (parity : Even k) :
    Good (extremalSymbol k) k ∧ Good (extremalSymbol k) (3*k) ∧
      ∀ n : ℕ, k < n → n < 3*k → ¬ Good (extremalSymbol k) n := by
  have bad (n : ℕ) (lo : k < n) (hi : n < 3*k) : ¬ Good (extremalSymbol k) n := by
    let m := n-k
    have eq : n=k+m := by dsimp [m]; omega
    rw [eq]
    apply bad_inside_gap (k := k) (d := k) (m := m) (q := box k) (by omega) (by omega)
    · intro j hj
      change j ∈ Finset.Icc 0 (k:ℤ) at hj
      have := Finset.mem_Icc.mp hj
      push_cast
      omega
    · simp [box_apply]
    · intro i h₁ h₂
      exact box_window hk i h₁ (by omega)
  obtain ⟨j,lb,ub,gj⟩ := coarse_window_sharp (extremal_symm k) (extremal_even parity) k (by omega)
  have geq : j=k := by
    by_contra h
    exact bad j (by omega) (by omega) gj
  subst j
  obtain ⟨l,lb,ub,gl⟩ := next_regular_sharp (extremal_symm k) (extremal_even parity) (by omega : 2 ≤ k) gj
  have leq : l=3*k := by
    by_contra h
    exact bad l lb (by omega) gl
  exact ⟨gj,leq ▸ gl,bad⟩

end OMA.PrimeDiff

namespace OMA.PrimeDiff
open Finset Matrix

def toeplitz (a : ℤ → F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => a ((i.val:ℤ)-j.val)

private def indexEmb (n : ℕ) : Fin n ↪ ℤ :=
  ⟨fun i => (i.val:ℤ), fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)⟩

private noncomputable def embed {n : ℕ} (x : Fin n → F) : Vec :=
  (Finsupp.equivFunOnFinite.symm x).embDomain (indexEmb n)

private theorem embed_index {n : ℕ} (x : Fin n → F) (j : Fin n) :
    embed x (j.val:ℤ) = x j := Finsupp.embDomain_apply_self (indexEmb n) _ j

private theorem embed_inside {n : ℕ} (x : Fin n → F) : Inside n (embed x) := by
  intro i hi
  rw [embed,Finsupp.support_embDomain] at hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  change 0 ≤ (j.val:ℤ) ∧ (j.val:ℤ)<n
  exact ⟨by exact_mod_cast Nat.zero_le _,by exact_mod_cast j.isLt⟩

private theorem evaluate_embed {n : ℕ} (a : ℤ → F) (x : Fin n → F) (j : Fin n) :
    ev a (embed x) j.val = ((toeplitz a n) *ᵥ x) j := by
  change ((Finsupp.equivFunOnFinite.symm x).embDomain (indexEmb n)).sum
    (fun z c => c*a ((j.val:ℤ)-z)) = _
  rw [Finsupp.sum_embDomain,Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  change (∑ l : Fin n, x l * a ((j.val:ℤ)-l.val)) = ∑ l : Fin n, a ((j.val:ℤ)-l.val) * x l
  simp only [mul_comm]

/-- The finite section kernel is exactly the finite convolution kernel. -/
theorem good_iff_det {a : ℤ → F} {n : ℕ} :
    Good a n ↔ (toeplitz a n).det ≠ 0 := by
  classical
  constructor
  · intro good h
    obtain ⟨x,nz,hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have kernel (i : ℤ) (hi : 0 ≤ i) (hi' : i < (n:ℤ)) : ev a (embed x) i=0 := by
      let j : Fin n := ⟨i.toNat,by omega⟩
      have ej : (j.val:ℤ)=i := Int.toNat_of_nonneg hi
      rw [← ej,evaluate_embed,hx]
      rfl
    have zero := good _ (embed_inside x) kernel
    apply nz
    ext j
    exact (embed_index x j).symm.trans (DFunLike.congr_fun zero (j.val:ℤ))
  · intro h v hv ker
    let x (j : Fin n) := v (j.val:ℤ)
    have eq : embed x=v := by
      ext j
      by_cases hj : 0 ≤ j ∧ j < (n:ℤ)
      · let z : Fin n := ⟨j.toNat,by omega⟩
        have ez : (z.val:ℤ)=j := Int.toNat_of_nonneg hj.1
        rw [← ez,embed_index]
      · have ho : j < 0 ∨ (n:ℤ) ≤ j := by omega
        rw [vanish_of_inside (embed_inside x) ho,vanish_of_inside hv ho]
    have zero : x=0 := by
      by_contra nz
      apply h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,nz,?_⟩)
      ext i
      rw [← evaluate_embed,eq]
      exact ker _ (by omega) (by exact_mod_cast i.isLt)
    rw [← eq,zero]
    apply Finsupp.embDomain_eq_zero.mpr
    ext j
    rfl

def primeSymbol (i : ℤ) : F := if i.natAbs.Prime then 1 else 0

def integerA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if ((i.val:ℤ)-j.val).natAbs.Prime then 1 else 0

private theorem prime_even_tail (z : ℤ) (hz : 1 < z) : primeSymbol (2*z)=0 := by
  have h : ¬ (2*z).natAbs.Prime := by
    rw [Int.natAbs_mul]
    have h2 : (2:ℤ).natAbs=2 := by decide
    rw [h2]
    intro hp
    have eq := (Nat.prime_mul_iff.mp hp)
    have hz' : 1 < z.natAbs := by omega
    rcases eq with h|h <;> omega
  simp [primeSymbol,h]

theorem prime_even_part : EvenPart primeSymbol := by
  intro z
  by_cases h₁ : z=1
  · subst z; decide
  by_cases h₂ : z=(-1)
  · subst z; decide
  rw [if_neg (by simp [h₁,h₂])]
  by_cases pos : 1 < z
  · exact prime_even_tail z pos
  by_cases ze : z=0
  · subst z; decide
  have hz := prime_even_tail (-z) (by omega)
  rwa [show 2*(-z) = -(2*z) by ring,show primeSymbol (-(2*z))=primeSymbol (2*z) by simp [primeSymbol]] at hz

theorem prime_regular_between (N : ℕ) (hn : 4 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ n ≤ 3*(N-1) ∧ (toeplitz primeSymbol n).det ≠ 0 := by
  obtain ⟨n,lo,hi,g⟩ := coarse_window_sharp (a := primeSymbol)
    (fun z => by simp [primeSymbol]) prime_even_part N (by omega)
  exact ⟨n,lo,by omega,good_iff_det.mp g⟩

theorem sharpness_for_binary_determinants (k : ℕ) (hk : 4 ≤ k) (parity : Even k) :
    (toeplitz (extremalSymbol k) k).det ≠ 0 ∧
    (toeplitz (extremalSymbol k) (3*k)).det ≠ 0 ∧
    ∀ n : ℕ, k < n → n < 3*k → (toeplitz (extremalSymbol k) n).det=0 := by
  obtain ⟨g₁,g₂,bad⟩ := extreme_gap k hk parity
  refine ⟨good_iff_det.mp g₁,good_iff_det.mp g₂,?_⟩
  intro n h h'
  by_contra regular
  exact bad n h h' (good_iff_det.mpr regular)

/-- Every multiplicative interval [N,3N+1] contains a prime-difference
matrix with odd determinant. Its rational determinant is therefore nonzero. -/
theorem prime_matrix_in_window (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ n ≤ 3*N+1 ∧ Odd (integerA n).det ∧
      (OMA.S_mo_514613.A n).det ≠ 0 := by
  obtain ⟨n,hn,hn',g⟩ := regular_in_window (a := primeSymbol)
    (fun i => by simp [primeSymbol]) (by decide) prime_even_tail N
  have odddet := good_iff_det.mp g
  have eF : (Int.castRingHom F).mapMatrix (integerA n) = toeplitz primeSymbol n := by
    ext i j
    simp [integerA,toeplitz,primeSymbol,apply_ite]
  have eQ : (Int.castRingHom ℚ).mapMatrix (integerA n) = OMA.S_mo_514613.A n := by
    ext i j
    simp [integerA,OMA.S_mo_514613.A,apply_ite]
  have hf : ((integerA n).det : F) ≠ 0 := by
    change (Int.castRingHom F) (integerA n).det ≠ 0
    rw [RingHom.map_det,eF]
    exact odddet
  have hi : (integerA n).det ≠ 0 := by
    intro h
    exact hf (by rw [h,Int.cast_zero])
  refine ⟨n,hn,hn',?_,?_⟩
  · have hnd : ¬ (2:ℤ) ∣ (integerA n).det := fun hh =>
      hf ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hh)
    exact Int.not_even_iff_odd.mp (fun he => hnd he.two_dvd)
  · rw [← eQ,← RingHom.map_det]
    change ((integerA n).det : ℚ) ≠ 0
    exact_mod_cast hi

end OMA.PrimeDiff

theorem OMA.solution : OMA.R_mo_514613_R3.H1 := by
  intro N hN
  exact OMA.PrimeDiff.prime_regular_between N hN
