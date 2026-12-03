import OMAStatements.S_mo_97282
import Mathlib

/-!
# Rotor-routing and the bicycle action on spanning trees

Credit for the statement and earlier team argument belongs to @ihor-sokoliuk
and the contributors to the problem board. The rotor-routing construction
follows Holroyd, Levine, Mészáros, Peres, Propp and Wilson, *Chip-firing and
rotor-routing on directed graphs*, §3.

The proof records signed counts of dart rotations. For a zero-divergence
rotation between two trees, the last arrow from every positively firing
vertex must stay inside that set. Following those arrows would never reach
the root. The same reasoning with the trees exchanged excludes negative
counts. Thus the action is faithful modulo chip-firing. Its two-torsion
consists exactly of the half-cuts arising from bicycles.
-/

namespace RotorStop

open OMA.S_mo_97282 Function Filter

variable {V A : Type*} [DecidableEq V]

/-- Each vertex follows its rotor either to the sink or to the current chip.
The latter alternative permits one transient directed cycle through the chip. -/
private def Configuration (r : V) (src : A → V) (rev : A → A)
    (p : V × (V → Option A)) : Prop :=
  p.2 r = none ∧ (∀ w, w ≠ r → ∃ a, p.2 w = some a ∧ src a = w) ∧
  ∀ w, ∃ n : ℕ, (parent r src rev p.2)^[n] w = r ∨ (parent r src rev p.2)^[n] w = p.1

private theorem update_or_same (f g : V → V) (v : V) (h : ∀ x, x ≠ v → g x = f x)
    (n : ℕ) (w : V) : (∃ k : ℕ, g^[k] w = v) ∨ g^[n] w = f^[n] w := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rcases ih with h₁|h₂
    · exact Or.inl h₁
    by_cases he : g^[n] w = v
    · exact Or.inl ⟨n, he⟩
    · exact Or.inr (by simpa only [iterate_succ_apply', h _ he] using congrArg f h₂)

private theorem step_configuration (r : V) (src : A → V) (rev next : A → A)
    (hs : ∀ a, src (next a) = src a) {p : V × (V → Option A)}
    (hp : Configuration r src rev p) : Configuration r src rev (step r src rev next p) := by
  by_cases h : p.1 = r
  · simpa [step,h] using hp
  obtain ⟨a,ha,hsrc⟩ := hp.2.1 p.1 h
  let t := update p.2 p.1 (some (next a))
  let v := src (rev (next a))
  change Configuration r src rev (step r src rev next p)
  rw [show step r src rev next p = (v,t) by simp [step,h,ha,v,t]]
  have hstep : parent r src rev t p.1 = v := by simp [parent,t,v]
  refine ⟨?_,?_,?_⟩
  · simpa [t,Ne.symm h] using hp.1
  · intro w hw
    by_cases he : w = p.1
    · subst w
      exact ⟨next a,by simp [t],(hs a).trans hsrc⟩
    · simpa [t,he] using hp.2.1 w hw
  · intro w
    obtain ⟨n,hn⟩ := hp.2.2 w
    have hnew {k : ℕ} (hk : (parent r src rev t)^[k] w = p.1) :
        ∃ n : ℕ, (parent r src rev t)^[n] w = r ∨ (parent r src rev t)^[n] w = v :=
      ⟨k+1, Or.inr (by rw [iterate_succ_apply', hk, hstep])⟩
    rcases update_or_same (parent r src rev p.2) (parent r src rev t) p.1
      (fun x hx => by simp [parent,t,hx]) n w with ⟨k,hk⟩ | hk
    · exact hnew hk
    · rcases hn with hn|hn
      · exact ⟨n, Or.inl (hk.trans hn)⟩
      · exact hnew (hk.trans hn)

private theorem step_away (r : V) (src : A → V) (rev next : A → A)
    (p : V × (V → Option A)) (w : V) (hw : w ≠ p.1) :
    (step r src rev next p).2 w = p.2 w := by
  by_cases h : p.1 = r
  · simp [step,h]
  · cases hrot : p.2 p.1 <;> simp [step,h,hrot,hw]

/-- On an interval during which the chip avoids a vertex, its rotor is fixed. -/
private theorem rotor_interval (r : V) (src : A → V) (rev next : A → A)
    (q : ℕ → V × (V → Option A)) (hq : ∀ n, q (n+1) = step r src rev next (q n))
    (m k : ℕ) (w : V) (hw : ∀ j < k, (q (m+j)).1 ≠ w) :
    (q (m+k)).2 w = (q m).2 w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, hq, step_away _ _ _ _ _ _ (hw k (by omega)).symm]
    exact ih (fun j hj => hw j (by omega))

/-- If the chip and rotor jointly recur, the next rotor in the cyclic order
also recurs at that vertex: wait for the first return after any given visit. -/
private theorem recurring_next (r : V) (src : A → V) (rev next : A → A)
    (q : ℕ → V × (V → Option A)) (hq : ∀ n, q (n+1) = step r src rev next (q n))
    (w : V) (hw : w ≠ r) (a : A)
    (h : ∃ᶠ n : ℕ in atTop, (q n).1 = w ∧ (q n).2 w = some a) :
    ∃ᶠ n : ℕ in atTop, (q n).1 = w ∧ (q n).2 w = some (next a) := by
  classical
  rw [frequently_atTop] at h ⊢
  intro N
  obtain ⟨n,hn,hw₁,ha⟩ := h N
  obtain ⟨m,hm,hmw,-⟩ := h (n+1)
  have hret : ∃ k, (q (n+1+k)).1 = w := ⟨m-(n+1), by rwa [Nat.add_sub_of_le hm]⟩
  let k := Nat.find hret
  have hchip : (q (n+1+k)).1 = w := Nat.find_spec hret
  have hrot : (q (n+1)).2 w = some (next a) := by simp [hq,step,hw₁,hw,ha]
  have hnoret : ∀ j < k, (q (n+1+j)).1 ≠ w := fun j hj => Nat.find_min hret hj
  exact ⟨n+1+k,by omega,hchip,(rotor_interval r src rev next q hq (n+1) k w hnoret).trans hrot⟩

/-- A vertex visited infinitely often sends the chip along every outgoing dart
infinitely often. Finiteness selects a recurrent rotor, and cyclicity gives all the others. -/
private theorem recurring_neighbor [Fintype A] (r : V) (src : A → V) (rev next : Equiv.Perm A)
    (hs : ∀ a, src (next a) = src a)
    (hc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (q : ℕ → V × (V → Option A)) (hq : ∀ n, q (n+1) = step r src rev next (q n))
    (hvalid : ∀ n, Configuration r src rev (q n)) (w : V) (hw : w ≠ r)
    (a : A) (ha : src a = w) (hfreq : ∃ᶠ n : ℕ in atTop, (q n).1 = w) :
    ∃ᶠ n : ℕ in atTop, (q n).1 = src (rev a) := by
  have hchoice : ∃ᶠ n : ℕ in atTop, ∃ b : A, (q n).1 = w ∧ (q n).2 w = some b ∧ src b = w := by
    apply hfreq.mono
    intro n hn
    obtain ⟨b,hb,hbs⟩ := (hvalid n).2.1 w hw
    exact ⟨b,hn,hb,hbs⟩
  obtain ⟨b,hb⟩ := frequently_exists.mp hchoice
  have hbs : src b = w := by obtain ⟨n,hn⟩ := hb.exists; exact hn.2.2
  have hnext (k : ℕ) :
      ∃ᶠ n : ℕ in atTop, (q n).1 = w ∧ (q n).2 w = some (next^[k] b) := by
    induction k with
    | zero => exact hb.mono (fun n hn => ⟨hn.1,hn.2.1⟩)
    | succ k ih =>
      rw [iterate_succ_apply']
      exact recurring_next r src rev next q hq w hw _ ih
  have hold : src (next.symm a) = w := by rw [← hs (next.symm a), Equiv.apply_symm_apply, ha]
  obtain ⟨k,hk⟩ := hc b (next.symm a) (hbs.trans hold.symm)
  have hf := hnext k
  rw [hk,frequently_atTop] at hf
  rw [frequently_atTop]
  intro N
  obtain ⟨n,hn,hwn,hrot⟩ := hf N
  exact ⟨n+1,by omega,by simp [hq,step,hwn,hw,hrot]⟩

/-- Starting at a rooted tree, a chip reaches the root after finitely many
rotations. The final rotors again form a rooted tree. -/
theorem single_chip [Fintype V] [Fintype A]
    (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a) = a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a = u ∧ src (rev a) = w) root v)
    (hsrc : ∀ a, src (next a) = src a)
    (hcyc : ∀ a b, src a = src b → ∃ n : ℕ, next^[n] a = b)
    (v : V) (T : Trees root src rev) :
    ∃ (n : ℕ) (T' : Trees root src rev),
      (step root src rev next)^[n] (v,T.val) = (root,T'.val) := by
  classical
  let q (n : ℕ) := (step root src rev next)^[n] (v,T.val)
  have hq (n : ℕ) : q (n+1) = step root src rev next (q n) := iterate_succ_apply' _ _ _
  have hv (n : ℕ) : Configuration root src rev (q n) := by
    induction n with
    | zero => exact ⟨T.property.1,T.property.2.1,fun w => (T.property.2.2 w).imp (fun n h => Or.inl h)⟩
    | succ n ih => rw [hq]; exact step_configuration _ _ _ _ hsrc ih
  have hhit : ∃ n, (q n).1 = root := by
    by_contra! havoid
    let Rec (w : V) := ∃ᶠ n : ℕ in atTop, (q n).1 = w
    obtain ⟨w,hw⟩ : ∃ w : V, Rec w :=
      frequently_exists.mp (Frequently.of_forall (fun n : ℕ => ⟨(q n).1,rfl⟩))
    have hroot (w : V) (hpath : Relation.ReflTransGen
        (fun u w => ∃ a, src a = u ∧ src (rev a) = w) root w) : Rec w → Rec root := by
      induction hpath with
      | refl => exact id
      | tail hpath edge ih =>
        intro hw
        obtain ⟨a,hs,hd⟩ := edge
        by_cases he : src (rev a) = root
        · simpa [← hd,he] using hw
        · apply ih
          have hh := recurring_neighbor root src rev next hsrc hcyc q hq hv
            (src (rev a)) he (rev a) rfl (hd.symm ▸ hw)
          simpa [hrev,hs] using hh
    obtain ⟨n,hn⟩ := (hroot w (hconn w) hw).exists
    exact havoid n hn
  obtain ⟨n,hn⟩ := hhit
  refine ⟨n, ⟨(q n).2,(hv n).1,(hv n).2.1,?_⟩,Prod.ext hn rfl⟩
  intro w
  obtain ⟨k,hk⟩ := (hv n).2.2 w
  exact ⟨k,hk.elim id (fun h => h.trans hn)⟩

end RotorStop

namespace RotorStop

open OMA.S_mo_97282 Function

variable {V A : Type*} [DecidableEq V]

/-- On reaching the sink both the chip and all the rotors remain fixed. -/
theorem sink_fixed (r : V) (src : A → V) (rev next : A → A) (t : V → Option A) (n : ℕ) :
    (step r src rev next)^[n] (r,t) = (r,t) :=
  (show IsFixedPt (step r src rev next) (r,t) by simp [IsFixedPt,step]).iterate n

/-- The tree at the sink is independent of the chosen stopping time. -/
theorem terminal_unique (r : V) (src : A → V) (rev next : A → A)
    {p : V × (V → Option A)} {n m : ℕ} {t u : V → Option A}
    (ht : (step r src rev next)^[n] p = (r,t))
    (hu : (step r src rev next)^[m] p = (r,u)) : t = u := by
  wlog hle : n ≤ m generalizing n m t u
  · exact (this hu ht (by omega)).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_comm,iterate_add_apply,ht,sink_fixed] at hu
  exact congrArg Prod.snd hu

end RotorStop
namespace Rotor97282
open OMA.S_mo_97282 Finset
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

def bit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0
def delta (v : V) : V → ℤ := fun w => if w=v then 1 else 0

def divg (src : A → V) (rev : Equiv.Perm A) (c : A → ℤ) (v : V) : ℤ :=
  ∑ a : A, if src a=v then c a - c (rev a) else 0

def Related (root : V) (src : A → V) (rev next : Equiv.Perm A)
    (d : V → ℤ) (t u : V → Option A) : Prop :=
  ∃ c : A → ℤ, (∀ a, src a=root → c a=0) ∧
    (∀ a, c a - c (next a) = bit (u (src a)=some a) - bit (t (src a)=some a)) ∧
    ∀ v, v≠root → d v=divg src rev c v

omit [Fintype V] [DecidableEq A] in
theorem div_add (src : A → V) (rev : Equiv.Perm A) (c e : A → ℤ) (v : V) :
    divg src rev (c+e) v = divg src rev c v + divg src rev e v := by
  simp only [divg,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : src a=v <;> simp [h]; ring

omit [Fintype V] [DecidableEq A] in
theorem div_neg (src : A → V) (rev : Equiv.Perm A) (c : A → ℤ) (v : V) :
    divg src rev (-c) v = -divg src rev c v := by
  simp only [divg,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : src a=v <;> simp [h]; ring

variable {root : V} {src : A → V} {rev next : Equiv.Perm A}
variable {t u z : V → Option A} {d e : V → ℤ}

omit [Fintype V] in
theorem rel_refl (t : V → Option A) : Related root src rev next 0 t t := by
  refine ⟨0,by simp,by simp,?_⟩
  simp [divg]

omit [Fintype V] in
theorem rel_symm (h : Related root src rev next d t u) : Related root src rev next (-d) u t := by
  obtain ⟨c,hr,hc,hd⟩ := h
  refine ⟨-c,fun a h => by simp [hr a h],fun a => ?_,fun v h => by simp [hd v h,div_neg]⟩
  have := hc a
  simp only [Pi.neg_apply]
  omega

omit [Fintype V] in
theorem rel_trans (h : Related root src rev next d t u) (g : Related root src rev next e u z) :
    Related root src rev next (d+e) t z := by
  obtain ⟨c,hr,hc,hd⟩ := h
  obtain ⟨b,br,bc,bd⟩ := g
  refine ⟨c+b,fun a h => by simp [hr a h,br a h],fun a => ?_,fun v h => by simp [hd v h,bd v h,div_add]⟩
  have := hc a
  have := bc a
  simp only [Pi.add_apply]
  omega

omit [Fintype V] in
theorem rel_congr (h : Related root src rev next d t u) (he : ∀ v, v≠root → e v=d v) :
    Related root src rev next e t u := by
  obtain ⟨c,hr,hc,hd⟩ := h
  exact ⟨c,hr,hc,fun v hv => (he v hv).trans (hd v hv)⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem src_iter (hs : ∀ a, src (next a)=src a) (a : A) (k : ℕ) :
    src (next^[k] a)=src a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',hs,ih]

private theorem along {α : Type*} (f : α → α) (w : α → ℤ) (b : α)
    (a : α) (k : ℕ) (hf : f^[k] a=b)
    (hm : ∀ i : ℕ, f^[i] a≠b → w (f^[i] a)≤w (f (f^[i] a))) : w a ≤ w b := by
  induction k generalizing a with
  | zero => simpa using le_of_eq (congrArg w hf)
  | succ k ih =>
    by_cases h : a=b
    · simp [h]
    · apply (hm 0 h).trans
      apply ih (f a) (by simpa [Function.iterate_succ_apply] using hf)
      intro i hi
      simpa only [← Function.iterate_succ_apply] using hm (i+1) (by simpa [Function.iterate_succ_apply] using hi)

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem local_flow_bounds (hs : ∀ a, src (next a)=src a)
    (hcyc : ∀ a b, src a=src b → ∃ k:ℕ, next^[k] a=b)
    (c : A → ℤ) (hc : ∀ a, c a-c (next a)=bit (u (src a)=some a)-bit (t (src a)=some a))
    {v : V} {a b : A} (ha : src a=v) (hb : src b=v) (hu : u v=some b) :
    c a ≤ c b ∧ c b ≤ c a+1 := by
  obtain ⟨k,hk⟩ := hcyc a b (ha.trans hb.symm)
  constructor
  · apply along (next : A → A) c b a k hk
    intro i hi

    have hh := hc (next^[i] a)
    rw [src_iter hs,ha,hu] at hh
    have hn : (some b : Option A) ≠ some (next^[i] a) := fun he => hi (Option.some.inj he).symm
    simp only [bit,if_neg hn] at hh
    split_ifs at hh <;> omega
  · obtain ⟨j,hj⟩ := hcyc b a (hb.trans ha.symm)
    have bound : ∀ j : ℕ, c b ≤ c (next^[j] b)+1 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        have hh := hc (next^[i] b)
        rw [src_iter hs,hb,hu] at hh
        by_cases he : next^[i] b=b
        · rw [he] at hh ⊢
          simp only [bit] at hh
          split_ifs at hh <;> omega
        · have hn : (some b : Option A) ≠ some (next^[i] b) := fun h => he (Option.some.inj h).symm
          simp only [bit,if_neg hn] at hh
          split_ifs at hh <;> omega
    simpa [hj] using bound j

omit [Fintype V] [DecidableEq A] in
theorem sum_cut (src : A → V) (rev : Equiv.Perm A) (hrev : ∀ a, rev (rev a)=a)
    (c : A → ℤ) (S : Finset V) :
    (∑ v ∈ S, divg src rev c v) =
      ∑ a : A, ((if src a∈S then c a else 0) - (if src (rev a)∈S then c a else 0)) := by
  classical
  unfold divg
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]
  calc
    _ = ∑ a : A, ((if src a∈S then c a else 0) - (if src a∈S then c (rev a) else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : src a∈S <;> simp [h]
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
      congr 1
      exact Fintype.sum_equiv rev _ _ (fun a => by rw [hrev])

theorem no_positive (hrev : ∀ a, rev (rev a)=a) (hs : ∀ a, src (next a)=src a)
    (hcyc : ∀ a b, src a=src b → ∃ k:ℕ, next^[k] a=b)
    (t u : Trees root src rev) (c : A → ℤ) (hr : ∀ a, src a=root → c a=0)
    (hc : ∀ a, c a-c (next a)=bit (u.val (src a)=some a)-bit (t.val (src a)=some a))
    (hd : ∀ v, v≠root → divg src rev c v=0) (a : A) : c a ≤ 0 := by
  classical
  let S := Finset.univ.filter (fun v : V => ∃ a, src a=v ∧ 0<c a)
  have mem (v : V) : v∈S ↔ ∃ a, src a=v ∧ 0<c a := by simp [S]
  have hroot : root∉S := by
    rintro h
    obtain ⟨b,hb,hpos⟩ := (mem _).1 h
    simp [hr b hb] at hpos
  have nonneg (b : A) (hb : src b∈S) : 0≤c b := by
    obtain ⟨j,hj,hpos⟩ := (mem _).1 hb
    obtain ⟨f,hf,hsf⟩ := u.2.2.1 (src b) (by intro e; exact hroot (e ▸ hb))
    have hm := local_flow_bounds hs hcyc c hc hj hsf hf
    have hn := local_flow_bounds hs hcyc c hc (a:=b) rfl hsf hf
    omega
  let term := fun a : A => (if src a∈S then c a else 0) - (if src (rev a)∈S then c a else 0)
  have ht (b : A) : 0 ≤ term b := by
    by_cases h : src b∈S
    · by_cases k : src (rev b)∈S <;> simp [term,h,k,nonneg b h]
    · have hh : c b≤0 := by by_contra! he; exact h ((mem _).2 ⟨b,rfl,he⟩)
      by_cases k : src (rev b)∈S <;> simp [term,h,k,hh]
  have hsum : ∑ b : A, term b = 0 := by
    rw [show (∑ b : A, term b) = ∑ v ∈ S, divg src rev c v from (sum_cut src rev hrev c S).symm]
    exact Finset.sum_eq_zero fun v hv => hd v (by rintro rfl; exact hroot hv)
  have htzero (b : A) := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => ht x)).mp hsum b (Finset.mem_univ b)
  have closed (v : V) (hv : v∈S) : parent root src rev u.val v∈S := by
    obtain ⟨j,hj,hpos⟩ := (mem _).1 hv
    obtain ⟨f,hf,hsf⟩ := u.2.2.1 v (by rintro rfl; exact hroot hv)
    have hm := (local_flow_bounds hs hcyc c hc hj hsf hf).1
    have hfv : src f∈S := hsf ▸ hv
    have hdst : src (rev f)∈S := by
      by_contra hn
      have hz := htzero f
      simp [term,hfv,hn] at hz
      omega
    simpa [parent,hf] using hdst
  by_contra! hp
  have hv := (mem _).2 ⟨a,rfl,hp⟩
  obtain ⟨k,hk⟩ := u.2.2.2 (src a)
  have hstable : ∀ k : ℕ, (parent root src rev u.val)^[k] (src a) ∈ S := by
    intro k
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact closed _ ih
  exact hroot (hk ▸ hstable k)
end Rotor97282

namespace Rotor97282
open OMA.S_mo_97282 Finset
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {root : V} {src : A → V} {rev next : Equiv.Perm A}

theorem zero_unique (hrev : ∀ a, rev (rev a)=a) (hs : ∀ a, src (next a)=src a)
    (hcyc : ∀ a b, src a=src b → ∃ k:ℕ, next^[k] a=b)
    (t u : Trees root src rev) (h : Related root src rev next 0 t.val u.val) : t=u := by
  obtain ⟨c,hr,hc,hd⟩ := h
  have hn (a) := no_positive hrev hs hcyc t u c hr hc (fun v hv => (hd v hv).symm) a
  have hp (a) := no_positive hrev hs hcyc u t (-c) (fun b h => by simp [hr b h])
    (fun b => by have := hc b; simp only [Pi.neg_apply]; omega)
    (fun v hv => by rw [div_neg,← hd v hv]; simp) a
  have hzero (a) : c a=0 := by have := hn a; have := hp a; simp only [Pi.neg_apply] at *; omega
  apply Subtype.ext
  funext v
  by_cases hv : v=root
  · subst v; rw [t.2.1,u.2.1]
  · obtain ⟨a,ha,hsr⟩ := t.2.2.1 v hv
    have hrot := hc a
    rw [hzero,hzero,hsr,ha] at hrot
    by_contra hne
    have hn : u.val v ≠ some a := by rw [←ha];exact Ne.symm hne
    simp [bit,hn] at hrot

private def arcCount (next : Equiv.Perm A) (s : A) : ℕ → A → ℤ
  | 0, _ => 0
  | k+1, a => arcCount next s k a + bit (next^[k+1] s=a)

omit [Fintype A] in
private theorem arc_diff (next : Equiv.Perm A) (s : A) (k : ℕ) (a : A) :
    arcCount next s k a - arcCount next s k (next a) =
      bit (next^[k] s=a) - bit (s=a) := by
  induction k with
  | zero => change 0-0 = bit (s=a)-bit (s=a); omega
  | succ k ih =>
    simp only [arcCount,Function.iterate_succ_apply',Equiv.apply_eq_iff_eq]
    omega

omit [Fintype V] [Fintype A] in
private theorem local_sweep (_hs : ∀ a, src (next a)=src a)
    (hcyc : ∀ a b, src a=src b → ∃ k:ℕ, next^[k] a=b)
    (t u : Trees root src rev) (v : V) :
    ∃ f : A → ℤ, (v=root → ∀ a, f a=0) ∧
      ∀ a, src a=v → f a-f (next a)=bit (u.val v=some a)-bit (t.val v=some a) := by
  by_cases hv : v=root
  · subst v
    refine ⟨0,by simp,fun a _ => ?_⟩
    simp [t.2.1,u.2.1]
  · obtain ⟨b,hb,hbs⟩ := t.2.2.1 v hv
    obtain ⟨e,he,hes⟩ := u.2.2.1 v hv
    obtain ⟨k,hk⟩ := hcyc b e (hbs.trans hes.symm)
    refine ⟨arcCount next b k,fun h => (hv h).elim,fun a _ => ?_⟩
    simp only [arc_diff,hk,hb,he,Option.some.injEq]

omit [Fintype V] in
theorem exists_rel (hs : ∀ a, src (next a)=src a)
    (hcyc : ∀ a b, src a=src b → ∃ k:ℕ, next^[k] a=b)
    (t u : Trees root src rev) : ∃ d, Related root src rev next d t.val u.val := by
  classical
  choose flow hroot hrot using local_sweep hs hcyc t u
  let c := fun a => flow (src a) a
  refine ⟨divg src rev c,c,fun a h => hroot (src a) h a,fun a => ?_,fun _ _ => rfl⟩
  simpa [c,hs] using hrot (src a) a rfl

omit [Fintype V] in
theorem balanced_iff (hcyc : ∀ a b, src a=src b → ∃ k:ℕ, next^[k] a=b)
    (hs : ∀ a, src (next a)=src a) (t : Trees root src rev) (d : V → ℤ) :
    Related root src rev next d t.val t.val ↔
        ∃ z : V → ℤ, ∀ v, v≠root → d v =
          ∑ a : A, if src a=v then z v-z (src (rev a)) else 0 := by
  classical
  constructor
  · rintro ⟨c,hr,hc,hd⟩
    have constrot (a) : c (next a)=c a := by have := hc a; omega
    have iter (a) (k : ℕ) : c (next^[k] a)=c a := by
      induction k with
      | zero => rfl
      | succ k hk => rw [Function.iterate_succ_apply',constrot,hk]
    let z := fun v : V => if h : ∃ a, src a=v then c h.choose else 0
    have he (a : A) : z (src a)=c a := by
      unfold z
      rw [dif_pos (show ∃ b, src b=src a from ⟨a,rfl⟩)]
      generalize_proofs h
      obtain ⟨k,hk⟩ := hcyc h.choose a h.choose_spec
      exact (iter h.choose k).symm.trans (congrArg c hk)
    refine ⟨z,fun v hv => (hd v hv).trans ?_⟩
    unfold divg
    apply Finset.sum_congr rfl
    intro a _
    by_cases hh : src a=v
    · subst v; simp [he]
    · simp [hh]
  · rintro ⟨z,hz⟩
    let c := fun a => z (src a)-z root
    refine ⟨c,fun a h => by simp [c,h],fun a => by simp [c,hs],fun v hv => (hz v hv).trans ?_⟩
    unfold divg
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : src a=v <;> simp [h,c]

omit [Fintype V] in
private theorem div_single (hrev : ∀ a, rev (rev a)=a) (b : A) (v : V) :
    divg src rev (fun a => bit (a=b)) v = delta (src b) v - delta (src (rev b)) v := by
  unfold divg
  have eq (a : A) : rev a=b ↔ a=rev b := by
    constructor
    · intro h; exact (hrev a).symm.trans (congrArg rev h)
    · intro h; exact (congrArg rev h).trans (hrev b)
  calc
    _ = ∑ a : A, ((if a=b then delta (src b) v else 0) -
        (if a=rev b then delta (src (rev b)) v else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [bit,eq,delta]
      split_ifs <;> grind
    _ = _ := by simp [Finset.sum_sub_distrib]

def Well (root : V) (src : A → V) (t : V → Option A) : Prop :=
  t root=none ∧ ∀ v, v≠root → ∃ a, t v=some a ∧ src a=v

omit [Fintype V] in
theorem step_rel (hrev : ∀ a, rev (rev a)=a) (hs : ∀ a, src (next a)=src a)
    (p : V × (V → Option A)) (hp : Well root src p.2) :
    let q := step root src rev next p
    Well root src q.2 ∧ Related root src rev next (delta p.1-delta q.1) p.2 q.2 := by
  classical
  rcases p with ⟨v,t⟩
  by_cases hv : v=root
  · subst v; simpa [step] using And.intro hp (rel_refl (root:=root) (src:=src) (rev:=rev) (next:=next) t)
  · obtain ⟨b,hb,hsrc⟩ := hp.2 v hv
    change t v = some b at hb
    let u := Function.update t v (some (next b))
    have hs' : src (next b)=v := (hs b).trans hsrc
    simp only [step,if_neg hv,hb]
    refine ⟨⟨by simpa [Function.update_of_ne (Ne.symm hv)] using hp.1,fun w hw => ?_⟩,?_⟩
    · by_cases he : w=v
      · subst w
        exact ⟨next b,Function.update_self ..,hs'⟩
      · simpa [Function.update_of_ne he] using hp.2 w hw
    · refine ⟨fun a => bit (a=next b),fun a ha => ?_,fun a => ?_,fun w _ => ?_⟩
      · have hn : a≠next b := by rintro rfl; exact hv (hs'.symm.trans ha)
        simp [bit,hn]
      · simp only [Equiv.apply_eq_iff_eq]
        by_cases he : src a=v
        · rw [he,Function.update_self,hb]
          simp [bit,eq_comm]
        · have han : a ≠ next b := by rintro rfl; exact he hs'
          have hab : a ≠ b := by rintro rfl; exact he hsrc
          simp [Function.update_of_ne he,bit,han,hab]
      · rw [div_single hrev,hs']
        rfl

omit [Fintype V] in
theorem iter_rel (hrev : ∀ a, rev (rev a)=a) (hs : ∀ a, src (next a)=src a)
    (p : V × (V → Option A)) (hp : Well root src p.2) (n : ℕ) :
    let q := (step root src rev next)^[n] p
    Well root src q.2 ∧ Related root src rev next (delta p.1-delta q.1) p.2 q.2 := by
  induction n with
  | zero => simpa using And.intro hp (rel_refl (root:=root) (src:=src) (rev:=rev) (next:=next) p.2)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let q := (step root src rev next)^[n] p
    obtain ⟨hq,hd⟩ := step_rel hrev hs q ih.1
    refine ⟨hq,rel_congr (rel_trans ih.2 hd) (fun v _ => ?_)⟩
    simp [q]
end Rotor97282

namespace Rotor97282
open OMA.S_mo_97282 Finset
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {root : V} {src : A → V} {rev next : Equiv.Perm A}

private inductive Depth (root : V) (src : A → V) (rev : Equiv.Perm A) : V → ℕ → Prop
  | root : Depth root src rev root 0
  | extend (a : A) {n : ℕ} : Depth root src rev (src (rev a)) n → Depth root src rev (src a) (n+1)

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem has_tree (hrev : ∀ a, rev (rev a)=a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a=u ∧ src (rev a)=w) root v) :
    Nonempty (Trees root src rev) := by
  classical
  have reach (v : V) : ∃ n, Depth root src rev v n := by
    induction hconn v with
    | refl => exact ⟨0,.root⟩
    | tail _ step ih =>
      obtain ⟨a,hs,hd⟩ := step
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,hd ▸ Depth.extend (rev a) ?_⟩
      simpa [hrev,hs] using hn
  let dist (v : V) := Nat.find (reach v)
  have choose_dart (v : V) (hv : v≠root) : ∃ a, src a=v ∧ dist (src (rev a))<dist v := by
    have hp : Depth root src rev v (dist v) := Nat.find_spec (reach v)
    generalize en : dist v=k at hp
    cases hp with
    | root => exact (hv rfl).elim
    | extend a h =>
      exact ⟨a,rfl,lt_of_le_of_lt (Nat.find_min' _ h) (by omega)⟩
  let t := fun v : V => if h : v=root then none else some (choose_dart v h).choose
  refine ⟨t,by simp [t],fun v hv => ?_,?_⟩
  · exact ⟨_,by simp [t,hv],(choose_dart v hv).choose_spec.1⟩
  · intro v
    generalize he : dist v=k
    induction k using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases hv : v=root
      · exact ⟨0,hv⟩
      · have ht : parent root src rev t v = src (rev (choose_dart v hv).choose) := by
          simp [parent,t,hv]
        have hlt : dist (parent root src rev t v)<k := by
          rw [ht,←he]
          exact (choose_dart v hv).choose_spec.2
        obtain ⟨n,hn⟩ := ih _ hlt _ rfl
        exact ⟨n+1,by simpa [Function.iterate_succ_apply] using hn⟩

theorem action_of_routing (hrev : ∀ a, rev (rev a)=a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a=u ∧ src (rev a)=w) root v)
    (hs : ∀ a, src (next a)=src a)
    (hcyc : ∀ a b, src a=src b → ∃ k:ℕ, next^[k] a=b)
    (stop : ∀ (v : V) (t : Trees root src rev), ∃ (n : ℕ) (u : Trees root src rev),
      (step root src rev next)^[n] (v,t.val) = (root,u.val)) :
    ∃ act : Multiplicative (V → ℤ) →* Equiv.Perm (Trees root src rev),
      (∀ (v : V) (t : Trees root src rev), ∃ n : ℕ,
        (step root src rev next)^[n] (v,t.val) = (root,(act (Multiplicative.ofAdd (delta v)) t).val)) ∧
      (∀ t u : Trees root src rev, ∃ d : V → ℤ, act (Multiplicative.ofAdd d) t = u) ∧
      (∀ d : V → ℤ, act (Multiplicative.ofAdd d)=1 ↔ ∃ z : V → ℤ, ∀ v, v≠root →
          d v=∑ a : A, if src a=v then z v - z (src (rev a)) else 0) := by
  classical
  let T := Trees root src rev
  let : Finite T := Finite.of_injective (fun t : T => t.val) Subtype.val_injective
  have unique {d : V → ℤ} {t u w : T} (hu : Related root src rev next d t.val u.val)
      (hw : Related root src rev next d t.val w.val) : u=w :=
    zero_unique hrev hs hcyc u w (by simpa using rel_trans (rel_symm hu) hw)
  let acts (d : V→ℤ) := ∀ t : T, ∃ u : T, Related root src rev next d t.val u.val
  have actneg {d} (hd : acts d) : acts (-d) := by
    choose f hf using hd
    have hfI : Function.Injective f := by
      intro x y he
      have hxy := rel_trans (hf x) (he.symm ▸ rel_symm (hf y))
      exact zero_unique hrev hs hcyc _ _ (by simpa using hxy)
    have hfS := Finite.surjective_of_injective hfI
    intro t
    obtain ⟨u,rfl⟩ := hfS t
    exact ⟨u,rel_symm (hf u)⟩
  let H : AddSubgroup (V→ℤ) := {
    carrier := acts
    zero_mem' := fun t => ⟨t,rel_refl t.val⟩
    add_mem' := fun {d e} hd he t => by
      obtain ⟨u,hu⟩ := hd t
      obtain ⟨z,hz⟩ := he u
      exact ⟨z,rel_trans hu hz⟩
    neg_mem' := fun {d} hd => actneg hd }
  have hchip (v : V) : delta v ∈ H := by
    intro t
    obtain ⟨n,u,hen⟩ := stop v t
    have hh := (iter_rel hrev hs (v,t.val) ⟨t.2.1,t.2.2.1⟩ n).2
    rw [hen] at hh
    refine ⟨u,rel_congr hh (fun w hw => ?_)⟩
    simp [delta,hw]
  have allmem (d : V → ℤ) : d ∈ H := by
    have hfun : ∑ v : V, d v • delta v = d := by
      funext w
      simp [Finset.sum_apply,delta]
    rw [←hfun]
    exact H.sum_mem (fun i _ => H.zsmul_mem (hchip i) _)
  have allact (d : V → ℤ) : acts d := allmem d
  choose f hf using allact
  have comp (d e : V → ℤ) (t : T) : f (d+e) t = f d (f e t) := by
    apply unique (hf _ _)
    simpa [add_comm d e] using rel_trans (hf e t) (hf d (f e t))
  have zero (t : T) : f 0 t=t := unique (hf 0 t) (rel_refl _)
  let perm (d : V→ℤ) : Equiv.Perm T := {
    toFun := f d
    invFun := f (-d)
    left_inv := fun t => by rw [←comp,neg_add_cancel,zero]
    right_inv := fun t => by rw [←comp,add_neg_cancel,zero] }
  let act : Multiplicative (V→ℤ) →* Equiv.Perm T := {
    toFun := fun d => perm d.toAdd
    map_one' := Equiv.ext zero
    map_mul' := fun d e => Equiv.ext (comp d.toAdd e.toAdd) }
  refine ⟨act,fun v t => ?_,fun t u => ?_,fun d => ?_⟩
  · obtain ⟨n,u,hen⟩ := stop v t
    refine ⟨n,hen.trans ?_⟩
    have hh := (iter_rel hrev hs (v,t.val) ⟨t.2.1,t.2.2.1⟩ n).2
    rw [hen] at hh
    have hrel : Related root src rev next (delta v) t.val u.val :=
      rel_congr hh (fun w hw => by simp [delta,hw])
    exact congrArg (fun q : T => (root,q.val)) (unique hrel (hf _ _))
  · obtain ⟨d,hd⟩ := exists_rel hs hcyc t u
    exact ⟨d,unique (hf _ _) hd⟩
  · constructor
    · intro h
      obtain ⟨t⟩ := has_tree hrev hconn
      have hf' : f d t=t := Equiv.congr_fun h t
      apply (balanced_iff hcyc hs t d).mp
      simpa [hf'] using hf d t
    · intro h
      apply Equiv.ext
      intro t
      exact unique (hf _ _) ((balanced_iff hcyc hs t d).mpr h)
end Rotor97282

/-!
The cut formula identifies the two-torsion in the reduced Laplacian quotient.
For the rotor-routing interpretation, see Holroyd, Levine, Mészáros, Peres,
Propp and Wilson, *Chip-firing and rotor-routing on directed graphs*, §3.
-/
namespace Bike97282

open OMA.S_mo_97282
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]

def lap (src : A → V) (rev : A → A) (z : V → ℤ) (v : V) : ℤ :=
  ∑ a : A, if src a=v then z v-z (src (rev a)) else 0

def principal (root : V) (src : A → V) (rev : A → A) (d : V → ℤ) : Prop :=
  ∃ z : V → ℤ, ∀ v, v ≠ root → d v = lap src rev z v

omit [Fintype V] in
theorem form (src : A→V) (rev : A→A) (x y : V→ℤ) (a b c : ℤ) (v) :
    lap src rev (fun u => a*x u+b*y u+c) v =
      a*lap src rev x v+b*lap src rev y v := by
  simp only [lap,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)

theorem weighted (src : A→V) (rev : A→A) (x z : V→ℤ) :
    ∑ v, x v * lap src rev z v = ∑ a, x (src a)*(z (src a)-z (src (rev a))) := by
  simp only [lap,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite]

theorem total (src : A→V) (rev : Equiv.Perm A) (z : V→ℤ) :
    ∑ v, lap src rev z v = 0 := by
  have h := weighted src rev (fun _ => 1) z
  have hr := Equiv.sum_comp rev (fun a => z (src a))
  simpa [Finset.sum_sub_distrib,hr] using h

theorem even_root (root : V) (src : A→V) (rev : Equiv.Perm A) (z : V→ℤ)
    (h : ∀ v, v≠root → Even (lap src rev z v)) : ∀ v, Even (lap src rev z v) := by
  classical
  intro v
  by_cases hv : v=root
  · subst v
    have hs := Finset.sum_erase_add (s:=Finset.univ) (f:=lap src rev z) (Finset.mem_univ root)
    have ht := total src rev z
    have he : Even (∑ x ∈ Finset.univ.erase root, lap src rev z x) :=
      Finset.even_sum _ (fun i hi => h i (Finset.mem_erase.mp hi).1)
    obtain ⟨k,hk⟩ := he
    exact ⟨-k,by omega⟩
  · exact h v hv

theorem constant_of_lap (root : V) (src : A→V) (rev : Equiv.Perm A)
    (hrev : ∀ a, rev (rev a)=a)
    (hconn : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a=u ∧ src (rev a)=w) root v)
    (z : V→ℤ) (hz : ∀ v, v≠root → lap src rev z v=0) : ∀ v, z v=z root := by
  classical
  have he := weighted src rev (fun v => z v-z root) z
  have hl : ∑ v, (z v-z root)*lap src rev z v=0 := Finset.sum_eq_zero (fun i _ => by
    by_cases h : i=root <;> simp [h,hz])
  rw [hl] at he
  let F (a : A) := (z (src a)-z root)*(z (src a)-z (src (rev a)))
  have hf : ∑ a, F a=0 := he.symm
  have hr : ∑ a, F (rev a)=0 := (Equiv.sum_comp rev F).trans hf
  have hsum : ∑ a, (z (src a)-z (src (rev a)))^2=0 := by
    calc
      _ = (∑ a, F a)+(∑ a, F (rev a)) := ?_
      _ = 0 := by rw [hf,hr,add_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [F,hrev]
    ring
  have ha (a : A) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset A)) => sq_nonneg (z (src i)-z (src (rev i))))).mp hsum a
    (Finset.mem_univ a)
  intro v
  induction hconn v with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨a,ha₁,ha₂⟩ := edge
    have h := ha a
    rw [ha₁,ha₂] at h
    nlinarith

end Bike97282

namespace Bike97282

open OMA.S_mo_97282

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]

omit [Fintype V] in
private theorem eq_act {T : Type*}
    (act : Multiplicative (V→ℤ) →* Equiv.Perm T) (root : V) (src : A→V) (rev : A→A)
    (hk : ∀ d, act (.ofAdd d)=1 ↔ principal root src rev d) (d e : V→ℤ) :
    act (.ofAdd d)=act (.ofAdd e) ↔ principal root src rev (d-e) := by
  rw [← hk,← div_eq_one,← map_div]
  rfl

private theorem parity_cut (root : V) (src : A→V) (rev : Equiv.Perm A)
    (d : V→ℤ) (hp : principal root src rev (d+d)) :
    ∃ s : V→Bool, Bike root src rev s ∧ principal root src rev (d-halfCut src rev s) := by
  obtain ⟨z,hz⟩ := hp
  let s (v : V) : Bool := decide ((z v-z root)%2=1)
  let w (v : V) := (z v-z root)/2
  have hzform : (fun v => 1*mark (s v)+2*w v+z root)=z := by
    funext v
    simp only [s,w,mark,decide_eq_true_eq,one_mul]
    split <;> omega
  have hform (v:V) : lap src rev z v = signedCut src rev s v + 2*lap src rev w v := by
    have hw := form src rev (fun v => mark (s v)) w 1 2 (z root) v
    rw [hzform] at hw
    exact hw.trans (by simp [lap,signedCut])
  have he : ∀ v, Even (lap src rev z v) := even_root root src rev z <| by
    intro v hv
    exact ⟨d v,(hz v hv).symm⟩
  have hcut (v) : Even (signedCut src rev s v) := by
    obtain ⟨k,hk⟩ := he v
    exact ⟨k - lap src rev w v,by linarith [hform v]⟩
  refine ⟨s,⟨by simp [s],hcut⟩,w,?_⟩
  intro v hv
  have hh := hz v hv
  change d v+d v = _ at hh
  change d v - signedCut src rev s v / 2 = _
  have := hform v
  omega

omit [Fintype V] in
private theorem of_cut (root : V) (src : A→V) (rev : A→A) (d : V→ℤ) (s:V→Bool)
    (hb : Bike root src rev s) (hp : principal root src rev (d-halfCut src rev s)) :
    principal root src rev (d+d) := by
  obtain ⟨z,hz⟩ := hp
  refine ⟨fun v => 1*mark (s v)+2*z v+0,?_⟩
  intro v hv
  rw [form]
  obtain ⟨k,hk⟩ := hb.2 v
  have hh := hz v hv
  change d v-signedCut src rev s v/2=_ at hh
  change d v+d v=1*signedCut src rev s v + 2*lap src rev z v
  omega

private theorem trivial_bike (root : V) (src : A→V) (rev : Equiv.Perm A)
    (hr : ∀ a, rev (rev a)=a)
    (hc : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a=u ∧ src (rev a)=w) root v)
    (s : V→Bool) (hb : Bike root src rev s) (hp : principal root src rev (halfCut src rev s)) :
    ∀ v, s v=false := by
  obtain ⟨z,hz⟩ := hp
  let t (v : V) := 1*mark (s v)+(-2)*z v+0
  have ht (v) (hv:v≠root) : lap src rev t v=0 := by
    rw [show lap src rev t v = _ from form src rev (fun v => mark (s v)) z 1 (-2) 0 v]
    obtain ⟨k,hk⟩ := hb.2 v
    have hh := hz v hv
    change signedCut src rev s v/2=_ at hh
    change 1*signedCut src rev s v + (-2)*lap src rev z v=0
    omega
  intro v
  have h := constant_of_lap root src rev hr hc t ht v
  cases hs : s v
  · rfl
  · simp [t,mark,hs,hb.1] at h
    omega

omit [Fintype V] in
private theorem cut_xor (src : A→V) (rev : A→A) (s u : V→Bool) (v) :
    signedCut src rev (fun i => xor (s i) (u i)) v =
    signedCut src rev s v + signedCut src rev u v - 2*signedCut src rev (fun i => s i && u i) v := by
  have h (x y : Bool) : mark (xor x y)=mark x + mark y - 2*mark (x&&y) := by
    cases x <;> cases y <;> decide
  simp only [signedCut,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [h]
  split_ifs <;> ring

omit [Fintype V] [DecidableEq V] in
private theorem free_of_trans {T : Type*} (act : Multiplicative (V→ℤ) →* Equiv.Perm T)
    (htrans : ∀ t u : T, ∃ d : V→ℤ, act (.ofAdd d) t=u) (d : V→ℤ) (t:T)
    (ht : act (.ofAdd d) t=t) : act (.ofAdd d)=1 := by
  ext u
  obtain ⟨e,rfl⟩ := htrans t u
  have hcomm : act (.ofAdd d)*act (.ofAdd e) = act (.ofAdd e)*act (.ofAdd d) := by
    exact (act.map_mul _ _).symm.trans ((congrArg act (mul_comm _ _)).trans (act.map_mul _ _))
  exact (congrArg (fun f : Equiv.Perm T => f t) hcomm).trans (congrArg (act (.ofAdd e)) ht)

theorem bicycle_conclusions (root : V) (src : A→V) (rev : Equiv.Perm A)
    (hr : ∀ a, rev (rev a)=a)
    (hc : ∀ v, Relation.ReflTransGen (fun u w => ∃ a, src a=u ∧ src (rev a)=w) root v)
    (act : Multiplicative (V→ℤ) →* Equiv.Perm (Trees root src rev))
    (hk : ∀ d, act (.ofAdd d)=1 ↔ principal root src rev d)
    (htrans : ∀ t u : Trees root src rev, ∃ d : V→ℤ, act (.ofAdd d) t=u) :
    (∀ d : V → ℤ, act (Multiplicative.ofAdd (d + d)) = 1 ↔
        ∃ s : V → Bool, Bike root src rev s ∧
          act (Multiplicative.ofAdd d) = act (Multiplicative.ofAdd (halfCut src rev s))) ∧
      (∀ (s : V → Bool), Bike root src rev s → ∀ t : Trees root src rev,
        act (Multiplicative.ofAdd (halfCut src rev s)) t = t ↔ ∀ v, s v = false) ∧
      (∀ (s u : V → Bool), Bike root src rev s → Bike root src rev u →
        Bike root src rev (fun v => xor (s v) (u v)) ∧
        act (Multiplicative.ofAdd (halfCut src rev (fun v => xor (s v) (u v)))) =
          act (Multiplicative.ofAdd (halfCut src rev s)) *
          act (Multiplicative.ofAdd (halfCut src rev u))) := by
  refine ⟨?_,?_,?_⟩
  · intro d
    rw [hk]
    simp_rw [eq_act act root src rev hk]
    exact ⟨parity_cut root src rev d,fun ⟨s,hs,hw⟩ => of_cut root src rev d s hs hw⟩
  · intro s hs t
    constructor
    · intro h
      exact trivial_bike root src rev hr hc s hs ((hk _).mp (free_of_trans act htrans _ t h))
    · intro h
      have hz : halfCut src rev s=0 := by ext v; simp [halfCut,signedCut,h,mark]
      rw [hz]
      exact congrArg (fun f : Equiv.Perm _ => f t) (act.map_one)
  · intro s u hs hu
    let k (v : V) := mark (s v && u v)
    have hb (v) : Even (signedCut src rev (fun i => xor (s i) (u i)) v) := by
      rw [cut_xor]
      exact ((hs.2 v).add (hu.2 v)).sub (even_two_mul _)
    refine ⟨⟨by simp [hs.1,hu.1],hb⟩,?_⟩
    rw [← map_mul]
    change act (.ofAdd _) = act (.ofAdd (halfCut src rev s+halfCut src rev u))
    rw [eq_act act root src rev hk]
    refine ⟨fun v => (-1)*k v+0*k v+0,?_⟩
    intro v _
    rw [form]
    change signedCut src rev (fun i => xor (s i) (u i)) v / 2 -
      (signedCut src rev s v/2 + signedCut src rev u v/2) =
      -1*signedCut src rev (fun i => s i && u i) v+0*_
    obtain ⟨i,hi⟩ := hs.2 v
    obtain ⟨j,hj⟩ := hu.2 v
    rw [cut_xor]
    omega

end Bike97282
theorem OMA.solution : type_of% @OMA.S_mo_97282.main := by
  intro V A _ _ _ root src rev next hrev _ hconn hsrc hcyc
  classical
  obtain ⟨act,hstep,htrans,hker⟩ := Rotor97282.action_of_routing hrev hconn hsrc hcyc
    (RotorStop.single_chip root src rev next hrev hconn hsrc hcyc)
  exact ⟨act,hstep,htrans,Bike97282.bicycle_conclusions root src rev hrev hconn act hker htrans⟩
