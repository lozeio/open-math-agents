import OMAReductions.R_mo_208020_R1
import Mathlib

/-!
# Independent Fourier blocks for consecutive zero inner products

Source: https://mathoverflow.net/questions/208020. The Lean statement is by Sudharsan Rajendiran. The use of adjacent differences builds on @LDJAI and @aukaukauk’s board notes #944562 and #963006. We retain the integer differences by working at powers of two of arbitrary size.
-/

section

namespace OMA.CyclicFourier

open Finset OMA.S_mo_208020
open scoped BigOperators ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def mass (a : Fin 3) : ℝ := if a = 0 then 1/2 else 1/4

def step (a : Fin 3) (g : G) : G := if a = 0 then 0 else if a = 1 then g else -g

noncomputable def factor (χ : AddChar G ℂ) (g : G) : ℝ := (1+(χ g).re)/2

open Classical in
noncomputable def atom {n : ℕ} (v : Fin n → G) : ℝ :=
  ∑ w : Fin n → Fin 3, if ∑ j, step (w j) (v j) = 0 then weightW w else 0

theorem factor_mem (χ : AddChar G ℂ) (g : G) : 0 ≤ factor χ g ∧ factor χ g ≤ 1 := by
  have h := Complex.abs_re_le_norm (χ g)
  rw [χ.norm_apply] at h
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> dsimp [factor] <;> linarith

theorem factor_eq (χ : AddChar G ℂ) (g : G) :
    (factor χ g : ℂ) = ∑ a : Fin 3, (mass a:ℂ)*χ (step a g) := by
  have hi : χ (-g) = conj (χ g) := by
    rw [AddChar.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq,χ.norm_apply]
    simp
  simp only [Fin.sum_univ_three]
  norm_num [step,mass,hi]
  apply Complex.ext <;> simp [factor,hi] <;> ring

theorem char_sum {ι : Type*} (χ : AddChar G ℂ) (s : Finset ι) (v : ι → G) :
    χ (∑ j ∈ s, v j) = ∏ j ∈ s, χ (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha,AddChar.map_add_eq_mul,ih]

theorem product_eq {n : ℕ} (v : Fin n → G) (χ : AddChar G ℂ) :
    ((∏ j, factor χ (v j) : ℝ):ℂ) =
      ∑ w : Fin n → Fin 3, (weightW w:ℂ)*χ (∑ j, step (w j) (v j)) := by
  rw [Complex.ofReal_prod]
  simp_rw [factor_eq]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib,char_sum]
  congr 1
  simp only [weightW,Complex.ofReal_prod,mass]

theorem atom_fourier {n : ℕ} (v : Fin n → G) :
    atom v = (∑ χ : AddChar G ℂ, ∏ j, factor χ (v j))/(Fintype.card G:ℝ) := by
  classical
  have eq : ((∑ χ : AddChar G ℂ, ∏ j, factor χ (v j):ℝ):ℂ) =
      (atom v:ℂ)*(Fintype.card G:ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [product_eq]
    rw [Finset.sum_comm]
    unfold atom
    rw [Complex.ofReal_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro w _
    rw [← Finset.mul_sum,AddChar.sum_apply_eq_ite]
    split <;> simp_all
  apply (eq_div_iff (show (Fintype.card G:ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)).mpr
  exact_mod_cast eq.symm

end OMA.CyclicFourier
end

section

namespace OMA.CyclicFourier
open Finset OMA.S_mo_208020
open scoped BigOperators

def bit (a : Bool) : ℤ := if a then 1 else 0

def cycleIdx {n : ℕ} (u : ℕ) (j : Fin n) : Fin n :=
  ⟨(u+j.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def difference {n h : ℕ} (v : Fin n → Bool) (j : Fin n) (i : Fin h) : ℤ :=
  bit (v (cycleIdx (i.val+1) j)) - bit (v (cycleIdx i.val j))

def modularCol {n h : ℕ} (q : ℕ) (v : Fin n → Bool) (j : Fin n) (i : Fin h) : ZMod q :=
  (difference v j i : ZMod q)

theorem C_fin {n : ℕ} (v : Fin n → Bool) (w : Fin n → Fin 3) (u : ℕ) :
    C v w u = ∑ j : Fin n, wval (w j)*vval (v (cycleIdx u j)) := by
  unfold C
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp [entW,entV,j.isLt,cycleIdx,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)]

theorem difference_identity {n h : ℕ} (v : Fin n → Bool) (w : Fin n → Fin 3) (i : Fin h) :
    C v w (i.val+1)-C v w i.val = 2*∑ j : Fin n,wval (w j)*difference v j i := by
  have sign (a : Bool) : vval a = 2*bit a-1 := by cases a <;> decide
  rw [C_fin,C_fin,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [difference,sign]
  ring

theorem zero_modular {n h : ℕ} (q : ℕ) (v : Fin n → Bool) (w : Fin n → Fin 3)
    (hc : ∀ i : ℕ, i ≤ h → C v w i = 0) :
    (∑ j : Fin n, step (w j) (modularCol (h:=h) q v j)) = 0 := by
  funext i
  have zdiff := difference_identity v w i
  rw [hc _ (by have := i.isLt; omega),hc _ (by have := i.isLt; omega)] at zdiff
  have zz : (∑ j : Fin n, wval (w j)*difference v j i) = 0 := by omega
  have modzero := congrArg (fun x : ℤ => (x : ZMod q)) zz
  push_cast at modzero
  rw [Finset.sum_apply]
  change (∑ j, step (w j) (modularCol q v j) i) = 0
  convert modzero using 1
  apply sum_congr rfl
  intro j _
  by_cases h0 : w j = 0
  · simp [step,h0,wval]
  by_cases h1 : w j = 1
  · simp [step,h1,wval,modularCol]
  · simp [step,h0,h1,wval,modularCol]

theorem prob_modular {n h q : ℕ} [NeZero q] (hw : (h:ℝ) ≤ (n:ℝ)/Real.logb 2 n) :
    prob n ≤ (∑ v : Fin n → Bool, atom (modularCol (h:=h) q v))/(2:ℝ)^n := by
  classical
  unfold prob atom
  rw [Finset.sum_div]
  apply sum_le_sum
  intro v _
  rw [Finset.sum_div]
  apply sum_le_sum
  intro w _
  have wt : 0 ≤ weightW w := by
    apply prod_nonneg; intro i _; split <;> norm_num
  by_cases yes : ∀ i : ℕ, (i:ℝ) ≤ (n:ℝ)/Real.logb 2 n → C v w i = 0
  · have hz := zero_modular (h:=h) q v w (fun i hi => yes i ((by exact_mod_cast hi : (i:ℝ)≤h).trans hw))
    rw [if_pos yes,if_pos hz]
    rw [div_pow]
    simp [div_eq_inv_mul]
  · rw [if_neg yes]
    split <;> positivity

end OMA.CyclicFourier
end

section

namespace OMA.CyclicFourier
open Finset OMA.S_mo_208020
open scoped BigOperators

private def seedRestrict {a b : ℕ} (h : a ≤ b) (s : Fin b → Bool) (i : Fin a) : Bool :=
  s ⟨i.val, lt_of_lt_of_le i.isLt h⟩

private def splitSeed (a b : ℕ) : (Fin (a+b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun s := (fun i => s (Fin.castAdd b i), fun j => s (Fin.natAdd a j))
  invFun p := Fin.addCases p.1 p.2
  left_inv s := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv p := by ext <;> simp

private theorem average_restrict {a b : ℕ} (h : a ≤ b) (f : (Fin a → Bool) → ℝ) :
    (∑ s : Fin b → Bool, f (seedRestrict h s))/(2:ℝ)^b =
      (∑ s : Fin a → Bool, f s)/(2:ℝ)^a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have eqf (s : Fin (a+d) → Bool) : seedRestrict h s = ((splitSeed a d) s).1 := rfl
  simp_rw [eqf]
  rw [(splitSeed a d).sum_comp (fun p => f p.1), Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

private def chunks (t k : ℕ) : (Fin (t*k) → Bool) ≃ (Fin t → Fin k → Bool) where
  toFun s b j := s (finProdFinEquiv (b,j))
  invFun f j := f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv s := by funext j; exact congrArg s (finProdFinEquiv.apply_symm_apply j)
  right_inv f := by funext b j; simp

def blockIndex {t k n : ℕ} (le : t*k ≤ n) (b : Fin t) (j : Fin k) : Fin n :=
  Fin.castLE le (finProdFinEquiv (b,j))

theorem independent_blocks {t k n : ℕ} (le : t*k ≤ n) (f : (Fin k → Bool) → ℝ) :
    (∑ s : Fin n → Bool, ∏ b : Fin t, f (fun j => s (blockIndex le b j)))/(2:ℝ)^n =
      ((∑ s : Fin k → Bool, f s)/(2:ℝ)^k)^t := by
  let F (s : Fin (t*k) → Bool) := ∏ b : Fin t, f ((chunks t k) s b)
  have tr := average_restrict le F
  change _ = (∑ s : Fin (t*k) → Bool, F s)/(2:ℝ)^(t*k) at tr
  have splitSum : (∑ s, F s) = (∑ s, f s)^t := by
    unfold F
    rw [(chunks t k).sum_comp (fun p => ∏ b, f (p b)), ← Fintype.prod_sum (fun (_ : Fin t) s => f s)]
    simp
  change (∑ s : Fin n → Bool, F (seedRestrict le s))/(2:ℝ)^n = _
  rw [tr,splitSum,div_pow,pow_mul,(pow_right_comm (2:ℝ) t k)]

def blockCol {h : ℕ} (q : ℕ) (s : Fin (3*h) → Bool) (j : Fin (2*h)) (i : Fin h) : ZMod q :=
  (if s ⟨i.val+j.val+1,by have := i.isLt; have := j.isLt; omega⟩ then 1 else 0) -
  (if s ⟨i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩ then 1 else 0)

private def inner {h : ℕ} (j : Fin (2*h)) : Fin (3*h) := ⟨j.val,by have := j.isLt; omega⟩

theorem column_in_block {n h t : ℕ} (q : ℕ) (le : t*(3*h)≤n) (s : Fin n → Bool)
    (b : Fin t) (j : Fin (2*h)) :
    modularCol (h:=h) q s (blockIndex le b (inner j)) =
      blockCol q (fun k => s (blockIndex le b k)) j := by
  funext i
  have last := (Nat.mul_le_mul_right (3*h) (Nat.succ_le_of_lt b.isLt)).trans le
  rw [Nat.succ_mul,Nat.mul_comm b.val (3*h)] at last
  have lo : i.val+j.val < 3*h := by have := i.isLt; have := j.isLt; omega
  have hi : i.val+j.val+1 < 3*h := by have := i.isLt; have := j.isLt; omega
  have a0 : cycleIdx i.val (blockIndex le b (inner j)) = blockIndex le b ⟨i.val+j.val,lo⟩ := by
    apply Fin.ext
    change (i.val+(j.val+(3*h)*b.val))%n = i.val+j.val+(3*h)*b.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have a1 : cycleIdx (i.val+1) (blockIndex le b (inner j)) = blockIndex le b ⟨i.val+j.val+1,hi⟩ := by
    apply Fin.ext
    change (i.val+1+(j.val+(3*h)*b.val))%n = i.val+j.val+1+(3*h)*b.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have bitCast (u : Bool) : (bit u : ZMod q) = (if u then 1 else 0) := by
    cases u <;> simp [bit]
  simp only [modularCol,difference,a0,a1,Int.cast_sub,bitCast,blockCol]

theorem omit_columns {ι κ G : Type*} [Fintype ι] [Fintype κ] [AddCommGroup G] [Fintype G]
    (e : ι ↪ κ) (v : κ → G) (χ : AddChar G ℂ) :
    ∏ j, factor χ (v j) ≤ ∏ i, factor χ (v (e i)) := by
  classical
  have hp := Finset.prod_le_prod_of_subset_of_le_one
    (s:=univ.map e) (t:=univ) (f:=fun j => factor χ (v j)) (subset_univ _)
    (fun j _ => (factor_mem χ (v j)).1) (fun j _ _ => (factor_mem χ (v j)).2)
  simpa only [Finset.prod_map] using hp

theorem block_product {n h t : ℕ} {q : ℕ} [NeZero q] (le : t*(3*h)≤n) (s : Fin n → Bool)
    (χ : AddChar (Fin h → ZMod q) ℂ) :
    (∏ j : Fin n, factor χ (modularCol q s j)) ≤
      ∏ b : Fin t, ∏ j : Fin (2*h), factor χ (blockCol q (fun k => s (blockIndex le b k)) j) := by
  let e : (Fin t × Fin (2*h)) ↪ Fin n := {
    toFun := fun p => blockIndex le p.1 (inner p.2)
    inj' := by
      rintro ⟨a,b⟩ ⟨c,d⟩ eq
      have ee : finProdFinEquiv (a,inner b) = finProdFinEquiv (c,inner d) :=
        Fin.ext (congrArg (fun u : Fin n => u.val) eq)
      obtain ⟨rfl,p⟩ := Prod.mk.inj (finProdFinEquiv.injective ee)
      exact congrArg (Prod.mk a) (Fin.ext (congrArg (fun u : Fin (3*h) => u.val) p)) }
  have hh := omit_columns e (modularCol q s) χ
  rw [Fintype.prod_prod_type] at hh
  apply hh.trans_eq
  apply prod_congr rfl
  intro b _
  apply prod_congr rfl
  intro j _
  exact congrArg (factor χ) (column_in_block q le s b j)

noncomputable def blockMean {h q : ℕ} [NeZero q] (χ : AddChar (Fin h → ZMod q) ℂ) : ℝ :=
  (∑ s : Fin (3*h) → Bool, ∏ j : Fin (2*h), factor χ (blockCol q s j))/(2:ℝ)^(3*h)

theorem blockMean_mem {h q : ℕ} [NeZero q] (χ : AddChar (Fin h → ZMod q) ℂ) :
    0 ≤ blockMean χ ∧ blockMean χ ≤ 1 := by
  have lo (s : Fin (3*h) → Bool) : 0 ≤ ∏ j, factor χ (blockCol q s j) :=
    prod_nonneg fun _ _ => (factor_mem _ _).1
  have hi (s : Fin (3*h) → Bool) : ∏ j, factor χ (blockCol q s j) ≤ 1 :=
    prod_le_one (fun _ _ => (factor_mem _ _).1) (fun _ _ => (factor_mem _ _).2)
  refine ⟨div_nonneg (sum_nonneg fun s _ => lo s) (by positivity),?_⟩
  rw [blockMean,div_le_one (by positivity)]
  exact (sum_le_sum (s:=univ) fun s _ => hi s).trans_eq (by simp)

theorem block_moment {n h t q : ℕ} [NeZero q] (le : t*(3*h)≤n)
    (win : (h:ℝ) ≤ (n:ℝ)/Real.logb 2 n) :
    prob n ≤ (∑ χ : AddChar (Fin h → ZMod q) ℂ, (blockMean χ)^t)/(Fintype.card (AddChar (Fin h → ZMod q) ℂ):ℝ) := by
  let G := Fin h → ZMod q
  let W := fun (s : Fin n → Bool) (χ : AddChar G ℂ) => ∏ j, factor χ (modularCol q s j)
  let B := fun (s : Fin n → Bool) (χ : AddChar G ℂ) =>
    ∏ b : Fin t, ∏ j : Fin (2*h), factor χ (blockCol q (fun k => s (blockIndex le b k)) j)
  have bound := prob_modular (q:=q) win
  simp_rw [atom_fourier] at bound
  rw [← Finset.sum_div,Finset.sum_comm,div_div, mul_comm,← div_div, Finset.sum_div] at bound
  calc
    prob n ≤ (∑ χ : AddChar G ℂ,(∑ s,W s χ)/(2:ℝ)^n)/(Fintype.card (AddChar G ℂ):ℝ) := by simpa [W,G] using bound
    _ ≤ (∑ χ : AddChar G ℂ,(∑ s,B s χ)/(2:ℝ)^n)/(Fintype.card (AddChar G ℂ):ℝ) := by
      gcongr with χ hχ s hs
      exact block_product le s χ
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro χ _
      exact independent_blocks le (fun u => ∏ j, factor χ (blockCol q u j))

end OMA.CyclicFourier
end

section

namespace OMA.CyclicFourier

theorem dimensions (n : ℕ) (hn : 64 ≤ n) :
    let h := ⌊(n:ℝ)/Real.logb 2 n⌋₊
    let t := n/(3*h)
    (h:ℝ) ≤ (n:ℝ)/Real.logb 2 n ∧ t*(3*h) ≤ n ∧ n ≤ 6*h*t ∧ 0 < h := by
  intro h t
  have nr : (64:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  have lg : (6:ℝ)≤Real.logb 2 n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) np).mpr
    norm_num at nr ⊢
    exact nr
  have lg0 : 0 < Real.logb 2 n := by linarith
  have lng : Real.logb 2 n ≤ n := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) np).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
  have hpos : 1 ≤ h := Nat.le_floor (by simpa using (one_le_div lg0).mpr lng)
  have hd : (h:ℝ) ≤ (n:ℝ)/Real.logb 2 n := Nat.floor_le (div_nonneg np.le lg0.le)
  have hh : 6*h ≤ n := by
    have left := (le_div_iff₀ lg0).mp hd
    have right := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg h : (0:ℝ)≤h)
    exact_mod_cast (show (6:ℝ)*h ≤ n by linarith)
  have hm := Nat.mod_lt n (show 0 < 3*h by omega)
  have id := Nat.mod_add_div n (3*h)
  change n%(3*h)+(3*h)*t=n at id
  refine ⟨hd, Nat.div_mul_le_self _ _,?_,by omega⟩
  nlinarith

end OMA.CyclicFourier
end

section

namespace OMA.CyclicFourier

open Finset

theorem norm_one_sub_pow {z : ℂ} (hu : ‖z‖=1) (j : ℕ) :
    ‖1-z^j‖ ≤ (j:ℝ)*‖1-z‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have eq : 1-z^(j+1) = (1-z^j)+z^j*(1-z) := by ring
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow,hu,one_pow,one_mul,Nat.cast_succ]
    linarith

theorem root_spacing {q : ℕ} (hq : 0<q) {z : ℂ} (hu : ‖z‖=1) (hp : z^q=1) (hn : z≠1) :
    1/(q:ℝ) ≤ ‖1-z‖ := by
  have gs : ∑ i ∈ range q,z^i=0 := by rw [geom_sum_eq hn,hp]; simp
  have eq : ∑ i ∈ range q, (1-z^i)=(q:ℂ) := by rw [sum_sub_distrib,gs]; simp
  have total := norm_sum_le (range q) (fun i => 1-z^i)
  rw [eq,Complex.norm_natCast] at total
  have bound (j : ℕ) (hj : j ∈ range q) : ‖1-z^j‖ ≤ (q:ℝ)*‖1-z‖ :=
    (norm_one_sub_pow hu _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _))
  have sumBd := total.trans (sum_le_sum bound)
  simp only [sum_const,card_range,nsmul_eq_mul] at sumBd
  have qpos : 0<(q:ℝ) := by exact_mod_cast hq
  apply (div_le_iff₀ qpos).mpr
  have := (le_mul_iff_one_le_right qpos).mp sumBd
  linarith only [mul_comm (q:ℝ) ‖1-z‖,this]

theorem root_contraction {q : ℕ} (hq : 0<q) {z : ℂ} (hu : ‖z‖=1) (hp : z^q=1) (hn : z≠1) :
    (2+‖1+z‖)/4 ≤ 1-1/(16*(q:ℝ)^2) := by
  have sp := root_spacing hq hu hp hn
  have sq : (1/(q:ℝ))^2 ≤ ‖1-z‖^2 := pow_le_pow_left₀ (by positivity) sp 2
  have para := parallelogram_law_with_norm_mul ℝ (1:ℂ) z
  rw [norm_one,hu] at para
  have plus : ‖1+z‖≤2 := by
    have h := norm_add_le (1:ℂ) z
    rw [norm_one,hu] at h
    linarith
  have diff : (1/(q:ℝ))^2 ≤ 4*(2-‖1+z‖) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr plus) (sub_nonneg.mpr plus)]
  rw [show 1/(16*(q:ℝ)^2) = (1/(q:ℝ))^2/16 by ring]
  linarith

theorem pair_contraction (w z : ℂ) (hw : ‖w‖=1) :
    (1+w.re)/2 + (1+(w*z).re)/2 ≤ 2*((2+‖1+z‖)/4) := by
  have r := Complex.re_le_norm (w*(1+z))
  rw [norm_mul,hw,one_mul,mul_add,mul_one,Complex.add_re] at r
  linarith

end OMA.CyclicFourier
end

section

namespace OMA.CyclicFourier

open Finset

def dbasis (q : ℕ) {h : ℕ} (a : Fin (h+1)) (i : Fin h) : ZMod q :=
  (if a=i.succ then 1 else 0) - (if a=i.castSucc then 1 else 0)

theorem basis_sum (q : ℕ) {h : ℕ} (c : Fin (h+1) → ℕ) :
    ∑ a, c a • dbasis q a =
      fun i : Fin h => (c i.succ : ZMod q) - (c i.castSucc : ZMod q) := by
  funext i
  simp only [Finset.sum_apply,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,dbasis,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem basis_spans {h q : ℕ} [NeZero q] (x : Fin h → ZMod q) :
    ∃ c : Fin (h+1)→ℕ, ∑ a, c a • dbasis q a=x := by
  let v (j : ℕ) := if hj : j<h then (x ⟨j,hj⟩).val else 0
  refine ⟨fun a => ∑ j ∈ range a.val,v j,?_⟩
  rw [basis_sum]
  funext i
  change ((∑ j ∈ range (i.val+1), v j : ℕ):ZMod q) - ((∑ j ∈ range i.val,v j : ℕ):ZMod q) = x i
  rw [sum_range_succ,Nat.cast_add]
  simp [v,i.isLt]

theorem active_position {h q : ℕ} [NeZero q] (χ : AddChar (Fin h → ZMod q) ℂ) (hn : χ ≠ 0) :
    ∃ r : Fin (h+1), χ (dbasis q r) ≠ 1 ∧ ∀ a, r<a → χ (dbasis q a)=1 := by
  classical
  have someActive : ∃ a : Fin (h+1), χ (dbasis q a)≠1 := by
    by_contra! trivial
    apply hn
    ext x
    obtain ⟨c,he⟩ := basis_spans x
    rw [← he,char_sum]
    simp only [AddChar.map_nsmul_eq_pow,trivial,one_pow,Finset.prod_const_one,AddChar.zero_apply]
  let A := univ.filter (fun a : Fin (h+1) => χ (dbasis q a)≠1)
  obtain ⟨a,ha⟩ := someActive
  have nonempty : A.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  let r := A.max' nonempty
  refine ⟨r,(mem_filter.mp (A.max'_mem nonempty)).2,?_⟩
  intro b hb
  by_contra ne
  exact (not_le_of_gt hb) (A.le_max' b (mem_filter.mpr ⟨mem_univ _,ne⟩))

def readBit {n : ℕ} (s : Fin n → Bool) (k : ℕ) : Bool := if hk : k<n then s ⟨k,hk⟩ else false

noncomputable def phase {m n : ℕ} (z : Fin m → ℂ) (s : Fin n → Bool) (j : ℕ) : ℂ :=
  ∏ a, (if readBit s (j+a.val) then z a else 1)

theorem block_phase {h q : ℕ} [NeZero q] (χ : AddChar (Fin h → ZMod q) ℂ)
    (s : Fin (3*h) → Bool) (j : Fin (2*h)) :
    χ (blockCol q s j) = phase (fun a => χ (dbasis q a)) s j.val := by
  let c (a : Fin (h+1)) : ℕ := if readBit s (j.val+a.val) then 1 else 0
  have asSum : ∑ a, c a • dbasis q a = blockCol q s j := by
    rw [basis_sum]
    funext i
    have h1 : j.val+(i.val+1)<3*h := by have := i.isLt; have := j.isLt; omega
    have h0 : j.val+i.val<3*h := by have := i.isLt; have := j.isLt; omega
    simp only [c,Fin.val_succ,Fin.val_castSucc,readBit,dif_pos h1,dif_pos h0,blockCol]
    have e1 : (⟨j.val+(i.val+1),h1⟩ : Fin (3*h)) = ⟨i.val+j.val+1,by omega⟩ := by
      apply Fin.ext; change j.val+(i.val+1) = i.val+j.val+1; omega
    have e0 : (⟨j.val+i.val,h0⟩ : Fin (3*h)) = ⟨i.val+j.val,by omega⟩ := by
      apply Fin.ext; change j.val+i.val = i.val+j.val; omega
    rw [e0,e1]
    split <;> split <;> simp
  rw [←asSum,char_sum]
  apply prod_congr rfl
  intro a _
  rw [AddChar.map_nsmul_eq_pow]
  dsimp [c]
  split <;> simp_all

theorem character_power {h q : ℕ} [NeZero q] (χ : AddChar (Fin h → ZMod q) ℂ) (v : Fin h → ZMod q) :
    (χ v)^q=1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  have z : q • v=0 := by funext i; simp [nsmul_eq_mul]
  simp [z]

end OMA.CyclicFourier
end

section

namespace OMA.CyclicFourier
open Finset

def flipBit {n : ℕ} (p : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun s i := if i=p then !(s i) else s i
  invFun s i := if i=p then !(s i) else s i
  left_inv s := by funext i; by_cases h : i=p <;> simp [h]
  right_inv s := by funext i; by_cases h : i=p <;> simp [h]

theorem read_flip_other {n : ℕ} (p : Fin n) (s : Fin n → Bool) {k : ℕ} (hn : k≠p.val) :
    readBit (flipBit p s) k = readBit s k := by
  unfold readBit
  split
  · rename_i h
    have ne : (⟨k,h⟩ : Fin n)≠p := fun eq => hn (congrArg Fin.val eq)
    simp [flipBit,ne]
  · rfl

theorem read_flip_same {n : ℕ} (p : Fin n) (s : Fin n → Bool) :
    readBit (flipBit p s) p.val = !(readBit s p.val) := by
  simp [readBit,flipBit,p.isLt]

noncomputable def gain {m n : ℕ} (z : Fin m → ℂ) (s : Fin n → Bool) (j : ℕ) : ℝ :=
  (1+(phase z s j).re)/2

theorem partial_unit {m n : ℕ} (S : Finset (Fin m)) (z : Fin m → ℂ) (hz : ∀ a, ‖z a‖=1)
    (s : Fin n → Bool) (j : ℕ) :
    ‖∏ a ∈ S, (if readBit s (j+a.val) then z a else 1)‖=1 := by
  rw [Complex.norm_prod]
  apply Finset.prod_eq_one
  intro a _
  split <;> simp [hz]

theorem gain_nonneg {m n : ℕ} (z : Fin m → ℂ) (hz : ∀ a, ‖z a‖=1)
    (s : Fin n → Bool) (j : ℕ) : 0 ≤ gain z s j := by
  have hu := partial_unit univ z hz s j
  change ‖phase z s j‖=1 at hu
  have hr := Complex.abs_re_le_norm (phase z s j)
  rw [hu,abs_le] at hr
  dsimp [gain]
  linarith [hr.1]

theorem earlier_phase {m n : ℕ} (z : Fin m → ℂ) (r : Fin m) (last : ∀ a, r<a → z a=1)
    (s : Fin n → Bool) (j k : ℕ) (hj : j<k) (hk : k+r.val<n) :
    phase z (flipBit ⟨k+r.val,hk⟩ s) j = phase z s j := by
  apply prod_congr rfl
  intro a _
  by_cases eq : j+a.val=k+r.val
  · have aafter : r<a := by change r.val<a.val; omega
    simp [last a aafter]
  · rw [read_flip_other _ _ eq]

theorem newest_pair {m n : ℕ} (z : Fin m → ℂ) (hz : ∀ a, ‖z a‖=1) (r : Fin m)
    (s : Fin n → Bool) (k : ℕ) (hk : k+r.val<n) :
    gain z s k+gain z (flipBit ⟨k+r.val,hk⟩ s) k ≤ 2*((2+‖1+z r‖)/4) := by
  classical
  let p : Fin n := ⟨k+r.val,hk⟩
  let f (s : Fin n → Bool) (a : Fin m) := if readBit s (k+a.val) then z a else 1
  let tail (s : Fin n → Bool) := ∏ a ∈ univ.erase r, f s a
  have tail_unit : ‖tail s‖=1 := partial_unit _ z hz s k
  have keep : tail (flipBit p s)=tail s := by
    apply prod_congr rfl
    intro a ha
    have ne := (mem_erase.mp ha).1
    have off : k+a.val≠p.val := by
      intro e
      apply ne
      apply Fin.ext
      dsimp [p] at e
      omega
    simp only [f,read_flip_other _ _ off]
  have decomp (u : Fin n → Bool) : phase z u k=tail u*(f u r) :=
    (Finset.prod_erase_mul univ (f u) (mem_univ r)).symm
  have flip : readBit (flipBit p s) (k+r.val) = !(readBit s (k+r.val)) := read_flip_same p s
  change gain z s k+gain z (flipBit p s) k ≤ _
  simp only [gain,decomp,keep,f,flip]
  have pc := pair_contraction (tail s) (z r) tail_unit
  cases e : readBit s (k+r.val) <;> simpa [e,add_comm] using pc

theorem pair_sum {S : Type*} [Fintype S] (e : S ≃ S) (g f : S→ℝ) (D : ℝ)
    (hg : ∀ s, 0 ≤ g s) (hs : ∀ s,g (e s)=g s) (hf : ∀ s,f s+f (e s)≤2*D) :
    ∑ s,g s*f s ≤ D*∑ s,g s := by
  have other : (∑ s,g s*f (e s)) = ∑ s,g s*f s := by
    calc
      _ = ∑ s,g (e s)*f (e s) := by simp only [hs]
      _ = _ := e.sum_comp (fun u => g u*f u)
  have h := sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left (hf s) (hg s)
  simp only [mul_add,sum_add_distrib,other,← Finset.sum_mul] at h
  linarith

theorem prefix_gain {m n : ℕ} (z : Fin m → ℂ) (hz : ∀ a, ‖z a‖=1)
    (r : Fin m) (last : ∀ a, r<a → z a=1) (k : ℕ) (fit : k+r.val ≤ n) :
    (∑ s : Fin n → Bool, ∏ j ∈ range k, gain z s j) ≤ ((2+‖1+z r‖)/4)^k*(2:ℝ)^n := by
  let D := (2+‖1+z r‖)/4
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k+r.val<n := by omega
    let p : Fin n := ⟨k+r.val,hk⟩
    let g (s : Fin n → Bool) := ∏ j ∈ range k, gain z s j
    have pos (s : Fin n → Bool) : 0 ≤ g s := prod_nonneg fun j _ => gain_nonneg _ hz s j
    have prev (s : Fin n → Bool) : g (flipBit p s)=g s := by
      apply prod_congr rfl
      intro j hj
      exact congrArg (fun x : ℂ => (1+x.re)/2) (earlier_phase z r last s j k (mem_range.mp hj) hk)
    have pair := pair_sum (flipBit p) g (fun s => gain z s k) D pos prev (fun s => newest_pair z hz r s k hk)
    simp only [prod_range_succ]
    apply pair.trans
    have next := mul_le_mul_of_nonneg_left (ih (by omega)) D0
    convert next using 1 <;> dsimp [D,g] <;> ring

end OMA.CyclicFourier
end

section

namespace OMA.CyclicFourier

open Finset OMA.S_mo_208020
open scoped BigOperators

theorem block_gap {h q : ℕ} [NeZero q] (χ : AddChar (Fin h → ZMod q) ℂ) (nontriv : χ≠0) :
    blockMean χ ≤ Real.exp (-(h:ℝ)/(8*(q:ℝ)^2)) := by
  let z (a : Fin (h+1)) := χ (dbasis q a)
  obtain ⟨r,hr,final⟩ := active_position χ nontriv
  have unit (a : Fin (h+1)) : ‖z a‖=1 := χ.norm_apply _
  have bound := prefix_gain (n:=3*h) z unit r final (2*h) (by have := r.isLt; omega)
  have value (s : Fin (3*h)→Bool) :
      (∏ j : Fin (2*h), factor χ (blockCol q s j)) = ∏ j ∈ range (2*h), gain z s j := by
    rw [←Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro j _
    exact congrArg (fun w : ℂ => (1+w.re)/2) (block_phase χ s j)
  have root := root_contraction (Nat.pos_of_ne_zero (NeZero.ne q)) (unit r) (character_power χ (dbasis q r)) hr
  let D := (2+‖1+z r‖)/4
  have d0 : 0 ≤ D := by dsimp [D]; positivity
  have small : D ≤ Real.exp (-1/(16*(q:ℝ)^2)) := by
    have e := Real.add_one_le_exp (-1/(16*(q:ℝ)^2))
    change D ≤ 1-1/(16*(q:ℝ)^2) at root
    exact root.trans ((show 1-1/(16*(q:ℝ)^2) = -1/(16*(q:ℝ)^2)+1 by ring).le.trans e)
  calc
    blockMean χ ≤ D^(2*h) := by
      unfold blockMean
      simp_rw [value]
      exact (div_le_iff₀ (by positivity)).mpr bound
    _ ≤ (Real.exp (-1/(16*(q:ℝ)^2)))^(2*h) := pow_le_pow_left₀ d0 small _
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring

/-- A finite probability bound retaining the full modular size of each coordinate. -/
theorem modular_bound {n h t q : ℕ} [NeZero q] (le : t*(3*h)≤n)
    (hw : (h:ℝ) ≤ (n:ℝ)/Real.logb 2 n) :
    prob n ≤ (1/(q:ℝ))^h + Real.exp (-((h:ℝ)*t)/(8*(q:ℝ)^2)) := by
  classical
  let X := AddChar (Fin h → ZMod q) ℂ
  let u := Real.exp (-(h:ℝ)/(8*(q:ℝ)^2))
  have point (χ : X) : (blockMean χ)^t ≤ (if χ=0 then (1:ℝ) else 0)+u^t := by
    by_cases h0 : χ=0
    · rw [if_pos h0]
      exact (pow_le_one₀ (blockMean_mem χ).1 (blockMean_mem χ).2).trans
        (le_add_of_nonneg_right (pow_nonneg (Real.exp_pos _).le t))
    · rw [if_neg h0,zero_add]
      exact pow_le_pow_left₀ (blockMean_mem χ).1 (block_gap χ h0) t
  have hs := sum_le_sum (s:=univ) (fun χ _ => point χ)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul] at hs
  have car : (Fintype.card X:ℝ) = (q:ℝ)^h := by simp [X]
  have cp : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have up : u^t = Real.exp (-((h:ℝ)*t)/(8*(q:ℝ)^2)) := by
    dsimp [u]; rw [←Real.exp_nat_mul]; congr 1; ring
  apply (block_moment (q:=q) le hw).trans
  apply (div_le_iff₀ cp).mpr
  apply hs.trans_eq
  rw [car,←up,div_pow,one_pow]
  have qne : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
  field_simp [pow_ne_zero h qne] <;> ring

/-- Every modulus q with 48 q² log q ≤ log₂ n gives a q^{-floor(n/log₂ n)} bound. -/
theorem original_modulus_bound (n q : ℕ) (hn : 64 ≤ n) (hq : 0<q)
    (size : 48*(q:ℝ)^2*Real.log q ≤ Real.logb 2 n) :
    prob n ≤ 2*(1/(q:ℝ))^⌊(n:ℝ)/Real.logb 2 n⌋₊ := by
  haveI : NeZero q := ⟨hq.ne'⟩
  let h := ⌊(n:ℝ)/Real.logb 2 n⌋₊
  let t := n/(3*h)
  have dims := dimensions n hn
  change (h:ℝ) ≤ (n:ℝ)/Real.logb 2 n ∧ t*(3*h)≤n ∧ n≤6*h*t ∧ 0<h at dims
  have nr : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have lg := Real.logb_pos (by norm_num : (1:ℝ)<2) nr
  have hr : 0 < (h:ℝ) := by exact_mod_cast dims.2.2.2
  have log_t : Real.logb 2 n ≤ 6*(t:ℝ) := by
    apply (le_of_mul_le_mul_left _ hr)
    have lower := (le_div_iff₀ lg).mp dims.1
    have upper : (n:ℝ) ≤ 6*(h:ℝ)*t := by exact_mod_cast dims.2.2.1
    nlinarith only [lower,upper]
  have qr : 0 < (q:ℝ) := by exact_mod_cast hq
  have scale : Real.log q ≤ (t:ℝ)/(8*(q:ℝ)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [size.trans log_t]
  have ex : Real.exp (-((h:ℝ)*t)/(8*(q:ℝ)^2)) ≤ (1/(q:ℝ))^h := by
    have expo : (1/(q:ℝ))^h=Real.exp (-((h:ℝ)*Real.log q)) := by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log qr,div_pow,one_pow,one_div]
    rw [expo]
    apply Real.exp_le_exp.mpr
    calc
      -((h:ℝ)*t)/(8*(q:ℝ)^2) = -((h:ℝ)*(t/(8*(q:ℝ)^2))) := by ring
      _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_left scale hr.le)
  have bound := modular_bound (q:=q) dims.2.1 dims.1
  change prob n ≤ 2*(1/(q:ℝ))^h
  exact bound.trans (by linarith)

end OMA.CyclicFourier
end

section

namespace OMA.CyclicFourier
open Filter OMA.S_mo_208020
open scoped Topology

theorem choose_modulus (β : ℝ) (hβ : 0<β) (hβ' : β<1/2) :
    ∀ᶠ L : ℝ in atTop, ∃ q : ℕ, 0<q ∧ 48*(q:ℝ)^2*Real.log q≤L ∧
      Real.log 2+β*Real.log L ≤ Real.log q := by
  let α := (β+1/2)/2
  have ba : β<α := by dsimp [α]; linarith
  have a0 := hβ.trans ba
  have a1 : α<1/2 := by dsimp [α]; linarith
  let γ := 1-2*α
  have g0 : 0<γ := by dsimp [γ]; linarith
  have asym := (isLittleO_log_rpow_atTop g0).bound (show (0:ℝ)<1/384 by norm_num)
  have long := Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2/(α-β))
  filter_upwards [asym,long,eventually_ge_atTop (2:ℝ)] with L hs hl hL
  have Lp : 0<L := by linarith
  have L1 : 1≤L := by linarith
  have l0 := Real.log_nonneg L1
  let y := L^α
  let q := ⌈y⌉₊
  have y1 : 1≤y := Real.one_le_rpow L1 a0.le
  have yp : 0<y := by linarith
  have yq : y≤(q:ℝ) := Nat.le_ceil _
  have y2 : (q:ℝ)≤2*y := by linarith [Nat.ceil_lt_add_one yp.le]
  have qp : 0<(q:ℝ) := yp.trans_le yq
  have q0 : 0<q := by exact_mod_cast qp
  have ql0 := Real.log_nonneg (le_trans y1 yq)
  have logy : Real.log y=α*Real.log L := Real.log_rpow Lp α
  have aL : α*Real.log L ≤ Real.log L := by nlinarith [mul_nonneg (show 0≤1-α by linarith) l0]
  have eq2 : Real.log (2*y)=Real.log 2+α*Real.log L := by
    rw [Real.log_mul (by norm_num) yp.ne',logy]
  have l2 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL
  have logq : Real.log q≤2*Real.log L := by linarith [Real.log_le_log qp y2,eq2]
  have small : Real.log L ≤ 1/384*L^γ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg l0,abs_of_nonneg (Real.rpow_nonneg Lp.le γ)] using hs
  have sq : (q:ℝ)^2 ≤ (2*y)^2 := pow_le_pow_left₀ qp.le y2 2
  have combine : y^2*L^γ=L := by
    dsimp [y]
    rw [←Real.rpow_natCast (L^α) 2,← Real.rpow_mul Lp.le, ← Real.rpow_add Lp]
    norm_num only [Nat.cast_ofNat]
    rw [show α*(2:ℝ)+γ = 1 by dsimp [γ]; ring,Real.rpow_one]
  refine ⟨q,q0,?_,?_⟩
  · calc
      48*(q:ℝ)^2*Real.log q ≤ 48*(2*y)^2*(2*Real.log L) := by gcongr
      _ = 384*y^2*Real.log L := by ring
      _ ≤ 384*y^2*(1/384*L^γ) := mul_le_mul_of_nonneg_left small (by positivity)
      _ = L := by linear_combination combine
  · have lo := Real.log_le_log yp yq
    rw [logy] at lo
    have bygap := (div_le_iff₀ (sub_pos.mpr ba)).mp hl
    linarith

/-- The decay exponent beats every coefficient below one half in front of
floor(n/log₂ n) times log(log₂ n). -/
theorem subexponential_window (β : ℝ) (hβ : 0<β) (hβ' : β<1/2) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.logb 2 n
      let h := ⌊(n:ℝ)/L⌋₊
      prob n ≤ Real.exp (-β*(h:ℝ)*Real.log L) := by
  have lim := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  have choose := lim.eventually (choose_modulus β hβ hβ')
  filter_upwards [choose,eventually_ge_atTop 64] with n sel hn
  let L := Real.logb 2 n
  let h := ⌊(n:ℝ)/L⌋₊
  obtain ⟨q,qpos,fit,rate⟩ := sel
  have qp : 0<(q:ℝ) := by exact_mod_cast qpos
  have ini : 1 ≤ h := (dimensions n hn).2.2.2
  have h1 : (1:ℝ)≤h := by exact_mod_cast ini
  have h0 : (0:ℝ)≤h := Nat.cast_nonneg _
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  change Real.log 2+β*Real.log L≤Real.log q at rate
  change prob n ≤ Real.exp (-β*(h:ℝ)*Real.log L)
  apply (original_modulus_bound n q hn qpos fit).trans
  change 2*(1/(q:ℝ))^h ≤ _
  rw [show 2*(1/(q:ℝ))^h=Real.exp (Real.log 2-(h:ℝ)*Real.log q) by
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log qp,div_pow, one_pow,one_div]]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left rate h0,mul_nonneg (sub_nonneg.mpr h1) l2]

end OMA.CyclicFourier
end

open OMA.S_mo_208020 OMA.CyclicFourier

theorem OMA.solution : OMA.R_mo_208020_R1.H1 := by
  intro n hn
  let h := ⌊(n:ℝ)/Real.logb 2 n⌋₊
  let t := n/(3*h)
  let q := 2^(n+1)
  haveI : NeZero q := ⟨pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)⟩
  have dims := dimensions n hn
  change (h:ℝ) ≤ (n:ℝ)/Real.logb 2 n ∧ t*(3*h)≤n ∧ n≤6*h*t ∧ 0<h at dims
  exact ⟨fun χ => blockMean_mem χ, dims.2.2.1, block_moment (q:=q) dims.2.1 dims.1⟩
