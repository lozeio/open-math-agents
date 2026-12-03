import OMAReductions.R_mo_89219_R1

/-!
The folded minimax map and the score criterion are due to @Oceanswave
(open-math-agents, mo-89219.R1 and its third hypothesis). Here a secant
estimate gives a quantitative positive interval at every branching factor
where the derivative and tail satisfy explicit scalar inequalities.
-/

namespace MinimaxBands

open Set

def U {α : Type*} [Ring α] (k : ℕ) (z : α) : α := 1-(1-z^(k+1))^(k+1)
def v {α : Type*} [Ring α] (k : ℕ) (z : α) : α := (k+1 : ℕ)*z^k
def speed {α : Type*} [Ring α] (k : ℕ) (z : α) : α :=
  ((k+1 : ℕ) : α)^2 * (z*(1-z^(k+1)))^k

def score (k : ℕ) (w z : ℝ) : ℝ :=
  v k w * ((U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1)) -
    (U k (U k z)-2*U k z+z)

def Bands (k : ℕ) : Prop :=
  ∃ r a b t γ β : ℝ, 0 < r ∧ r^(k+1)=1-r ∧ r ≤ a ∧ a ≤ b ∧ b ≤ t ∧ t<1 ∧ 0<γ ∧ 0<β ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc r t, 0 ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc a b, γ ≤ score k w z) ∧
    (∀ w ∈ Icc r 1, ∀ z ∈ Icc t 1, -β ≤ score k w z) ∧
    β*(1-(U k)^[3] t) < γ*((U k)^[3] b-(U k)^[3] a)

theorem powDeriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z^(k+1)) (v k x) x := by
  simpa [v] using (hasDerivAt_pow (k+1) x)

theorem UDeriv (k : ℕ) (x : ℝ) : HasDerivAt (U k) (speed k x) x := by
  have h := (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_const x (1:ℝ)).sub (powDeriv k x)).pow (k+1))
  convert h using 1 <;> try rfl
  simp [speed,v,mul_pow]
  ring

theorem continuousU (k : ℕ) : Continuous (U k : ℝ → ℝ) := by unfold U; fun_prop

theorem Umono (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    U k x ≤ U k y := by
  unfold U
  exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (hx.trans hxy) hy))
    (sub_le_sub_left (pow_le_pow_left₀ hx hxy _) 1) _) 1

@[simp] theorem Uone (k : ℕ) : U k (1:ℝ) = 1 := by simp [U]

theorem Ufixed {k : ℕ} {r : ℝ} (hr : r^(k+1)=1-r) : U k r=r := by simp [U,hr]

theorem Umem {k : ℕ} {r z : ℝ} (hr0 : 0 ≤ r) (hr : r^(k+1)=1-r) (hz : z∈Icc r 1) :
    U k z∈Icc r 1 := by
  constructor
  · rw [← Ufixed hr]
    exact Umono k hr0 hz.1 hz.2
  · rw [← Uone k]
    exact Umono k (hr0.trans hz.1) hz.2 le_rfl

/-- Secant bounds expressed in terms of a derivative on a closed interval. -/
theorem secant {f d : ℝ → ℝ} (df : ∀ z, HasDerivAt f (d z) z) {x y l h : ℝ} (xy : x ≤ y)
    (bounds : ∀ z ∈ Icc x y, l ≤ d z ∧ d z ≤ h) :
    l*(y-x) ≤ f y-f x ∧ f y-f x ≤ h*(y-x) := by
  rcases xy.eq_or_lt with rfl | xy
  · simp
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f d xy
    (continuous_iff_continuousAt.mpr (fun z => (df z).continuousAt)).continuousOn (fun z _ => df z)
  have ee := (eq_div_iff (sub_ne_zero.mpr xy.ne')).mp e
  obtain ⟨lo,hi⟩ := bounds z ⟨hz.1.le,hz.2.le⟩
  rw [← ee]
  exact ⟨mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr xy.le),
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr xy.le)⟩

theorem power_secant (k : ℕ) {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) :
    v k x * (y-x) ≤ y^(k+1)-x^(k+1) ∧ y^(k+1)-x^(k+1) ≤ v k y * (y-x) := by
  apply secant (powDeriv k) xy
  intro z hz
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 hz.1 _) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (x0.trans hz.1) hz.2 _) (Nat.cast_nonneg _)⟩

theorem speed_at_fixed {k : ℕ} {r : ℝ} (hr : r^(k+1)=1-r) :
    speed k r = (v k r)^2 := by
  unfold speed v
  rw [hr,sub_sub_cancel,mul_pow,mul_pow]
  ring

/-- The derivative of the folded map decreases to the right of its fixed point.
The proof follows the Bernoulli inequality used for H3 by @Oceanswave. -/
theorem speed_decreasing {k : ℕ} {r x y : ℝ} (r0 : 0 ≤ r) (hr : r^(k+1)=1-r)
    (rx : r ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) : speed k y ≤ speed k x := by
  have x0 := r0.trans rx
  have y0 := x0.trans xy
  have crit : 1 ≤ ((k:ℝ)+2)*r^(k+1) := by
    have bern := one_add_mul_sub_le_pow (by linarith : -1 ≤ r) (k+1)
    rw [hr] at bern ⊢
    push_cast at bern
    nlinarith only [bern]
  have powinc := (power_secant (k+1) x0 xy).1
  have hgrad : 1 ≤ v (k+1) x := by
    unfold v
    push_cast
    nlinarith only [crit, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 rx (k+1)) (show 0 ≤ (k:ℝ)+2 by positivity)]
  have hxy := mul_le_mul_of_nonneg_right hgrad (sub_nonneg.mpr xy)
  have core : y*(1-y^(k+1)) ≤ x*(1-x^(k+1)) := by
    rw [pow_succ y (k+1), pow_succ x (k+1)] at powinc
    linarith only [powinc,hxy]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg y0 (sub_nonneg.mpr (pow_le_one₀ y0 y1))) core k) (sq_nonneg _)

theorem boundsU {k : ℕ} {r s x y : ℝ} (r0 : 0 ≤ r) (hr : r^(k+1)=1-r)
    (rx : r ≤ x) (xy : x ≤ y) (ys : y ≤ s) (s1 : s ≤ 1) :
    speed k s*(y-x) ≤ U k y-U k x ∧ U k y-U k x ≤ (v k r)^2*(y-x) := by
  apply secant (UDeriv k) xy
  intro z hz
  constructor
  · exact speed_decreasing r0 hr (rx.trans hz.1) (hz.2.trans ys) s1
  · rw [← speed_at_fixed hr]
    exact speed_decreasing r0 hr le_rfl (rx.trans hz.1) (hz.2.trans (ys.trans s1))

/-- If the slope of U stays at least L up to s and U z ≤ s, its score
dominates a fixed positive multiple of the distance from the fixed point. -/
theorem initial_score {k : ℕ} {r s L w z : ℝ} (r0 : 0 ≤ r) (hr : r^(k+1)=1-r)
    (rw0 : r ≤ w) (rz : r ≤ z) (zs : z ≤ s) (s1 : s ≤ 1) (uzs : U k z ≤ s)
    (hL : 1 ≤ L) (ls : L ≤ speed k s) (lam : 1 ≤ (v k r)^2) :
    ((v k r)^2-1)*(L-1)^2*(z-r) ≤ score k w z := by
  let u := U k z
  let t := U k u
  have z0 := r0.trans rz
  have u0 : 0 ≤ u := r0.trans (Umem r0 hr ⟨rz,zs.trans s1⟩).1
  have ur : r ≤ u := (Umem r0 hr ⟨rz,zs.trans s1⟩).1
  have h1 := (boundsU r0 hr le_rfl rz zs s1).1
  rw [Ufixed hr] at h1
  have a : (L-1)*(z-r) ≤ u-z := by
    linarith only [h1,mul_le_mul_of_nonneg_right ls (sub_nonneg.mpr rz)]
  have zu : z ≤ u := by linarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr rz)]
  have h2 := (boundsU r0 hr rz zu uzs s1).1
  have b : (L-1)*(u-z) ≤ t-2*u+z := by
    linarith only [h2,mul_le_mul_of_nonneg_right ls (sub_nonneg.mpr zu)]
  have low : (L-1)^2*(z-r) ≤ t-2*u+z := by
    nlinarith only [b,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hL)]
  have cur : 0 ≤ t-2*u+z := le_trans (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr rz)) low
  have ut : u ≤ t := by linarith
  have up := (power_secant k u0 ut).1
  have down := (power_secant k z0 zu).2
  have sec : v k u*(t-2*u+z) ≤ t^(k+1)-2*u^(k+1)+z^(k+1) := by linarith only [up,down]
  have vr : 0 ≤ v k r := by unfold v; positivity
  have vw : v k r ≤ v k w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 rw0 _) (Nat.cast_nonneg _)
  have vu : v k r ≤ v k u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 ur _) (Nat.cast_nonneg _)
  have vv : (v k r)^2 ≤ v k w*v k u := by
    rw [pow_two]
    exact mul_le_mul vw vu vr (vr.trans vw)
  change _ ≤ v k w*(t^(k+1)-2*u^(k+1)+z^(k+1))-(t-2*u+z)
  nlinarith only [mul_le_mul_of_nonneg_left sec (vr.trans vw),mul_le_mul_of_nonneg_right vv cur,
    mul_le_mul_of_nonneg_left low (sub_nonneg.mpr lam)]

theorem tail_score {k : ℕ} {r w z : ℝ} (r0 : 0 ≤ r) (hr : r^(k+1)=1-r)
    (hw : w∈Icc r 1) (hz : z∈Icc r 1) :
    -(2*((k+1 : ℕ) : ℝ)+2) ≤ score k w z := by
  let u := U k z
  let t := U k u
  have hU : u∈Icc r 1 := Umem r0 hr hz
  have ht : t∈Icc r 1 := Umem r0 hr hU
  have z0 := r0.trans hz.1
  have u0 := r0.trans hU.1
  have t0 := r0.trans ht.1
  have nonneg : 0 ≤ v k w := by unfold v; positivity [r0.trans hw.1]
  have mx : v k w ≤ ((k+1 : ℕ) : ℝ) := by
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (r0.trans hw.1) hw.2)
  have lower : -2 ≤ t^(k+1)-2*u^(k+1)+z^(k+1) := by
    linarith only [pow_nonneg t0 (k+1),pow_nonneg z0 (k+1),pow_le_one₀ (n:=k+1) u0 hU.2]
  change _ ≤ v k w*(t^(k+1)-2*u^(k+1)+z^(k+1))-(t-2*u+z)
  linarith only [mul_le_mul_of_nonneg_left lower nonneg,mx,ht.2,hz.2,u0]

theorem iterate_upper {k : ℕ} {r z : ℝ} (r0 : 0 ≤ r) (hr : r^(k+1)=1-r)
    (hz : z∈Icc r 1) (n : ℕ) :
    (U k)^[n] z∈Icc r 1 ∧ (U k)^[n] z-r ≤ ((v k r)^2)^n*(z-r) := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    refine ⟨Umem r0 hr ih.1,?_⟩
    have e := (boundsU r0 hr le_rfl ih.1.1 ih.1.2 le_rfl).2
    rw [Ufixed hr] at e
    nlinarith only [e,mul_le_mul_of_nonneg_left ih.2 (sq_nonneg (v k r))]

/-- The score criterion reduces to one scalar inequality once a point s of
large derivative and a lower bound on the mass below U²(s) have been found. -/
theorem scalarBands {k : ℕ} {r s L : ℝ} (r0 : 0 < r) (hr : r^(k+1)=1-r)
    (rs : r < s) (s1 : s < 1) (hL : 1 < L) (ls : L ≤ speed k s)
    (hD : 1 < (v k r)^2)
    (mass : 4*((v k r)^2)^3*(2*((k+1:ℕ):ℝ)+2)*(1-U k (U k s)) <
      ((v k r)^2-1)*(L-1)^2*(U k (U k s)-r)^2) : Bands k := by
  let D := (v k r)^2
  let A := (D-1)*(L-1)^2
  let β := 2*((k+1:ℕ):ℝ)+2
  let V := U k (U k s)
  have Dpos : 0 < D := lt_trans zero_lt_one hD
  have Apos : 0 < A := mul_pos (sub_pos.mpr hD) (sq_pos_of_pos (sub_pos.mpr hL))
  have hβ : 0 < β := by dsimp [β]; positivity
  have h1 := (boundsU r0.le hr le_rfl rs.le (le_refl s) s1.le).1
  rw [Ufixed hr] at h1
  have su : s ≤ U k s := by
    nlinarith only [h1,mul_le_mul_of_nonneg_right (le_trans hL.le ls) (sub_nonneg.mpr rs.le)]
  have Usmem := Umem r0.le hr ⟨rs.le,s1.le⟩
  have sV : s ≤ V := su.trans (Umono k (r0.le.trans rs.le) su Usmem.2)
  have rV : r < V := lt_of_lt_of_le rs sV
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc rs.le (continuousU k).continuousOn
    (show s∈Icc (U k r) (U k s) from ⟨(Ufixed hr).le.trans rs.le,su⟩)
  have Vt : (U k)^[3] t = V := by change U k (U k (U k t)) = V; rw [et]
  have Vr : (U k)^[3] r = r := Function.iterate_fixed (Ufixed hr) _
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc ht.1 ((continuousU k).iterate 3).continuousOn
    (show (r+V)/2∈Icc ((U k)^[3] r) ((U k)^[3] t) by rw [Vr,Vt]; constructor <;> linarith)
  have ra : r < a := by
    apply lt_of_le_of_ne ha.1
    rintro rfl
    rw [Vr] at ea
    linarith
  have hsco {w z : ℝ} (w0 : r ≤ w) (rz : r ≤ z) (zt : z ≤ t) :
      A*(z-r) ≤ score k w z := by
    apply initial_score r0.le hr w0 rz (zt.trans ht.2) s1.le _ hL.le ls hD.le
    exact (Umono k (r0.le.trans rz) zt (ht.2.trans s1.le)).trans et.le
  refine ⟨r,a,t,t,A*(a-r),β,r0,hr,ra.le,ha.2,le_rfl,lt_of_le_of_lt ht.2 s1,
    mul_pos Apos (sub_pos.mpr ra),hβ,?_,?_,?_,?_⟩
  · intro w hw z hz
    exact (mul_nonneg Apos.le (sub_nonneg.mpr hz.1)).trans (hsco hw.1 hz.1 hz.2)
  · intro w hw z hz
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.1 r) Apos.le).trans
      (hsco hw.1 (ra.le.trans hz.1) hz.2)
  · intro w hw z hz
    exact tail_score r0.le hr hw ⟨ht.1.trans hz.1,hz.2⟩
  · rw [Vt,ea]
    have d := (iterate_upper r0.le hr ⟨ra.le,ha.2.trans (ht.2.trans s1.le)⟩ 3).2
    rw [ea] at d
    change (r+V)/2-r ≤ D^3*(a-r) at d
    change 4*D^3*β*(1-V) < A*(V-r)^2 at mass
    apply (mul_lt_mul_iff_left₀ (show 0 < D^3 by positivity)).mp
    nlinarith only [mass,mul_le_mul_of_nonneg_right d (mul_nonneg Apos.le (sub_nonneg.mpr rV.le))]

end MinimaxBands

namespace MinimaxBands

open Set

/-- Fixed-point interval arithmetic. Each nonlinear operation is followed by
outward rounding to a multiple of 2⁻⁵⁰ before the next power is evaluated. -/
def down (x : ℚ) : ℚ := (⌊x*1125899906842624⌋ : ℤ)/1125899906842624
def up (x : ℚ) : ℚ := (⌈x*1125899906842624⌉ : ℤ)/1125899906842624

theorem down_le (x : ℚ) : down x ≤ x := by
  exact (div_le_iff₀ (by norm_num)).mpr (Int.floor_le _)
theorem le_up (x : ℚ) : x ≤ up x := by
  exact (le_div_iff₀ (by norm_num)).mpr (Int.le_ceil _)
theorem down_nonneg {x : ℚ} (h : 0 ≤ x) : 0 ≤ down x := by
  apply div_nonneg _ (by norm_num)
  exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg h (by norm_num : (0:ℚ) ≤ 1125899906842624)))
theorem up_le_one {x : ℚ} (h : x ≤ 1) : up x ≤ 1 := by
  apply (div_le_one (by norm_num)).mpr
  have e : ⌈x*1125899906842624⌉ ≤ (1125899906842624:ℤ) := Int.ceil_le.mpr (by push_cast; linarith)
  exact_mod_cast e

abbrev Qunit := Icc (0:ℚ) 1
theorem qpow {x : ℚ} (h : x∈Qunit) (n : ℕ) : x^n∈Qunit :=
  ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩
theorem qdown {x : ℚ} (h : x∈Qunit) : down x∈Qunit :=
  ⟨down_nonneg h.1,(down_le _).trans h.2⟩
theorem qup {x : ℚ} (h : x∈Qunit) : up x∈Qunit :=
  ⟨h.1.trans (le_up _),up_le_one h.2⟩
theorem qflip {x : ℚ} (h : x∈Qunit) : 1-x∈Qunit :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
theorem castUnit {q : ℚ} (h : q∈Qunit) : (q:ℝ)∈Icc (0:ℝ) 1 :=
  ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

def UL (k : ℕ) (q : ℚ) : ℚ := 1-up ((1-down (q^(k+1)))^(k+1))
def UH (k : ℕ) (q : ℚ) : ℚ := 1-down ((1-up (q^(k+1)))^(k+1))

theorem ULmem (k : ℕ) : MapsTo (UL k) Qunit Qunit :=
  fun _ hx => qflip (qup (qpow (qflip (qdown (qpow hx _))) _))
theorem UHmem (k : ℕ) : MapsTo (UH k) Qunit Qunit :=
  fun _ hx => qflip (qdown (qpow (qflip (qup (qpow hx _))) _))

theorem ULle (k : ℕ) {x : ℚ} (hx : x∈Qunit) : UL k x ≤ U k x := by
  apply sub_le_sub_left _ 1
  apply le_trans _ (le_up _)
  exact pow_le_pow_left₀ (qflip (qpow hx _)).1 (sub_le_sub_left (down_le _) 1) _
theorem UleH (k : ℕ) {x : ℚ} (hx : x∈Qunit) : U k x ≤ UH k x := by
  apply sub_le_sub_left _ 1
  apply le_trans (down_le _) _
  exact pow_le_pow_left₀ (qflip (qup (qpow hx _))).1 (sub_le_sub_left (le_up _) 1) _

theorem castU (k : ℕ) (q : ℚ) : ((U k q : ℚ):ℝ)=U k (q:ℝ) := by simp [U]
theorem castV (k : ℕ) (q : ℚ) : ((v k q : ℚ):ℝ)=v k (q:ℝ) := by simp [v]
theorem castSpeed (k : ℕ) (q : ℚ) : ((speed k q : ℚ):ℝ)=speed k (q:ℝ) := by simp [speed]

theorem iterBox (k : ℕ) {l h : ℚ} {x : ℝ} (hl : l∈Qunit) (hh : h∈Qunit)
    (lx : (l:ℝ) ≤ x) (xh : x ≤ (h:ℝ)) (n : ℕ) :
    (((UL k)^[n] l : ℚ):ℝ) ≤ (U k)^[n] x ∧ (U k)^[n] x ≤ (((UH k)^[n] h : ℚ):ℝ) := by
  induction n with
  | zero => exact ⟨lx,xh⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have lp := (ULmem k).iterate n hl
    have hp := (UHmem k).iterate n hh
    have b1 := Umono k (castUnit lp).1 ih.1 (ih.2.trans (castUnit hp).2)
    have b2 := Umono k ((castUnit lp).1.trans ih.1) ih.2 (castUnit hp).2
    have lo := ULle k lp
    have hi := UleH k hp
    rw [← castU] at b1 b2
    exact ⟨le_trans (by exact_mod_cast lo) b1,b2.trans (by exact_mod_cast hi)⟩

def wLower (k : ℕ) (q : ℚ) : ℚ := (k+1:ℕ)*down (q^k)
def wUpper (k : ℕ) (q : ℚ) : ℚ := (k+1:ℕ)*up (q^k)
def dLower (k : ℕ) (q : ℚ) : ℚ := down ((wLower k q)^2)
def dUpper (k : ℕ) (q : ℚ) : ℚ := up ((wUpper k q)^2)
def lowerSpeed (k : ℕ) (q : ℚ) : ℚ :=
  ((k+1:ℕ):ℚ)^2 * down ((down (q*(1-up (q^(k+1)))))^k)

theorem speedBound (k : ℕ) {q : ℚ} (qh : q∈Qunit) : (lowerSpeed k q : ℝ) ≤ speed k (q:ℝ) := by
  rw [← castSpeed]
  suffices lowerSpeed k q ≤ speed k q by exact_mod_cast this
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (down_le _).trans
  apply pow_le_pow_left₀ (down_nonneg (mul_nonneg qh.1 (qflip (qup (qpow qh _))).1))
  exact (down_le _).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_up _) _) qh.1)

theorem vmono (k : ℕ) {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) : v k x ≤ v k y :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0 xy _) (Nat.cast_nonneg _)

theorem wBounds (k : ℕ) {l h : ℚ} {x : ℝ} (hl : l∈Qunit) (lx : (l:ℝ) ≤ x) (xh : x ≤ (h:ℝ)) :
    (wLower k l : ℝ) ≤ v k x ∧ v k x ≤ (wUpper k h : ℝ) := by
  have a : wLower k l ≤ v k l := mul_le_mul_of_nonneg_left (down_le _) (Nat.cast_nonneg _)
  have b : v k h ≤ wUpper k h := mul_le_mul_of_nonneg_left (le_up _) (Nat.cast_nonneg _)
  have lo := vmono k (castUnit hl).1 lx
  have hi := vmono k ((castUnit hl).1.trans lx) xh
  rw [← castV] at lo hi
  exact ⟨le_trans (by exact_mod_cast a) lo,hi.trans (by exact_mod_cast b)⟩

theorem dBounds (k : ℕ) {l h : ℚ} {x : ℝ} (hl : l∈Qunit) (lx : (l:ℝ) ≤ x) (xh : x ≤ (h:ℝ)) :
    (dLower k l : ℝ) ≤ (v k x)^2 ∧ (v k x)^2 ≤ (dUpper k h : ℝ) := by
  obtain ⟨a,b⟩ := wBounds k hl lx xh
  have q0 : 0 ≤ wLower k l := mul_nonneg (Nat.cast_nonneg _) (down_nonneg (pow_nonneg hl.1 k))
  have m0 : (0:ℝ) ≤ wLower k l := by exact_mod_cast q0
  have lo : dLower k l ≤ (wLower k l)^2 := down_le _
  have hi : (wUpper k h)^2 ≤ dUpper k h := le_up _
  exact ⟨(by exact_mod_cast lo : (dLower k l : ℝ) ≤ (wLower k l : ℝ)^2) |>.trans (pow_le_pow_left₀ m0 a 2),
    (pow_le_pow_left₀ (m0.trans a) b 2).trans (by exact_mod_cast hi)⟩

theorem rootBox (k : ℕ) {l h : ℚ} (lh : l ≤ h)
    (a : l^(k+1)+l ≤ 1) (b : 1 ≤ h^(k+1)+h) :
    ∃ r : ℝ, r∈Icc (l:ℝ) (h:ℝ) ∧ r^(k+1)=1-r := by
  let f := fun z : ℝ => z^(k+1)+z
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc (show (l:ℝ) ≤ (h:ℝ) by exact_mod_cast lh)
    (show ContinuousOn f _ from (show Continuous f by dsimp [f]; fun_prop).continuousOn)
    (show (1:ℝ)∈Icc (f l) (f h) from ⟨by dsimp [f];exact_mod_cast a,by dsimp [f];exact_mod_cast b⟩)
  change r^(k+1)+r=1 at er
  exact ⟨r,hr,by linarith only [er]⟩

end MinimaxBands

namespace MinimaxBands

open Set

/-- The dyadic bracket and one evaluation point suffice to certify a
branching factor whenever the derivative criterion is strong enough. -/
def middleCheck (k : ℕ) (l h s : ℚ) : Bool := decide (
  0 < l ∧ l ≤ h ∧ h < s ∧ s < 1 ∧
  l^(k+1)+l ≤ 1 ∧ 1 ≤ h^(k+1)+h ∧
  1 < dLower k l ∧ 1 < lowerSpeed k s ∧ h < (UL k)^[2] s ∧
  4*(dUpper k h)^3*(2*((k+1:ℕ):ℚ)+2)*(1-(UL k)^[2] s) <
    (dLower k l-1)*(lowerSpeed k s-1)^2*((UL k)^[2] s-h)^2)

theorem mass_mono {D Dl Dh β V P L r h : ℝ}
    (dl1 : 1 < Dl) (ld : Dl ≤ D) (dh : D ≤ Dh) (β0 : 0 ≤ β)
    (pv : P ≤ V) (v1 : V ≤ 1) (rh : r ≤ h) (hp : h ≤ P)
    (cost : 4*Dh^3*β*(1-P)<(Dl-1)*(L-1)^2*(P-h)^2) :
    4*D^3*β*(1-V)<(D-1)*(L-1)^2*(V-r)^2 := by
  have D0 : 0 ≤ D := le_trans (le_trans zero_le_one dl1.le) ld
  have Dh0 := D0.trans dh
  have gain0 : 0 ≤ (D-1)*(L-1)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have left : 4*D^3*β*(1-V) ≤ 4*Dh^3*β*(1-P) := by
    gcongr
  apply lt_of_le_of_lt left
  apply lt_of_lt_of_le cost
  gcongr

theorem middle_sound (k : ℕ) (l h s : ℚ) (hc : middleCheck k l h s = true) : Bands k := by
  unfold middleCheck at hc
  obtain ⟨l0,lh,hs,s1,fl,fh,dl1,sl1,hp,cost⟩ := of_decide_eq_true hc
  have lmem : l∈Qunit := ⟨l0.le,lh.trans (hs.le.trans s1.le)⟩
  have smem : s∈Qunit := ⟨l0.le.trans (lh.trans hs.le),s1.le⟩
  obtain ⟨r,hr,er⟩ := rootBox k lh fl fh
  have r0 := lt_of_lt_of_le (show (0:ℝ) < (l:ℝ) by exact_mod_cast l0) hr.1
  have rs := lt_of_le_of_lt hr.2 (show (h:ℝ) < s by exact_mod_cast hs)
  have s1' : (s:ℝ) < 1 := by exact_mod_cast s1
  obtain ⟨ld,dh⟩ := dBounds k lmem hr.1 hr.2
  have D1 : (1:ℝ) < dLower k l := by exact_mod_cast dl1
  have L1 : (1:ℝ) < lowerSpeed k s := by exact_mod_cast sl1
  have Vlo := (iterBox k smem smem (le_refl (s:ℝ)) le_rfl 2).1
  change (((UL k)^[2] s : ℚ):ℝ) ≤ U k (U k (s:ℝ)) at Vlo
  have Vm := (Umem r0.le er (Umem r0.le er ⟨rs.le,s1'.le⟩)).2
  apply scalarBands r0 er rs s1' L1 (speedBound k smem) (lt_of_lt_of_le D1 ld)
  apply mass_mono D1 ld dh (by positivity) Vlo Vm hr.2 (show (h:ℝ) ≤ (((UL k)^[2] s : ℚ):ℝ) by exact_mod_cast hp.le)
  exact_mod_cast cost

end MinimaxBands

namespace MinimaxBands

open Set

def boxA (k : ℕ) (l h : ℚ) : ℚ :=
  down (((UL k)^[2] l)^(k+1))-2*up ((UH k h)^(k+1))+down (l^(k+1))
def boxB (k : ℕ) (l h : ℚ) : ℚ := (UH k)^[2] h-2*UL k l+h
def boxTest (k : ℕ) (m g l h : ℚ) : Bool := decide (
  g ≤ m*boxA k l h-boxB k l h ∧ g ≤ ((k+1:ℕ):ℚ)*boxA k l h-boxB k l h)

/-- A subdivision stops as soon as one affine bound certifies the entire cell. -/
def boxCheck (k : ℕ) (m g : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, l, h => boxTest k m g l h
  | d+1, l, h => boxTest k m g l h ||
      (boxCheck k m g d l ((l+h)/2) && boxCheck k m g d ((l+h)/2) h)

theorem lowerPower {q : ℚ} {x : ℝ} (q0 : 0 ≤ q) (qx : (q:ℝ) ≤ x) (n : ℕ) :
    (down (q^n) : ℝ) ≤ x^n := by
  have h : (down (q^n) : ℝ) ≤ (q:ℝ)^n := by exact_mod_cast down_le (q^n)
  exact h.trans (pow_le_pow_left₀ (by exact_mod_cast q0) qx _)
theorem upperPower {q : ℚ} {x : ℝ} (x0 : 0 ≤ x) (xq : x ≤ (q:ℝ)) (n : ℕ) :
    x^n ≤ (up (q^n) : ℝ) := by
  have h : (q:ℝ)^n ≤ (up (q^n) : ℝ) := by exact_mod_cast le_up (q^n)
  exact (pow_le_pow_left₀ x0 xq _).trans h

theorem boxTest_sound (k : ℕ) {m g l h : ℚ} {w z : ℝ}
    (hl : l∈Qunit) (hh : h∈Qunit) (lz : (l:ℝ) ≤ z) (zh : z ≤ (h:ℝ))
    (wm : (m:ℝ) ≤ v k w) (w0 : 0 ≤ v k w) (wc : v k w ≤ ((k+1:ℕ):ℝ))
    (test : boxTest k m g l h = true) : (g:ℝ) ≤ score k w z := by
  unfold boxTest at test
  obtain ⟨goodL,goodH⟩ := of_decide_eq_true test
  obtain ⟨lo1,hi1⟩ := iterBox k hl hh lz zh 1
  obtain ⟨lo2,hi2⟩ := iterBox k hl hh lz zh 2
  change (UL k l : ℝ) ≤ U k z at lo1
  change U k z ≤ (UH k h : ℝ) at hi1
  change (((UL k)^[2] l : ℚ):ℝ) ≤ U k (U k z) at lo2
  change U k (U k z) ≤ (((UH k)^[2] h : ℚ):ℝ) at hi2
  have p0 := lowerPower hl.1 lz (k+1)
  have p1 := upperPower ((castUnit (ULmem k hl)).1.trans lo1) hi1 (k+1)
  have p2 := lowerPower (((ULmem k).iterate 2 hl).1) lo2 (k+1)
  let A := (boxA k l h : ℝ)
  let B := (boxB k l h : ℝ)
  have qa : A ≤ (U k (U k z))^(k+1)-2*(U k z)^(k+1)+z^(k+1) := by
    dsimp only [A,boxA]
    push_cast
    linarith only [p0,p1,p2]
  have qb : U k (U k z)-2*U k z+z ≤ B := by
    dsimp only [B,boxB]
    push_cast
    linarith only [hi2,lo1,zh]
  have gl : (g:ℝ) ≤ (m:ℝ)*A-B := by dsimp only [A,B]; exact_mod_cast goodL
  have gh : (g:ℝ) ≤ ((k+1:ℕ):ℝ)*A-B := by dsimp only [A,B]; exact_mod_cast goodH
  have aux : (g:ℝ) ≤ v k w*A-B := by
    by_cases sign : 0 ≤ A
    · linarith only [gl,mul_le_mul_of_nonneg_right wm sign]
    · linarith only [gh,mul_le_mul_of_nonpos_right wc (le_of_not_ge sign)]
  unfold score
  linarith only [aux,mul_le_mul_of_nonneg_left qa w0,qb]

theorem boxCheck_sound (k d : ℕ) {m g : ℚ} {w z : ℝ}
    (wm : (m:ℝ) ≤ v k w) (w0 : 0 ≤ v k w) (wc : v k w ≤ ((k+1:ℕ):ℝ)) :
    ∀ {l h : ℚ}, l∈Qunit → h∈Qunit → (l:ℝ) ≤ z → z ≤ (h:ℝ) →
      boxCheck k m g d l h = true → (g:ℝ) ≤ score k w z := by
  induction d with
  | zero =>
    intro l h hl hh lz zh ok
    exact boxTest_sound k hl hh lz zh wm w0 wc ok
  | succ d ih =>
    intro l h hl hh lz zh ok
    change (_ || _) = true at ok
    rcases Bool.or_eq_true_iff.mp ok with direct | halves
    · exact boxTest_sound k hl hh lz zh wm w0 wc direct
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp halves
    have hm : (l+h)/2∈Qunit := ⟨by linarith only [hl.1,hh.1],by linarith only [hl.2,hh.2]⟩
    rcases le_total z (((l+h)/2 : ℚ):ℝ) with zl | zr
    · exact ih hl hm lz zl left
    · exact ih hm hh zr zh right

end MinimaxBands

namespace MinimaxBands

open Set

/-- Six small branching factors use the score itself on a dyadic subdivision.
On the initial interval the secant theorem covers its zero at the fixed point. -/
def smallCheck (k : ℕ) (l h e a b t γ : ℚ) : Bool :=
  decide (0 < l ∧ l ≤ h ∧ h < e ∧ e ≤ a ∧ a ≤ b ∧ b ≤ t ∧ t < 1 ∧ 0 < γ ∧
    l^(k+1)+l ≤ 1 ∧ 1 ≤ h^(k+1)+h ∧ 1 ≤ dLower k l ∧
    e ≤ UH k e ∧ 1 ≤ lowerSpeed k (UH k e) ∧
    (2*((k+1:ℕ):ℚ)+2)*(1-(UL k)^[3] t) < γ*((UL k)^[3] b-(UH k)^[3] a)) &&
  ((boxCheck k (wLower k l) 0 8 e a && boxCheck k (wLower k l) γ 8 a b) &&
    boxCheck k (wLower k l) 0 8 b t)

theorem small_sound (k : ℕ) (l h e a b t γ : ℚ) (ok : smallCheck k l h e a b t γ = true) :
    Bands k := by
  change (_ && _) = true at ok
  obtain ⟨facts,checks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨l0,lh,he,ea,ab,bt,t1,g0,fl,fh,dl,eu,sl,mass⟩ := of_decide_eq_true facts
  obtain ⟨firstTwo,last⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨first,middle⟩ := Bool.and_eq_true_iff.mp firstTwo
  have allmem {q : ℚ} (lq : l ≤ q) (qt : q ≤ t) : q∈Qunit :=
    ⟨l0.le.trans lq,qt.trans t1.le⟩
  have lmem := allmem (le_refl l) (by linarith : l ≤ t)
  have emem := allmem (by linarith : l ≤ e) (by linarith)
  have amem := allmem (by linarith : l ≤ a) (by linarith)
  have bmem := allmem (by linarith : l ≤ b) bt
  have tmem := allmem (by linarith : l ≤ t) (le_refl t)
  obtain ⟨r,hr,er⟩ := rootBox k lh fl fh
  have r0 := lt_of_lt_of_le (show (0:ℝ) < l by exact_mod_cast l0) hr.1
  have re := lt_of_le_of_lt hr.2 (show (h:ℝ) < e by exact_mod_cast he)
  have Dgood := (le_trans (by exact_mod_cast dl : (1:ℝ) ≤ dLower k l) (dBounds k lmem hr.1 hr.2).1)
  have slope := le_trans (by exact_mod_cast sl : (1:ℝ) ≤ lowerSpeed k (UH k e)) (speedBound k (UHmem k emem))
  have eg : (e:ℝ) ≤ a := by exact_mod_cast ea
  have bg : (b:ℝ) ≤ t := by exact_mod_cast bt
  have pos : (0:ℝ) < γ := by exact_mod_cast g0
  let β : ℝ := 2*((k+1:ℕ):ℝ)+2
  have bw {w : ℝ} (hw : w∈Icc r 1) :
      (wLower k l : ℝ) ≤ v k w ∧ 0 ≤ v k w ∧ v k w ≤ ((k+1:ℕ):ℝ) := by
    have wnon := r0.le.trans hw.1
    refine ⟨(wBounds k (h:=1) lmem (hr.1.trans hw.1) (by exact_mod_cast hw.2)).1,?_,?_⟩
    · unfold v; positivity
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ wnon hw.2)
  refine ⟨r,(a:ℝ),(b:ℝ),(t:ℝ),(γ:ℝ),β,r0,er,re.le.trans eg,by exact_mod_cast ab,bg,
    by exact_mod_cast t1,pos,by dsimp [β];positivity,?_,?_,?_,?_⟩
  · intro w hw z hz
    obtain ⟨wl,w0,wc⟩ := bw hw
    rcases le_total z (e:ℝ) with ze | ez
    · have uz := (iterBox k lmem emem (hr.1.trans hz.1) ze 1).2
      have eb : (e:ℝ) ≤ (UH k e:ℝ) := by exact_mod_cast eu
      have init := initial_score r0.le er hw.1 hz.1 (ze.trans eb) (castUnit (UHmem k emem)).2
        uz (le_refl (1:ℝ)) slope Dgood
      simpa using init
    rcases le_total z (a:ℝ) with za | az
    · exact_mod_cast boxCheck_sound k 8 wl w0 wc emem amem ez za first
    rcases le_total z (b:ℝ) with zb | bz
    · exact pos.le.trans (boxCheck_sound k 8 wl w0 wc amem bmem az zb middle)
    · exact_mod_cast boxCheck_sound k 8 wl w0 wc bmem tmem bz hz.2 last
  · intro w hw z hz
    obtain ⟨wl,w0,wc⟩ := bw hw
    exact boxCheck_sound k 8 wl w0 wc amem bmem hz.1 hz.2 middle
  · intro w hw z hz
    exact tail_score r0.le er hw ⟨(re.le.trans (eg.trans ((by exact_mod_cast ab : (a:ℝ) ≤ b).trans bg))).trans hz.1,hz.2⟩
  · have tl := (iterBox k tmem tmem (le_refl (t:ℝ)) le_rfl 3).1
    have bl := (iterBox k bmem bmem (le_refl (b:ℝ)) le_rfl 3).1
    have ah := (iterBox k amem amem (le_refl (a:ℝ)) le_rfl 3).2
    have exactmass : β*(1-(((UL k)^[3] t : ℚ):ℝ)) <
        (γ:ℝ)*((((UL k)^[3] b : ℚ):ℝ)-(((UH k)^[3] a : ℚ):ℝ)) := by
      dsimp [β];exact_mod_cast mass
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left tl 1) (by dsimp [β];positivity))
      (lt_of_lt_of_le exactmass (mul_le_mul_of_nonneg_left (sub_le_sub bl ah) pos.le))

end MinimaxBands
namespace MinimaxBands

def dyadic (i : ℕ) : ℚ := i/1125899906842624

def middleTable : Array (ℕ × ℕ × ℕ) := #[
  (940215416408682,940215416408683,1002877878097938),
  (950707099005080,950707099005081,1008440298363583),
  (959886770028158,959886770028159,1013524160760596),
  (967999956560651,967999956560652,1018178657609026),
  (975232738330265,975232738330266,1022450642148426),
  (981729030385858,981729030385859,1025902824032393),
  (987602096595772,987602096595773,1029570780976354),
  (992942441205989,992942441205990,1032553934946314),
  (997823352753697,997823352753698,1035349177529408),
  (1002304883547723,1002304883547724,1037972482351374),
  (1006436761000851,1006436761000852,1040775705244516),
  (1010260553827109,1010260553827110,1042119160298266),
  (1013811308392300,1013811308392301,1043421877497099),
  (1017118801780881,1017118801780882,1044682221914193),
  (1020208513273800,1020208513273801,1046188177955324),
  (1023102386023769,1023102386023770,1047353674967007),
  (1025819430400223,1025819430400224,1048747189015958),
  (1028376206440480,1028376206440481,1050083341064049),
  (1030787212993246,1030787212993247,1051113715818402),
  (1033065204127744,1033065204127745,1052352215849388),
  (1035221448322854,1035221448322855,1053541615903538),
  (1037265942256374,1037265942256375,1054684617925175),
  (1039207588286278,1039207588286279,1055783763903195),
  (1041054342679676,1041054342679677,1056841439854019),
  (1042813340110573,1042813340110574,1057859881919722),
  (1044490998780392,1044490998780393,1058841183698016),
  (1046093109619852,1046093109619853,1059787304202823),
  (1047624912338408,1047624912338409,1060896022497114),
  (1049091160547967,1049091160547968,1061772700907190),
  (1050496177764259,1050496177764260,1062619593640045),
  (1051843905754769,1051843905754770,1063438183417638),
  (1053137946436210,1053137946436211,1064408161401338),
  (1054381598311856,1054381598311857,1065170659820732),
  (1055577888267919,1055577888267920,1066079148216238),
  (1056729599409804,1056729599409805,1066791154827708),
  (1057839295506559,1057839295506560,1067481302348613),
  (1058909342519930,1058909342519931,1068310547513205),
  (1059941927618998,1059941927618999,1068957137257777),
  (1060939076019176,1060939076019177,1069738339086096),
  (1061902665932851,1061902665932852,1070345385622226),
  (1062834441876133,1062834441876134,1071082862845048),
  (1063736026540452,1063736026540453,1071798313349176),
  (1064608931407816,1064608931407817,1072351457629962),
  (1065454566263348,1065454566263349,1073028841767514),
  (1066274247737525,1066274247737526,1073550611708445),
  (1067069206992545,1067069206992546,1074193090337148),
  (1067840596651999,1067840596652000,1074686082656503),
  (1068589497060015,1068589497060016,1075296468774996),
  (1069316921944970,1069316921944971,1075890507953276),
  (1070023823553306,1070023823553307,1076343803323643),
  (1070711097310856,1070711097310857,1076909496907843),
  (1071379586062036,1071379586062037,1077460688800332),
  (1072030083931165,1072030083931166,1077878886855883),
  (1072663339844956,1072663339844957,1078404907427896),
  (1073280060750594,1073280060750595,1078917996317915),
  (1073880914559927,1073880914559928,1079305003739617),
  (1074466532846752,1074466532846753,1079795629322536),
  (1075037513321235,1075037513321236,1080274668105122),
  (1075594422102788,1075594422102789,1080742545119524),
  (1076137795810465,1076137795810466,1081092725739406),
  (1076668143487851,1076668143487852,1081541198837834),
  (1077185948377665,1077185948377666,1081979612471146),
  (1077691669559678,1077691669559679,1082408317191726),
  (1078185743464169,1078185743464170,1082726642973387),
  (1078668585271894,1078668585271895,1083138461779907),
  (1079140590210454,1079140590210455,1083541484383050),
  (1079602134755951,1079602134755952,1083936002718513),
  (1080053577747973,1080053577747974,1084226579051816),
  (1080495261425178,1080495261425179,1084606303980219),
  (1080927512388019,1080927512388020,1084978287344702),
  (1081350642494596,1081350642494597,1085342774407192),
  (1081764949695000,1081764949695001,1085699999928440),
  (1082170718809086,1082170718809087,1085960470131803),
  (1082568222252105,1082568222252106,1086305064369494),
  (1082957720712281,1082957720712282,1086643012701551),
  (1083339463784014,1083339463784015,1086974514319789),
  (1083713690560093,1083713690560094,1087299760344320),
  (1084080630186014,1084080630186015,1087534489312900),
  (1084440502379205,1084440502379206,1087848857541548),
  (1084793517915749,1084793517915750,1088157472974624),
  (1085139879086980,1085139879086981,1088460499217788),
  (1085479780128106,1085479780128107,1088758093584069),
  (1085813407620859,1085813407620860,1088970633387563),
  (1086140940872006,1086140940872007,1089258787960585),
  (1086462552269399,1086462552269400,1089541925646039),
  (1086778407617117,1086778407617118,1089820182185826),
  (1087088666451128,1087088666451129,1090093688353399),
  (1087393482336795,1087393482336796,1090362570182333),
  (1087693003149423,1087693003149424,1090626949182270),
  (1087987371339001,1087987371339002,1090813070705645),
  (1088276724180141,1088276724180142,1091069632695537),
  (1088561194008213,1088561194008214,1091322013439143),
  (1088840908442531,1088840908442532,1091570318830343),
  (1089115990597442,1089115990597443,1091814651133966),
  (1089386559282067,1089386559282068,1092055109142176),
  (1089652729189404,1089652729189405,1092291788322772),
  (1089914611075470,1089914611075471,1092455990540162),
  (1090172311929063,1090172311929064,1092686118736546),
  (1090425935132748,1090425935132749,1092912721426791),
  (1090675580615572,1090675580615573,1093135882535491),
  (1090921344998016,1090921344998017,1093355683283195),
  (1091163321729633,1091163321729634,1093572202295994),
  (1091401601219818,1091401601219819,1093785515709784),
  (1091636270962089,1091636270962090,1093995697269478),
  (1091867415652271,1091867415652272,1094139090374080),
  (1092095117300925,1092095117300926,1094343852708679),
  (1092319455340344,1092319455340345,1094545679335838),
  (1092540506726428,1092540506726429,1094744635650132),
  (1092758346035727,1092758346035728,1094940785074086),
  (1092973045557908,1092973045557909,1095134189133002),
  (1093184675383908,1093184675383909,1095324907526386),
  (1093393303489997,1093393303489998,1095512998196130),
  (1093598995817988,1093598995817989,1095698517391638),
  (1093801816351780,1093801816351781,1095822705198616),
  (1094001827190450,1094001827190451,1096003785480749),
  (1094199088618054,1094199088618055,1096182444208278),
  (1094393659170331,1094393659170332,1096358731687177),
  (1094585595698453,1094585595698454,1096532696808375),
  (1094774953429983,1094774953429984,1096704387097861),
  (1094961786027183,1094961786027184,1096873848764649),
  (1095146145642801,1095146145642802,1097041126746724),
  (1095328082973469,1095328082973470,1097206264755054),
  (1095507647310833,1095507647310834,1097369305315762),
  (1095684886590516,1095684886590517,1097476151059588),
  (1095859847439037,1095859847439038,1097635581639195),
  (1096032575218778,1096032575218779,1097793028302883),
  (1096203114071085,1096203114071086,1097948529394869),
  (1096371506957614,1096371506957615,1098102122255759),
  (1096537795699980,1096537795699981,1098253843255622),
  (1096702021017816,1096702021017817,1098403727825756),
  (1096864222565294,1096864222565295,1098551810489197),
  (1097024438966198,1097024438966199,1098698124890040),
  (1097182707847599,1097182707847600,1098842703821618),
  (1097339065872219,1097339065872220,1098985579253593),
  (1097493548769516,1097493548769517,1099077027196810),
  (1097646191365579,1097646191365580,1099216980970540),
  (1097797027611856,1097797027611857,1099355316698472),
  (1097946090612796,1097946090612797,1099492063429736),
  (1098093412652433,1098093412652434,1099627249507118),
  (1098239025219964,1098239025219965,1099760902588697),
  (1098382959034377,1098382959034378,1099893049668673),
  (1098525244068151,1098525244068152,1100023717097440),
  (1098665909570083,1098665909570084,1100152930600926),
  (1098804984087278,1098804984087279,1100280715299234),
  (1098942495486326,1098942495486327,1100407095724613),
  (1099078470973721,1099078470973722,1100532095838782),
  (1099212937115536,1099212937115537,1100655739049650),
  (1099345919856393,1099345919856394,1100778048227434),
  (1099477444537758,1099477444537759,1100854016302357),
  (1099607535915586,1099607535915587,1100974048210559),
  (1099736218177351,1099736218177352,1101092807271898),
  (1099863514958470,1099863514958471,1101210314441100),
  (1099989449358162,1099989449358163,1101326590205614),
  (1100114043954761,1100114043954762,1101441654598742),
  (1100237320820496,1100237320820497,1101555527212321),
  (1100359301535772,1100359301535773,1101668227208980),
  (1100480007202963,1100480007202964,1101779773333983),
  (1100599458459737,1100599458459738,1101890183926688),
  (1100717675491944,1100717675491945,1101999476931613),
  (1100834678046059,1100834678046060,1102107669909154),
  (1100950485441226,1100950485441227,1102214780045941),
  (1101065116580896,1101065116580897,1102320824164859),
  (1101178589964086,1101178589964087,1102425818734755),
  (1101290923696274,1101290923696275,1102488934756065),
  (1101402135499936,1101402135499937,1102592147211231),
  (1101512242724743,1101512242724744,1102694354190022),
  (1101621262357440,1101621262357441,1102795570895095),
  (1101729211031396,1101729211031397,1102895812217734),
  (1101836105035862,1101836105035863,1102995092745889),
  (1101941960324935,1101941960324936,1103093426771956),
  (1102046792526237,1102046792526238,1103190828300329),
  (1102150616949328,1102150616949329,1103287311054708),
  (1102253448593854,1102253448593855,1103382888485191),
  (1102355302157447,1102355302157448,1103477573775148),
  (1102456192043382,1102456192043383,1103571379847886),
  (1102556132367997,1102556132367998,1103664319373113),
  (1102655136967891,1102655136967892,1103756404773211),
  (1102753219406905,1102753219406906,1103847648229320),
  (1102850392982893,1102850392982894,1103938061687241),
  (1102946670734283,1102946670734284,1104027656863168),
  (1103042065446459,1103042065446460,1104116445249248),
  (1103136589657938,1103136589657939,1104167742837705),
  (1103230255666375,1103230255666376,1104255170338265),
  (1103323075534386,1103323075534387,1104341821793695),
  (1103415061095211,1103415061095212,1104427707892028),
  (1103506223958198,1103506223958199,1104512839121892),
  (1103596575514144,1103596575514145,1104597225777197),
  (1103686126940473,1103686126940474,1104680877961690),
  (1103774889206269,1103774889206270,1104763805593385),
  (1103862873077168,1103862873077169,1104846018408863),
  (1103950089120108,1103950089120109,1104927525967460),
  (1104036547707948,1104036547707949,1105008337655327),
  (1104122259023958,1104122259023959,1105088462689391),
  (1104207233066182,1104207233066183,1105167910121198),
  (1104291479651679,1104291479651680,1105246688840651),
  (1104375008420653,1104375008420654,1105324807579653),
  (1104457828840462,1104457828840463,1105402274915642),
  (1104539950209522,1104539950209523,1105479099275039),
  (1104621381661105,1104621381661106,1105555288936596),
  (1104702132167032,1104702132167033,1105630852034661),
  (1104782210541266,1104782210541267,1105705796562352),
  (1104861625443414,1104861625443415,1105747189718656),
  (1104940385382126,1104940385382127,1105821098731019),
  (1105018498718415,1105018498718416,1105894410535648),
  (1105095973668880,1105095973668881,1105967132617346),
  (1105172818308847,1105172818308848,1106039272333836),
  (1105249040575434,1105249040575435,1106110836918485),
  (1105324648270521,1105324648270522,1106181833482949),
  (1105399649063662,1105399649063663,1106252269019759),
  (1105474050494904,1105474050494905,1106322150404832),
  (1105547859977547,1105547859977548,1106391484399924),
  (1105621084800825,1105621084800826,1106460277655021),
  (1105693732132521,1105693732132522,1106528536710667),
  (1105765809021517,1105765809021518,1106596268000233),
  (1105837322400280,1105837322400281,1106663477852133),
  (1105908279087278,1105908279087279,1106730172491981),
  (1105978685789349,1105978685789350,1106796358044697),
  (1106048549103996,1106048549103997,1106862040536560),
  (1106117875521639,1106117875521640,1106927225897211),
  (1106186671427798,1106186671427799,1106991919961606),
  (1106254943105232,1106254943105233,1107056128471921),
  (1106322696736022,1106322696736023,1107119857079415),
  (1106389938403604,1106389938403605,1107183111346241),
  (1106456674094748,1106456674094749,1107245896747221),
  (1106522909701498,1106522909701499,1107308218671572),
  (1106588651023057,1106588651023058,1107370082424592),
  (1106653903767631,1106653903767632,1107402343385834),
  (1106718673554226,1106718673554227,1107463447480740),
  (1106782965914406,1106782965914407,1107524107556890),
  (1106846786294008,1106846786294009,1107584328616839),
  (1106910140054811,1106910140054812,1107644115586795),
  (1106973032476177,1106973032476178,1107703473318081),
  (1107035468756642,1107035468756643,1107762406588576),
  (1107097454015476,1107097454015477,1107820920104113),
  (1107158993294207,1107158993294208,1107879018499852),
  (1107220091558109,1107220091558110,1107936706341616),
  (1107280753697650,1107280753697651,1107993988127197),
  (1107340984529918,1107340984529919,1108050868287638),
  (1107400788800006,1107400788800007,1108107351188479),
  (1107460171182365,1107460171182366,1108163441130979),
  (1107519136282132,1107519136282133,1108219142353310),
  (1107577688636424,1107577688636425,1108274459031721),
  (1107635832715606,1107635832715607,1108329395281680),
  (1107693572924521,1107693572924522,1108383955158992),
  (1107750913603710,1107750913603711,1108438142660887),
  (1107807859030587,1107807859030588,1108491961727083)]

def middleCertified (k : ℕ) : Bool :=
  let (l,h,s) := middleTable.getD (k-9) (0,0,0)
  middleCheck k (dyadic l) (dyadic h) (dyadic s)

theorem middleFromRow (k : ℕ) (checked : middleCertified k = true) : Bands k := by
  unfold middleCertified at checked
  exact middle_sound k _ _ _ checked

def smallTable : Array (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := #[
  (815705429146910,815705429146911,823343386087108,836327912885445,925692009085760,930274783249879,22980592936428),
  (849916694104728,849916694104729,856018286313996,862730037744190,938694860749568,941440577243738,26806670309911),
  (876051006667451,876051006667452,881115529454127,884407469265467,951259170049589,952018848467590,27736277741822),
  (896829214109247,896829214109248,901150315452625,902662700922808,960349403856904,961645734259917,27938146620625),
  (913839271507902,913839271507903,917603175768067,918355956620101,962958222103053,970297835410374,29658644663913),
  (928079927350627,928079927350628,931411585203639,931578168096290,966560575552914,978054795145804,29825053966162)]

def smallCertified (k : ℕ) : Bool :=
  let (l,h,e,a,b,t,g) := smallTable.getD (k-3) (0,0,0,0,0,0,0)
  smallCheck k (dyadic l) (dyadic h) (dyadic e) (dyadic a) (dyadic b) (dyadic t) (dyadic g)

theorem smallFromRow (k : ℕ) (checked : smallCertified k = true) : Bands k := by
  unfold smallCertified at checked
  exact small_sound k _ _ _ _ _ _ _ checked

def rangeCheck (f : ℕ → Bool) (first count : ℕ) : Bool :=
  (List.range count).all fun i => f (first+i)

theorem range_sound {f : ℕ → Bool} {first count k : ℕ}
    (ok : rangeCheck f first count = true) (lo : first ≤ k) (hi : k < first+count) : f k = true := by
  have h := List.all_eq_true.mp ok (k-first) (List.mem_range.mpr (by omega))
  simpa only [show first+(k-first)=k by omega] using h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem smallCases3 : rangeCheck smallCertified 3 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem smallCases4 : rangeCheck smallCertified 4 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem smallCases5 : rangeCheck smallCertified 5 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem smallCases6 : rangeCheck smallCertified 6 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem smallCases7 : rangeCheck smallCertified 7 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem smallCases8 : rangeCheck smallCertified 8 1 = true := by decide +kernel

theorem small_cases (k : ℕ) (lo : 3 ≤ k) (hi : k < 9) : Bands k := by
  apply smallFromRow
  by_cases h3_6 : k < 6
  · by_cases h1_4 : k < 4
    · exact range_sound smallCases3 (by omega) (by omega)
    · by_cases h1_5 : k < 5
      · exact range_sound smallCases4 (by omega) (by omega)
      · exact range_sound smallCases5 (by omega) (by omega)
  · by_cases h1_7 : k < 7
    · exact range_sound smallCases6 (by omega) (by omega)
    · by_cases h1_8 : k < 8
      · exact range_sound smallCases7 (by omega) (by omega)
      · exact range_sound smallCases8 (by omega) (by omega)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases9 : rangeCheck middleCertified 9 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases19 : rangeCheck middleCertified 19 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases29 : rangeCheck middleCertified 29 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases39 : rangeCheck middleCertified 39 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases49 : rangeCheck middleCertified 49 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases59 : rangeCheck middleCertified 59 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases69 : rangeCheck middleCertified 69 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases79 : rangeCheck middleCertified 79 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases89 : rangeCheck middleCertified 89 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases99 : rangeCheck middleCertified 99 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases109 : rangeCheck middleCertified 109 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases119 : rangeCheck middleCertified 119 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases129 : rangeCheck middleCertified 129 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases139 : rangeCheck middleCertified 139 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases149 : rangeCheck middleCertified 149 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases159 : rangeCheck middleCertified 159 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases169 : rangeCheck middleCertified 169 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases179 : rangeCheck middleCertified 179 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases189 : rangeCheck middleCertified 189 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases199 : rangeCheck middleCertified 199 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases209 : rangeCheck middleCertified 209 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases219 : rangeCheck middleCertified 219 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases229 : rangeCheck middleCertified 229 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases239 : rangeCheck middleCertified 239 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem middleCases249 : rangeCheck middleCertified 249 6 = true := by decide +kernel

theorem middle_cases (k : ℕ) (lo : 9 ≤ k) (hi : k < 255) : Bands k := by
  apply middleFromRow
  by_cases h12_129 : k < 129
  · by_cases h6_69 : k < 69
    · by_cases h3_39 : k < 39
      · by_cases h1_19 : k < 19
        · exact range_sound middleCases9 (by omega) (by omega)
        · by_cases h1_29 : k < 29
          · exact range_sound middleCases19 (by omega) (by omega)
          · exact range_sound middleCases29 (by omega) (by omega)
      · by_cases h1_49 : k < 49
        · exact range_sound middleCases39 (by omega) (by omega)
        · by_cases h1_59 : k < 59
          · exact range_sound middleCases49 (by omega) (by omega)
          · exact range_sound middleCases59 (by omega) (by omega)
    · by_cases h3_99 : k < 99
      · by_cases h1_79 : k < 79
        · exact range_sound middleCases69 (by omega) (by omega)
        · by_cases h1_89 : k < 89
          · exact range_sound middleCases79 (by omega) (by omega)
          · exact range_sound middleCases89 (by omega) (by omega)
      · by_cases h1_109 : k < 109
        · exact range_sound middleCases99 (by omega) (by omega)
        · by_cases h1_119 : k < 119
          · exact range_sound middleCases109 (by omega) (by omega)
          · exact range_sound middleCases119 (by omega) (by omega)
  · by_cases h6_189 : k < 189
    · by_cases h3_159 : k < 159
      · by_cases h1_139 : k < 139
        · exact range_sound middleCases129 (by omega) (by omega)
        · by_cases h1_149 : k < 149
          · exact range_sound middleCases139 (by omega) (by omega)
          · exact range_sound middleCases149 (by omega) (by omega)
      · by_cases h1_169 : k < 169
        · exact range_sound middleCases159 (by omega) (by omega)
        · by_cases h1_179 : k < 179
          · exact range_sound middleCases169 (by omega) (by omega)
          · exact range_sound middleCases179 (by omega) (by omega)
    · by_cases h3_219 : k < 219
      · by_cases h1_199 : k < 199
        · exact range_sound middleCases189 (by omega) (by omega)
        · by_cases h1_209 : k < 209
          · exact range_sound middleCases199 (by omega) (by omega)
          · exact range_sound middleCases209 (by omega) (by omega)
      · by_cases h2_239 : k < 239
        · by_cases h1_229 : k < 229
          · exact range_sound middleCases219 (by omega) (by omega)
          · exact range_sound middleCases229 (by omega) (by omega)
        · by_cases h1_249 : k < 249
          · exact range_sound middleCases239 (by omega) (by omega)
          · exact range_sound middleCases249 (by omega) (by omega)

end MinimaxBands



namespace MinimaxBands

open Set

/-- An explicit bracket for the fixed point.  The lower bound on c(1-r)
is what makes the derivative of the folded map uniformly large. -/
theorem large_root (k : ℕ) (hk : 256 ≤ k+1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r^(k+1)=1-r ∧ 3 ≤ ((k+1:ℕ):ℝ)*(1-r) := by
  let C : ℝ := (k+1:ℕ)
  have hC : 256 ≤ C := by dsimp only [C]; exact_mod_cast hk
  have C0 : 0 < C := by linarith
  let x := 1-3/C
  let y := 1+4/C
  have x0 : 0 ≤ x := by dsimp [x]; rw [sub_nonneg,div_le_one C0]; linarith
  have x1 : x < 1 := by dsimp [x]; linarith [div_pos (show (0:ℝ)<3 by norm_num) C0]
  have xy : 1 ≤ x*y := by dsimp [x,y]; field_simp; nlinarith only [hC]
  have e4 : Real.exp 4 ≤ 81 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
    norm_num at h
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using h
  have ey : y^(k+1) ≤ 81 := by
    have h := Real.one_sub_div_pow_le_exp_neg (n:=k+1) (t:=-4) (by change -4 ≤ C; linarith)
    change (1-(-4)/C)^(k+1) ≤ _ at h
    simpa [y,neg_div] using h.trans (by simpa using e4)
  have hx : 3/C ≤ x^(k+1) := by
    have h := one_le_pow₀ (n:=k+1) xy
    rw [mul_pow] at h
    have b := mul_le_mul_of_nonneg_left ey (pow_nonneg x0 (k+1))
    have small : 3/C ≤ 1/81 := (div_le_div_iff₀ C0 (by norm_num)).2 (by linarith)
    linarith only [h,b,small]
  let f := fun z : ℝ => z^(k+1)+z
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc x0
    (show ContinuousOn f _ from (show Continuous f by unfold f; fun_prop).continuousOn)
    (show (1:ℝ)∈Icc (f 0) (f x) by
      constructor
      · simp [f]
      · change 1 ≤ x^(k+1)+(1-3/C); linarith only [hx])
  change r^(k+1)+r=1 at eq
  have r0 : 0 < r := by
    apply lt_of_le_of_ne hr.1
    rintro rfl
    simp at eq
  have small : 3/C ≤ 1-r := by linarith only [hr.2]
  exact ⟨r,r0,lt_of_le_of_lt hr.2 x1,by linarith only [eq],
    by change 3 ≤ C*(1-r); rw [mul_comm]; exact (div_le_iff₀ C0).mp small⟩

/-- A single Taylor term dominates the polynomial loss at every c ≥ 256. -/
theorem large_exp_tail {C δ : ℝ} (hC : 256 ≤ C) (δ0 : 0 ≤ δ)
    (rootbound : 3 ≤ C*δ) : 1200*C*Real.exp (-(C*Real.sqrt δ)) < δ^2 := by
  have C0 : 0 < C := by linarith
  have budget : (1200:ℝ)*20922789888000 < (C*δ)^10*C^5 := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) rootbound 10)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤256) hC 5)
      (by norm_num : (0:ℝ)≤256^5) (pow_nonneg (mul_nonneg C0.le δ0) _)
    norm_num at h
    linarith only [h]
  have h := Real.pow_div_factorial_le_exp (C*Real.sqrt δ) (mul_nonneg C0.le (Real.sqrt_nonneg δ)) 16
  have sq : (Real.sqrt δ)^16=δ^8 := by
    calc
      _ = ((Real.sqrt δ)^2)^8 := by ring
      _ = _ := by rw [Real.sq_sqrt δ0]
  rw [mul_pow,sq] at h
  norm_num [Nat.factorial] at h
  have h' : C^16*δ^8 ≤ Real.exp (C*Real.sqrt δ)*20922789888000 := by linarith only [h]
  rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
  nlinarith only [mul_lt_mul_of_pos_right budget C0,
    mul_le_mul_of_nonneg_right h' (sq_nonneg δ)]

theorem large_reciprocal_bounds (k : ℕ) (hk : 256 ≤ k+1) :
    (1-1/((k+1:ℕ):ℝ))^(k+1) ≤ 1/2 ∧ 1/3 ≤ (1-1/((k+1:ℕ):ℝ))^k := by
  have hC : (256:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h := Real.one_sub_div_pow_le_exp_neg (n:=k+1) (t:=1) (by linarith only [hC])
  constructor
  · apply h.trans
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
  · have e := (Real.one_add_inv_pow_le_exp (n:=k)).trans Real.exp_one_lt_three.le
    have b : 1-1/((k+1:ℕ):ℝ)=(1+(k:ℝ)⁻¹)⁻¹ := by
      push_cast
      field_simp
      ring
    rw [b, inv_pow]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) e

end MinimaxBands

namespace MinimaxBands

open Set

theorem large_mass {C δ T D : ℝ} (hC : 256 ≤ C) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (T0 : 0 ≤ T) (hD : 9 ≤ D) (small : 1200*C*T < δ^2) :
    4*D^3*(2*C+2)*T < (D-1)*(D/3-1)^2*(δ-T)^2 := by
  have Dpos : 0 < D := by linarith
  have cost : 400*(2*C+2)*T < δ^2 := by
    nlinarith only [small,mul_nonneg (show 0 ≤ C-2 by linarith) T0]
  have half : δ/2 ≤ δ-T := by
    nlinarith only [small,mul_nonneg (show 0 ≤ 1200*C-2 by linarith) T0,
      mul_nonneg δ0 (sub_nonneg.mpr δ1)]
  have a : 8*D/9 ≤ D-1 := by linarith
  have b : 2*D/9 ≤ D/3-1 := by linarith
  have b2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*D/9) b 2
  have gain0 : D^3/25 ≤ (D-1)*(D/3-1)^2 := by
    nlinarith only [mul_le_mul a b2 (sq_nonneg _) (show 0 ≤ D-1 by linarith),pow_nonneg Dpos.le 3]
  have squared := pow_le_pow_left₀ (by positivity : 0 ≤ δ/2) half 2
  have gain := mul_le_mul gain0 squared (sq_nonneg _) (mul_nonneg (by linarith : 0 ≤ D-1) (sq_nonneg _))
  nlinarith only [mul_lt_mul_of_pos_left cost (pow_pos Dpos 3),gain]

theorem large_bands (k : ℕ) (hk : 256 ≤ k+1) : Bands k := by
  obtain ⟨r,r0,r1,hr,rootbound⟩ := large_root k hk
  let C : ℝ := (k+1:ℕ)
  let δ := 1-r
  let D := (v k r)^2
  have hC : 256 ≤ C := by dsimp only [C]; exact_mod_cast hk
  have C0 : 0 < C := by linarith
  have δ0 : 0 < δ := sub_pos.mpr r1
  have δ1 : δ ≤ 1 := by dsimp only [δ]; linarith
  change 3 ≤ C*δ at rootbound
  have vr : 0 ≤ v k r := by unfold v; positivity
  have vrprod : v k r*r = C*δ := by
    change C*r^k*r=C*δ
    rw [mul_assoc, ← pow_succ,hr]
  have vr3 : 3 ≤ v k r := by
    linarith only [rootbound,vrprod,mul_le_of_le_one_right vr r1.le]
  have hD : 9 ≤ D := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) vr3 2
    norm_num at h
    exact h
  have addpos : 0 < r/C := div_pos r0 C0
  have cr : r/C < r := div_lt_self r0 (by linarith)
  let q := δ+r/C
  have rq : r^(k+1) < q := by change r^(k+1) < (1-r)+r/C; rw [hr]; linarith
  have q1 : q < 1 := by dsimp only [q,δ]; linarith
  obtain ⟨s,hs,es⟩ := intermediate_value_Icc r1.le
    (show ContinuousOn (fun z : ℝ => z^(k+1)) _ by fun_prop)
    (show q∈Icc (r^(k+1)) (1^(k+1)) by rw [one_pow]; exact ⟨rq.le,q1.le⟩)
  change s^(k+1)=q at es
  have rs : r < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith only [rq,es])
  have s1 : s < 1 := lt_of_le_of_ne hs.2 (by rintro rfl; rw [one_pow] at es; linarith)
  have factor : 1-q = r*(1-1/C) := by dsimp only [q,δ]; ring
  have base0 : 0 ≤ 1-1/C := by rw [sub_nonneg,div_le_one C0]; linarith
  obtain ⟨half,third⟩ := large_reciprocal_bounds k hk
  change (1-1/C)^(k+1) ≤ 1/2 at half
  change 1/3 ≤ (1-1/C)^k at third
  have grad : D*(1-1/C)^k ≤ speed k s := by
    unfold speed
    rw [es,factor,mul_pow,mul_pow]
    change (C*r^k)^2*(1-1/C)^k ≤ C^2*(s^k*(r^k*(1-1/C)^k))
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0.le rs.le k)
      (show 0 ≤ C^2*r^k*(1-1/C)^k by positivity)]
  have Lgood : D/3 ≤ speed k s := by
    linarith only [grad,mul_le_mul_of_nonneg_left third (sq_nonneg (v k r))]
  have umem := Umem r0.le hr hs
  have uhalfgap : 1-U k s ≤ δ/2 := by
    unfold U
    rw [es,factor,mul_pow,hr]
    change 1-(1-δ*(1-1/C)^(k+1)) ≤ δ/2
    linarith only [mul_le_mul_of_nonneg_left half δ0.le]
  have urt : Real.sqrt r ≤ U k s := by
    change 1-U k s ≤ (1-r)/2 at uhalfgap
    nlinarith only [uhalfgap,Real.sq_sqrt r0.le,sq_nonneg (Real.sqrt r-1)]
  have rtPower : Real.sqrt δ=(Real.sqrt r)^(k+1) := by
    apply (Real.sqrt_eq_iff_eq_sq δ0.le (pow_nonneg (Real.sqrt_nonneg _) _)).mpr
    calc
      δ = ((Real.sqrt r)^2)^(k+1) := by rw [Real.sq_sqrt r0.le,hr]
      _ = ((Real.sqrt r)^(k+1))^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have rt : Real.sqrt δ ≤ (U k s)^(k+1) := by
    rw [rtPower]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg r) urt _
  have rt1 : Real.sqrt δ ≤ 1 := (Real.sqrt_le_sqrt δ1).trans_eq Real.sqrt_one
  have eh := Real.one_sub_div_pow_le_exp_neg (n:=k+1) (t:=C*Real.sqrt δ)
    (show C*Real.sqrt δ ≤ C from mul_le_of_le_one_right C0.le rt1)
  change (1-C*Real.sqrt δ/C)^(k+1) ≤ Real.exp (-(C*Real.sqrt δ)) at eh
  rw [mul_div_cancel_left₀ _ C0.ne'] at eh
  let T := 1-U k (U k s)
  have T0 : 0 ≤ T := sub_nonneg.mpr (Umem r0.le hr umem).2
  have tail : T ≤ Real.exp (-(C*Real.sqrt δ)) := by
    change 1-(1-(1-(U k s)^(k+1))^(k+1)) ≤ _
    rw [sub_sub_cancel]
    apply le_trans _ eh
    exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (r0.le.trans umem.1) umem.2))
      (sub_le_sub_left rt _) _
  have small : 1200*C*T < δ^2 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left tail (by positivity)) (large_exp_tail hC δ0.le rootbound)
  apply scalarBands r0 hr rs s1 (show 1 < D/3 by linarith) Lgood (by change 1 < D; linarith)
  have e : U k (U k s)-r=δ-T := by dsimp only [δ,T]; ring
  rw [e]
  exact large_mass hC δ0.le δ1 T0 hD small

end MinimaxBands

theorem MinimaxBands.all_bands (k : ℕ) (hk : 3 ≤ k) : MinimaxBands.Bands k := by
  by_cases small : k < 9
  · exact MinimaxBands.small_cases k hk small
  by_cases mid : k < 255
  · exact MinimaxBands.middle_cases k (by omega) mid
  exact MinimaxBands.large_bands k (by omega)


theorem OMA.solution : OMA.R_mo_89219_R1.H1 := by
  intro k hk
  left
  exact MinimaxBands.all_bands k hk
