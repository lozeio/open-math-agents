import OMAReductions.R_mo_194216_R2
import Mathlib


/-! Integer coordinates for Type II solutions of the Erdős–Straus equation. -/
namespace OMA.EgyptCoordinates

def SquareWitness (p : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
    IsSquare ((a : ℤ)^2 * (b : ℤ)^2 - (a : ℤ)*b - (a : ℤ)*p)

def TypeTwo (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x.Coprime p ∧
    (4 : ℚ)/p = 1/x + 1/((p : ℚ)*y) + 1/((p : ℚ)*z)

theorem from_square {p a b : ℕ} (hp : p%4=1) (ha : 0<a) (hb : 0<b) (hb4 : b%4=3)
    (hs : IsSquare ((a : ℤ)^2*(b : ℤ)^2-(a : ℤ)*b-(a : ℤ)*p)) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 4*x=p+b ∧ y+z=a*b ∧ y*z=a*x := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨x,hx⟩ : 4 ∣ p+b := Nat.dvd_of_mod_eq_zero (by omega)
  have xp : 0<x := by omega
  have ex : (4:ℤ)*x = p+b := by exact_mod_cast hx.symm
  let A := (a:ℤ)*b
  have e : (A-s)*(A+s)=4*((a:ℤ)*x) := by
    dsimp [A]
    linear_combination hs - (a:ℤ)*ex
  have evenProd : Even ((A-s)*(A+s)) := ⟨2*((a:ℤ)*x),by rw [e]; ring⟩
  have evenL : Even (A-s) := by
    rcases Int.even_mul.mp evenProd with h|h
    · exact h
    · obtain ⟨k,hk⟩ := h
      exact ⟨k-s,by omega⟩
  obtain ⟨y,hy⟩ := evenL
  let z := y+s
  have sum : y+z = A := by dsimp [z]; omega
  have prod : y*z = (a:ℤ)*x := by
    have left : A-s=2*y := by omega
    have right : A+s=2*z := by omega
    rw [left,right] at e
    linarith
  have ap : (0:ℤ)<A := by dsimp [A]; positivity
  have yzpos : 0<y*z := by rw [prod]; positivity
  obtain both|both := mul_pos_iff.mp yzpos
  · obtain ⟨yp,zp⟩ := both
    have ycast : (y.toNat:ℤ)=y := Int.toNat_of_nonneg yp.le
    have zcast : (z.toNat:ℤ)=z := Int.toNat_of_nonneg zp.le
    refine ⟨x,y.toNat,z.toNat,xp,by omega,by omega,hx.symm,?_,?_⟩
    · exact_mod_cast (show (y.toNat:ℤ)+z.toNat=(a:ℤ)*b by simpa only [ycast,zcast] using sum)
    · exact_mod_cast (show (y.toNat:ℤ)*z.toNat=(a:ℤ)*x by simpa only [ycast,zcast] using prod)
  · omega

theorem rational_form {p x y z : ℕ} (hp : 0<p) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    (4 : ℚ)/p = 1/x + 1/((p : ℚ)*y) + 1/((p : ℚ)*z) ↔
      4*x*(y*z)=p*(y*z)+x*(y+z) := by
  have p₀ : (p:ℚ)≠0 := by positivity
  have x₀ : (x:ℚ)≠0 := by positivity
  have y₀ : (y:ℚ)≠0 := by positivity
  have z₀ : (z:ℚ)≠0 := by positivity
  have h (pq xq yq zq : ℚ) (np : pq≠0) (nx : xq≠0) (ny : yq≠0) (nz : zq≠0) :
      4/pq=1/xq+1/(pq*yq)+1/(pq*zq) ↔ 4*xq*(yq*zq)=pq*(yq*zq)+xq*(yq+zq) := by
    constructor
    · intro e
      field_simp [np,nx,ny,nz] at e
      linarith
    · intro e
      field_simp [np,nx,ny,nz]
      linarith
  rw [h _ _ _ _ p₀ x₀ y₀ z₀]
  exact_mod_cast Iff.rfl

theorem small_first {p x y z : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (he : 4*x*(y*z)=p*(y*z)+x*(y+z)) : 2*x≤p ∧ p<4*x := by
  have c : y+z ≤ 2*(y*z) := by
    have e₁ := Nat.mul_le_mul_left y hz
    have e₂ := Nat.mul_le_mul_right z hy
    nlinarith
  constructor
  · by_contra! h
    have ex := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hy hz)
    nlinarith [Nat.mul_le_mul_left x c]
  · by_contra! h
    have ex := Nat.mul_le_mul_right (y*z) h
    have pos := Nat.mul_pos hx (Nat.add_pos_left hy z)
    nlinarith

theorem to_square {p x y z : ℕ} (hp : p%4=1) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : x.Coprime p) (he : 4*x*(y*z)=p*(y*z)+x*(y+z)) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ b%4=3 ∧ 4*x=p+b ∧ y+z=a*b ∧ y*z=a*x ∧
      (a : ℤ)^2*(b : ℤ)^2-(a : ℤ)*b-(a : ℤ)*p = ((y:ℤ)-z)*((y:ℤ)-z) := by
  have xdiv : x ∣ p*(y*z) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right x (y+z))).mpr
    rw [←he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨a,ha⟩ := hc.dvd_of_dvd_mul_left xdiv
  have ap : 0<a := by
    by_contra! e
    have ap₀:a=0:=by omega
    have := Nat.mul_pos hy hz
    simp [ap₀] at ha
    omega
  let b := 4*x-p
  have bounds := small_first hx hy hz he
  have bp : 0<b := by dsimp [b]; omega
  have eqb : 4*x=p+b := by dsimp [b]; omega
  have e₁ : x*(a*b) = x*(y+z) := by
    rw [eqb, Nat.add_mul,ha] at he
    nlinarith
  have ab := Nat.eq_of_mul_eq_mul_left hx e₁
  have ax : y*z=a*x := by rw [ha,mul_comm]
  refine ⟨a,b,ap,bp,by dsimp [b]; omega,eqb,ab.symm,ax,?_⟩
  have se : (y:ℤ)+z=(a:ℤ)*b := by exact_mod_cast ab.symm
  have pe : (y:ℤ)*z=(a:ℤ)*x := by exact_mod_cast ax
  have be : (4:ℤ)*x=p+b := by exact_mod_cast eqb
  calc
    _ = ((a:ℤ)*b)^2-(a:ℤ)*(p+b) := by ring
    _ = ((y:ℤ)+z)^2-4*((y:ℤ)*z) := by rw [←se,←be,pe]; ring
    _ = _ := by ring

theorem equivalence (p : ℕ) (pp : p.Prime) (hp : p%4=1) :
    SquareWitness p ↔ TypeTwo p := by
  constructor
  · rintro ⟨a,b,ha,hb,hb4,hs⟩
    obtain ⟨x,y,z,hx,hy,hz,eb,es,ep⟩ := from_square hp ha hb hb4 hs
    have eq : 4*x*(y*z)=p*(y*z)+x*(y+z) := by
      rw [eb,es,ep]
      ring
    have xl : x<p := by have := (small_first hx hy hz eq).1; omega
    exact ⟨x,y,z,hx,hy,hz,(pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx xl)).symm,
      (rational_form pp.pos hx hy hz).mpr eq⟩
  · rintro ⟨x,y,z,hx,hy,hz,hc,hs⟩
    obtain ⟨a,b,ap,bp,hb,_,_,_,he⟩ := to_square hp hx hy hz hc ((rational_form pp.pos hx hy hz).mp hs)
    exact ⟨a,b,ap,bp,hb,((y:ℤ)-z),he⟩

end OMA.EgyptCoordinates

namespace OMA.EgyptCoordinates

abbrev SquarePairs (p : ℕ) := {q : ℕ×ℕ // 0 < q.1 ∧ 0 < q.2 ∧ q.2%4=3 ∧
  IsSquare ((q.1:ℤ)^2*(q.2:ℤ)^2-(q.1:ℤ)*q.2-(q.1:ℤ)*p)}

abbrev OrderedTriples (p : ℕ) := {t : ℕ×ℕ×ℕ //
  0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.1 ≤ t.2.2 ∧ t.1.Coprime p ∧
  (4:ℚ)/p=1/t.1+1/((p:ℚ)*t.2.1)+1/((p:ℚ)*t.2.2)}

noncomputable def equivalenceOfRelation {S T : Type*} (R : S→T→Prop)
    (forward : ∀ s, ∃ t, R s t) (backward : ∀ t, ∃ s, R s t)
    (leftUnique : ∀ s s' t, R s t → R s' t → s=s')
    (rightUnique : ∀ s t t', R s t → R s t' → t=t') : S ≃ T where
  toFun s := Classical.choose (forward s)
  invFun t := Classical.choose (backward t)
  left_inv s := leftUnique _ _ _ (Classical.choose_spec (backward _)) (Classical.choose_spec (forward s))
  right_inv t := rightUnique _ _ _ (Classical.choose_spec (forward _)) (Classical.choose_spec (backward t))

theorem ordered_pair_eq {y z v w : ℕ} (h₁ : y≤z) (h₂ : v≤w)
    (hs : y+z=v+w) (hp : y*z=v*w) : y=v ∧ z=w := by
  have s : (y:ℤ)+z=v+w := by exact_mod_cast hs
  have p : (y:ℤ)*z=v*w := by exact_mod_cast hp
  have e : ((y:ℤ)-v)*((y:ℤ)-w)=0 := by linear_combination (y:ℤ)*s-p
  rcases mul_eq_zero.mp e with h|h <;> omega

def Coordinates {p : ℕ} (ab : SquarePairs p) (t : OrderedTriples p) : Prop :=
  4*t.val.1=p+ab.val.2 ∧ t.val.2.1+t.val.2.2=ab.val.1*ab.val.2 ∧
    t.val.2.1*t.val.2.2=ab.val.1*t.val.1

theorem coords_forward (p : ℕ) (pp : p.Prime) (hm : p%4=1) :
    ∀ s : SquarePairs p, ∃ t : OrderedTriples p, Coordinates s t := by
  rintro ⟨⟨a,b⟩,ha,hb,hb4,hs⟩
  obtain ⟨x,y,z,hx,hy,hz,eb,es,ep⟩ := from_square hm ha hb hb4 hs
  have give (u v : ℕ) (hu : 0<u) (hv : 0<v) (le : u≤v) (esu : u+v=a*b) (epu : u*v=a*x) :
      ∃ t : OrderedTriples p, Coordinates ⟨(a,b),ha,hb,hb4,hs⟩ t := by
    have eq : 4*x*(u*v)=p*(u*v)+x*(u+v) := by rw [eb,esu,epu]; ring
    have xl : x<p := by have := (small_first hx hu hv eq).1; omega
    have co := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx xl)).symm
    exact ⟨⟨(x,u,v),hx,hu,hv,le,co,(rational_form pp.pos hx hu hv).mpr eq⟩,eb,esu,epu⟩
  rcases le_total y z with h|h
  · exact give y z hy hz h es ep
  · exact give z y hz hy h (by simpa [add_comm] using es) (by simpa [mul_comm] using ep)

theorem coords_backward (p : ℕ) (pp : p.Prime) (hm : p%4=1) :
    ∀ t : OrderedTriples p, ∃ s : SquarePairs p, Coordinates s t := by
  rintro ⟨⟨x,y,z⟩,hx,hy,hz,_,co,eq⟩
  obtain ⟨a,b,ap,bp,b₄,eb,es,ep,hs⟩ := to_square hm hx hy hz co ((rational_form pp.pos hx hy hz).mp eq)
  exact ⟨⟨(a,b),ap,bp,b₄,((y:ℤ)-z),hs⟩,eb,es,ep⟩

theorem coords_left_unique {p : ℕ} : ∀ (s s' : SquarePairs p) (t : OrderedTriples p),
    Coordinates s t → Coordinates s' t → s=s' := by
  rintro ⟨⟨a,b⟩,ab⟩ ⟨⟨c,d⟩,cd⟩ ⟨⟨x,y,z⟩,hx,_⟩ ⟨e₁,_,p₁⟩ ⟨e₂,_,p₂⟩
  dsimp only at *
  have ac : a=c := Nat.eq_of_mul_eq_mul_right hx (p₁.symm.trans p₂)
  have bd : b=d := by omega
  subst c
  subst d
  rfl

theorem coords_right_unique {p : ℕ} : ∀ (s : SquarePairs p) (t t' : OrderedTriples p),
    Coordinates s t → Coordinates s t' → t=t' := by
  rintro ⟨⟨a,b⟩,ab⟩ ⟨⟨x,y,z⟩,_,_,_,hy,_⟩ ⟨⟨u,v,w⟩,_,_,_,hv,_⟩
    ⟨e₁,s₁,p₁⟩ ⟨e₂,s₂,p₂⟩
  dsimp only at *
  have xu : x=u := by omega
  subst u
  obtain ⟨yv,zw⟩ := ordered_pair_eq hy hv (s₁.trans s₂.symm) (p₁.trans p₂.symm)
  change y=v at yv
  change z=w at zw
  subst v
  subst w
  rfl

/-- The correspondence remembers each square-producing pair and each unordered Type II solution. -/
noncomputable def squareEquiv (p : ℕ) (pp : p.Prime) (hm : p%4=1) :
    SquarePairs p ≃ OrderedTriples p :=
  equivalenceOfRelation Coordinates (coords_forward p pp hm) (coords_backward p pp hm)
    coords_left_unique coords_right_unique

end OMA.EgyptCoordinates

namespace OMA.EgyptCoordinates
theorem shift_coprime (p x b : ℕ) (eq : 4*x=p+b) (cx : x.Coprime p) : b.Coprime x := by
  let g := b.gcd x
  have gb : g∣b := Nat.gcd_dvd_left .. 
  have gx : g∣x := Nat.gcd_dvd_right .. 
  have gs : g∣p+b := eq ▸ dvd_mul_of_dvd_right gx 4
  have gp : g∣p := (Nat.dvd_add_iff_left gb).mpr gs
  have gd : g∣x.gcd p := Nat.dvd_gcd gx gp
  rw [show x.gcd p=1 from cx] at gd
  exact Nat.dvd_one.mp gd

/-- Outside the residue class 1 mod 4 all primes have an explicit Type II solution. -/
theorem other_prime_classes (p : ℕ) (pp : p.Prime) (hm : p%4≠1) : TypeTwo p := by
  rcases pp.eq_two_or_odd with rfl|odd
  · exact ⟨1,1,1,by norm_num,by norm_num,by norm_num,by decide,by norm_num⟩
  have hp : p%4=3 := by omega
  let x:=(p+1)/4
  have xe : 4*x=p+1 := by dsimp [x]; omega
  have hx : 0<x := by omega
  have lt : x<p := by omega
  have co := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx lt)).symm
  have h₂ : 0<2*x := by omega
  refine ⟨x,2*x,2*x,hx,h₂,h₂,co,(rational_form pp.pos hx h₂ h₂).mpr ?_⟩
  calc
    _ = (p+1)*(2*x*(2*x)) := by rw [xe]
    _ = _ := by ring
end OMA.EgyptCoordinates

namespace OMA.EgyptCoordinates

abbrev BoundedFactors (p : ℕ) := {c : ℕ×ℕ //
  p<4*c.1 ∧ 2*c.1≤p ∧ 0<c.2 ∧ c.2≤c.1 ∧ c.2∣c.1^2 ∧ (4*c.1-p)∣c.1+c.2}

theorem factor_products {b x y z : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (he : b*(y*z)=x*(y+z)) :
    x<b*y ∧ x<b*z ∧ (b*y-x)*(b*z-x)=x^2 := by
  have xy : x<b*y := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right z h,Nat.mul_pos hx hy]
  have xz : x<b*z := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right y h,Nat.mul_pos hx hz]
  refine ⟨xy,xz,?_⟩
  let u:=b*y-x
  let v:=b*z-x
  have eu : x+u=b*y := by dsimp [u]; omega
  have ev : x+v=b*z := by dsimp [v]; omega
  have e : (x+u)*(x+v)=x*((x+u)+(x+v)) := by
    rw [eu,ev]
    calc
      _ = b*(b*(y*z)) := by ring
      _ = x*(b*y+b*z) := by rw [he]; ring
  change u*v=x^2
  nlinarith only [e]

def Selected {p : ℕ} (t : OrderedTriples p) (c : BoundedFactors p) : Prop :=
  t.val.1=c.val.1 ∧ (4*t.val.1-p)*t.val.2.1=t.val.1+c.val.2

theorem selected_forward (p : ℕ) (pp : p.Prime) :
    ∀ t : OrderedTriples p, ∃ c : BoundedFactors p, Selected t c := by
  rintro ⟨⟨x,y,z⟩,hx,hy,hz,le,co,hq⟩
  change y≤z at le
  have eq := (rational_form pp.pos hx hy hz).mp hq
  change 4*x*(y*z)=p*(y*z)+x*(y+z) at eq
  obtain ⟨lo,hi⟩ := small_first hx hy hz eq
  let b:=4*x-p
  let u:=b*y-x
  let v:=b*z-x
  have be : 4*x=p+b := by dsimp [b]; omega
  have he : b*(y*z)=x*(y+z) := by rw [be,Nat.add_mul] at eq; omega
  obtain ⟨hu,hv,hprod⟩ := factor_products hx hy hz he
  change x<b*y at hu
  change x<b*z at hv
  change u*v=x^2 at hprod
  have uv : u≤v := Nat.sub_le_sub_right (Nat.mul_le_mul_left b le) x
  have bound : u≤x := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left u uv,Nat.mul_self_lt_mul_self h]
  have eu : x+u=b*y := by dsimp [u]; omega
  exact ⟨⟨(x,u),hi,lo,by dsimp [u]; omega,bound,⟨v,hprod.symm⟩,⟨y,eu⟩⟩,rfl,eu.symm⟩

theorem selected_backward (p : ℕ) (pp : p.Prime) :
    ∀ c : BoundedFactors p, ∃ t : OrderedTriples p, Selected t c := by
  rintro ⟨⟨x,d⟩,hi,lo,hd,dx,⟨v,hv⟩,⟨y,ey⟩⟩
  change p<4*x at hi
  change 2*x≤p at lo
  change 0<d at hd
  change d≤x at dx
  change x^2=d*v at hv
  let b:=4*x-p
  have xp : 0<x := by omega
  have bp : 0<b := by dsimp [b]; omega
  have be : 4*x=p+b := by dsimp [b]; omega
  have co := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt xp (show x<p by omega))).symm
  have cb := shift_coprime p x b be co
  change x+d=b*y at ey
  have ve : x*(x+v)=(x+d)*v := by nlinarith only [hv]
  have hvd : b∣x*(x+v) := by rw [ve,ey]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨z,ez⟩ := cb.dvd_of_dvd_mul_left hvd
  have yp : 0<y := by by_contra! h; interval_cases y; simp_all
  have zp : 0<z := by by_contra! h; interval_cases z; simp_all
  have dv : d≤v := by
    by_contra! h
    nlinarith [Nat.mul_lt_mul_of_pos_left h hd,Nat.mul_self_le_mul_self dx]
  have le : y≤z := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h bp
    omega
  have e : (b*y)*(b*z)=x*(b*y+b*z) := by
    rw [←ey,←ez]
    nlinarith only [hv]
  have he : b*(y*z)=x*(y+z) := Nat.eq_of_mul_eq_mul_left bp (by nlinarith only [e])
  have eq : 4*x*(y*z)=p*(y*z)+x*(y+z) := by rw [be,Nat.add_mul,he]
  exact ⟨⟨(x,y,z),xp,yp,zp,le,co,(rational_form pp.pos xp yp zp).mpr eq⟩,rfl,ey.symm⟩

theorem selected_left_unique (p : ℕ) : ∀ (t t' : OrderedTriples p) (c : BoundedFactors p),
    Selected t c → Selected t' c → t=t' := by
  rintro ⟨⟨x,y,z⟩,hx,hy,hz,_,_,hq⟩ ⟨⟨u,v,w⟩,hu,hv,hw,_,_,hq'⟩
    ⟨⟨a,d⟩,h₁,h₂,_,_,_,_⟩ ⟨e₁,s₁⟩ ⟨e₂,s₂⟩
  dsimp only at *
  subst a
  subst u
  have bp : 0<4*x-p := by omega
  have yv : y=v := Nat.eq_of_mul_eq_mul_left bp (s₁.trans s₂.symm)
  subst v
  have pp : 0<p := by omega
  have eq : 1/((p:ℚ)*z)=1/((p:ℚ)*w) := by linarith
  have c₁ : (p:ℚ)≠0 := by positivity
  have c₂ : (z:ℚ)≠0 := by positivity
  have c₃ : (w:ℚ)≠0 := by positivity
  have zw : z=w := by
    have er := (div_eq_div_iff (mul_ne_zero c₁ c₂) (mul_ne_zero c₁ c₃)).mp eq
    simp only [one_mul] at er
    exact_mod_cast (mul_left_cancel₀ c₁ er).symm
  subst w
  rfl

theorem selected_right_unique (p : ℕ) : ∀ (t : OrderedTriples p) (c c' : BoundedFactors p),
    Selected t c → Selected t c' → c=c' := by
  rintro ⟨⟨x,y,z⟩,tt⟩ ⟨⟨a,d⟩,ad⟩ ⟨⟨a',d'⟩,ad'⟩ ⟨e,s⟩ ⟨e',s'⟩
  dsimp only at *
  subst a
  subst a'
  have ed : d=d' := by omega
  subst d'
  rfl

noncomputable def factorEquiv (p : ℕ) (pp : p.Prime) : OrderedTriples p ≃ BoundedFactors p :=
  equivalenceOfRelation Selected (selected_forward p pp) (selected_backward p pp)
    (selected_left_unique p) (selected_right_unique p)

instance (p : ℕ) : Finite (BoundedFactors p) := by
  refine Finite.of_injective (fun c : BoundedFactors p =>
    ((⟨c.val.1,by have h:=c.property.2.1; omega⟩ : Fin (p+1)),
     (⟨c.val.2,by have h:=c.property.2.1; have g:=c.property.2.2.2.1; omega⟩ : Fin (p+1)))) ?_
  intro a b h
  exact Subtype.ext (Prod.ext (congrArg (fun v => v.1.val) h) (congrArg (fun v => v.2.val) h))

/-- An exact count for every prime in the original residue class. -/
theorem square_pair_count (p : ℕ) (pp : p.Prime) (hm : p%4=1) :
    Nat.card (SquarePairs p) = Nat.card (BoundedFactors p) :=
  Nat.card_congr ((squareEquiv p pp hm).trans (factorEquiv p pp))

end OMA.EgyptCoordinates

namespace OMA.EgyptCoordinates

def eligible (p x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun d => d∣x^2 ∧ (4*x-p)∣x+d)

def squareCount (p : ℕ) : ℕ :=
  ∑ x ∈ Finset.Icc (p/4+1) (p/2), (eligible p x).card

theorem exact_count (p : ℕ) (pp : p.Prime) (hm : p%4=1) :
    Nat.card (SquarePairs p) = squareCount p := by
  let s := Finset.Icc (p/4+1) (p/2)
  let t := s.sigma (fun x => eligible p x)
  have mem (x d : ℕ) : (⟨x,d⟩ : Σ _ : ℕ, ℕ) ∈ t ↔
      p<4*x ∧ 2*x≤p ∧ 0<d ∧ d≤x ∧ d∣x^2 ∧ (4*x-p)∣x+d := by
    simp only [t,s,Finset.mem_sigma,Finset.mem_Icc,eligible,Finset.mem_filter]
    omega
  let e : BoundedFactors p ≃ {v // v∈t} := {
    toFun c := ⟨⟨c.val.1,c.val.2⟩,(mem ..).mpr c.property⟩
    invFun v := ⟨(v.val.1,v.val.2),(mem ..).mp v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  calc
    _ = Nat.card (BoundedFactors p) := square_pair_count p pp hm
    _ = Nat.card {v // v∈t} := Nat.card_congr e
    _ = t.card := by simp
    _ = squareCount p := Finset.card_sigma _ _

theorem full_type_two_equivalence :
    (∀ p : ℕ, p.Prime → p%4=1 → SquareWitness p) ↔
    ∀ p : ℕ, p.Prime → TypeTwo p := by
  constructor
  · intro h p pp
    by_cases hm : p%4=1
    · exact (equivalence p pp hm).mp (h p pp hm)
    · exact other_prime_classes p pp hm
  · intro h p pp hm
    exact (equivalence p pp hm).mpr (h p pp)

/-- A prime left by the three families in the earlier reduction has exactly two pairs. -/
theorem count_193 : Nat.card (SquarePairs 193) = 2 := by
  rw [exact_count 193 (by norm_num) (by decide)]
  decide

theorem discriminant_ne_zero {p a b : ℕ} (pp : p.Prime) (hm : p%4=1)
    (ha : 0<a) (hb : b%4=3) :
    (a:ℤ)^2*(b:ℤ)^2-(a:ℤ)*b-(a:ℤ)*p ≠ 0 := by
  intro h
  have ac : (a:ℤ)≠0 := by positivity
  have e : (a:ℤ)*((a:ℤ)*b^2-(b+p))=0 := by linear_combination h
  have g := (mul_eq_zero.mp e).resolve_left ac
  have gn : a*b^2=b+p := by exact_mod_cast (sub_eq_zero.mp g)
  have hsum : b∣p+b := by
    rw [add_comm,←gn,pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_right b b) _
  have divides := (Nat.dvd_add_iff_left (dvd_refl b)).mpr hsum
  rcases (Nat.dvd_prime pp).mp divides with h|h <;> omega

theorem distinct_denominators {p : ℕ} (pp : p.Prime) (hm : p%4=1) (t : OrderedTriples p) :
    t.val.2.1 < t.val.2.2 := by
  rcases t with ⟨⟨x,y,z⟩,hx,hy,hz,le,co,eq⟩
  change y<z
  change y≤z at le
  by_contra! h
  have yz : y=z := by omega
  subst z
  obtain ⟨a,b,ap,_,h₄,_,_,_,hs⟩ := to_square hm hx hy hz co ((rational_form pp.pos hx hy hz).mp eq)
  apply discriminant_ne_zero pp hm ap h₄
  simpa using hs

end OMA.EgyptCoordinates

theorem OMA.solution : OMA.R_mo_194216_R2.H2 := by
  intro p pp
  exact ⟨OMA.EgyptCoordinates.factorEquiv p pp⟩
