import OMAReductions.R_mo_314293_R2

/-!
Integer descent for the three-square step of MathOverflow 314293.
Intersect the sphere a second time with the line from the rational point to a
nearest integer vector. Dimension three gives a strict improvement in the denominator.
-/

namespace ThreeSquareDescent

private theorem centeredDivision (x d : ℤ) (hd : 0 < d) :
    ∃ a r : ℤ, x = d * a + r ∧ -d ≤ 2 * r ∧ 2 * r ≤ d := by
  have h := Int.emod_add_mul_ediv x d
  have lo := Int.emod_nonneg x hd.ne'
  have hi := Int.emod_lt_of_pos x hd
  by_cases half : 2 * (x % d) ≤ d
  · exact ⟨x / d, x % d, by linarith, by omega, half⟩
  · refine ⟨x / d + 1, x % d - d, ?_, by omega, by omega⟩
    linarith

private theorem centered_square {d r : ℤ} (lo : -d ≤ 2*r) (hi : 2*r ≤ d) :
    4*r^2 ≤ d^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ d+2*r by omega)]

/-- If three integer squares sum to a square multiple of m, then m is a sum of
three integer squares as long as that square multiple is positive. -/
theorem remove_denominator (m : ℤ) (d : ℕ) (hd : 0 < d) (x y z : ℤ)
    (eqn : x^2+y^2+z^2 = m * (d : ℤ)^2) :
    ∃ a b c : ℤ, a^2+b^2+c^2 = m := by
  induction d using Nat.strong_induction_on generalizing x y z with
  | h d ih =>
    have pos : 0 < (d : ℤ) := by exact_mod_cast hd
    obtain ⟨a,r,hx,lr,ur⟩ := centeredDivision x d pos
    obtain ⟨b,s,hy,ls,us⟩ := centeredDivision y d pos
    obtain ⟨c,t,hz,lt,ut⟩ := centeredDivision z d pos
    rw [hx, hy, hz] at eqn
    let C := a^2+b^2+c^2-m
    let D := -(d : ℤ)*C-2*(a*r+b*s+c*t)
    have sq : r^2+s^2+t^2 = (d : ℤ)*D := by
      dsimp [D,C]
      linear_combination eqn
    by_cases zero : r^2+s^2+t^2 = 0
    · have hr : r = 0 := by nlinarith [sq_nonneg s,sq_nonneg t,sq_nonneg r]
      have hs : s = 0 := by nlinarith [sq_nonneg t,sq_nonneg r,sq_nonneg s]
      have ht : t = 0 := by nlinarith [sq_nonneg r,sq_nonneg s,sq_nonneg t]
      subst r; subst s; subst t
      refine ⟨a,b,c, ?_⟩
      apply (mul_left_cancel₀ (pow_ne_zero 2 pos.ne') :
        (d : ℤ)^2 * (a^2+b^2+c^2) = (d : ℤ)^2 * m → _)
      linear_combination eqn
    · have positive : 0 < r^2+s^2+t^2 := by
        exact lt_of_le_of_ne (by positivity) (Ne.symm zero)
      have dpos : 0 < D := pos_of_mul_pos_right (sq ▸ positive) pos.le
      have bound : 4*(r^2+s^2+t^2) ≤ 3*(d : ℤ)^2 := by
        linarith [centered_square lr ur,centered_square ls us,centered_square lt ut]
      have smaller : D < d := by
        by_contra! h
        nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h), sq_pos_of_pos pos]
      have cast : (D.toNat : ℤ) = D := Int.toNat_of_nonneg dpos.le
      apply ih D.toNat (by omega) (by omega) (D*a+C*r) (D*b+C*s) (D*c+C*t)
      rw [cast]
      calc
        (D*a+C*r)^2+(D*b+C*s)^2+(D*c+C*t)^2 =
          D^2*(a^2+b^2+c^2) + 2*D*C*(a*r+b*s+c*t) + C^2*(r^2+s^2+t^2) := by ring
        _ = m*D^2 := by rw [sq]; dsimp [D,C]; ring

/-- An integer is represented by x²+y²+z² over ℚ if and only if it is
represented over ℤ. -/
theorem rational_iff_integral (m : ℤ) :
    (∃ x y z : ℚ, x^2+y^2+z^2 = m) ↔ (∃ a b c : ℤ, a^2+b^2+c^2 = m) := by
  constructor
  · rintro ⟨x,y,z,h⟩
    let d : ℕ := x.den*y.den*z.den
    let a : ℤ := x.num*y.den*z.den
    let b : ℤ := y.num*x.den*z.den
    let c : ℤ := z.num*x.den*y.den
    have hd : 0 < d := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos
    have ax : (a : ℚ) = x * (d : ℚ) := by
      dsimp [a,d]; push_cast
      linear_combination -(y.den : ℚ)*(z.den : ℚ)*(Rat.mul_den_eq_num x)
    have by' : (b : ℚ) = y * (d : ℚ) := by
      dsimp [b,d]; push_cast
      linear_combination -(x.den : ℚ)*(z.den : ℚ)*(Rat.mul_den_eq_num y)
    have cz : (c : ℚ) = z * (d : ℚ) := by
      dsimp [c,d]; push_cast
      linear_combination -(x.den : ℚ)*(y.den : ℚ)*(Rat.mul_den_eq_num z)
    apply remove_denominator m d hd a b c
    have e : (a : ℚ)^2+(b : ℚ)^2+(c : ℚ)^2 = (m : ℚ)*(d : ℚ)^2 := by
      rw [ax,by',cz]
      linear_combination (d : ℚ)^2*h
    exact_mod_cast e
  · rintro ⟨a,b,c,h⟩
    exact ⟨a,b,c,by exact_mod_cast h⟩

end ThreeSquareDescent

/-! Auxiliary primes and integral congruences for Legendre's three-square theorem. -/

namespace ThreeSquareAuxiliary

/-- The data for the indefinite form X² + qY² − mZ². -/
def Auxiliary (m : ℕ) : Prop := ∃ q : ℕ, 0 < q ∧ m.Coprime q ∧
    (∃ a b : ℕ, a^2+b^2=q) ∧
    (∃ r : ℤ, (m : ℤ) ∣ r^2+(q : ℤ)) ∧ (∃ s : ℤ, (q : ℤ) ∣ s^2-(m : ℤ))

private theorem primeInClass {m a : ℕ} (hm : 0 < m) (ha : Odd a) (hc : a.Coprime m) :
    ∃ p : ℕ, m < p ∧ p.Prime ∧ p % 8 = a % 8 ∧ (p : ℤ) ≡ a [ZMOD m] := by
  have hc8 : a.Coprime 8 := by simpa using ha.coprime_two_right.pow_right 3
  obtain ⟨p, hp, prime, congr⟩ := Nat.forall_exists_prime_gt_and_modEq m
    (q := 8*m) (a := a) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨hc8,hc⟩)
  exact ⟨p,hp,prime,congr.of_dvd (dvd_mul_right 8 m),
    Int.natCast_modEq_iff.mpr (congr.of_dvd (dvd_mul_left m 8))⟩

private theorem liftSquare {m p : ℕ} (prime : p.Prime) (h : jacobiSym (m : ℤ) p = 1) :
    ∃ s : ℤ, (p : ℤ) ∣ s^2-(m : ℤ) := by
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨v,hv⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  refine ⟨v.val, Int.modEq_iff_dvd.mp ?_⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  simpa [pow_two] using hv

private theorem minusOnePrime {m : ℕ} (hm : 0 < m) (res : m % 4 = 1) : Auxiliary m := by
  let a := 2*m-1
  have ai : (a : ℤ) = 2*(m : ℤ)-1 := by dsimp [a]; omega
  have cop : a.Coprime m := by
    apply Nat.isCoprime_iff_coprime.mp
    exact ⟨-1,2,by rw [ai]; ring⟩
  obtain ⟨p,above,prime,mod8,congr⟩ := primeInClass hm (a:=a) (Nat.odd_iff.mpr (by dsimp [a]; omega)) cop
  have mp : m.Coprime p := (prime.coprime_iff_not_dvd.mpr (fun v => (Nat.le_of_dvd hm v).not_gt above)).symm
  have p4 : p % 4 = 1 := by dsimp [a] at mod8; omega
  have mq : (p : ℤ) ≡ -1 [ZMOD m] := congr.trans (Int.modEq_iff_dvd.mpr ⟨-2,by rw [ai]; ring⟩)
  let : Fact p.Prime := ⟨prime⟩
  refine ⟨p,prime.pos,mp,Nat.Prime.sq_add_sq (by omega),⟨1,?_⟩,liftSquare prime ?_⟩
  · obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp mq
    exact ⟨-k,by linear_combination -hk⟩
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) p4,
      jacobiSym.mod_left' mq, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_one_mod_four res]

private theorem oddSquareRoot {p m : ℕ} (podd : Odd p) (modd : Odd m) (v : ℤ)
    (hv : (p : ℤ) ∣ v^2-(m : ℤ)) : ∃ s : ℤ, (2*p : ℤ) ∣ s^2-(m : ℤ) := by
  obtain ⟨h,hh⟩ := podd
  obtain ⟨j,hj⟩ := modd
  obtain ⟨w,hw⟩ := hv
  let s : ℤ := v+p*(v+1)
  have si : s = 2*(v+(h : ℤ)*(v+1))+1 := by dsimp [s]; rw [hh]; push_cast; ring
  refine ⟨s, ?_⟩
  apply (Nat.isCoprime_iff_coprime.mpr (Odd.coprime_two_right (⟨h,hh⟩ : Odd p)).symm).mul_dvd
  · refine ⟨2*(v+(h : ℤ)*(v+1))^2 + 2*(v+(h : ℤ)*(v+1)) - j, ?_⟩
    rw [si,hj]; push_cast; ring
  · refine ⟨w + 2*v*(v+1)+(p : ℤ)*(v+1)^2, ?_⟩
    dsimp [s]
    linear_combination hw

private theorem minusTwoPrime {m : ℕ} (res : m % 8 = 3) : Auxiliary m := by
  have hm : 0 < m := by omega
  have modd : Odd m := Nat.odd_iff.mpr (by omega)
  let a := m-2
  have ai : (a : ℤ) = (m : ℤ)-2 := by dsimp [a]; omega
  have cop : a.Coprime m := (Nat.coprime_self_sub_left (by omega : 2 ≤ m)).mpr modd.coprime_two_right.symm
  obtain ⟨p,above,prime,mod8,congr⟩ := primeInClass hm (a:=a) (Nat.odd_iff.mpr (by dsimp [a]; omega)) cop
  have mp : m.Coprime p := (prime.coprime_iff_not_dvd.mpr (fun v => (Nat.le_of_dvd hm v).not_gt above)).symm
  have p4 : p % 4 = 1 := by dsimp [a] at mod8; omega
  have podd : Odd p := Nat.odd_iff.mpr (by omega)
  have mq : (p : ℤ) ≡ -2 [ZMOD m] := congr.trans (Int.modEq_iff_dvd.mpr ⟨-1,by rw [ai]; ring⟩)
  have sym : jacobiSym (m : ℤ) p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' modd p4,
      jacobiSym.mod_left' mq,jacobiSym.at_neg_two modd,ZMod.χ₈'_nat_eq_if_mod_eight]
    simp [res,show m%2≠0 by omega]
  obtain ⟨v,hv⟩ := liftSquare prime sym
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨x,y,hxy⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  refine ⟨2*p,Nat.mul_pos (by decide) prime.pos,Nat.coprime_mul_iff_right.mpr ⟨modd.coprime_two_right,mp⟩,
    ?_,⟨2,?_⟩,?_⟩
  · obtain ⟨a,b,eqn⟩ := Nat.sq_add_sq_mul (show 2=1^2+1^2 by decide) hxy.symm
    exact ⟨a,b,eqn.symm⟩
  · obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp mq
    exact ⟨-2*k,by push_cast; linear_combination -2*hk⟩
  · simpa using oddSquareRoot podd modd v hv

private theorem twiceOdd {u : ℕ} (odd : Odd u) : Auxiliary (2*u) := by
  have upos : 0 < u := by have := Nat.odd_iff.mp odd; omega
  let m := 2*u
  have hm : 0 < m := by dsimp [m]; omega
  let a := m-1
  have ai : (a : ℤ) = (m : ℤ)-1 := by dsimp [a]; omega
  have cop : a.Coprime m := (Nat.coprime_self_sub_left (by omega : 1 ≤ m)).mpr (Nat.coprime_one_left _)
  obtain ⟨p,above,prime,mod8,congr⟩ := primeInClass hm (a:=a) (Nat.odd_iff.mpr (by dsimp [a,m]; omega)) cop
  have mp : m.Coprime p := (prime.coprime_iff_not_dvd.mpr (fun v => (Nat.le_of_dvd hm v).not_gt above)).symm
  have p4 : p % 4 = 1 := by have := Nat.odd_iff.mp odd; dsimp [a,m] at mod8; omega
  have podd : Odd p := Nat.odd_iff.mpr (by omega)
  have mq : (p : ℤ) ≡ -1 [ZMOD m] := congr.trans (Int.modEq_iff_dvd.mpr ⟨-1,by rw [ai]; ring⟩)
  have uq : (p : ℤ) ≡ -1 [ZMOD u] := mq.of_dvd ⟨2,by dsimp [m]; ring⟩
  let : Fact p.Prime := ⟨prime⟩
  refine ⟨p,prime.pos,mp,Nat.Prime.sq_add_sq (by omega),⟨1,?_⟩,liftSquare prime ?_⟩
  · obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp mq
    exact ⟨-k,by change 1^2+(p : ℤ)=(m : ℤ)*(-k); linear_combination -hk⟩
  · rw [Nat.cast_mul,Nat.cast_two,jacobiSym.mul_left,jacobiSym.at_two podd,
      jacobiSym.quadratic_reciprocity_one_mod_four' odd p4,jacobiSym.mod_left' uq,
      jacobiSym.at_neg_one odd,ZMod.χ₈_nat_eq_if_mod_eight]
    have p2 := Nat.odd_iff.mp podd
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp odd) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h]
      have p8 : p%8=1 := by dsimp [a,m] at mod8; omega
      simp [p2,p8]
    · rw [ZMod.χ₄_nat_three_mod_four h]
      have p8 : p%8=5 := by dsimp [a,m] at mod8; omega
      simp [p2,p8]

theorem auxiliary {m : ℕ} (hm : 0 < m) (four : m%4≠0) (eight : m%8≠7) : Auxiliary m := by
  by_cases h : m%4=1
  · exact minusOnePrime hm h
  by_cases j : m%8=3
  · exact minusTwoPrime j
  obtain ⟨u,hu⟩ : ∃ u : ℕ, m=2*u ∧ Odd u := by
    refine ⟨m/2, by omega, Nat.odd_iff.mpr (by omega)⟩
  rw [hu.1]
  exact twiceOdd hu.2

end ThreeSquareAuxiliary

namespace ThreeSquareLattice

open Matrix

private theorem square_congr {k x r t : ℤ} (diff : k ∣ x-r) (root : k ∣ r^2+t) :
    k ∣ x^2+t := by
  obtain ⟨v,h⟩ := diff
  obtain ⟨w,e⟩ := root
  obtain rfl : x=r+k*v := by linarith
  exact ⟨w+2*r*v+k*v^2,by linear_combination e⟩

private theorem parity_basis (a b c : ℤ) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, U.det=2 ∧
      ∀ t : Fin 3 → ℤ, 2 ∣ a*(U *ᵥ t) 0+b*(U *ᵥ t) 1+c*(U *ᵥ t) 2 := by
  by_cases oa : Odd a
  · obtain ⟨h,e⟩ := oa
    refine ⟨!![2,b,c; 0,1,0; 0,0,1],by norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail],?_⟩
    intro v
    refine ⟨a*v 0+(h+1)*(b*v 1+c*v 2), ?_⟩
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,e]; ring
  by_cases ob : Odd b
  · obtain ⟨h,e⟩ := ob
    refine ⟨!![1,0,0; a,2,c; 0,0,1],by norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail],?_⟩
    intro v
    refine ⟨b*v 1+(h+1)*(a*v 0+c*v 2), ?_⟩
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,e]; ring
  by_cases oc : Odd c
  · obtain ⟨h,e⟩ := oc
    refine ⟨!![1,0,0; 0,1,0; a,b,2],by norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail],?_⟩
    intro v
    refine ⟨c*v 2+(h+1)*(a*v 0+b*v 1), ?_⟩
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,e]; ring
  obtain ⟨a',ha⟩ := (Int.even_or_odd a).resolve_right oa
  obtain ⟨b',hb⟩ := (Int.even_or_odd b).resolve_right ob
  obtain ⟨c',hc⟩ := (Int.even_or_odd c).resolve_right oc
  refine ⟨!![2,0,0; 0,1,0; 0,0,1],by norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail],?_⟩
  intro v
  refine ⟨2*a'*v 0+b'*v 1+c'*v 2, ?_⟩
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,ha,hb,hc]; ring

private theorem even_squares (a b c x y z : ℤ) (h : 2 ∣ a*x+b*y+c*z) :
    2 ∣ a*x^2+b*y^2+c*z^2 := by
  obtain ⟨h,hh⟩ := h
  obtain ⟨i,hi⟩ := Int.even_mul_pred_self x
  obtain ⟨j,hj⟩ := Int.even_mul_pred_self y
  obtain ⟨k,hk⟩ := Int.even_mul_pred_self z
  exact ⟨h+a*i+b*j+c*k,by linear_combination a*hi+b*hj+c*hk+hh⟩

/-- An integral lattice of determinant 2mq on which X²+qY²−mZ² is divisible by 2mq. -/
theorem congruence_lattice (m q r s : ℤ) (cop : IsCoprime m q)
    (rootm : m ∣ r^2+q) (rootq : q ∣ s^2-m) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℤ, L.det=2*(m*q) ∧
      ∀ v : Fin 3 → ℤ, let t := L *ᵥ v
        2*(m*q) ∣ t 0^2+q*t 1^2-m*t 2^2 := by
  obtain ⟨i,j,bez⟩ := cop
  let A := r*j*q
  let B := s*i*m
  have hA : m*q ∣ A^2+q := by
    apply (show IsCoprime m q from ⟨i,j,bez⟩).mul_dvd
    · apply square_congr (r:=r) _ rootm
      exact ⟨-r*i,by dsimp [A]; linear_combination r*bez⟩
    · exact ⟨r^2*j^2*q+1,by dsimp [A]; ring⟩
  have hB : m*q ∣ B^2-m := by
    apply (show IsCoprime m q from ⟨i,j,bez⟩).mul_dvd
    · exact ⟨s^2*i^2*m-1,by dsimp [B]; ring⟩
    · apply square_congr (r:=s) (t:=-m) _ (by simpa [sub_eq_add_neg] using rootq)
      exact ⟨-s*j,by dsimp [B]; linear_combination s*bez⟩
  obtain ⟨D,hD⟩ := hA
  obtain ⟨E,hE⟩ := hB
  let K := r*s*i*j
  have hK : A*B=m*q*K := by dsimp [A,B,K]; ring
  obtain ⟨U,detU,parity⟩ := parity_basis (m*q) D E
  let P : Matrix (Fin 3) (Fin 3) ℤ := !![m*q,A,B; 0,1,0; 0,0,1]
  refine ⟨P*U, ?_, ?_⟩
  · rw [Matrix.det_mul,detU]; simp [P,Matrix.det_fin_three]; ring
  intro v
  let t := U *ᵥ v
  obtain ⟨w,hw⟩ := even_squares (m*q) D E (t 0) (t 1) (t 2) (parity v)
  refine ⟨w+A*t 0*t 1+B*t 0*t 2+K*t 1*t 2,?_⟩
  rw [← Matrix.mulVec_mulVec]
  change (P *ᵥ t) 0 ^ 2 + q*(P *ᵥ t) 1 ^ 2-m*(P *ᵥ t) 2 ^ 2=_
  simp [P,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  linear_combination (t 1)^2*hD + (t 2)^2*hE + 2*(t 1)*(t 2)*hK + (m*q)*hw

end ThreeSquareLattice

namespace ThreeSquareCylinder

open Set MeasureTheory Matrix

def cylinder : Set (Fin 3 → ℝ) := {v | |v 0| < 1 ∧ v 1 ^ 2 + v 2 ^ 2 < 1}

private theorem symmetric : ∀ v ∈ cylinder, -v ∈ cylinder := by
  intro v hv
  change |v 0| < 1 ∧ v 1^2+v 2^2<1 at hv
  change |-(v 0)| < 1 ∧ (-(v 1))^2+(-(v 2))^2 < 1
  simpa only [abs_neg, neg_sq] using hv

private theorem sq_mix (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b=1) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  calc
    (a*x+b*y)^2 ≤ (a*x+b*y)^2+a*b*(x-y)^2 := le_add_of_nonneg_right (by positivity)
    _ = a*x^2+b*y^2 := by linear_combination (a*x^2+b*y^2)*sum

private theorem convex_cylinder : Convex ℝ cylinder := by
  intro u hu v hv a b ha hb sum
  rcases hu with ⟨hu0,hu12⟩
  rcases hv with ⟨hv0,hv12⟩
  change |a*u 0+b*v 0| < 1 ∧ (a*u 1+b*v 1)^2+(a*u 2+b*v 2)^2 < 1
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (abs_add_le ..) (by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      nlinarith only [sum, mul_nonneg ha (sub_nonneg.mpr hu0.le), mul_nonneg hb (sub_nonneg.mpr hv0.le),
        mul_pos (show 0 < a+b by linarith) (sub_pos.mpr (max_lt hu0 hv0)),
        mul_nonneg ha (sub_nonneg.mpr (le_max_left |u 0| |v 0|)),
        mul_nonneg hb (sub_nonneg.mpr (le_max_right |u 0| |v 0|))])
  · let U := u 1^2+u 2^2
    let V := v 1^2+v 2^2
    have h : a*U+b*V ≤ max U V := by
      calc a*U+b*V ≤ a*max U V+b*max U V := add_le_add
             (mul_le_mul_of_nonneg_left (le_max_left ..) ha) (mul_le_mul_of_nonneg_left (le_max_right ..) hb)
           _ = max U V := by rw [← add_mul, sum, one_mul]
    have hmax : max U V < 1 := max_lt hu12 hv12
    dsimp [U,V] at h hmax
    linarith [sq_mix (u 1) (v 1) a b ha hb sum,sq_mix (u 2) (v 2) a b ha hb sum]

private theorem cylinder_measure : volume cylinder = ENNReal.ofReal (2*Real.pi) := by
  let disk : Set (Fin 2 → ℝ) := (WithLp.toLp 2) ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have area : volume disk = ENNReal.ofReal Real.pi := by
    dsimp only [disk]
    rw [(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
        EuclideanSpace.volume_ball_fin_two]
    norm_num
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have eqn : cylinder = split ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ disk) := by
    ext v
    change (|v 0| < 1 ∧ v 1^2+v 2^2<1) ↔ ((-1<v 0 ∧ v 0<1) ∧
      (WithLp.toLp 2 (fun i : Fin 2 => v i.succ)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    rw [abs_lt,Metric.mem_ball,dist_zero_right]
    refine and_congr_right fun _ => ?_
    let x := WithLp.toLp 2 (fun i : Fin 2 => v i.succ)
    have sq : ‖x‖^2=v 1^2+v 2^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp only [Real.norm_eq_abs,sq_abs]; rfl
    change _ ↔ ‖x‖<1
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  rw [eqn,(volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).measure_preimage_emb
        split.measurableEmbedding _,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,area]
  norm_num [ENNReal.ofReal_mul]

/-- A lattice of sufficiently small covolume meets the open unit cylinder away from zero. -/
theorem small_integer_vector (T : Matrix (Fin 3) (Fin 3) ℝ)
    (nonzero : T.det ≠ 0) (small : 4*|T.det| < 3) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ T *ᵥ (fun i => (v i : ℝ)) ∈ cylinder := by
  classical
  let b := Pi.basisFun ℝ (Fin 3)
  let L := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    (inferInstance : Countable (Submodule.span ℤ (Set.range b)))
  let s := T.toLin' ⁻¹' cylinder
  have det : LinearMap.det T.toLin' = T.det := by simp
  have positive : 0 < |T.det| := abs_pos.mpr nonzero
  have fund : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
    simp [Real.volume_Ico]
  have large : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [fund,one_mul]
    simp only [Module.finrank_pi, Fintype.card_fin]
    rw [show volume s= _ from volume.addHaar_preimage_linearMap (f:=T.toLin') (det ▸ nonzero) cylinder,
      det,cylinder_measure,abs_inv,← ENNReal.ofReal_mul (inv_nonneg.mpr positive.le)]
    have gt : (8 : ℝ) < |T.det|⁻¹ * (2*Real.pi) := by
      rw [← div_eq_inv_mul,lt_div_iff₀ positive]
      linarith [Real.pi_gt_three]
    exact_mod_cast ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 8) |>.mpr gt
  obtain ⟨u,un,inside⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (s:=s)
    (fun v hv => by change T.toLin' (-v) ∈ cylinder; rw [map_neg]; exact symmetric _ hv)
    (convex_cylinder.linear_preimage T.toLin') large
  have integers : ∀ i, ∃ z : ℤ, (z : ℝ) = (u.val i) := fun i =>
    (b.mem_span_iff_repr_mem ℤ u.val).mp u.property i
  choose v hv using integers
  refine ⟨v, ?_, ?_⟩
  · intro zero
    apply un
    apply Subtype.ext
    funext i
    simp [← hv i, zero]
  · change T *ᵥ u.val ∈ cylinder at inside
    simpa only [hv] using inside

end ThreeSquareCylinder

namespace LegendreThreeSquares

open Matrix

private theorem zero_of_small_multiple {M x y : ℤ} (_positive : 0 < M)
    (xlo : 0 ≤ x) (ylo : 0 ≤ y) (xhi : x < M) (yhi : y < M) (div : M ∣ x-y) :
    x=y := by
  rcases le_total y x with h | h
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr h) (show x-y<M by omega) div
    omega
  · have nd : M ∣ y-x := by simpa only [neg_sub] using dvd_neg.mpr div
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr h) (show y-x<M by omega) nd
    omega

private theorem lattice_zero (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (L : Matrix (Fin 3) (Fin 3) ℤ) (detL : L.det=2*((m:ℤ)*q))
    (div : ∀ v : Fin 3 → ℤ, let z := L *ᵥ v
      2*((m:ℤ)*q) ∣ z 0^2+(q:ℤ)*z 1^2-(m:ℤ)*z 2^2) :
    ∃ x y z : ℤ, z≠0 ∧ x^2+(q:ℤ)*y^2=(m:ℤ)*z^2 := by
  let a := Real.sqrt (2*(m:ℝ))
  let b := Real.sqrt (2*(q:ℝ))
  let k := Real.sqrt 2
  have ap : 0 < a := by dsimp [a]; positivity
  have bp : 0 < b := by dsimp [b]; positivity
  have kp : 0 < k := by dsimp [k]; positivity
  have a2 : a^2=2*(m:ℝ) := Real.sq_sqrt (by positivity)
  have b2 : b^2=2*(q:ℝ) := Real.sq_sqrt (by positivity)
  have k2 : k^2=2 := Real.sq_sqrt (by norm_num)
  have ab2 : a^2*b^2=4*(m:ℝ)*q := by rw [a2,b2]; ring
  let D : Matrix (Fin 3) (Fin 3) ℝ := !![0,0,b⁻¹; k/(a*b),0,0; 0,a⁻¹,0]
  let R := L.map (fun z => (z:ℝ))
  let T := D*R
  have rdet : R.det=2*(m:ℝ)*q := by
    rw [show R.det=(L.det:ℝ) from (Int.cast_det L).symm,detL]
    push_cast; ring
  have detD : D.det=b⁻¹*(k/(a*b))*a⁻¹ := by
    simp [D,Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have detT : T.det=k/2 := by
    rw [show T.det=D.det*R.det from Matrix.det_mul D R,detD,rdet]
    field_simp [ap.ne',bp.ne']
    nlinarith only [ab2, show k*(a^2*b^2)=k*(4*(m:ℝ)*q) by rw [ab2]]
  have small : 4*|T.det|<3 := by
    rw [detT,abs_of_pos (by positivity)]
    nlinarith [sq_nonneg (k-3/2)]
  obtain ⟨v,vne,inside⟩ := ThreeSquareCylinder.small_integer_vector T (by rw [detT]; positivity) small
  let w := L *ᵥ v
  have mapv : R *ᵥ (fun i => (v i : ℝ)) = fun i => (w i : ℝ) := by
    funext i
    simp [R,w,Matrix.mulVec,dotProduct,Matrix.map_apply]
  change (D * R) *ᵥ (fun i => (v i : ℝ)) ∈ ThreeSquareCylinder.cylinder at inside
  rw [← Matrix.mulVec_mulVec,mapv] at inside
  change |(D *ᵥ fun i => (w i : ℝ)) 0|<1 ∧
    (D *ᵥ fun i => (w i : ℝ)) 1^2+(D *ᵥ fun i => (w i : ℝ)) 2^2<1 at inside
  simp [D,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at inside
  obtain ⟨hz,hxy⟩ := inside
  have zsmall : (w 2:ℝ)^2 < b^2 := by
    have abslt : |(w 2:ℝ)| < b := by
      rw [abs_of_pos bp, ← div_eq_inv_mul, div_lt_one bp] at hz
      exact hz
    nlinarith [mul_pos (sub_pos.mpr abslt) (add_pos_of_pos_of_nonneg bp (abs_nonneg (w 2:ℝ))), sq_abs (w 2:ℝ)]
  have xyid : a^2*b^2*((k/(a*b)*(w 0:ℝ))^2+(a⁻¹*(w 1:ℝ))^2)=
      2*(w 0:ℝ)^2+b^2*(w 1:ℝ)^2 := by
    calc
      _ = k^2*(w 0:ℝ)^2+b^2*(w 1:ℝ)^2 := by field_simp [ap.ne', bp.ne']
      _ = _ := by rw [k2]
  have xybound : (w 0:ℤ)^2+(q:ℤ)*(w 1)^2<2*((m:ℤ)*q) := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    have h' := mul_lt_mul_of_pos_left hxy (mul_pos (sq_pos_of_pos ap) (sq_pos_of_pos bp))
    rw [xyid, mul_one, ab2, b2] at h'
    linarith
  have zbound : (w 2:ℤ)^2<2*q := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    linarith
  have mpos : 0 < (m:ℤ) := by exact_mod_cast hm
  have qpos : 0 < (q:ℤ) := by exact_mod_cast hq
  have equation : w 0^2+(q:ℤ)*w 1^2=(m:ℤ)*w 2^2 := by
    apply zero_of_small_multiple (M:=2*((m:ℤ)*q)) (by positivity) (by positivity) (by positivity) xybound _ (div v)
    nlinarith [mul_lt_mul_of_pos_left zbound mpos]
  refine ⟨w 0,w 1,w 2,?_,equation⟩
  intro z0
  rw [z0] at equation
  have x0 : w 0=0 := by nlinarith [mul_nonneg qpos.le (sq_nonneg (w 1)),sq_nonneg (w 0)]
  have y0 : w 1=0 := by
    by_contra h
    nlinarith [mul_pos qpos (sq_pos_of_ne_zero h),sq_nonneg (w 0)]
  have wn : L *ᵥ v=0 := by
    funext i
    change w i = 0
    fin_cases i <;> assumption
  have zero : L.det=0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,vne,wn⟩
  rw [detL] at zero
  nlinarith [mul_pos mpos qpos]

/-- Positive integers congruent to 1, 2, 3, 5, or 6 modulo 8 are sums of three squares. -/
theorem admissible_residue {m : ℕ} (pos : 0 < m) (four : m % 4 ≠ 0) (eight : m % 8 ≠ 7) :
    ∃ x y z : ℕ, x^2+y^2+z^2=m := by
  obtain ⟨q,hq,cp,⟨a,b,sums⟩,⟨r,rm⟩,⟨s,sq⟩⟩ := ThreeSquareAuxiliary.auxiliary pos four eight
  obtain ⟨L,detL,div⟩ := ThreeSquareLattice.congruence_lattice m q r s (Nat.isCoprime_iff_coprime.mpr cp) rm sq
  obtain ⟨x,y,z,zn,eqn⟩ := lattice_zero m q pos hq L detL div
  have sums' : (a:ℤ)^2+(b:ℤ)^2=q := by exact_mod_cast sums
  have denom : x^2+((a:ℤ)*y)^2+((b:ℤ)*y)^2=(m:ℤ)*(z.natAbs:ℤ)^2 := by
    rw [Int.natCast_natAbs,sq_abs]
    linear_combination eqn+y^2*sums'
  obtain ⟨u,v,w,rep⟩ := ThreeSquareDescent.remove_denominator m z.natAbs (Int.natAbs_pos.mpr zn) x (a*y) (b*y) denom
  refine ⟨u.natAbs,v.natAbs,w.natAbs,?_⟩
  zify
  simpa only [Int.natCast_natAbs,sq_abs] using rep

private theorem squareModEight (n : ℕ) : n^2%8=0 ∨ n^2%8=1 ∨ n^2%8=4 := by
  rw [Nat.pow_mod]
  have b := Nat.mod_lt n (by decide : 0<8)
  interval_cases n%8 <;> decide

private theorem notSeven (x y z : ℕ) : (x^2+y^2+z^2)%8≠7 := by
  rcases squareModEight x with a|a|a <;> rcases squareModEight y with b|b|b <;>
    rcases squareModEight z with c|c|c <;> omega

private theorem squareModFour (n : ℕ) : n^2%4=n%2 := by
  have b := Nat.mod_lt n (by decide : 0<4)
  have congr : (n%4)%2=n%2 := Nat.mod_mod_of_dvd n (by decide : 2∣4)
  rw [Nat.pow_mod,← congr]
  interval_cases n%4 <;> decide

private theorem divideFour (n : ℕ) (h : ∃ x y z : ℕ, x^2+y^2+z^2=4*n) :
    ∃ x y z : ℕ, x^2+y^2+z^2=n := by
  obtain ⟨x,y,z,e⟩ := h
  have xr := squareModFour x
  have yr := squareModFour y
  have zr := squareModFour z
  obtain ⟨a,ha⟩ : 2∣x := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨b,hb⟩ : 2∣y := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨c,hc⟩ : 2∣z := Nat.dvd_of_mod_eq_zero (by omega)
  refine ⟨a,b,c,?_⟩
  rw [ha,hb,hc] at e
  nlinarith only [e]

/-- Legendre's three-square theorem. The obstruction is exactly the family 4^a(8b+7). -/
theorem three_squares_iff (n : ℕ) :
    (∃ x y z : ℕ, x^2+y^2+z^2=n) ↔ ¬ ∃ a b : ℕ, n=4^a*(8*b+7) := by
  constructor
  · intro rep ⟨a,b,eqn⟩
    subst n
    induction a with
    | zero =>
        obtain ⟨x,y,z,e⟩ := rep
        simp only [pow_zero,one_mul] at e
        have := notSeven x y z
        omega
    | succ a ih =>
        apply ih
        apply divideFour
        simpa only [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using rep
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro admissible
      by_cases zero : n=0
      · exact ⟨0,0,0,by simp [zero]⟩
      by_cases four : n%4=0
      · obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero four
        have ua : ¬∃ a b : ℕ, u=4^a*(8*b+7) := by
          rintro ⟨a,b,e⟩
          exact admissible ⟨a+1,b,by rw [hu,e,pow_succ]; ring⟩
        obtain ⟨x,y,z,e⟩ := ih u (by omega) ua
        exact ⟨2*x,2*y,2*z,by rw [hu,← e]; ring⟩
      · apply admissible_residue (by omega) four
        intro seven
        exact admissible ⟨0,n/8,by simp; omega⟩

end LegendreThreeSquares

/-- The squarefree specialization of Legendre's theorem needed for matrix norms. -/
theorem OMA.solution : OMA.R_mo_314293_R2.H1 := by
  intro m hsf h8
  have hn : 0 < m := Nat.pos_of_ne_zero hsf.ne_zero
  have h4 : m % 4 ≠ 0 := by
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨x, y, z, h⟩ := LegendreThreeSquares.admissible_residue hn h4 h8
  refine ⟨![x,y,z], ?_⟩
  simpa [Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] using h
