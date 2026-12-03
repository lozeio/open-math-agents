import OMAStatements.S_mo_194216
import Mathlib

/-!
# The square problem, Type II Egyptian fractions, and a finite divisor count

For a prime p congruent to 1 modulo 4 the square-producing pairs (a,b)
are in bijection with the Type II solutions of

  4/p = 1/x + 1/(py) + 1/(pz),   y ≤ z,   gcd(x,p)=1.

The first denominator and the two factors of the discriminant are
determined by 4x=p+b, y+z=ab, yz=ax. Starting with the square c²,
the two factors ab±c are positive even integers. Dividing by two
gives y and z, ordered by size. Conversely the fraction equation gives
x | pyz. Coprimality gives a=yz/x and the recovered square is (y−z)².

There is also an exact finite count. For each x with p<4x and 2x≤p,
put b=4x−p. Factor (by−x)(bz−x)=x² and take the smaller factor d.
Then d≤x and b divides x+d. Conversely, if de=x² and b divides x+d,
coprimality of b and x forces b to divide x+e as well. The recovered
denominators y=(x+d)/b and z=(x+e)/b are unique.

Consequently each square-producing pair contributes exactly once to

  ∑_{p/4 < x ≤ p/2} #{ d : 0<d≤x, d | x², 4x−p | x+d }.

The open part H3 now contains two bounded integers with ordinary
divisibility constraints. The two bijections H1 and H2 also identify
the precise published conjecture behind the question. For a prime
p congruent to 3 modulo 4 take x=(p+1)/4 and y=z=2x. For p=2 take
x=y=z=1. Thus an affirmative answer here is equivalent to Type II
solvability for every prime, the m=4 case of Pomerance and
Weingartner's Remark 8.2. Their reported verification for p<10^13
therefore applies to the square problem. The numerical verification
is an external result and is not used by this Lean proof.

Sources: the original question and comments at
https://mathoverflow.net/questions/194216 ; Elsholtz and Tao,
https://arxiv.org/abs/1107.1010 ; Pomerance and Weingartner,
https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf#page=21 .
The registered question was stated by @JeremyDevs.
-/
namespace OMA.R_mo_194216_R2

/-- Exact correspondence between square-producing pairs and Type II
solutions with the two scaled denominators in nondecreasing order. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 → Nonempty
    ({q : ℕ×ℕ // 0<q.1 ∧ 0<q.2 ∧ q.2%4=3 ∧
      IsSquare ((q.1:ℤ)^2*(q.2:ℤ)^2-(q.1:ℤ)*q.2-(q.1:ℤ)*p)} ≃
     {t : ℕ×ℕ×ℕ // 0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ t.2.1≤t.2.2 ∧ t.1.Coprime p ∧
       (4:ℚ)/p=1/t.1+1/((p:ℚ)*t.2.1)+1/((p:ℚ)*t.2.2)})

/-- The smaller of the two complementary divisors counts every ordered solution once. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Nonempty
    ({t : ℕ×ℕ×ℕ // 0<t.1 ∧ 0<t.2.1 ∧ 0<t.2.2 ∧ t.2.1≤t.2.2 ∧ t.1.Coprime p ∧
       (4:ℚ)/p=1/t.1+1/((p:ℚ)*t.2.1)+1/((p:ℚ)*t.2.2)} ≃
     {c : ℕ×ℕ // p<4*c.1 ∧ 2*c.1≤p ∧ 0<c.2 ∧ c.2≤c.1 ∧ c.2∣c.1^2 ∧
       (4*c.1-p)∣c.1+c.2})

/-- A bounded divisor with the required residue exists for every remaining prime. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=1 → ∃ x d : ℕ,
    p<4*x ∧ 2*x≤p ∧ 0<d ∧ d≤x ∧ d∣x^2 ∧ (4*x-p)∣x+d

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_194216.main := by
  intro he hf hd p pp hm
  obtain ⟨first⟩ := he p pp hm
  obtain ⟨second⟩ := hf p pp
  obtain ⟨x,d,h⟩ := hd p pp hm
  let pair := first.symm (second.symm ⟨(x,d),h⟩)
  exact ⟨pair.val.1,pair.val.2,pair.property⟩

end OMA.R_mo_194216_R2
