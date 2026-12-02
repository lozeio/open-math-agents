import OMAStatements.S_mo_314293

/-!
# A three-column arithmetic reduction for the nonnegative matrix norm problem

Source: https://mathoverflow.net/questions/314293

The rank-one construction is due to Sébastien Palcoux. The arithmetic
separation follows Palcoux and the earlier two-column work of @KoaOkano
and @perturbedmuffin. The new construction uses two equal columns and a
third column chosen so all weighted column sums coincide.

Only squarefree kernels need to be tested. For a remaining kernel m the
new arithmetic problem asks for a triple w of squared length 3m and a
lattice point u in the box 0 ≤ 2u ≤ w satisfying w·u = m. Examples for
23 and 167 are (w,u) = ((2,4,7),(1,0,3)) and ((7,14,16),(3,7,3)).
The two exceptions 7 and 47 are proved separately by cyclic columns.
-/

namespace OMA.R_mo_314293_R2

open OMA.S_mo_314293
private theorem row_bound (a : Fin 3 → ℕ) (x : Fin 3 → ℝ) :
    (∑ i, (a i : ℝ) * x i) ^ 2 ≤
      (∑ i, (a i : ℝ)) * (∑ i, (a i : ℝ) * x i ^ 2) := by
  simp only [Fin.sum_univ_three]
  have pair (i j : Fin 3) : 0 ≤ (a i : ℝ) * a j * (x i - x j) ^ 2 := by positivity
  nlinarith [pair 0 1, pair 0 2, pair 1 2]

/-- If the sums of the columns of the Gram matrix are all m, the
constant vector attains the norm, and row-wise Cauchy–Schwarz bounds it. -/
private theorem balanced (A : Matrix (Fin 3) (Fin 3) ℕ) (m : ℕ)
    (h : ∀ j, ∑ i, (∑ k, A i k) * A i j = m) :
    IsGreatest (sqNormValues A) (m : ℝ) := by
  let w (i : Fin 3) : ℝ := ∑ k, (A i k : ℝ)
  have col (j : Fin 3) : ∑ i, w i * (A i j : ℝ) = m := by
    dsimp [w]
    exact_mod_cast h j
  have weighted (f : Fin 3 → ℝ) :
      ∑ i, w i * (∑ j, (A i j : ℝ) * f j) = m * ∑ j, f j := calc
    _ = ∑ j, (∑ i, w i * (A i j : ℝ)) * f j := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp_rw [col]; rw [Finset.mul_sum]
  have total : ∑ i, w i ^ 2 = (m : ℝ) * 3 := by
    simpa [w, pow_two, Fin.sum_univ_three] using weighted (fun _ => 1)
  let c : ℝ := (Real.sqrt 3)⁻¹
  have hc : c ^ 2 = (1 : ℝ) / 3 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · refine ⟨fun _ => c, ?_, ?_⟩
    · simp [hc]
    · have one (i : Fin 3) : (∑ j, (A i j : ℝ) * c) ^ 2 = w i ^ 2 * c ^ 2 := by
        rw [← Finset.sum_mul, mul_pow]
      simp_rw [one]
      rw [← Finset.sum_mul, total, hc]
      ring
  · rintro r ⟨x, hx, rfl⟩
    calc
      _ ≤ ∑ i, w i * (∑ j, (A i j : ℝ) * x j ^ 2) :=
        Finset.sum_le_sum fun i _ => row_bound (A i) x
      _ = _ := by rw [weighted (fun j => x j ^ 2), hx, mul_one]

private theorem rank_one (u v : Fin 3 → ℕ) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (sqNormValues A)
      (((∑ i, u i ^ 2) * (∑ i, v i ^ 2) : ℕ) : ℝ) := by
  let A : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j => u i * v j
  let a : ℝ := ∑ i, (u i : ℝ) ^ 2
  let b : ℝ := ∑ i, (v i : ℝ) ^ 2
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have energy (x : Fin 3 → ℝ) :
      ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 = a * (∑ j, (v j : ℝ) * x j) ^ 2 := by
    simp only [A, a, Matrix.of_apply, Nat.cast_mul, mul_assoc, ← Finset.mul_sum,
      mul_pow, ← Finset.sum_mul]
  have top (x : Fin 3 → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
      ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2 ≤ a * b := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (v i : ℝ)) x
    rw [hx, mul_one] at h
    rw [energy]
    exact mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨A, ?_⟩
  push_cast
  change IsGreatest (sqNormValues A) (a * b)
  refine ⟨?_, fun _ ⟨x, hx, he⟩ => he ▸ top x hx⟩
  by_cases hz : b = 0
  · let x : Fin 3 → ℝ := ![1, 0, 0]
    have hx : ∑ i, x i ^ 2 = 1 := by norm_num [x, Fin.sum_univ_succ]
    refine ⟨x, hx, le_antisymm ?_ (top x hx)⟩
    rw [hz, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · let c := Real.sqrt b
    have hc : c ^ 2 = b := Real.sq_sqrt hb
    let x (i : Fin 3) : ℝ := (v i : ℝ) / c
    have hx : ∑ i, x i ^ 2 = 1 := by
      simp only [x, div_pow, ← Finset.sum_div, hc]
      exact div_self hz
    have hdot : ∑ i, (v i : ℝ) * x i = b / c := by
      simp only [x, ← mul_div_assoc, ← Finset.sum_div, ← pow_two, b]
    refine ⟨x, hx, ?_⟩
    rw [energy, hdot, div_pow, hc, pow_two, mul_div_cancel_right₀ _ hz]

private theorem scale {m : ℕ} (d : ℕ)
    (h : ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (sqNormValues A) (m : ℝ)) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (sqNormValues A) (((d ^ 2 * m) : ℕ) : ℝ) := by
  obtain ⟨A, ⟨x, hx, he⟩, hmax⟩ := h
  let B : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j => d * A i j
  have energy (y : Fin 3 → ℝ) : ∑ i, (∑ j, (B i j : ℝ) * y j) ^ 2 =
      (d : ℝ) ^ 2 * ∑ i, (∑ j, (A i j : ℝ) * y j) ^ 2 := by
    simp only [B, Matrix.of_apply, Nat.cast_mul, mul_assoc, ← Finset.mul_sum, mul_pow]
  refine ⟨B, ⟨x, hx, ?_⟩, ?_⟩
  · rw [energy, Nat.cast_mul, Nat.cast_pow, he]
  · rintro r ⟨y, hy, rfl⟩
    rw [energy, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (hmax (show _ ∈ sqNormValues A from ⟨y, hy, rfl⟩)) (sq_nonneg _)

private theorem cyclic (a b c : ℕ) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (sqNormValues A)
      ((a^2 + b^2 + c^2 + a*b + b*c + c*a : ℕ) : ℝ) := by
  let A : Matrix (Fin 3) (Fin 3) ℕ := ![![a,b,0], ![b,c,0], ![c,a,0]]
  let M : ℝ := a^2 + b^2 + c^2 + a*b + b*c + c*a
  let D : ℝ := a*b + b*c + c*a
  have energy (x : Fin 3 → ℝ) : ∑ i, (∑ j, (A i j : ℝ) * x j)^2 =
      M * (x 0 ^ 2 + x 1 ^ 2) - D * (x 0 - x 1)^2 := by
    simp [A, M, D, Fin.sum_univ_three]
    ring
  refine ⟨A, ?_⟩
  push_cast
  change IsGreatest (sqNormValues A) M
  let e : ℝ := (Real.sqrt 2)⁻¹
  have he : e ^ 2 = (1:ℝ)/2 := by dsimp [e]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨⟨![e,e,0], ?_, ?_⟩, ?_⟩
  · norm_num [Fin.sum_univ_succ, he]
  · rw [energy]; norm_num [he]
  · rintro r ⟨x, hx, rfl⟩
    rw [energy]
    simp only [Fin.sum_univ_three] at hx
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    nlinarith [mul_nonneg hD (sq_nonneg (x 0-x 1)), mul_nonneg hM (sq_nonneg (x 2)),
      congrArg (M * ·) hx]

private theorem box_certificate (m : ℕ) (w u : Fin 3 → ℕ)
    (hbox : ∀ i, 2*u i ≤ w i) (hlen : ∑ i, w i ^ 2 = 3*m)
    (hdot : ∑ i, w i * u i = m) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (sqNormValues A) (m : ℝ) := by
  let A : Matrix (Fin 3) (Fin 3) ℕ :=
    Matrix.of fun i j => if j = 2 then w i - 2*u i else u i
  have row (i : Fin 3) : ∑ j, A i j = w i := by
    simp [A, Fin.sum_univ_three]
    have := hbox i
    omega
  have last : ∑ i, w i * (w i - 2*u i) = m := by
    have h (i : Fin 3) : w i * (w i - 2*u i) + 2*(w i*u i) = w i ^ 2 := by
      have := Nat.sub_add_cancel (hbox i)
      nlinarith [congrArg (w i * ·) this]
    have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => h i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdot, hlen] at hs
    omega
  refine ⟨A, balanced A m ?_⟩
  intro j
  simp_rw [row]
  by_cases h : j = 2
  · simpa [A, h] using last
  · simpa [A, h] using hdot

/-- The classical three-square theorem on squarefree inputs outside 7 mod 8. -/
def H1 : Prop := ∀ m : ℕ, Squarefree m → m % 8 ≠ 7 → ∃ v : Fin 3 → ℕ, ∑ i, v i ^ 2 = m

/-- One bounded linear equation in three variables, after representing 3m as a sum of three squares. -/
def H2 : Prop := ∀ m : ℕ, Squarefree m → m % 8 = 7 → m ≠ 7 → m ≠ 47 →
  (∀ d : ℕ, d ∣ m → d % 8 = 1 ∨ d % 8 = 7) →
  ∃ w u : Fin 3 → ℕ, (∀ i, 2 * u i ≤ w i) ∧ ∑ i, w i ^ 2 = 3*m ∧ ∑ i, w i * u i = m

theorem main : H1 → H2 → type_of% @OMA.S_mo_314293.main := by
  intro three box n
  obtain ⟨m, t, rfl, hsf⟩ := Nat.sq_mul_squarefree n
  apply scale t
  by_cases hm : m % 8 = 7
  · by_cases h7 : m = 7
    · subst m; exact_mod_cast cyclic 2 1 0
    by_cases h47 : m = 47
    · subst m; exact_mod_cast cyclic 5 2 1
    by_cases hd : ∀ d : ℕ, d ∣ m → d % 8 = 1 ∨ d % 8 = 7
    · obtain ⟨w,u,hb,hl,hu⟩ := box m hsf hm h7 h47 hd
      exact box_certificate m w u hb hl hu
    · obtain ⟨d, hbad⟩ := not_forall.mp hd
      obtain ⟨hdm, hres⟩ := Classical.not_imp.mp hbad
      obtain ⟨e, he⟩ := hdm
      have hde : (d % 8 * (e % 8)) % 8 = 7 := by rw [← Nat.mul_mod, ← he, hm]
      have hd7 : d % 8 ≠ 7 := fun h => hres (Or.inr h)
      have hd1 : d % 8 ≠ 1 := fun h => hres (Or.inl h)
      have he7 : e % 8 ≠ 7 := by
        by_contra! h
        rw [h] at hde
        omega
      rw [he] at hsf ⊢
      obtain ⟨u, hu⟩ := three d (hsf.squarefree_of_dvd (dvd_mul_right _ _)) hd7
      obtain ⟨v, hv⟩ := three e (hsf.squarefree_of_dvd (dvd_mul_left _ _)) he7
      simpa only [hu, hv] using rank_one u v
  · obtain ⟨v, hv⟩ := three m hsf hm
    have one : ∑ i, (![1,0,0] : Fin 3 → ℕ) i ^ 2 = 1 := by norm_num [Fin.sum_univ_succ]
    simpa only [one, mul_one, hv] using rank_one v ![1,0,0]

end OMA.R_mo_314293_R2
