module
public import P.LevelCoordinateSpace_M89264
public import P.SummableNormThetaDerivative_M50379

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private def shifted_rational_vector (c : Der_100 g M) (n : Fin g → ℤ) : Fin g → ℚ :=
  fun j => (n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M

private def lattice_phase (c : Der_100 g M) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j, shifted_rational_vector c n j * ((c.2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

private def level_theta_series_term (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (x : level_coordinate_space g M)
    (n : Fin g → ℤ) : ℂ :=
  ((Sum.elim (fun _ => (1 : ℚ))
      (fun p : Der_100 g M × Fin g => shifted_rational_vector (to_rank_index x) n p.2) x : ℚ) :
      ℂ) *
    lattice_phase (to_rank_index x) n *
    period_quadratic_phase (Matrix.of fun j k =>
        shifted_rational_vector (to_rank_index x) n j * shifted_rational_vector (to_rank_index x) n k)
      (if level_coordinate_flag x then shifted_rational_vector (to_rank_index x) n else 0) τ z

private theorem prod_period_phase_eq_phase_sum {ι : Type} (t : Finset ι)
    (A : ι → Matrix (Fin g) (Fin g) ℚ) (v : ι → Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    ∏ s ∈ t, period_quadratic_phase (A s) (v s) τ z =
      period_quadratic_phase (∑ s ∈ t, A s) (∑ s ∈ t, v s) τ z := by
  simp only [period_quadratic_phase, ← Complex.exp_sum]
  congr 1
  simp only [Matrix.sum_apply, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private theorem theta_expansion_gram_phase (m : level_coordinate_space g M →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : monomial_index_type m → Fin g → ℤ) :
    ∏ s, level_theta_series_term τ z s.1 (n s) =
      (monomial_lattice_weight n : ℂ) * theta_monomial_term n *
        period_quadratic_phase (rational_gram_matrix n) (monomial_frequency n) τ z := by
  simp only [level_theta_series_term, Finset.prod_mul_distrib]
  rw [prod_period_phase_eq_phase_sum]
  congr 2
  · rw [monomial_lattice_weight, Rat.cast_prod]
    rfl
  · simp only [theta_monomial_term, lattice_phase, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    rfl

private theorem eval_monomial_eq_indexed_prod (x : level_coordinate_space g M → ℂ) (m : level_coordinate_space g M →₀ ℕ) :
    eval x (monomial m 1) = ∏ s : monomial_index_type m, x s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  simp [Finset.prod_const]

private theorem has_sum_finite_product {X : Type} (k : ℕ) :
    ∀ (f : Fin k → X → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → X => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → X => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨hs', ha'⟩ := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hs i.succ) (fun i => ha i.succ)
    set G : (Fin k → X) → ℂ := fun n => ∏ i, f i.succ (n i) with hG
    have he : ∀ p : X × (Fin k → X),
        ∏ i, f i (Fin.consEquiv (fun _ => X) p i) = f 0 p.1 * G p.2 := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    have hsn : Summable fun p : X × (Fin k → X) => ‖f 0 p.1 * G p.2‖ := (hs 0).mul_norm hs'
    have hm : HasSum (fun p : X × (Fin k → X) => f 0 p.1 * G p.2)
        (a 0 * ∏ i : Fin k, a i.succ) := by
      rw [← (ha 0).tsum_eq, ← ha'.tsum_eq, tsum_mul_tsum_of_summable_norm (hs 0) hs']
      exact hsn.of_norm.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ => X).summable_iff]
      exact hsn.congr fun p => by simp only [Function.comp_apply, he]
    · rw [← (Fin.consEquiv fun _ => X).hasSum_iff, Fin.prod_univ_succ]
      exact hm.congr_fun fun p => by simp only [Function.comp_apply, he]

private theorem has_sum_product_family {ι X : Type} [Fintype ι] (f : ι → X → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖) (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → X => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → X => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨hs', ha'⟩ := has_sum_finite_product (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let φ : (Fin (Fintype.card ι) → X) ≃ (ι → X) := (e.arrowCongr (Equiv.refl X)).symm
  have hφ : ∀ p, ∏ i, f i (φ p i) = ∏ j, f (e.symm j) (p j) := by
    intro p
    exact Fintype.prod_equiv e _ _ fun i => by simp [φ, Equiv.arrowCongr]
  refine ⟨?_, ?_⟩
  · rw [← φ.summable_iff]
    exact hs'.congr fun p => by simp only [Function.comp_apply, hφ]
  · rw [← φ.hasSum_iff, ← Fintype.prod_equiv e.symm (fun j => a (e.symm j)) a fun _ => rfl]
    exact ha'.congr_fun fun p => by simp only [Function.comp_apply, hφ]

private theorem has_sum_grouped_by_fibers {X Y : Type} (F c : X → ℂ) (E : Y → ℂ) (fr : X → Y)
    (hF : ∀ x, F x = c x * E (fr x)) (hs : Summable fun x => ‖F x‖) {a : ℂ} (ha : HasSum F a) :
    Summable (fun y => ‖(∑' x : {x // fr x = y}, c x) * E y‖) ∧
      HasSum (fun y => (∑' x : {x // fr x = y}, c x) * E y) a := by
  let e := Equiv.sigmaFiberEquiv fr
  have hlo_133 : ∀ y, (∑' x : {x // fr x = y}, c x) * E y = ∑' x : {x // fr x = y}, F x := by
    intro y
    rw [← tsum_mul_right]
    exact tsum_congr fun x => by rw [hF, x.2]
  have hsF : Summable fun p => F (e p) := e.summable_iff.mpr hs.of_norm
  have hsN : Summable fun p => ‖F (e p)‖ := e.summable_iff.mpr hs
  refine ⟨?_, ?_⟩
  · have hN := (e.hasSum_iff.mpr hs.hasSum).sigma fun y => (hsN.sigma_factor y).hasSum
    refine hN.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    rw [hlo_133]
    exact norm_tsum_le_tsum_norm (hsN.sigma_factor y)
  · have hA := (e.hasSum_iff.mpr ha).sigma fun y => (hsF.sigma_factor y).hasSum
    refine hA.congr_fun fun y => ?_
    rw [hlo_133]
    rfl

private def period_lattice_vector_2 (c : Der_100 g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private def theta_derivative_term (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : Der_100 g M)
    (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * dotProduct u (Matrix.mulVec τ u) +
    2 * Real.pi * Complex.I * dotProduct u fun j => w j + ((c.2 j : ℕ) : ℂ) / M)

private theorem period_phase_rank_one_eq_theta_term (q : Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) :
    period_quadratic_phase (Matrix.of fun j k => q j * q k) q τ w =
      theta_series_lattice_term τ w (fun j => (q j : ℝ)) := by
  simp only [period_quadratic_phase, theta_series_lattice_term, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Complex.ofReal_ratCast, Rat.cast_mul]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem period_phase_zero_vector (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    period_quadratic_phase A 0 τ z = period_quadratic_phase A v τ 0 := by
  simp [period_quadratic_phase]

private theorem quadratic_coordinate_eval (c : Der_100 g M) (n : Fin g → ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    lattice_phase c n * period_quadratic_phase (Matrix.of fun j k => shifted_rational_vector c n j * shifted_rational_vector c n k)
      (shifted_rational_vector c n) τ w = theta_derivative_term τ w c n := by
  simp only [lattice_phase, period_quadratic_phase, theta_derivative_term, ← Complex.exp_add, dotProduct,
    Matrix.mulVec, Matrix.of_apply]
  congr 1
  push_cast [shifted_rational_vector]
  have h1 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) *
      ∑ y, τ x y * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) =
      ∑ x, ∑ y, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) *
        τ x y :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * (w x + ((c.2 x : ℕ) : ℂ) / M) =
      ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((c.2 x : ℕ) : ℂ) / M +
        ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * w x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

private theorem norm_lattice_phase (c : Der_100 g M) (n : Fin g → ℤ) : ‖lattice_phase c n‖ = 1 := by
  rw [lattice_phase, Complex.norm_exp]
  simp

private theorem norm_shifted_theta_term (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : Der_100 g M) (n : Fin g → ℤ) :
    ‖theta_derivative_term τ w c n‖ = ‖theta_series_lattice_term τ w (period_lattice_vector_2 c n)‖ := by
  rw [← quadratic_coordinate_eval, norm_mul, norm_lattice_phase, one_mul, period_phase_rank_one_eq_theta_term]
  congr 3
  funext j
  simp [shifted_rational_vector, period_lattice_vector_2]

private theorem summable_weighted_theta_norm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (s : Multiset (Fin g)) (w : Fin g → ℂ) (c : Der_100 g M) :
    Summable fun n => ‖weighted_degree_1 s (period_lattice_vector_2 c n) * theta_derivative_term τ w c n‖ := by
  refine (summable_norm_theta_derivative s hτ (fun j => ((c.1 j : ℕ) : ℝ) / M) w).congr fun n => ?_
  rw [norm_mul, norm_mul, norm_shifted_theta_term]
  rfl

section

open Matrix Real

private def coordinate_functional_1 (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma pairing_eq_dot_product_2 (u v : Fin g → ℂ) : coordinate_functional_1 u v = u ⬝ᵥ v := by
  simp [coordinate_functional_1, dotProduct]

private lemma norm_coordinate_functional_le (u : Fin g → ℂ) : ‖coordinate_functional_1 u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [pairing_eq_dot_product_2, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def theta_summand_real_shift (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma theta_exponent_re (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma norm_theta_term_le_1 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖theta_summand_real_shift τ u b z‖ ≤
      Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) := by
  rw [theta_summand_real_shift, Complex.norm_exp, theta_exponent_re]
  refine Real.exp_le_exp.mpr ?_
  have h_loc_5629 : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h_loc_5629 j
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  nlinarith [pi_pos]

private lemma has_fderiv_at_theta_summand (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (theta_summand_real_shift τ u b)
      (theta_summand_real_shift τ u b z • ((2 * π * Complex.I) • coordinate_functional_1 fun j => (u j : ℂ))) z := by
  have he : theta_summand_real_shift τ u b = fun x => Complex.exp ((π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
        fun j => (b j : ℂ))) + ((2 * π * Complex.I) • coordinate_functional_1 fun j => (u j : ℂ)) x) := by
    funext x
    simp only [theta_summand_real_shift, _root_.smul_apply, pairing_eq_dot_product_2, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * Complex.I) • coordinate_functional_1 fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma abs_coordinate_le_exp_sum_abs (u : Fin g → ℝ) (j : Fin g) : |u j| ≤ Real.exp (∑ k, |u k|) := by
  have := Finset.single_le_sum (f := fun k => |u k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [Real.add_one_le_exp (∑ k, |u k|)]

private lemma norm_theta_derivative_term_le (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖theta_summand_real_shift τ u b z • ((2 * π * Complex.I) • coordinate_functional_1 fun j => (u j : ℂ))‖ ≤
      2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
  have hT := norm_theta_term_le_1 τ hq u b z hz
  have hL : ‖coordinate_functional_1 fun j => (u j : ℂ)‖ ≤ Real.exp (∑ j, |u j|) := by
    refine (norm_coordinate_functional_le _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖theta_summand_real_shift τ u b z‖ * (2 * π * ‖coordinate_functional_1 fun j => (u j : ℂ)‖)
      ≤ Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) *
          (2 * π * Real.exp (∑ j, |u j|)) := by
        gcongr
    _ = 2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

private theorem summable_weighted_theta_norm_1 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (z : Fin g → ℂ)
    (c : Der_100 g M) (j : Fin g) :
    Summable (fun n : Fin g → ℤ => ‖((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M))‖) ∧
      HasSum (fun n : Fin g → ℤ => ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M)))
        (theta_coordinate_derivative M τ z c j) := by
  obtain ⟨lam, homogeneous_pred, hq⟩ := Siegel_1.exists_pos_lower_bound_imaginary_form hτ
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have h_loc_5629 : ∀ n w, Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => w j + ((c.2 j : ℕ) : ℂ) / M)) = theta_summand_real_shift τ (idx n) shift w := by
    intro n w
    simp only [theta_summand_real_shift, idx, shift]
    push_cast
    rfl
  have h_loc_17619 : ∀ n : Fin g → ℤ, ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (idx n j : ℂ) := by
    intro n
    simp only [idx]
    push_cast
    rfl
  simp only [h_loc_5629, h_loc_17619]
  have hθ : (fun w => the_102 M τ w c) =
      fun w => ∑' n, theta_summand_real_shift τ (idx n) shift w := by
    funext w
    rw [the_102]
    exact tsum_congr fun n => h_loc_5629 n w
  obtain ⟨R, h_loc_18331⟩ : ∃ R : ℝ, R = ‖z‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [h_loc_18331]; positivity
  have height_bound_prod : Summable fun n : Fin g → ℤ =>
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    refine (gaussian_lattice_product_bound 0 (mul_pos pi_pos homogeneous_pred) one_ne_zero (2 * π * R + 1)
      fun j => ((c.1 j : ℕ) : ℝ) / M).congr fun n => ?_
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, idx]
    congr 3 <;> exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hball : ∀ x ∈ Metric.ball z 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := Complex.abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z‖ + ‖x - z‖ := norm_le_norm_add_norm_sub' x z
      _ ≤ R := by rw [h_loc_18331]; linarith
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hnorm : ∀ n, ‖theta_summand_real_shift τ (idx n) shift z‖ ≤
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    intro n
    refine (norm_theta_term_le_1 τ hq (idx n) shift z (hball z hz)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ∑ j, |idx n j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith
  have eq_zero_of_rat_mul_integral : Summable fun n => theta_summand_real_shift τ (idx n) shift z :=
    (height_bound_prod.of_nonneg_of_le (fun n => norm_nonneg _) hnorm).of_norm
  have hD := hasFDerivAt_tsum_of_isPreconnected (height_bound_prod.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z 1).isPreconnected
    (fun n x _ => has_fderiv_at_theta_summand τ (idx n) shift x)
    (fun n x hx => norm_theta_derivative_term_le τ hq _ _ x (hball x hx)) hz eq_zero_of_rat_mul_integral hz
  have h_loc_15195 : Summable fun n =>
      theta_summand_real_shift τ (idx n) shift z •
        ((2 * π * Complex.I) • coordinate_functional_1 fun j => (idx n j : ℂ)) :=
    Summable.of_norm_bounded (height_bound_prod.mul_left (2 * π))
      fun n => norm_theta_derivative_term_le τ hq _ _ z (hball z hz)
  have hA := (h_loc_15195.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1))).div_const
    (2 * π * Complex.I)
  have h_loc_24267 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  refine ⟨?_, ?_⟩
  · refine (height_bound_prod.mul_left 1).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |idx n j| * ‖theta_summand_real_shift τ (idx n) shift z‖
        ≤ Real.exp (∑ k, |idx n k|) *
          Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + 2 * π * R * ∑ j, |idx n j|) :=
          mul_le_mul (abs_coordinate_le_exp_sum_abs _ j) (norm_theta_term_le_1 τ hq _ _ z (hball z hz))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
          rw [← Real.exp_add]
          ring_nf
  · rw [theta_coordinate_derivative, hθ, hD.fderiv]
    refine hA.congr_fun fun n => ?_
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul,
      pairing_eq_dot_product_2, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp

end

private theorem theta_summable_and_has_sum {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (z : Fin g → ℂ)
    (x : level_coordinate_space g M) :
    Summable (fun n => ‖level_theta_series_term τ z x n‖) ∧ HasSum (level_theta_series_term τ z x) (level_theta_coordinates M τ z x) := by
  rcases x with (c | c) | ⟨c, j⟩
  · have ht : ∀ n, level_theta_series_term τ z (Sum.inl (Sum.inl c)) n = theta_derivative_term τ 0 c n := by
      intro n
      simp only [level_theta_series_term, level_coordinate_flag, to_rank_index, Sum.elim_inl, id_eq,
        Rat.cast_one, one_mul, Bool.false_eq_true, ite_false]
      rw [period_phase_zero_vector _ (shifted_rational_vector c n), quadratic_coordinate_eval]
    have hs : Summable fun n => ‖theta_derivative_term τ 0 c n‖ := by
      simpa [weighted_degree_1] using summable_weighted_theta_norm hτ 0 0 c
    have wed_100 : level_theta_coordinates M τ z (Sum.inl (Sum.inl c)) = ∑' n, theta_derivative_term τ 0 c n := rfl
    rw [wed_100, show level_theta_series_term τ z (Sum.inl (Sum.inl c)) = theta_derivative_term τ 0 c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, level_theta_series_term τ z (Sum.inl (Sum.inr c)) n = theta_derivative_term τ z c n := by
      intro n
      simp only [level_theta_series_term, level_coordinate_flag, to_rank_index, Sum.elim_inl, Sum.elim_inr,
        id_eq, Rat.cast_one, one_mul, ite_true]
      rw [quadratic_coordinate_eval]
    have hs : Summable fun n => ‖theta_derivative_term τ z c n‖ := by
      simpa [weighted_degree_1] using summable_weighted_theta_norm hτ 0 z c
    have wed_100 : level_theta_coordinates M τ z (Sum.inl (Sum.inr c)) = ∑' n, theta_derivative_term τ z c n := rfl
    rw [wed_100, show level_theta_series_term τ z (Sum.inl (Sum.inr c)) = theta_derivative_term τ z c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, level_theta_series_term τ z (Sum.inr (c, j)) n =
        ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) * theta_derivative_term τ z c n := by
      intro n
      simp only [level_theta_series_term, level_coordinate_flag, to_rank_index, Sum.elim_inr, ite_true]
      rw [mul_assoc, quadratic_coordinate_eval]
      congr 1
      push_cast [shifted_rational_vector]
      rfl
    obtain ⟨h1, h2⟩ := summable_weighted_theta_norm_1 hτ z c j
    show _ ∧ HasSum _ (theta_coordinate_derivative M τ z c j)
    refine ⟨h1.congr fun n => ?_, h2.congr_fun fun n => ?_⟩
    · rw [ht]
      rfl
    · rw [ht]
      rfl

private theorem summable_gram_phase_expansion {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (z : Fin g → ℂ)
    (m : level_coordinate_space g M →₀ ℕ) :
    Summable (fun n : monomial_index_type m → Fin g → ℤ =>
        ‖(monomial_lattice_weight n : ℂ) * theta_monomial_term n *
          period_quadratic_phase (rational_gram_matrix n) (monomial_frequency n) τ z‖) ∧
      HasSum (fun n : monomial_index_type m → Fin g → ℤ =>
          (monomial_lattice_weight n : ℂ) * theta_monomial_term n *
            period_quadratic_phase (rational_gram_matrix n) (monomial_frequency n) τ z)
        (eval (level_theta_coordinates M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := has_sum_product_family (fun s : monomial_index_type m => level_theta_series_term τ z s.1)
    (fun s => level_theta_coordinates M τ z s.1) (fun s => (theta_summable_and_has_sum hτ z s.1).1)
    (fun s => (theta_summable_and_has_sum hτ z s.1).2)
  rw [eval_monomial_eq_indexed_prod]
  simp only [theta_expansion_gram_phase] at hs ha
  exact ⟨hs, ha⟩

private theorem period_quadratic_phase_norm_bound {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (z : Fin g → ℂ)
    (m : level_coordinate_space g M →₀ ℕ) :
    Summable (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖theta_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z‖) ∧
      HasSum (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          theta_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z)
        (eval (level_theta_coordinates M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := summable_gram_phase_expansion hτ z m
  have hc : ∀ TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ), theta_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2 =
      ∑' n : {n : monomial_index_type m → Fin g → ℤ // (rational_gram_matrix n, monomial_frequency n) = TorsionActionCompatibility},
        (monomial_lattice_weight n.1 : ℂ) * theta_monomial_term n.1 := by
    intro TorsionActionCompatibility
    rw [theta_monomial_value]
    exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun n => by
      rw [Prod.ext_iff]) (fun n => (monomial_lattice_weight n.1 : ℂ) * theta_monomial_term n.1)).symm
  have key := has_sum_grouped_by_fibers
    (fun n : monomial_index_type m → Fin g → ℤ => (monomial_lattice_weight n : ℂ) * theta_monomial_term n *
      period_quadratic_phase (rational_gram_matrix n) (monomial_frequency n) τ z)
    (fun n => (monomial_lattice_weight n : ℂ) * theta_monomial_term n)
    (fun TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) => period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z)
    (fun n => (rational_gram_matrix n, monomial_frequency n)) (fun _ => rfl) hs ha
  simp only [hc]
  exact key

theorem level_polynomial_condition_holds_1 : level_theta_polynomial_expansion g M := by
  intro _ Q τ z hτ
  have hQ : ∀ TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      evaluate_level_polynomial Q TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z =
        ∑ m ∈ Q.support, Q.coeff m *
          (theta_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z) := by
    intro TorsionActionCompatibility
    simp only [evaluate_level_polynomial, Finset.sum_mul, mul_assoc]
  have wed_100 : eval (level_theta_coordinates M τ z) Q =
      ∑ m ∈ Q.support, Q.coeff m * eval (level_theta_coordinates M τ z) (monomial m 1) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, eval_monomial, one_mul]
  simp only [hQ, wed_100]
  refine ⟨?_, hasSum_sum fun m _ => (period_quadratic_phase_norm_bound hτ z m).2.mul_left _⟩
  refine (summable_sum (s := Q.support)
    fun m _ => ((period_quadratic_phase_norm_bound hτ z m).1.mul_left ‖Q.coeff m‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun TorsionActionCompatibility => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end w_arith.AbelianHeights_1
