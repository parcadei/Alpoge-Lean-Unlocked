import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import P.StableOfIntegralPairing_M71359

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem complex_phase_add (s t : ℂ) : complex_phase (s + t) = complex_phase s * complex_phase t := by
  unfold complex_phase; rw [mul_add, exp_add]

theorem complex_phase_zero : complex_phase 0 = 1 := by simp [complex_phase]

theorem complex_phase_ne_zero (t : ℂ) : complex_phase t ≠ 0 := exp_ne_zero _

theorem complex_phase_int (N : ℤ) : complex_phase N = (-1 : ℂ) ^ N := by
  unfold complex_phase; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem complex_phase_even (N : ℤ) : complex_phase (2 * N) = 1 := by
  unfold complex_phase
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem complex_phase_sum_2 {α : Type} (s : Finset α) (t : α → ℂ) :
    complex_phase (∑ i ∈ s, t i) = ∏ i ∈ s, complex_phase (t i) := by
  unfold complex_phase; rw [Finset.mul_sum, exp_sum]

theorem norm_complex_phase_eq_exp (t : ℂ) : ‖complex_phase t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold complex_phase; rw [norm_exp]; congr 1; simp

theorem differentiable_complex_phase : Differentiable ℂ complex_phase := by
  unfold complex_phase; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem complexify_add_1 (a b : n → ℝ) :
    complexify_vector_1 (a + b) = complexify_vector_1 a + complexify_vector_1 b := by
  funext i; simp [complexify_vector_1]

omit [Fintype n] [DecidableEq n] in
theorem complexify_neg (a : n → ℝ) : complexify_vector_1 (-a) = -complexify_vector_1 a := by
  funext i; simp [complexify_vector_1]

omit [Fintype n] [DecidableEq n] in
theorem complexify_smul (c : ℝ) (a : n → ℝ) :
    complexify_vector_1 (c • a) = (c : ℂ) • complexify_vector_1 a := by
  funext i; simp [complexify_vector_1]

omit [DecidableEq n] in
theorem complexify_dot_product_2 (a b : n → ℝ) :
    complexify_vector_1 a ⬝ᵥ complexify_vector_1 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [complexify_vector_1, dotProduct]

omit [DecidableEq n] in
theorem period_vector_add (a b : period_coordinate_space n) :
    period_vector Ω (a + b) = period_vector Ω a + period_vector Ω b := by
  simp only [period_vector, Prod.fst_add, Prod.snd_add, complexify_add_1, mulVec_add]; abel

omit [DecidableEq n] in
theorem period_vector_neg (a : period_coordinate_space n) : period_vector Ω (-a) = -period_vector Ω a := by
  simp only [period_vector, Prod.fst_neg, Prod.snd_neg, complexify_neg, mulVec_neg]; abel

omit [DecidableEq n] in
theorem period_map_real_smul (c : ℝ) (a : period_coordinate_space n) :
    period_vector Ω (c • a) = (c : ℂ) • period_vector Ω a := by
  simp only [period_vector, Prod.smul_fst, Prod.smul_snd, complexify_smul, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem dot_mul_vec_comm_of_symm (h : Ω.IsSymm) (x y : n → ℂ) :
    x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem period_vector_pairing_identity (h : Ω.IsSymm) (a b : period_coordinate_space n) :
    complexify_vector_1 a.1 ⬝ᵥ period_vector Ω b = complexify_vector_1 b.1 ⬝ᵥ period_vector Ω a + real_pairing a
      b := by
  simp only [period_vector, dotProduct_add, real_pairing, complexify_dot_product_2]
  rw [dot_mul_vec_comm_of_symm h (complexify_vector_1 a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem real_pairing_skew (a b : period_coordinate_space n) : real_pairing b a = -real_pairing a b := by
  simp only [real_pairing]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem real_pairing_add_left_2 (a b c : period_coordinate_space n) :
    real_pairing (a + b) c = real_pairing a c + real_pairing b c := by
  simp only [real_pairing, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem real_pairing_add_right_2 (a b c : period_coordinate_space n) :
    real_pairing a (b + c) = real_pairing a b + real_pairing a c := by
  simp only [real_pairing, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem real_pairing_smul_left_2 (c : ℝ) (a b : period_coordinate_space n) :
    real_pairing (c • a) b = c * real_pairing a b := by
  simp only [real_pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem real_pairing_smul_right (c : ℝ) (a b : period_coordinate_space n) :
    real_pairing a (c • b) = c * real_pairing a b := by
  simp only [real_pairing, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem real_pairing_period_eq_dot_sub_dot (l l' : (n → ℤ) × (n → ℤ)) :
    real_pairing (period_lattice_vector l) (period_lattice_vector l') =
      ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [real_pairing, period_lattice_vector, dotProduct]

omit [DecidableEq n] in
theorem complexify_dot_im (x : n → ℝ) (z : n → ℂ) :
    (complexify_vector_1 x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [complexify_vector_1, dotProduct]

omit [DecidableEq n] in
theorem im_mul_vec_complexify (x : n → ℝ) :
    (fun i => ((Ω *ᵥ complexify_vector_1 x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [complexify_vector_1, mulVec, dotProduct]

omit [DecidableEq n] in
theorem riemann_theta_period_shift (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    riemann_theta Ω (z + period_vector Ω (period_lattice_vector l)) =
      complex_phase (-(complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ
        (Ω *ᵥ complexify_vector_1 (period_lattice_vector l).1 + 2 • z))) * riemann_theta Ω z := by
  unfold riemann_theta
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← complex_phase_add]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + complexify_vector_1 (period_lattice_vector l).1 := by
    funext i; simp [complexify_vector_1, period_lattice_vector]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ complexify_vector_1 (period_lattice_vector l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [complexify_vector_1, period_lattice_vector, dotProduct]
  rw [e1]
  have spe_100 : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
    (m i : ℂ)) + 2 • (z + period_vector Ω (period_lattice_vector l))) =
      (-(complexify_vector_1 (period_lattice_vector l).1 ⬝ᵥ (Ω *ᵥ complexify_vector_1 (period_lattice_vector l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + complexify_vector_1 (period_lattice_vector l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + complexify_vector_1 (period_lattice_vector l).1) + 2 • z)) + 2 *
          ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [period_vector, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [dot_mul_vec_comm_of_symm h (complexify_vector_1 (period_lattice_vector l).1) (fun i => (m i : ℂ))]
    ring
  rw [spe_100, complex_phase_add, complex_phase_even, mul_one]

omit [DecidableEq n] in
theorem riemann_theta_neg (z : n → ℂ) : riemann_theta Ω (-z) = riemann_theta Ω z := by
  unfold riemann_theta
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem summable_exp_neg_sum_abs_1 : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
  have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun l => (Real.exp_pos _).le) fun s => ?_
  set t : Finset ℤ := s.biUnion fun l => Finset.univ.image l with ht
  have hs : s ⊆ Fintype.piFinset fun _ : n => t := by
    intro l hl
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ l ∈ s, Real.exp (-∑ i, |(l i : ℝ)|)
      ≤ ∑ l ∈ Fintype.piFinset fun _ : n => t, Real.exp (-∑ i, |(l i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _i : n, ∑ k ∈ t, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

omit [DecidableEq n] in
theorem pos_def_lower_bound {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have is_compatible_lie_extension : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have tendsto_inv_pow_at_top_zero : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, tendsto_inv_pow_at_top_zero.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have h2 : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ i, |x i| ≤ N * ‖x‖ := by
    calc ∑ i, |x i| ≤ ∑ _i : n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
      _ = Fintype.card n * ‖x‖ := by simp
      _ ≤ _ := by rw [hN]; nlinarith
  have h4 : (∑ i, |x i|) ^ 2 ≤ (N * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3 2
  calc c / N ^ 2 * (∑ i, |x i|) ^ 2 ≤ c / N ^ 2 * (N * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h2

omit [DecidableEq n] in
theorem abs_dot_product_le_sum (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem norm_theta_term_le_prod {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (h_mem_2487 : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖complex_phase ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = complexify_vector_1 x := by funext i; simp [complexify_vector_1, hx]
  rw [e, norm_complex_phase_eq_exp, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (complexify_vector_1 x ⬝ᵥ (Ω *ᵥ complexify_vector_1 x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, complexify_dot_im,
      complexify_dot_im,
      im_mul_vec_complexify, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine abs_dot_product_le_sum _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact abs_dot_product_le_sum _ _ fun j => by simpa using h_mem_2487 i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := abs_dot_product_le_sum _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤
    (complexify_vector_1 x ⬝ᵥ (Ω *ᵥ complexify_vector_1 x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end ExplicitBounds_1.ArithmeticLinearAlgebra

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix MvPolynomial
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ →
    k} {θ : matrix_parameter_space n → k}

def matrix_parameter_bilinear_form (n : Type) [Fintype n] : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ matrix_parameter_pairing
  (fun a b c => by simp only [matrix_parameter_pairing, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by
    simp only [matrix_parameter_pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [matrix_parameter_pairing, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by
    simp only [matrix_parameter_pairing, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem matrix_pairing_eq_sum (a b : matrix_parameter_space n) :
    matrix_parameter_pairing a b = matrix_parameter_bilinear_form n a b := rfl

omit [DecidableEq n] in
theorem matrix_pairing_skew (a b : matrix_parameter_space n) :
    matrix_parameter_bilinear_form n a b = -matrix_parameter_bilinear_form n b a := by
  simp only [← matrix_pairing_eq_sum, matrix_parameter_pairing, dotProduct_comm a.1,
    dotProduct_comm a.2]; ring

def integral_matrix_parameter (z : (n → ℤ) × (n → ℤ)) : matrix_parameter_space n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_matrix_lattice_iff_2 {l : matrix_parameter_space n} :
    l ∈ prime_matrix_lattice n ↔ ∃ z, l = integral_matrix_parameter z := by
  simp only [prime_matrix_lattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem smul_matrix_parameter_of_residues {m : ℕ} (hm : m ≠ 0) (b : paired_residue_indices n m) :
    m • matrix_parameter_of_residues b = integral_matrix_parameter (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [matrix_parameter_of_residues, integral_matrix_parameter] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem nsmul_residue_mem_lattice {m : ℕ} (hm : m ≠ 0) (b : paired_residue_indices n m) :
    m • matrix_parameter_of_residues b ∈ prime_matrix_lattice n :=
  mem_matrix_lattice_iff_2.2 ⟨_, smul_matrix_parameter_of_residues hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem sq_smul_mem_lattice {a : matrix_parameter_space n} (h : r • a ∈ prime_matrix_lattice n) :
    r ^ 2 • a ∈ prime_matrix_lattice n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem exists_lattice_residue_representative {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : matrix_parameter_space n}
    (h : m • β = integral_matrix_parameter z) :
    ∃ b : paired_residue_indices n m, β - matrix_parameter_of_residues b ∈ prime_matrix_lattice n ∧ ∀ i,
      ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), mem_matrix_lattice_iff_2.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [integral_matrix_parameter] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [integral_matrix_parameter] using congrFun (congrArg Prod.snd h) i)

def matrix_parameter_pairing_1 (e : ℚ → k) (θ : matrix_parameter_space n → k) (A β : matrix_parameter_space n) : k :=
  e (matrix_parameter_pairing β A) * θ (A + β)

variable (h : EvenMatrixThetaRelations r e θ)
include h

theorem character_zero_1 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem rational_character_ne_zero (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, character_zero_1 h]))

theorem prod_character_eq_character_sum {J : Type} (s : Finset J) (f : J → ℚ) :
    ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character_zero_1 h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem character_two_mul_1 (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [character_zero_1 h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by
      push_cast; ring] at this
    rw [← this, ih]

theorem theta_translate_neg_neg (A β : matrix_parameter_space n) :
    matrix_parameter_pairing_1 e θ (-A) (-β) = matrix_parameter_pairing_1 e θ A β := by
  rw [matrix_parameter_pairing_1, matrix_parameter_pairing_1, ← neg_add, h.even, matrix_pairing_eq_sum,
    matrix_pairing_eq_sum]
  simp

theorem theta_transform_zero (β : matrix_parameter_space n) : matrix_parameter_pairing_1 e θ 0 β = θ β := by
  rw [matrix_parameter_pairing_1, matrix_pairing_eq_sum, map_zero, character_zero_1 h, zero_add, one_mul]

theorem exists_lattice_change_factor {β β' : matrix_parameter_space n} (hl : β - β' ∈ prime_matrix_lattice n) :
    ∃ u, u ≠ 0 ∧ ∀ A, matrix_parameter_pairing_1 e θ A β = u * matrix_parameter_pairing_1 e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + matrix_parameter_pairing β' l), rational_character_ne_zero h _, fun A => ?_⟩
  rw [matrix_parameter_pairing_1, matrix_parameter_pairing_1, ← add_assoc, h.eve_101 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [matrix_pairing_eq_sum, map_add, LinearMap.add_apply, matrix_pairing_skew l A]
  congr 2
  ring

theorem exists_paired_residue_coefficients (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J]
    (blo_104 : Fintype.card J = 2 * r)
    (β : J → matrix_parameter_space n) (h₁ : ∀ j, r ^ 2 • β j ∈ prime_matrix_lattice n) (h₂ : r • ∑ j,
      β j ∈ prime_matrix_lattice n) :
    ∃ (κ : paired_residue_indices n r → k) (ι : paired_residue_indices n r → J → paired_residue_indices n (r ^ 2)),
      ∀ (A : J → matrix_parameter_space n) (B : matrix_parameter_space n),
      ∑ j, A j = r • B → ∏ j, matrix_parameter_pairing_1 e θ (A j) (β j) = ∑ b, κ b * ∏ j,
        matrix_parameter_pairing_1 e θ (A j - B) (matrix_parameter_of_residues (ι b j)) := by
  have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.exists_shift_norm_prod_ge
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ tendsto_inv_pow_at_top_zero]⟩
  have : ∀ (b : paired_residue_indices n r) j, ∃ i : paired_residue_indices n (r ^ 2), ∃ u, ∀ A,
      matrix_parameter_pairing_1 e θ A (β j - δ + matrix_parameter_of_residues b) = u * matrix_parameter_pairing_1 e θ A
        (matrix_parameter_of_residues i) := fun b j => by
    obtain ⟨z, hz⟩ :=
      mem_matrix_lattice_iff_2.1
      (show r ^ 2 • (β j - δ + matrix_parameter_of_residues b) ∈ prime_matrix_lattice n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by
        rwa [sq, mul_smul,
          ← hδ])) (sq_smul_mem_lattice (nsmul_residue_mem_lattice hr b)))
    obtain ⟨i, h1, -⟩ := exists_lattice_residue_representative (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := exists_lattice_change_factor h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - matrix_parameter_pairing (matrix_parameter_of_residues b)
    (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq blo_104).symm
  have s1 : ∀ (A : J → matrix_parameter_space n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) :=
    fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, blo_104]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j =>
    θ (A j - B + (β j - δ) + matrix_parameter_of_residues (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ tendsto_inv_pow_at_top_zero]
    abel
  simp only [e2] at e1
  simp only [matrix_parameter_pairing_1, Finset.prod_mul_distrib, prod_character_eq_character_sum h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have spe_100 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [matrix_parameter_pairing_1, Finset.prod_mul_distrib, prod_character_eq_character_sum h,
    ← add_assoc] at spe_100
  simp only [add_sub_assoc'] at spe_100 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← spe_100]
  have finite_prime_condition_of_max_valuation_diff : ∑ j, matrix_parameter_pairing (β j) (A j) + (c b + matrix_parameter_pairing (matrix_parameter_of_residues b)
    (-(r • (B + δ)))) =
      c b - matrix_parameter_pairing (matrix_parameter_of_residues b) (r • δ) + ∑ j,
        matrix_parameter_pairing (β j - δ + matrix_parameter_of_residues b) (A j - B) := by
    simp only [matrix_pairing_eq_sum, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, blo_104]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, finite_prime_condition_of_max_valuation_diff, h.add]
  ring

end

end ExplicitBounds_1.ArithmeticLinearAlgebra
