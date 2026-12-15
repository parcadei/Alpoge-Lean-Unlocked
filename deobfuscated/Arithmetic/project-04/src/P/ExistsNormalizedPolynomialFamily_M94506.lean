import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.CoordinateMatrixTransform_M04318
import P.CoordinateTransformIdentityEqSum_M58051
import P.MatrixPowerBoundConjugate_M35319
import P.PairedBoundsOfIterateLe_M38597
import P.EvalSmulOfHomogeneousTernary_M20279
import P.ContinuousCoordinateMatrixTransform_M81619
import P.HermitianFormComparison_M98579

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix_3
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ComplexMatrixMeasure
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ContinuousIntegral_1
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.PolynomialDistribution
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ContinuousMeasures_2
open w_arith.Hyperbolic_1.Log_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.DifferentialMatrix

private def exists_normalized_polynomial_family {P : ℕ} (u : Space_1 P) : Space_1 P := ((Real.sqrt (exists_bounded_radical_certificate u))⁻¹ : ℂ) • u

private theorem quadratic_value_smul_eq_sq_mul {P : ℕ} (a : ℂ) (u : Space_1 P) : exists_bounded_radical_certificate (a • u) = ‖a‖ ^ 2 * exists_bounded_radical_certificate u := by
  unfold exists_bounded_radical_certificate
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem gauge_pos_of_ne_zero {P : ℕ} {u : Space_1 P} (hu : u ≠ 0) : 0 < exists_bounded_radical_certificate u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  unfold exists_bounded_radical_certificate
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem norm_normalize {P : ℕ} {u : Space_1 P} (hu : u ≠ 0) : exists_bounded_radical_certificate (exists_normalized_polynomial_family u) = 1 := by
  have hp := gauge_pos_of_ne_zero hu
  unfold exists_normalized_polynomial_family
  rw [quadratic_value_smul_eq_sq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem eq_sqrt_smul_normalized {P : ℕ} {u : Space_1 P} (hu : u ≠ 0) :
    u = (Real.sqrt (exists_bounded_radical_certificate u) : ℂ) • exists_normalized_polynomial_family u := by
  have hs : (Real.sqrt (exists_bounded_radical_certificate u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (gauge_pos_of_ne_zero hu)).ne'
  unfold exists_normalized_polynomial_family
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem normalize_unit_smul {P : ℕ} (u : Space_1 P) {a : ℂ} (ha : ‖a‖ = 1) :
    exists_normalized_polynomial_family (a • u) = a • exists_normalized_polynomial_family u := by
  unfold exists_normalized_polynomial_family
  rw [quadratic_value_smul_eq_sq_mul, ha, one_pow, one_mul, smul_comm]

private theorem continuous_at_normalize {P : ℕ} {u : Space_1 P} (hu : u ≠ 0) : ContinuousAt exists_normalized_polynomial_family u := by
  have hc : Continuous (exists_bounded_radical_certificate (ι := Fin P)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2
  have hs : (Real.sqrt (exists_bounded_radical_certificate u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (gauge_pos_of_ne_zero hu)).ne'
  show ContinuousAt (fun v : Space_1 P => ((Real.sqrt (exists_bounded_radical_certificate v))⁻¹ : ℂ) • v) u
  exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)).continuousAt.inv₀ hs).smul
    continuousAt_id

private theorem inner_product_cons_smul {N n : ℕ} (hG : PrimeFamilyEstimates) (a : ℂ) (u : Space_1 N) (V : Fin n → Space_1 N) :
    sum_100 (Fin.cons (a • u) V : Fin (n + 1) → Space_1 N) = ‖a‖ ^ 2 * sum_100 (Fin.cons u V : Fin (n + 1) → Space_1 N) := by
  have h := ((hG N (n + 1)).1 (Fin.cons u V : Fin (n + 1) → Space_1 N)).2.2
    (Matrix.diagonal (Fin.cons a fun _ => 1))
  have hB : (fun i => ∑ j, Matrix.diagonal (Fin.cons a fun _ => (1 : ℂ)) i j •
      (Fin.cons u V : Fin (n + 1) → Space_1 N) j) = (Fin.cons (a • u) V : Fin (n + 1) → Space_1 N) := by
    funext i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hB, Matrix.det_diagonal, Fin.prod_univ_succ] at h
  simpa using h


private theorem eval_linear_combination_2 {N R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N)
    (c : Space_1 R) : coordinate_representation_binop σ y c = ∑ i, c i • fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [coordinate_representation_binop, Finset.sum_apply]

private def pair_transform_1 {N n : ℕ} (C : Pair N n) (y : Space_1 N) (i : Fin C.R) : Space_1 N :=
  fun l => MvPolynomial.eval y (C.field i l)

private def pair_component_map {N n : ℕ} (C : Pair N n) (y : Space_1 N) (i : Fin C.R) : Space_1 C.P :=
  fun a => MvPolynomial.eval y (C.value i a)

private def pair_coordinate_map {N n : ℕ} (C : Pair N n) (y : Space_1 N) : Space_1 C.P :=
  fun a => MvPolynomial.eval y (C.euler a)

private def matrix_weight_condition_2 {N n : ℕ} (C : Pair N n) (H : Space_1 N → Fin N → Fin N → ℂ) (φ : Space_1 N → ℝ)
    (y : Space_1 N) (h : Matrix (Fin C.R) (Fin C.R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : Space_1 C.R, m * exists_bounded_radical_certificate x ≤ (star x ⬝ᵥ h *ᵥ x).re) ∧
  (Matrix.of (H y) * coordinate_matrix_transform (pair_transform_1 C y) h).trace.re < n ∧
  Real.exp (-φ y) / exists_bounded_radical_certificate (pair_coordinate_map C y) < matrix_power_bound n
    (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C y)) * coordinate_matrix_transform (pair_component_map C y) h * complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C y)))

private theorem coordinate_transform_add {N R : ℕ} (s : Fin R → Space_1 N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    coordinate_matrix_transform s (c₁ + c₂) = coordinate_matrix_transform s c₁ + coordinate_matrix_transform s c₂ := by
  simp only [coordinate_matrix_transform, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem coordinate_matrix_transform_smul {N R : ℕ} (s : Fin R → Space_1 N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    coordinate_matrix_transform s (t • c) = t • coordinate_matrix_transform s c := by
  simp only [coordinate_matrix_transform, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem hermitian_gram_apply {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : Space_1 R) :
    exists_hermitian_quadratic_potential (Sᴴ * S) w = exists_bounded_radical_certificate (S *ᵥ w) := by
  unfold exists_hermitian_quadratic_potential exists_bounded_radical_certificate
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem hermitian_real_smul {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem quadratic_form_re_linear {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : Space_1 R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem trace_transform_re_linear {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → Space_1 N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * coordinate_matrix_transform s (a • c₁ + b • c₂)).trace.re = a * (A * coordinate_matrix_transform s c₁).trace.re + b * (A * coordinate_matrix_transform s c₂).trace.re := by
  rw [coordinate_transform_add, coordinate_matrix_transform_smul, coordinate_matrix_transform_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]

private theorem continuous_complex_coordinate_function {P : ℕ} : Continuous (exists_bounded_radical_certificate (ι := Fin P)) :=
  continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2


theorem polynomial_elimination_condition_holds_8 : substitution_of_integral_polynomial_tests := by
  intro h_loc_12706 h_loc_18719 h_loc_6447 formHeight_1 N n C δ φ hsup
  obtain ⟨h_loc_9134, -, -⟩ := h_loc_18719 N n C.toPair.toCone
  obtain ⟨⟨H, h_loc_1738, hH⟩, ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩, -, -⟩ := formHeight_1 N n C δ φ hsup.1
  set S : Set (Space_1 N) := {y ∈ C.homogeneous_system_of_integral_extension | exists_bounded_radical_certificate y = 1} with h_loc_17124
  have hcf : ∀ y c, coordinate_representation_binop C.field y c = ∑ i, c i • pair_transform_1 C.toPair y i := fun y c => eval_linear_combination_2 _ _ _
  have h_le_1258 : ∀ y c, coordinate_representation_binop C.value y c = ∑ i, c i • pair_component_map C.toPair y i := fun y c => eval_linear_combination_2 _ _ _
  have h_ne_126 : ∀ y (c : Fin n → Space_1 C.R), C.specialization_at_marked_point y c =
      Fin.cons (pair_coordinate_map C.toPair y) fun j => ∑ i, c j i • pair_component_map C.toPair y i := by
    intro y c
    simp only [Pair.specialization_at_marked_point, h_le_1258]
    rfl
  have h_mem_1209 : ∀ y ∈ C.homogeneous_system_of_integral_extension, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine mul_vec_eq_zero_of_translation ((hH y hy).1) fun V a => ?_
    have := ((analytic_polynomial_condition_of_special_linear y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hu0 : ∀ y ∈ S, pair_coordinate_map C.toPair y ≠ 0 := by
    rintro y ⟨hy, hy1⟩ hu
    obtain ⟨-, -, exists_det_difference_representation, ⟨c, h_mem_2362, hcu⟩, -⟩ := C.fibre y hy
    have h0 : coordinate_representation_binop C.field y c = 0 := exists_det_difference_representation c (hcu.trans hu)
    rw [h_mem_2362] at h0
    subst h0
    simp [exists_bounded_radical_certificate] at hy1
  have h_loc_6260 : ∀ y ∈ S, 0 < exists_bounded_radical_certificate (pair_coordinate_map C.toPair y) := fun y hy => gauge_pos_of_ne_zero (hu0 y hy)
  have hv1 : ∀ y ∈ S, exists_bounded_radical_certificate (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) = 1 := fun y hy => norm_normalize (hu0 y hy)
  have h_ne_zero_49 : ∀ y ∈ S, ∀ ξ : Space_1 C.P, ξ ⬝ᵥ exists_normalized_polynomial_family (pair_coordinate_map C.toPair y) = 0 → ξ ⬝ᵥ pair_coordinate_map C.toPair y = 0 := by
    intro y hy ξ hξ
    rw [eq_sqrt_smul_normalized (hu0 y hy), dotProduct_smul, hξ, smul_zero]
  have h_loc_3952 : ∀ y ∈ S, ∀ V : Fin n → Space_1 C.P, sum_100 (Fin.cons (pair_coordinate_map C.toPair y) V : Fin (n + 1) → Space_1 C.P) =
      exists_bounded_radical_certificate (pair_coordinate_map C.toPair y) * sum_100 (Fin.cons (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) V : Fin (n + 1) → Space_1 C.P) := by
    intro y hy V
    have h := inner_product_cons_smul h_loc_12706 (Real.sqrt (exists_bounded_radical_certificate (pair_coordinate_map C.toPair y)) : ℂ) (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) V
    rw [← eq_sqrt_smul_normalized (hu0 y hy), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (h_loc_6260 y hy).le] at h
    exact h
  have exists_det_difference_representation : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ d : Space_1 C.R, ∑ i, d i • pair_component_map C.toPair y i = 0 →
      ∑ i, d i • pair_transform_1 C.toPair y i = 0 := by
    intro y hy d hd
    have := (C.fibre y hy).2.2.1 d
    rw [hcf, h_le_1258] at this
    exact this hd
  have h_loc_4448 : ∀ y ∈ S, ∃ d : Space_1 C.R, ∑ i, d i • pair_component_map C.toPair y i = exists_normalized_polynomial_family (pair_coordinate_map C.toPair y) ∧
      Matrix.of (H y) *ᵥ ∑ i, d i • pair_transform_1 C.toPair y i = 0 := by
    intro y hy
    obtain ⟨d, transformed_vector_eigenvalue, h_loc_17015⟩ := (C.fibre y hy.1).2.2.2.1
    rw [hcf] at transformed_vector_eigenvalue
    rw [h_le_1258] at h_loc_17015
    refine ⟨((Real.sqrt (exists_bounded_radical_certificate (pair_coordinate_map C.toPair y)))⁻¹ : ℂ) • d, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [h_loc_17015]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [transformed_vector_eigenvalue, Matrix.mulVec_smul, h_mem_1209 y hy.1, smul_zero]
  have complex_function_pairing : ∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → Space_1 C.R), y ∈ S → h.IsHermitian →
      (∀ ξ : Space_1 C.P, ξ ⬝ᵥ exists_normalized_polynomial_family (pair_coordinate_map C.toPair y) = 0 →
        exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ ∑ i, c j i • pair_component_map C.toPair y i) = exists_hermitian_quadratic_potential h fun i => ξ ⬝ᵥ pair_component_map C.toPair y i) →
      ∑ j, C.gram_form_eq_quadratic_of_sum δ φ y (coordinate_representation_binop C.field y (c j)) = (Matrix.of (H y) * coordinate_matrix_transform (pair_transform_1 C.toPair y) h).trace.re := by
    intro y hy h c hyS hh hξ
    simp only [(hH y hy).2, hcf]
    exact hermitian_form_comparison (hv1 y hyS) (hH y hy).1 hh (exists_det_difference_representation y hy) (h_loc_4448 y hyS) hξ
  have hΓ : ∀ y ∈ S, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → Space_1 C.R), h.IsHermitian →
      (∀ ξ : Space_1 C.P, ξ ⬝ᵥ exists_normalized_polynomial_family (pair_coordinate_map C.toPair y) = 0 →
        exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ ∑ i, c j i • pair_component_map C.toPair y i) = exists_hermitian_quadratic_potential h fun i => ξ ⬝ᵥ pair_component_map C.toPair y i) →
      sum_100 (C.specialization_at_marked_point y c) = exists_bounded_radical_certificate (pair_coordinate_map C.toPair y) * matrix_power_bound n (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) *
        coordinate_matrix_transform (pair_component_map C.toPair y) h * complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y))) := by
    intro y hy h c hh hξ
    rw [h_ne_126, h_loc_3952 y hy, hermitian_orthogonal_bound h_loc_12706 (hv1 y hy) hh hξ]
  have hconv : ∀ y ∈ S, Convex ℝ {h | h.IsHermitian ∧ matrix_weight_condition_2 C.toPair H φ y h} := by
    rintro y hyS c₁ ⟨hh₁, ⟨m₁, hm₁, h_arg_13065⟩, hΦ₁, h_arg_7697⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, h_arg_5362⟩, hΦ₂, h_arg_14660⟩ a b ha hb hab
    have hy := hyS.1
    obtain ⟨c, hc⟩ := (h_loc_6447 N n C.toPair y hy).1
    have h_le_1103 : ∀ i, pair_component_map C.toPair y i ∈ Submodule.span ℂ (Set.range
        (Fin.cons (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) fun j => ∑ k, c j k • pair_component_map C.toPair y k :
          Fin (n + 1) → Space_1 C.P)) := by
      intro i
      obtain ⟨a₀, a', hwa, -⟩ := ((h_loc_6447 N n C.toPair y hy).2.1 c hc).1 (Pi.single i 1)
      have hwi : coordinate_representation_binop C.value y (Pi.single i 1) = pair_component_map C.toPair y i := by
        rw [h_le_1258]
        simp [Pi.single_apply]
      have h_mem_1282 : pair_coordinate_map C.toPair y ∈ Submodule.span ℂ (Set.range
          (Fin.cons (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) fun j => ∑ k, c j k • pair_component_map C.toPair y k :
            Fin (n + 1) → Space_1 C.P)) := by
        have h0 : exists_normalized_polynomial_family (pair_coordinate_map C.toPair y) ∈ Submodule.span ℂ (Set.range
            (Fin.cons (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) fun j => ∑ k, c j k • pair_component_map C.toPair y k :
              Fin (n + 1) → Space_1 C.P)) := Submodule.subset_span ⟨0, by simp⟩
        have h1 := Submodule.smul_mem _ (Real.sqrt (exists_bounded_radical_certificate (pair_coordinate_map C.toPair y)) : ℂ) h0
        rwa [← eq_sqrt_smul_normalized (hu0 y hyS)] at h1
      rw [← hwi, hwa, h_ne_126, Fin.cons_zero]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ h_mem_1282)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
      simp [h_le_1258]
    obtain ⟨U, M, analytic_differentiability_13⟩ := exists_matrix_of_span_cons (hv1 y hyS) h_le_1103
    have hpos : 0 < Real.exp (-φ y) / exists_bounded_radical_certificate (pair_coordinate_map C.toPair y) := div_pos (Real.exp_pos _) (h_loc_6260 y hyS)
    refine ⟨(hermitian_real_smul hh₁ a).add (hermitian_real_smul hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [quadratic_form_re_linear]
      nlinarith [mul_le_mul_of_nonneg_left (h_arg_13065 x) ha, mul_le_mul_of_nonneg_left (h_arg_5362 x) hb]
    · show (Matrix.of (H y) * coordinate_matrix_transform (pair_transform_1 C.toPair y) (a • c₁ + b • c₂)).trace.re < n
      rw [trace_transform_re_linear]
      have h1 : a * (Matrix.of (H y) * coordinate_matrix_transform (pair_transform_1 C.toPair y) c₁).trace.re ≤ a * n :=
        mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * coordinate_matrix_transform (pair_transform_1 C.toPair y) c₂).trace.re ≤ b * n :=
        mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : Space_1 C.R,
          m * exists_bounded_radical_certificate x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, h_loc_15008⟩
        exact (pos_def_of_quadratic_lower_bound hc hm h_loc_15008).posSemidef.transpose.conjTranspose_mul_mul_same M
      have h_loc_2519 : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          matrix_power_bound n (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) * coordinate_matrix_transform (pair_component_map C.toPair y) c *
            complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y))) = (Mᴴ * cᵀ * M).det.re * sum_100 (N := C.P) (fun a l => U l a) :=
        fun c hc => by rw [analytic_differentiability_13 c, matrix_power_bound_conjugate h_loc_12706 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, h_arg_13065⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, h_arg_5362⟩
      have h_loc_10359 := h_loc_2519 c₁ hP₁ ▸ h_arg_7697
      have h_loc_10618 := h_loc_2519 c₂ hP₂ ▸ h_arg_14660
      have h_le_7156 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < sum_100 (N := C.P) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos h_le_7156 hg
        linarith
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_lower_bound_convex_combination (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos hpos hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 h_loc_10359
          · simpa using (div_lt_iff₀ hg).2 h_loc_10618)
      have h_loc_22438 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) / exists_bounded_radical_certificate (pair_coordinate_map C.toPair y) < matrix_power_bound n
        (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) * coordinate_matrix_transform (pair_component_map C.toPair y) (a • c₁ + b • c₂) *
          complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)))
      rw [h_loc_2519 _ h_loc_22438, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ h, matrix_weight_condition_2 C.toPair H φ y h →
      ∀ᶠ p in 𝓝 (y, h), p.1 ∈ S → matrix_weight_condition_2 C.toPair H φ p.1 p.2 := by
    rintro y hyS h ⟨⟨m, hm, h_loc_15008⟩, hΦ, hΓ⟩
    have hy := hyS.1
    have aev_102 : Continuous fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => pair_transform_1 C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.field i l)).comp continuous_fst
    have hwc : Continuous fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => pair_component_map C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst
    have huc : Continuous fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => pair_coordinate_map C.toPair p.1 :=
      continuous_pi fun l => (MvPolynomial.continuous_eval (C.euler l)).comp continuous_fst
    have hF : Continuous fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => coordinate_matrix_transform (pair_transform_1 C.toPair p.1) p.2 :=
      (continuous_coordinate_matrix_transform (N := N) (R := C.R)).comp (aev_102.prodMk continuous_snd)
    have h_loc_4252 : Continuous fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => coordinate_matrix_transform (pair_component_map C.toPair p.1) p.2 :=
      Continuous.comp (g := fun q : (Fin C.R → Space_1 C.P) × Matrix (Fin C.R) (Fin C.R) ℂ => coordinate_matrix_transform q.1 q.2)
        (f := fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => (pair_component_map C.toPair p.1, p.2))
        continuous_coordinate_matrix_transform (hwc.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}, p.1 ∈ C.homogeneous_system_of_integral_extension := fun p hp => hp.1
    have h_loc_4279 : ContinuousWithinAt (fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, h) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, h)) (h_loc_1738 y hy) continuous_fst.continuousWithinAt hT
    have h_loc_20885 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have h_cont_111 : ContinuousWithinAt (fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (Matrix.of (H p.1) * coordinate_matrix_transform (pair_transform_1 C.toPair p.1) p.2).trace.re) {p | p.1 ∈ S} (y, h) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, h))
        (f := fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), coordinate_matrix_transform (pair_transform_1 C.toPair p.1) p.2))
        h_loc_20885.continuousAt (h_loc_4279.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        Real.exp (-φ p.1) / exists_bounded_radical_certificate (pair_coordinate_map C.toPair p.1)) {p | p.1 ∈ S} (y, h) := by
      have : ContinuousWithinAt φ C.homogeneous_system_of_integral_extension y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact ((this.comp continuous_fst.continuousWithinAt hT).neg.rexp).div
        (continuous_complex_coordinate_function.comp huc).continuousWithinAt (h_loc_6260 y hyS).ne'
    have hN : ContinuousAt (fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => exists_normalized_polynomial_family (pair_coordinate_map C.toPair p.1))
        (y, h) :=
      ContinuousAt.comp (g := exists_normalized_polynomial_family) (f := fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => pair_coordinate_map C.toPair p.1)
        (x := (y, h)) (continuous_at_normalize (hu0 y hyS)) huc.continuousAt
    have hq : Continuous fun q : Space_1 C.P × Matrix (Fin C.P) (Fin C.P) ℂ =>
        matrix_power_bound n (complex_coordinate_matrix q.1 * q.2 * complex_coordinate_matrix q.1) :=
      continuous_matrix_power_bound.comp (((continuous_complex_coordinate_matrix.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
        (continuous_complex_coordinate_matrix.comp continuous_fst))
    have h_cont_17 : ContinuousAt (fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ => matrix_power_bound n
        (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair p.1)) * coordinate_matrix_transform (pair_component_map C.toPair p.1) p.2 *
          complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair p.1)))) (y, h) :=
      hq.continuousAt.comp (f := fun p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (exists_normalized_polynomial_family (pair_coordinate_map C.toPair p.1), coordinate_matrix_transform (pair_component_map C.toPair p.1) p.2)) (hN.prodMk h_loc_4252.continuousAt)
    have h1 : ∀ᶠ p in 𝓝[{p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        (Matrix.of (H p.1) * coordinate_matrix_transform (pair_transform_1 C.toPair p.1) p.2).trace.re < n :=
      h_cont_111.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : Space_1 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        Real.exp (-φ p.1) / exists_bounded_radical_certificate (pair_coordinate_map C.toPair p.1) < matrix_power_bound n
          (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair p.1)) * coordinate_matrix_transform (pair_component_map C.toPair p.1) p.2 *
            complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair p.1))) :=
      hφw.eventually_lt h_cont_17.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, h)).eventually (eventually_quadratic_form_lower_bound hm h_loc_15008)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have eva_108 : ∀ y ∈ S, ∃ h, h.IsHermitian ∧ matrix_weight_condition_2 C.toPair H φ y h := by
    intro y hyS
    have hy := hyS.1
    have hy1 := hyS.2
    obtain ⟨c, hc, h_arg_14752, h_arg_9327⟩ := hsup.2 y hy
    set S' : Matrix (Fin n) (Fin C.R) ℂ := Matrix.of c with hS'
    have hξ : ∀ ξ : Space_1 C.P, exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ ∑ i, c j i • pair_component_map C.toPair y i) =
        exists_hermitian_quadratic_potential (S'ᴴ * S') fun i => ξ ⬝ᵥ pair_component_map C.toPair y i := by
      intro ξ
      rw [hermitian_gram_apply]
      congr 1
      funext j
      rw [dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have h_loc_19264 : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    rw [complex_function_pairing y hy (S'ᴴ * S') c hyS h_loc_19264 fun ξ _ => hξ ξ] at h_arg_14752
    rw [hy1, one_pow, mul_one, hΓ y hyS (S'ᴴ * S') c h_loc_19264 fun ξ _ => hξ ξ] at h_arg_9327
    have h_lt_566 : Real.exp (-φ y) / exists_bounded_radical_certificate (pair_coordinate_map C.toPair y) < matrix_power_bound n
        (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) * coordinate_matrix_transform (pair_component_map C.toPair y) (S'ᴴ * S') *
          complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y))) := by
      rw [div_lt_iff₀ (h_loc_6260 y hyS)]
      linarith
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin C.R) (Fin C.R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h_loc_19379 : ∀ᶠ t in 𝓝 (0 : ℝ),
        (Matrix.of (H y) * coordinate_matrix_transform (pair_transform_1 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * coordinate_matrix_transform (pair_transform_1 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (continuous_coordinate_matrix_transform.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using h_arg_14752)
    have h_loc_17105 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) / exists_bounded_radical_certificate (pair_coordinate_map C.toPair y) < matrix_power_bound n
        (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) * coordinate_matrix_transform (pair_component_map C.toPair y) (S'ᴴ * S' + t • 1) *
          complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y))) := by
      have : Continuous fun t : ℝ => matrix_power_bound n (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y)) *
          coordinate_matrix_transform (pair_component_map C.toPair y) (S'ᴴ * S' + t • 1) * complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair y))) :=
        continuous_matrix_power_bound.comp ((continuous_const.matrix_mul
          (continuous_coordinate_matrix_transform.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using h_lt_566)
    have exi_115 : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (h_loc_19379.and h_loc_17105)
    obtain ⟨t, ⟨h_arg_12215, h_arg_11253⟩, ht⟩ := (exi_115.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, h_loc_19264.add (hermitian_real_smul Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩,
      h_arg_12215, h_arg_11253⟩
    have := hermitian_gram_apply S' x
    unfold exists_hermitian_quadratic_potential at this
    have hx : 0 ≤ exists_bounded_radical_certificate (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = exists_bounded_radical_certificate x := by
      simp only [exists_bounded_radical_certificate, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have h_mem_363 : ∀ y ∈ S, ∀ h, matrix_weight_condition_2 C.toPair H φ y h → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      matrix_weight_condition_2 C.toPair H φ (a • y) h := by
    rintro y ⟨hy, hy1⟩ h ⟨h_loc_15008, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨transformed_vector_eigenvalue, h_loc_17015, hde⟩ := C.degrees
    have hsa : pair_transform_1 C.toPair (a • y) = fun i => a ^ C.e • pair_transform_1 C.toPair y i := by
      funext i l
      simp [pair_transform_1, eval_smul_of_homogeneous_ternary (transformed_vector_eigenvalue i l) a y, smul_eq_mul]
    have hwa : pair_component_map C.toPair (a • y) = fun i => a ^ (C.e + C.k) • pair_component_map C.toPair y i := by
      funext i l
      simp [pair_component_map, eval_smul_of_homogeneous_ternary (h_loc_17015 i l) a y, smul_eq_mul]
    have hua : pair_coordinate_map C.toPair (a • y) = a ^ (C.k + 1) • pair_coordinate_map C.toPair y := by
      funext l
      simp [pair_coordinate_map, eval_smul_of_homogeneous_ternary (hde l) a y, smul_eq_mul]
    have hae : ∀ m : ℕ, ‖a ^ m‖ = 1 := fun m => by rw [norm_pow, ha, one_pow]
    have h_analytic_40 : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine hermitian_eq_of_quadratic_eq (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((analytic_polynomial_condition_of_special_linear y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, hermitian_potential_smul_2, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨h_loc_15008, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * coordinate_matrix_transform (pair_transform_1 C.toPair (a • y)) h).trace.re < n
      rw [h_analytic_40, hsa, coordinate_transform_smul_invariant _ _ (hae _)]
      exact hΦ
    · show Real.exp (-φ (a • y)) / exists_bounded_radical_certificate (pair_coordinate_map C.toPair (a • y)) < matrix_power_bound n
        (complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair (a • y))) * coordinate_matrix_transform (pair_component_map C.toPair (a • y)) h *
          complex_coordinate_matrix (exists_normalized_polynomial_family (pair_coordinate_map C.toPair (a • y))))
      rw [hφa, hua, normalize_unit_smul _ (hae _), coordinate_matrix_unit_smul _ (hae _), quadratic_value_smul_eq_sq_mul, hae, one_pow, one_mul, hwa,
        coordinate_transform_smul_invariant _ _ (hae _)]
      exact hΓ
  obtain ⟨hc, h_mem_621⟩ := exists_hermitian_convex_selection h_loc_9134 (fun y hy => hy.2) _ hconv hopen eva_108 h_mem_363
  refine ⟨hc, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨h_loc_19264, ⟨m, hm, h_loc_15008⟩, hΦ, h_arg_6718⟩ := h_mem_621 y hyS
  refine ⟨pos_def_of_quadratic_lower_bound h_loc_19264 hm h_loc_15008, fun c _ hξ => ⟨?_, ?_⟩⟩
  · have h_loc_11991 : ∀ ξ : Space_1 C.P, ξ ⬝ᵥ exists_normalized_polynomial_family (pair_coordinate_map C.toPair y) = 0 →
        exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ ∑ i, c j i • pair_component_map C.toPair y i) =
          exists_hermitian_quadratic_potential (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ pair_component_map C.toPair y i := fun ξ h_ne_zero_246 => by
      have := hξ ξ (h_ne_zero_49 y hyS ξ h_ne_zero_246)
      simp only [h_le_1258] at this
      exact this
    rw [complex_function_pairing y hy _ c hyS h_loc_19264 h_loc_11991]
    exact hΦ.le
  · have h_loc_11991 : ∀ ξ : Space_1 C.P, ξ ⬝ᵥ exists_normalized_polynomial_family (pair_coordinate_map C.toPair y) = 0 →
        exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ ∑ i, c j i • pair_component_map C.toPair y i) =
          exists_hermitian_quadratic_potential (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ pair_component_map C.toPair y i := fun ξ h_ne_zero_246 => by
      have := hξ ξ (h_ne_zero_49 y hyS ξ h_ne_zero_246)
      simp only [h_le_1258] at this
      exact this
    rw [hΓ y hyS _ c h_loc_19264 h_loc_11991]
    rw [div_lt_iff₀ (h_loc_6260 y hyS)] at h_arg_6718
    linarith

end w_arith.Hyperbolic_1.Log_1
