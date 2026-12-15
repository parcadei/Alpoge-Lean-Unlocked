import P.SubstitutionOfIntegralPolynomialTests_M98322

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1.Log_1.DifferentialIntegration.polynomial_elimination_auxiliary_hypothesis.HomogeneousEvaluation

open w_arith.Hyperbolic_1.Log_1

variable {N n : ℕ}

lemma eval_smul_of_homogeneous_ternary {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : ℂ) (y : Space_1 N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hp (MvPolynomial.mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
  ring

lemma coordinate_representation_smul_1 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N) (a : ℂ)
    (c : Space_1 R) : coordinate_representation_binop σ y (a • c) = a • coordinate_representation_binop σ y c := by
  funext l
  simp only [coordinate_representation_binop, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma coordinate_representation_sum {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space_1 N) {ι : Type}
    (s : Finset ι) (c : ι → Space_1 R) : coordinate_representation_binop σ y (∑ i ∈ s, c i) = ∑ i ∈ s, coordinate_representation_binop σ y (c i) := by
  funext l
  simp only [coordinate_representation_binop, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma coordinate_representation_smul_2 {R P d : ℕ} {σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous d) (a : ℂ) (y : Space_1 N) (c : Space_1 R) :
    coordinate_representation_binop σ (a • y) c = a ^ d • coordinate_representation_binop σ y c := by
  funext l
  simp only [coordinate_representation_binop, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, eval_smul_of_homogeneous_ternary (hσ _ l)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma coordinate_representation_smul (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : Space_1 N) (c : Space_1 C.R) :
    coordinate_representation_binop C.field (a • y) (a ^ ((1 : ℤ) - C.e) • c) = a • coordinate_representation_binop C.field y c := by
  rw [coordinate_representation_smul_1, coordinate_representation_smul_2 C.degrees.1, smul_smul]
  congr 1
  rw [← zpow_natCast, ← zpow_add₀ ha]
  simp

lemma specialization_smul_1 (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : Space_1 N) (c : Fin n → Space_1 C.R) :
    C.specialization_at_marked_point (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = a ^ (C.k + 1) • C.specialization_at_marked_point y c := by
  have wed_100 : ∀ d, coordinate_representation_binop C.value (a • y) (a ^ ((1 : ℤ) - C.e) • d) = a ^ (C.k + 1) • coordinate_representation_binop C.value y d := by
    intro d
    rw [coordinate_representation_smul_1, coordinate_representation_smul_2 C.degrees.2.1, smul_smul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ha]
    congr 1
    push_cast
    ring
  funext a' l
  refine Fin.cases ?_ (fun j => ?_) a'
  · simp [Pair.specialization_at_marked_point, eval_smul_of_homogeneous_ternary (C.degrees.2.2 l)]
  · simp only [Pair.specialization_at_marked_point, Fin.cons_succ, Pi.smul_apply]
    rw [wed_100]
    rfl

lemma dual_tangent_family_smul (hC : analytic_section_differentiability_condition) {C : Pair N n} {y : Space_1 N}
    {c : Fin n → Space_1 C.R} {a : ℂ} (ha : a ≠ 0) (h : C.Dua_100 y c) :
    C.Dua_100 (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) := by
  refine ⟨((hC N n C.toCone).2.2 y h.1).1 a ha |>.1, ?_⟩
  rw [specialization_smul_1 C ha]
  exact h.2.units_smul (fun _ => Units.mk0 _ (pow_ne_zero _ ha))

lemma continuous_coordinate_binop_left {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (b : Space_1 R) :
    Continuous fun z : Space_1 N => coordinate_representation_binop σ z b := by
  refine continuous_pi fun l => ?_
  simp only [coordinate_representation_binop]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)

lemma continuous_marked_specialization (C : Pair N n) (c : Fin n → Space_1 C.R) :
    Continuous fun z : Space_1 N => C.specialization_at_marked_point z c := by
  unfold Pair.specialization_at_marked_point
  exact Continuous.finCons (continuous_pi fun a => (MvPolynomial.continuous_eval _))
    (continuous_pi fun j => continuous_coordinate_binop_left _ _)

lemma gram_form_smul (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (a : ℂ) (V : Space_1 N) :
    C.gram_form_eq_quadratic_of_sum δ φ y (a • V) = ‖a‖ ^ 2 * C.gram_form_eq_quadratic_of_sum δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [exists_hermitian_quadratic_potential, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖a‖ : ℂ) ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

lemma gram_form_vanishes_on_radial_vectors (hF : DifferentialExactnessHypotheses) {C : ConeMatrixWitness N n} {δ : ℝ} {φ : Space_1 N → ℝ}
    (hφ : field_point_condition φ) {y : Space_1 N} (hy : y ∈ C.homogeneous_system_of_integral_extension) (a : ℂ) : C.gram_form_eq_quadratic_of_sum δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  simpa using gram_form_smul hF (δ := δ) hφ hy 0 0

end w_arith.Hyperbolic_1.Log_1.DifferentialIntegration.polynomial_elimination_auxiliary_hypothesis.HomogeneousEvaluation
