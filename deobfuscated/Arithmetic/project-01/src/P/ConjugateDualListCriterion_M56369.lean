import P.SpecializationAtMarkedPoint_M45110

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1

def bombieri_lang_height_condition_3 : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ), 0 < n → (∃ c : ℝ, C.field_point_and_mordell_bounds δ fun _ => c) ∧
  (∀ φ, C.field_point_and_mordell_bounds δ φ → ∀ᶠ δ' in 𝓝 δ, C.field_point_and_mordell_bounds δ' φ) ∧
  (∀ φ, field_point_condition φ → ∀ y ∈ C.homogeneous_system_of_integral_extension, (∀ c : ℂ, c ≠ 0 → C.effective_mordell_bound δ φ y → C.effective_mordell_bound δ φ (c • y)) ∧
    (y ∉ C.paired_bounds_of_parity_reduction → C.effective_mordell_bound δ φ y) ∧ ∀ V, C.HomogeneousOppositeMap y V → C.gram_form_eq_quadratic_of_sum δ φ y V < 0 → C.effective_mordell_bound δ φ y) ∧
  ∀ φ, field_point_condition φ → ∀ S ⊆ C.homogeneous_system_of_integral_extension, IsCompact S → (∀ y ∈ S, C.effective_mordell_bound δ φ y) → ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.homogeneous_system_of_integral_extension →
    ∀ ψ, φ y - η ≤ ψ y → (∀ V, C.HomogeneousOppositeMap y V → mem_weight_subgroup_of_block_diagonal ψ y V ≤ mem_weight_subgroup_of_block_diagonal φ y V + η * measurable_fiber_integral_sum y V) → C.effective_mordell_bound δ ψ y

def exists_common_minorant_with_error : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (φ ψ : Space_1 N → ℝ) (η : ℝ), 0 < n → 0 < η →
  C.field_point_and_mordell_bounds δ φ → field_point_condition ψ → (∀ y ∈ C.homogeneous_system_of_integral_extension, ψ y ≤ φ y + η → C.effective_mordell_bound δ ψ y) →
    ∃ χ, C.field_point_and_mordell_bounds δ χ ∧ ∀ y ∈ C.homogeneous_system_of_integral_extension, χ y ≤ φ y ∧ χ y ≤ ψ y + η

def bombieri_lang_height_condition_10 : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (ψ : Space_1 N → ℝ) (y : Space_1 N), 0 < n →
  field_point_condition ψ → C.effective_mordell_bound δ ψ y → (∀ᶠ z in 𝓝[C.homogeneous_system_of_integral_extension] y, ∀ η > 0, ∃ φ, C.field_point_and_mordell_bounds δ φ ∧ φ z < ψ z + η) →
    ∃ φ, C.field_point_and_mordell_bounds δ φ ∧ φ y < ψ y

def local_analytic_weight_condition : Prop := ∀ (N n : ℕ) (C : ConeMatrixWitness N n) (δ : ℝ) (U : Set (Space_1 n)) (χ : Space_1 n → Space_1 N)
  (c : Space_1 n → Fin n → Space_1 C.R) (g : Space_1 n → ℂ) (w : Space_1 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t) ∧ C.Dua_100 (χ t) (c t) ∧
    (∀ j, coordinate_representation_binop C.field (χ t) (c t j) = fderiv ℂ χ t (drop_nonpos_of_zero_direction j)) ∧ g t ≠ 0 ∧
    w t = C.box_approximation_bound δ (C.specialize_arithmetic_bound δ) (χ t) (c t) - (1 + δ) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.field_point_and_mordell_bounds δ φ → -D ≤ φ (χ s)) →
  analytic_weight_condition_2 U w ∧ ∀ t ∈ U, ∃ r > 0, ∃ c > 0, weight_domain_condition (ball t r) c w

def local_height_control : Prop := ∀ (N n M e e' : ℕ) (C : Pair N n) (S Δ : Set (Space_1 M)) (a₀ : Fin M → MvPolynomial (Fin N) ℂ)
  (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ), 0 ∉ S → (∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) →
  height_exceptional_set_condition S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a₀ i).IsHomogeneous e') →
  (∀ y ∈ C.paired_bounds_of_parity_reduction, ∃ a : Fin M → MvPolynomial (Fin N) ℂ, (fun i => MvPolynomial.eval y (a i)) ∈ S ∧
    ∀ z ∈ C.homogeneous_system_of_integral_extension, ∀ i j, MvPolynomial.eval z (a i * a₀ j) = MvPolynomial.eval z (a j * a₀ i)) →
  (∀ y ∈ C.homogeneous_system_of_integral_extension, ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a₀ i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.paired_bounds_of_parity_reduction, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a₀ i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.analytic_growth_at_point x D

def conjugate_dual_list_criterion {A : Type} [CommRing A] {r N P : ℕ} (l : Fin N → (Fin r → Fin P) → A) (y : Fin N → A)
    (B : Fin r → Fin P → A) : A := ∑ i, ∑ α, l i α * (y i * row_100 B α)

structure ConePolynomialData {M n : ℕ} (C : Pair (M + 1) n) (Z : SeparatingFormFamily n) where
  num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)
  lift : Fin n → Fin C.R → Polynomial (MvPolynomial (Fin n) ℂ)
  coeff : Fin (M + 1) → (Fin (n + 1) → Fin C.P) → ℂ
  num_zero : num 0 = Polynomial.C (Z.scaled_ball_mean_le_integral ^ 1)
  basis : ∀ p ∈ Z.homogeneous_system_of_integral_extension, Z.tangent_minor_cross_identity num 1 p ∈ C.paired_bounds_of_parity_reduction ∧ C.Dua_100 (Z.tangent_minor_cross_identity num 1 p) fun j => Z.tangent_minor_cross_identity (lift j) 1 p
  exists_glued_residue_data : ∀ U t, Z.evaluation_chart_condition U t → ∀ ξ ∈ U, ∀ j, fderiv ℂ (fun ζ => Z.tangent_minor_cross_identity num 1 (ζ, t ζ)) ξ (drop_nonpos_of_zero_direction j) =
    coordinate_representation_binop C.field (Z.tangent_minor_cross_identity num 1 (ξ, t ξ)) (Z.tangent_minor_cross_identity (lift j) 1 (ξ, t ξ))
  compare : ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ W, W = C.specialization_at_marked_point (Z.tangent_minor_cross_identity num 1 p) (fun j => Z.tangent_minor_cross_identity (lift j) 1 p) →
    exists_bounded_radical_certificate (Z.tangent_minor_cross_identity num 1 p) * sum_100 W ≤ B * (‖conjugate_dual_list_criterion coeff (Z.tangent_minor_cross_identity num 1 p) W‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1)) ∧
    ‖conjugate_dual_list_criterion coeff (Z.tangent_minor_cross_identity num 1 p) W‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) ≤ B * (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity num 1 p) * sum_100 W)

def integer_parameter_of_product_ne_zero : Prop := ∀ (M n e m j : ℕ) (C : Pair (M + 1) n) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z)
  (A B : MvPolynomial (Fin (M + 1)) ℂ) (δ c : ℝ), A.IsHomogeneous e → B.IsHomogeneous e → 0 < m →
  (j : ℝ) ≤ (1 + δ) * m → (∀ y ∈ C.homogeneous_system_of_integral_extension, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.homogeneous_system_of_integral_extension, y = y 0 • Z.tangent_minor_cross_identity u.num 1 p) →
  (∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖MvPolynomial.eval (Z.tangent_minor_cross_identity u.num 1 p) A‖ ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
    c * ‖MvPolynomial.eval (Z.tangent_minor_cross_identity u.num 1 p) B‖ ^ 2 * (1 + exists_bounded_radical_certificate p.1) ^ j) →
  ∀ p ∈ Z.homogeneous_system_of_integral_extension, MvPolynomial.eval (Z.tangent_minor_cross_identity u.num 1 p) (A * B) ≠ 0 → C.integer_parameter_condition δ (Z.tangent_minor_cross_identity u.num 1 p)

def exists_regular_weight_log_bound : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : SeparatingFormFamily n) (u : ConePolynomialData C Z) (δ : ℝ),
  0 < n → 0 ≤ δ → (∀ p ∈ Z.homogeneous_system_of_integral_extension, ∃ D, ∀ᶠ x in 𝓝 (Z.tangent_minor_cross_identity u.num 1 p), C.analytic_growth_at_point x D) →
  (∀ δ' > δ, ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.homogeneous_system_of_integral_extension, MvPolynomial.eval p.1 h ≠ 0 →
    C.integer_parameter_condition δ' (Z.tangent_minor_cross_identity u.num 1 p)) →
  ∃ (w : Space_1 n × ℂ → ℝ) (A : ℝ), Z.weight_regularity w ∧ ∀ p ∈ Z.homogeneous_system_of_integral_extension, w p ≤ A + (1 + δ) * Real.log (1 + exists_bounded_radical_certificate p.1) -
    ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity u.num 1 p))

end w_arith.Hyperbolic_1.Log_1
