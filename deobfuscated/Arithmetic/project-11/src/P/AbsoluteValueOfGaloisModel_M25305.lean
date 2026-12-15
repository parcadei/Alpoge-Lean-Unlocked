import P.FinsumOverFiberEqBaseAddIte_M05258
import P.PermutedDensityOperator_M66992

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open Polynomial NumberField IsDedekindDomain NumberFieldPolynomials_7.dedekind_domain_field_condition_2

def embedding_evaluation_matrix {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ (u a))

def finite_place_element_weight {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
              1 then 1 - 1 / (IntegralPolynomialModel.submodule_exponent P (q : F) : ℝ) else 1

def galois_model_extension_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ)
  (u u' : Fin d → ℚ), dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ (c • u + u') = (c : F) * dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u + dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u'

def galois_model_dedekind_norm_condition : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (embedding_evaluation_matrix x₀ ψ (C * v)).det = (C.det : L) * (embedding_evaluation_matrix x₀ ψ v).det

def determinant_lower_bound_of_entry_data : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), IntegralPolynomialModel.height_one_prime_extension_condition w q →
      (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ IntegralPolynomialModel.local_valuation_weight w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ IntegralPolynomialModel.local_valuation_weight w q N.det

def det_bound_of_column_bounds : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def valuation_exponent_reciprocal_lower_bound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → IntegralPolynomialModel.height_one_prime_extension_condition w q → x₀ ≠ 0 → x₀ ≠ 1 → matrix_orbit_condition (IntegralPolynomialModel.projective_coefficient_polynomial d
      x₀) u γ →
      dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u ≠ 0 →
  let 𝒮 := tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) u f) ≤ 1) →
    IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) (ψ x₀) - d * (padicValNat q d.factorial +
        Real.logb q (4 * d * 4 ^ d)) ≤
      IntegralPolynomialModel.local_valuation_weight w q (ψ (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u)) ∧
    (d < q → IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) (ψ x₀) ≤ IntegralPolynomialModel.local_valuation_weight
        w q (ψ (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f ≠
        0 →
      padicNorm q (extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) u f - ρ * padicValRat q
      (MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f)) < 1) → w.valuation L (ψ x₀) = 1 → ∀ P :
        HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
            1 / (IntegralPolynomialModel.submodule_exponent P (q : F) : ℝ) ≤ IntegralPolynomialModel.local_valuation_weight w q (ψ (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite
                x₀ u)))

def rational_matrix_approximation {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, matrix_orbit_condition (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f ∧ ∀ b, V b l / x l =
          extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) (v b) f

def local_weierstrass_bound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ)
  (C : Matrix (Fin s) (Fin s) ℚ),
  rational_matrix_approximation d s e x₀ v x V → IntegralPolynomialModel.height_one_prime_extension_condition w q → d < q →
      (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (embedding_evaluation_matrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, finite_place_vector_condition q x ((C * V) a)) →
    ∑ a', (IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) (ψ a' x₀) - finite_place_element_weight (P a') q x₀) ≤
        IntegralPolynomialModel.local_valuation_weight w q (embedding_evaluation_matrix x₀ ψ (C * v)).det

def embedding_det_valuation_lower_bound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  rational_matrix_approximation d s e x₀ v x V → IntegralPolynomialModel.height_one_prime_extension_condition w q → (embedding_evaluation_matrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
    (∀ a, finite_place_vector_condition q x ((C * V) a)) → ∑ a', IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) (ψ
        a' x₀) - s *
      (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
          IntegralPolynomialModel.local_valuation_weight w q (embedding_evaluation_matrix x₀ ψ (C * v)).det

def dedekind_ideal_hypothesis_2 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), rational_matrix_approximation d s e x₀ v x V → (embedding_evaluation_matrix x₀ ψ v).det ≠ 0 →
      C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', IntegralPolynomialModel.local_value (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (embedding_evaluation_matrix x₀ ψ (C * v)).det‖

def dedekind_local_hypothesis : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F)
  (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, IntegralPolynomialModel.height_one_prime_extension_condition (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧
    (w q).valuation L (1 - g (σ x)) = 1) → AbcStatement_1.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight (w q) q) (g (σ
          x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, IntegralPolynomialModel.local_value
            (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def galois_target_enumerating_embeddings : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def number_ring_arithmetic_condition_1 : Prop := galois_target_enumerating_embeddings → fiber_sum_number_field_height_bound → galois_model_dedekind_norm_condition → local_weierstrass_bound → embedding_det_valuation_lower_bound →
  dedekind_ideal_hypothesis_2 → dedekind_local_hypothesis → IntegralPolynomialModel.ideal_norm_condition_6 → IntegralPolynomialModel.galois_prime_log_norm_condition → IntegralPolynomialModel.averaged_log_sum_le_radical_add_discr →
      fiber_sum_absolute_value_comparison

def rational_matrix_estimate : Prop := arithmetic_abs_bound → galois_model_extension_condition → galois_model_dedekind_norm_condition → valuation_exponent_reciprocal_lower_bound → determinant_lower_bound_of_entry_data → local_weierstrass_bound
def dedekind_estimate_reduction : Prop := galois_model_extension_condition → galois_model_dedekind_norm_condition → valuation_exponent_reciprocal_lower_bound → determinant_lower_bound_of_entry_data → embedding_det_valuation_lower_bound
def rational_matrix_reduction : Prop := galois_model_dedekind_norm_condition → place_norm_bound → det_bound_of_column_bounds → dedekind_ideal_hypothesis_2
def galois_model_dedekind_factorization_condition : Prop := place_norm_bound → valuation_exponent_reciprocal_lower_bound
def galois_prime_comparison : Prop := IntegralPolynomialModel.ideal_norm_condition_6 → IntegralPolynomialModel.galois_prime_log_norm_condition → IntegralPolynomialModel.prime_ideal_factorization_condition → dedekind_local_hypothesis
def dedekind_global_hypothesis_1 : Prop := galois_model_extension_condition → galois_model_dedekind_norm_condition

structure ArithmeticOrderBounds : Prop where
  linear : galois_model_extension_condition
  mul : dedekind_global_hypothesis_1
  order : determinant_lower_bound_of_entry_data
  arch : det_bound_of_column_bounds
  place : galois_model_dedekind_factorization_condition
  inertia_action_of_finite_order : rational_matrix_estimate
  ideal_multiplicity_le : dedekind_estimate_reduction
  infinity : rational_matrix_reduction
  avg : galois_prime_comparison
  frame : galois_target_enumerating_embeddings
  local_exponent_sum_sub_correction : number_ring_arithmetic_condition_1

theorem absolute_value_of_galois_model (s : ArithmeticOrderBounds) (hP : IntegralPolynomialModel.ideal_norm_condition_6) (hC : IntegralPolynomialModel.galois_prime_log_norm_condition) (hH :
    IntegralPolynomialModel.prime_ideal_factorization_condition)
    (hR : IntegralPolynomialModel.averaged_log_sum_le_radical_add_discr) :
    fiber_sum_absolute_value_condition_1 := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.local_exponent_sum_sub_correction s.frame hM mul (s.inertia_action_of_finite_order hL s.linear mul place s.order) (s.ideal_multiplicity_le s.linear mul place s.order)
      (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
