module
public import P.AffineChartToSections_M13684

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Module MvPolynomial MeasureTheory

def differentiable_theta_value_of_siegel_1 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ c : Der_100 g M, Differentiable ℂ fun z => the_102 M τ z c

def arithmetic_analytic_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ (b : Der_100 g M) (z : Fin g → ℂ),
      the_102 M τ z b ≠ 0 → ∃ I : Fin g → Der_100 g M,
        (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b) z
                (Pi.single k 1)).det ≠ 0

def analytic_number_field_condition_6 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
          ∀ (b : Der_100 g M) (φ : affine_chart_to_sections hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (affine_chart_to_sections hM ρ b) a) = i a) →
            (∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
              ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((k : evaluation_field hM ρ)) : F) z = φ k) →
            ∃ z : Fin g → ℂ, the_102 M τ z b ≠ 0 ∧ ∀ c,
              φ ⟨evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                the_102 M τ z c / the_102 M τ z b

def arithmetic_analytic_condition_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
          ∀ (b : Der_100 g M) (r : evaluation_field hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ H {z | the_102 M τ z b ≠ 0} ∧
              ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((r : evaluation_field hM ρ)) : F) z = H z) → r ∈ affine_chart_to_sections hM ρ b

def archimedean_analytic_condition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), period_evaluation_compatible L i τ M F ρ →
      ∀ (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (r : Fin g → evaluation_field hM ρ),
        ∃ J : evaluation_field hM ρ,
          exteriorPower.ιMulti _ g (fun j => KaehlerDifferential.D L _ (r j)) =
            J • m.base_change_volume_form L (evaluation_field hM ρ) ∧
          ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((J : evaluation_field hM ρ)) : F) z * evaluation_field_comparison hM m i τ (Equiv.refl _) (fun _ => 1) z =
            (Matrix.of fun j k : Fin g => fderiv ℂ (twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : evaluation_field hM ρ)) : F)) z (Pi.single k 1)).det

def evaluation_comparison_ae_nonzero_constant : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ᵐ z, evaluation_field_comparison hM m i τ (Equiv.refl _) (fun _ => 1) z = c

def arithmetic_analytic_hypothesis : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : Der_100 g M) (I : Fin g → Der_100 g M),
            ∃ J ∈ affine_chart_to_sections hM ρ b, top_differential_form_1 hM ρ b I = J • m.base_change_volume_form L (evaluation_field hM ρ) ∧
              ∀ᵐ z, c * twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((J : evaluation_field hM ρ)) : F) z = (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => the_102 M τ z (I j) / the_102 M τ z b) z
                (Pi.single k 1)).det

def analytic_number_field_condition_4 : Prop :=
  differentiable_theta_value_of_siegel_1 → archimedean_analytic_condition → evaluation_comparison_ae_nonzero_constant → arithmetic_analytic_condition_3 →
    arithmetic_analytic_hypothesis

def number_field_analytic_condition_1 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∀ b : Der_100 g M, ∃ (n : ℕ) (a J : Fin n → evaluation_field hM ρ)
            (I : Fin n → Fin g → Der_100 g M),
            (∀ k, a k ∈ affine_chart_to_sections hM ρ b ∧ J k ∈ affine_chart_to_sections hM ρ b ∧
              top_differential_form_1 hM ρ b (I k) = J k • m.base_change_volume_form L (evaluation_field hM ρ)) ∧
            ∑ k, a k * J k = 1

def arithmetic_analytic_condition_2 : Prop :=
  differentiable_theta_value_of_siegel_1 → arithmetic_analytic_condition → analytic_number_field_condition_6 → arithmetic_analytic_hypothesis → number_field_analytic_condition_1

def arithmetic_analytic_bound_2 : Prop := number_field_analytic_condition_1 → volume_form_eq_sum_top_forms

theorem polynomial_bound_of_analytic_estimates (h_loc_22819 : differentiable_theta_value_of_siegel_1) (h_loc_392 : arithmetic_analytic_condition)
    (h_loc_5826 : analytic_number_field_condition_6) (h_loc_1609 : arithmetic_analytic_condition_3) (h_loc_13004 : archimedean_analytic_condition)
    (h_loc_14094 : evaluation_comparison_ae_nonzero_constant) (h_exists_166 : analytic_number_field_condition_4) (h_loc_8282 : arithmetic_analytic_condition_2)
    (h_arg_14177 : arithmetic_analytic_bound_2) : volume_form_eq_sum_top_forms :=
  h_arg_14177 (h_loc_8282 h_loc_22819 h_loc_392 h_loc_5826 (h_exists_166 h_loc_22819 h_loc_13004 h_loc_14094 h_loc_1609))

def matrix_function_bound_1 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ c : Der_100 g M, AnalyticOnNhd ℂ (fun z => the_102 M τ z c) Set.univ

def analytic_number_field_condition_2 : Prop :=
  ∀ (g : ℕ) (f : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ → (∃ z, f z ≠ 0) →
    volume {z | f z = 0} = 0

def analytic_number_field_transfer_condition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (Q : MvPolynomial (Der_100 g M) L),
      Q ∉ period_relation_ideal L i τ M →
        ∀ᵐ z, MvPolynomial.eval₂ i (fun c => the_102 M τ z c) Q ≠ 0

def analytic_height_condition_1 : Prop := matrix_function_bound_1 → analytic_number_field_condition_2 → analytic_number_field_transfer_condition

def analytic_embedding_condition : Prop := matrix_function_bound_1 → analytic_number_field_transfer_condition → archimedean_analytic_condition

def theta_values_up_to_scalar : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∀ p : Der_100 g M → ℂ, p ≠ 0 →
      (∀ P ∈ period_relation_ideal ℂ (RingHom.id ℂ) τ M, MvPolynomial.eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * the_102 M τ z c

def algebraic_linear_relation_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
      ∀ (n : ℕ) (r : Fin n → evaluation_field hM ρ) (c : Fin n → ℂ), c ≠ 0 →
        (∀ᵐ z, ∑ j, c j * twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : evaluation_field hM ρ)) : F) z = 0) →
          ∃ e : Fin n → evaluation_field hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
            ∑ j, e j * r j = 0

def analytic_growth_hypothesis_3 : Prop :=
  exists_ne_zero_theta_value → matrix_function_bound_1 → analytic_number_field_transfer_condition → theta_values_up_to_scalar →
    algebraic_linear_relation_condition → analytic_number_field_condition_6

def analytic_number_field_condition_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
          ∀ (b : Der_100 g M) (φ : affine_chart_to_sections hM ρ b →+* ℂ) (z₀ : Fin g → ℂ),
            (∀ a : L, φ (algebraMap L (affine_chart_to_sections hM ρ b) a) = i a) →
            (∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
              ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((k : evaluation_field hM ρ)) : F) z = φ k) →
            the_102 M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                the_102 M τ z₀ c / the_102 M τ z₀ b) →
            ∀ r : evaluation_field hM ρ, (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)),
              IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ H U ∧
                ∀ᵐ z ∂(volume.restrict U), twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((r : evaluation_field hM ρ)) : F) z = H z) →
            ∃ s t : affine_chart_to_sections hM ρ b, φ t ≠ 0 ∧ r * t = s

def arithmetic_analytic_criterion : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
          ∀ (b : Der_100 g M) (r : evaluation_field hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, AnalyticOnNhd ℂ H {z | the_102 M τ z b ≠ 0} ∧
              ∀ᵐ z, twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (((r : evaluation_field hM ρ)) : F) z = H z) → r ∈ affine_chart_to_sections hM ρ b

def arithmetic_function_condition : Prop :=
  matrix_function_bound_1 → analytic_number_field_condition_2 → analytic_number_field_transfer_condition → analytic_number_field_condition_6 →
    analytic_number_field_condition_3 → arithmetic_analytic_criterion

def arithmetic_analytic_hypothesis_of_criterion : Prop :=
  matrix_function_bound_1 → analytic_number_field_transfer_condition → archimedean_analytic_condition → evaluation_comparison_ae_nonzero_constant →
    arithmetic_analytic_criterion → arithmetic_analytic_hypothesis

def analytic_family_bound : Prop :=
  matrix_function_bound_1 → analytic_number_field_transfer_condition → arithmetic_analytic_condition → analytic_number_field_condition_6 → arithmetic_analytic_hypothesis →
    number_field_analytic_condition_1

theorem analytic_matrix_bound_transfer (h_loc_25007 : exists_ne_zero_theta_value) (hAn : matrix_function_bound_1) (h_loc_622 : analytic_number_field_condition_2)
    (h_loc_392 : arithmetic_analytic_condition) (h_arg_4890 : theta_values_up_to_scalar) (h_loc_10636 : algebraic_linear_relation_condition)
    (h_loc_20694 : analytic_number_field_condition_3) (h_loc_14094 : evaluation_comparison_ae_nonzero_constant)
    (h_arg_12313 : analytic_height_condition_1) (h_arg_13444 : analytic_embedding_condition) (h_arg_11140 : analytic_growth_hypothesis_3)
    (h_arg_6064 : arithmetic_function_condition) (h_exists_166 : arithmetic_analytic_hypothesis_of_criterion)
    (h_loc_8282 : analytic_family_bound) (h_arg_14177 : arithmetic_analytic_bound_2) : volume_form_eq_sum_top_forms := by
  have h_loc_2886 := h_arg_12313 hAn h_loc_622
  have h_loc_5826 := h_arg_11140 h_loc_25007 hAn h_loc_2886 h_arg_4890 h_loc_10636
  exact h_arg_14177 (h_loc_8282 hAn h_loc_2886 h_loc_392 h_loc_5826 (h_exists_166 hAn h_loc_2886 (h_arg_13444 hAn h_loc_2886) h_loc_14094 (h_arg_6064 hAn h_loc_622 h_loc_2886 h_loc_5826 h_loc_20694)))

end w_arith.AbelianHeights_1
