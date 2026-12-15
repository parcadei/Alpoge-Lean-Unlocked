import P.FourDividesSize_M68155
import P.ExistsGenericEvaluation_M19976
import P.AffineFunctionFieldModel_M24128
import P.UniformModelCondition_M38986

namespace w_arith.AbelianHeights_1

open NumberFieldEmbeddings_1 Module NumberField

theorem polynomial_height_of_dimension_bound_dvd : dimension_bound_polynomial_height_condition := by
  intro g M hM hd
  have hL : matrix_dimension_bound_1 g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M :=
    (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := exists_level_parameter hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨ideal_condition_of_dimension_dvd hM.ne' hd,
    fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact mem_range_of_is_algebraic hM h hρ (ideal_condition_of_dimension_dvd hM.ne' hd τ h L i y hy hζ).1
    (twisted_theta_kernel_descent hM (even_iff_two_dvd.2 (.trans (by decide) h₄))
      (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

theorem polynomial_dimension_bound_pos (g : ℕ) : 0 < polynomial_dimension_bound g := by
  unfold polynomial_dimension_bound matrix_dimension_bound_1 differential_dimension_bound
  positivity

theorem embedded_theta_coordinate_bound {g M : ℕ} (hM : 0 < M) (hd : polynomial_dimension_bound g ∣ M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : Der_100 g M → L) (hy : embedded_coordinate_condition i (theta_value_at_level M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) : period_relation_ideal_base_change L i τ M :=
  ((polynomial_height_of_dimension_bound_dvd g M hM hd).1 τ hτ L i y hy hζ).1

theorem polynomial_bound_of_dimension_dvd {g M : ℕ} (hM : 0 < M) (hd : polynomial_dimension_bound g ∣ M) :
    uniform_degree_condition_1 g M hM :=
  (polynomial_height_of_dimension_bound_dvd g M hM hd).2

def number_field_polynomial_condition_130 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ,
    ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      finrank ℚ L = d → embedded_coordinate_condition i (theta_value_at_level M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          m.lang_silverman_constant ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

theorem polynomial_condition_of_lang_silverman (h : lang_silverman_constant_discr_bound) :
    number_field_polynomial_condition_130 := by
  intro g ε hε
  obtain ⟨M₀, h_loc_3537, hM⟩ := h g ε hε
  refine ⟨M₀ * polynomial_dimension_bound g, Nat.mul_pos h_loc_3537 (polynomial_dimension_bound_pos g), fun M hM' hd d => ?_⟩
  obtain ⟨C, hC⟩ := hM M hM' ((dvd_mul_right _ _).trans hd) d
  exact ⟨C, fun τ hτ L _ _ i y exists_weighted_homogeneous_monic_relation hy hζ F _ _ ρ hρ m hm =>
    hC τ hτ L i y exists_weighted_homogeneous_monic_relation hy hζ
      (embedded_theta_coordinate_bound hM' ((dvd_mul_left _ _).trans hd) hτ L i y hy hζ)
      F ρ hρ m hm⟩


theorem arithmetic_measure_bound : arithmetic_measure_condition_2 :=
  fun g => ⟨polynomial_dimension_bound g, polynomial_dimension_bound_pos g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (embedded_theta_coordinate_bound hM hd hτ L i y hy hζ).ge⟩

end w_arith.AbelianHeights_1

