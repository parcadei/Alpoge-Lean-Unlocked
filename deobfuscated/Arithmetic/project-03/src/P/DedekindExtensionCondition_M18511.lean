module
public import P.NumberFieldDifferentialCondition_M52630
public import P.MatrixPeriodPoint_M13652
public import P.DedekindArithmeticOfHeightBound_M15766

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Module MvPolynomial MeasureTheory

variable {g M : ℕ}

def field_embedding_automorphism_compatibility {L E E' : Type} [Field L] [Field E] [Field E'] [Algebra L E']
    (φ : E →+* E') (Γ : E' ≃+* E') : Prop :=
  (∀ x, Γ (φ x) = φ x) ∧ ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')

def theta_polynomial_symmetry_condition {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) : Prop :=
  Siegel_1 τ ∧ (∀ c, ‖ε c‖ = 1) ∧ RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε ∧
    (∀ P ∈ RingHom.ker ρ, aeval (fun c => evaluation_coordinate hM ρ c) P = 0) ∧
    coordinate_derivation_condition ρ s τ σ ε ∧ rank_permutation_multiplier_condition hM ρ s τ σ ε

def compositum_automorphism_extension : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ γ : L ≃ₐ[K] L, ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)

def compositum_fixed_element_mem_range : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', (∀ Γ : E' ≃+* E', field_embedding_automorphism_compatibility (L := L) φ Γ → Γ e = e) →
      e ∈ Set.range φ

def compositum_eigenvector_descent_up_to_scalar : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', e ≠ 0 →
      (∀ Γ : E' ≃+* E', field_embedding_automorphism_compatibility (L := L) φ Γ → ∃ c : L,
        Γ e = algebraMap L E' c * e) →
      ∃ l : L, l ≠ 0 ∧ algebraMap L E' l * e ∈ Set.range φ

def number_field_condition_43 : Prop :=
  compositum_automorphism_extension → compositum_fixed_element_mem_range → compositum_eigenvector_descent_up_to_scalar

def theta_number_field_condition : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ m : AffineFunctionFieldModel L E' g, ∃ n : AffineFunctionFieldModel L E' g,
      (∀ j, (n.coord j : E') = Γ (m.coord j)) ∧ (n.coeff : E') = Γ m.coeff ∧
      ∀ s : L →+* ℂ, n.archimedean_contribution s = m.archimedean_contribution (s.comp (γ : L →+* L))

def affine_model_form_nonzero_and_proportional : Prop :=
  ∀ (g : ℕ) (L E : Type) [Field L] [CharZero L] [Field E] [Algebra L E] (m m' : AffineFunctionFieldModel L E g),
    m.gram_form_eq_quadratic_of_sum ≠ 0 ∧ ∃ e : E, e ≠ 0 ∧ m.gram_form_eq_quadratic_of_sum = e • m'.gram_form_eq_quadratic_of_sum

def theta_arithmetic_hypothesis : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ (m m' n n' : AffineFunctionFieldModel L E' g) (e : E'),
      (∀ j, (n.coord j : E') = Γ (m.coord j)) → (n.coeff : E') = Γ m.coeff →
      (∀ j, (n'.coord j : E') = Γ (m'.coord j)) → (n'.coeff : E') = Γ m'.coeff →
      m.gram_form_eq_quadratic_of_sum = e • m'.gram_form_eq_quadratic_of_sum → n.gram_form_eq_quadratic_of_sum = Γ e • n'.gram_form_eq_quadratic_of_sum

def affine_model_form_smul : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g) (c : L)
    (hc : c ≠ 0), (m.smul c hc).gram_form_eq_quadratic_of_sum = algebraMap L K c • m.gram_form_eq_quadratic_of_sum

def number_field_dedekind_hypothesis : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    Nonempty (AffineFunctionFieldModel L E' g) → Nonempty (AffineFunctionFieldModel K E g)

def theta_field_estimate : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ m m' : AffineFunctionFieldModel L E' g, m.Regular_1 → m'.Regular_1 →
      ∃ a : L, a ≠ 0 ∧ m.gram_form_eq_quadratic_of_sum = algebraMap L E' a • m'.gram_form_eq_quadratic_of_sum) →
    (∀ (m m' : AffineFunctionFieldModel L E' g) (a : L), a ≠ 0 → m.gram_form_eq_quadratic_of_sum = algebraMap L E' a • m'.gram_form_eq_quadratic_of_sum →
      m'.Regular_1 → m.Regular_1) →
    (∃ m₁ : AffineFunctionFieldModel L E' g, m₁.Regular_1) → Nonempty (AffineFunctionFieldModel K E g) →
    ∃ m : AffineFunctionFieldModel K E g, m.Regular_1 ∧ ∃ m' : AffineFunctionFieldModel L E' g, m'.Regular_1 ∧
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L))

def finite_place_condition_32 : Prop :=
  dedekind_field_extension_condition → compositum_eigenvector_descent_up_to_scalar → theta_number_field_condition → affine_model_form_nonzero_and_proportional → theta_arithmetic_hypothesis →
    theta_field_estimate

def theta_dedekind_condition : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum_1 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : AffineFunctionFieldModel K E g) (m' : AffineFunctionFieldModel L E' g), m.Regular_1 → m'.Regular_1 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      (∀ s : L →+* ℂ, m'.archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L))) →
      m'.lang_silverman_constant = ((finrank K L : ℝ) : EReal) * m.lang_silverman_constant

def archimedean_place_condition : Prop :=
  local_height_base_change_ramification_inertia → dedekind_number_field_condition_2 → sum_restricted_embeddings_eq_finrank_mul_sum →
    theta_dedekind_condition

def fiber_norm_sq_tsum_le_embedding_tsum : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g),
    theta_polynomial_symmetry_condition hM ρ s τ σ ε → evaluation_field_affine_model_condition hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ volume (period_neighborhood τ M \ U) = 0 ∧ DifferentiableOn ℂ X U ∧
      DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = evaluation_field_comparison hM m s τ σ ε u) ∧
      (∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ period_neighborhood τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2) ∧
      ∀ᵐ z : Fin g → ℂ,
        ∑' u : {u // u ∈ U ∩ period_neighborhood τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
          ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def ideal_norm_condition_38 : Prop :=
  arithmetic_derivation_condition_1 → derivation_rank_bound → fiber_norm_sq_tsum_le_embedding_tsum

def archimedean_contribution_of_constant_value : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (c : ℂ),
    theta_polynomial_symmetry_condition hM ρ s τ σ ε → ρ (X (standard_derivation_conditions hM)) ≠ 0 →
    (∀ᵐ z, evaluation_field_comparison hM m s τ σ ε z = c) →
    m.archimedean_contribution s = (‖c‖₊ : ENNReal) ^ 2 * volume (period_neighborhood τ M)

def fractional_ideal_condition_4 : Prop :=
  number_field_differential_condition_3 → number_field_differential_condition_5 → fiber_norm_sq_tsum_le_embedding_tsum → fourier_bound_condition →
    archimedean_contribution_eq_of_ring_le → archimedean_contribution_of_constant_value

def aeval_evaluation_coordinates_of_mem_ker : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
    Siegel_1 τ → period_evaluation_compatible L i τ M F ρ →
    ∀ P ∈ RingHom.ker ρ, aeval (fun c => evaluation_coordinate hM ρ c) P = 0

def integral_basis_condition_13 : Prop :=
  arithmetic_lattice_condition_1 → period_variable_not_mem_relation_ideal → aeval_evaluation_coordinates_of_mem_ker

def eventual_theta_polynomial_symmetry : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ s : L →+* ℂ,
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
            (ε : Der_100 g M → ℂ), theta_polynomial_symmetry_condition hM ρ s τ' σ ε

def affine_model_regularity_of_proportional_forms : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ (m m' : AffineFunctionFieldModel L (evaluation_field hM ρ) g) (a : L),
          a ≠ 0 → m.gram_form_eq_quadratic_of_sum = algebraMap L (evaluation_field hM ρ) a • m'.gram_form_eq_quadratic_of_sum → m'.Regular_1 →
          m.Regular_1

def local_height_condition_1 : Prop :=
  eventual_theta_polynomial_symmetry → dedekind_prime_condition_42 → twisted_period_eval_on_scalars → dedekind_specialization_hypothesis →
    period_variable_not_mem_relation_ideal → archimedean_contribution_of_constant_value → affine_model_regularity_of_proportional_forms

def dedekind_extension_condition_68 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m m' : AffineFunctionFieldModel L (evaluation_field hM ρ) g,
          m'.Regular_1 → m.compatible_model_relation m' → ∀ s : L →+* ℂ, m.archimedean_contribution s = m'.archimedean_contribution s

def global_height_condition_16 : Prop :=
  eventual_theta_polynomial_symmetry → dedekind_prime_condition_42 → twisted_period_eval_on_scalars → dedekind_specialization_hypothesis →
    period_variable_not_mem_relation_ideal → archimedean_contribution_of_constant_value → dedekind_extension_condition_68

def integral_model_hypothesis : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m m' : AffineFunctionFieldModel L (evaluation_field hM ρ) g,
          m.Regular_1 → m'.Regular_1 →
          ∃ a : L, a ≠ 0 ∧ m.gram_form_eq_quadratic_of_sum = algebraMap L (evaluation_field hM ρ) a • m'.gram_form_eq_quadratic_of_sum

def arithmetic_frame_condition_2 : Prop :=
  dedekind_field_constraint → (∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    siegel_coefficient_evaluation_identity g M hM) → dedekind_field_condition_9 → level_coefficient_degree_condition → twisted_theta_ideal_eq_period_ideal_of_trivial →
    integral_model_hypothesis

def regular_model_constant_invariance : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m m' : AffineFunctionFieldModel L (evaluation_field hM ρ) g,
          m.Regular_1 → m'.Regular_1 → m.lang_silverman_constant = m'.lang_silverman_constant

def uniform_arithmetic_condition_2 : Prop :=
  integral_model_hypothesis → local_height_bound_and_finite_support → dedekind_field_hypothesis_6 → local_height_change_by_place_order → dedekind_extension_condition_68 →
    affine_model_form_smul → base_change_volume_forms_eq → dedekind_ideal_hypothesis_3 → regular_model_constant_invariance

def dedekind_extension_condition_9 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K),
    A.admits_siegel_period_matrix → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.local_reduction_condition_2 w) → ∃ m : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, m.Regular_1 ∧
      ∃ h : ℝ, m.lang_silverman_constant = (h : EReal)

def dedekind_ring_condition_3 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K),
    A.admits_siegel_period_matrix → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.local_reduction_condition_2 w) → ∀ m m' : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim,
      m.Regular_1 → m'.Regular_1 → m.lang_silverman_constant = m'.lang_silverman_constant

end w_arith.AbelianHeights_1
