module
public import P.WeightedNormMulLe_M87218

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']

def root_translation_compatible (π : CompatibleCoordinateModel F B) (π' : CompatibleCoordinateModel F B') {𝒟 : approximate_root_translation_type F B T}
    {h_arg_11444 : approximate_root_translation_type F B' T'} (φ : 𝒟.RootTranslationMorphism h_arg_11444) : Prop :=
  (∀ v : witt_transform_of_linear_independent B F.coord, (φ.ring_hom v : K) = v) ∧
    (∀ t (v : witt_transform_of_linear_independent B F.coord), φ.onFun (t ⊗ₜ v) = φ.map_additive_coeffs t ⊗ₜ φ.ring_hom v) ∧ ∀ b i,
      algebraMap B' T' (π'.weighted_norm_mul_le b * φ.onBase (π.polynomial_eq_1.minor π.base)) * φ.matrix b i =
        algebraMap B' T' (φ.onBase (π.exists_nonzero_coeff_expansion π'.base b i))

def exists_compatible_root_translation_morphism_1 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : CompatibleCoordinateModel F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : CompatibleCoordinateModel F B') (𝒟 : approximate_root_translation_type F B T) (h_arg_11444 : approximate_root_translation_type F B' T')
    (β : B →ₐ[R] B') (j : T →+* T'), (∀ b, algebraMap B' K (β b) = algebraMap B K b) →
    (∀ b, j (algebraMap B T b) = algebraMap B' T' (β b)) → π.LargeParameterHypotheses 𝒟 → π'.LargeParameterHypotheses h_arg_11444 →
      ∃ φ : 𝒟.RootTranslationMorphism h_arg_11444, φ.onBase = β ∧ φ.map_additive_coeffs = j ∧ root_translation_compatible π π' φ

def polynomial_degree_hypothesis_9 : Prop := minor_update_and_determinant_identities → polynomial_elimination_condition_5 → polynomial_method_condition_2 → exists_compatible_root_translation_morphism_1

def derivation_compatible_of_root_translation : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : CompatibleCoordinateModel F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : CompatibleCoordinateModel F B') (𝒟 : approximate_root_translation_type F B T) (h_arg_11444 : approximate_root_translation_type F B' T')
    (μ : polynomial_index_translation_test_family 𝒟) (μ' : polynomial_index_translation_test_family h_arg_11444) (φ : 𝒟.RootTranslationMorphism h_arg_11444), filtration_condition F B T →
    π.LargeParameterHypotheses 𝒟 → π'.LargeParameterHypotheses h_arg_11444 → π.admissible_index_measure μ → π'.admissible_index_measure μ' →
    (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) → root_translation_compatible π π' φ →
      μ.derivation_compatible_at μ' φ.toRootTranslationMorphism_1 1 1

def coordinate_polynomial_condition_4 : Prop := minor_update_and_determinant_identities → derivation_compatible_of_root_translation

def polynomial_translation_property : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : CompatibleCoordinateModel F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : CompatibleCoordinateModel F B') (𝒟 : approximate_root_translation_type F B T) (h_arg_11444 : approximate_root_translation_type F B' T')
    (φ : 𝒟.RootTranslationMorphism h_arg_11444), 0 < g → (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) →
    root_translation_compatible π π' φ → φ.matrix.det = 1

def polynomial_support_condition_7 : Prop := minor_update_and_determinant_identities → polynomial_translation_property

def divisor_space_polynomial_system_condition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : CompatibleCoordinateModel F B),
    (∀ E, F.scale (algebraMap R K (F.minor E)) =
      2 ^ (F.zero_value + g * F.unit_value_1) * algebraMap R K (F.minor E)) ∧
    ∀ E j f, F.scale (π.polynomial_eq_1.field E j f) =
      2 ^ (F.zero_value + (g - 1) * F.unit_value_1) * π.polynomial_eq_1.field E j (F.scale f)

def dyadic_eigenspace_generation_on_chart : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : ProjectiveChartData R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h →
    AddSubgroup.closure
      (⋃ d : ℤ, {b : B | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b}) = ⊤ ∧
    AddSubgroup.closure (⋃ d : ℤ, {v : witt_transform_of_linear_independent B F.coord | F.scale v = 2 ^ d * (v : K)}) = ⊤ ∧
    ∀ c (v : witt_transform_of_linear_independent B F.coord), (v : K) ∈ exists_chart_for_parameter_fiber B F.coord c → v ∈ AddSubgroup.closure
      ((⋃ d : ℤ, {v : witt_transform_of_linear_independent B F.coord | F.scale v = 2 ^ d * (v : K)}) ∩
        {v | (v : K) ∈ exists_chart_for_parameter_fiber B F.coord c})

def multivariate_polynomial_condition_4 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : ProjectiveChartData R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : CompatibleCoordinateModel F B) (𝒟 : approximate_root_translation_type F B T)
    (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h → π.LargeParameterHypotheses 𝒟 →
      ∃ Γ : 𝒟.CompatibleDegreeFamilies, degree_family_compatible Γ

theorem polynomial_condition_of_divisor_spaces (h₁ : dyadic_eigenspace_generation_on_chart) (h₂ : LocalDivisorSpaces) (h₃ : polynomial_method_condition_2) :
    multivariate_polynomial_condition_4 := by
  intro R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ e he hs
  obtain ⟨g₁, g₂, g₃⟩ := h₁ R K g F B h e he
  have hc := (h₃ B K _ F.coord F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin).1
  refine ⟨⟨fun d => {b | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b},
    fun d => {v | F.scale v = 2 ^ d * (v : K)}, fun _ _ hb => hb, g₁, g₂, fun c v wed_100 => ?_,
    h₂ _ K (witt_transform_of_linear_independent B F.coord).val.toRingHom F.scale Subtype.val_injective g₂⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  rw [hs.2.2.1] at wed_100 ⊢
  exact AddSubgroup.closure_mono (Set.inter_subset_inter_right _ fun w hw => (hc c w).2 hw)
    (g₃ c v ((hc c v).1 wed_100))

def root_translation_condition_1 {𝒟 : approximate_root_translation_type F B T} (t : Tˣ) (φ : 𝒟.RootTranslationMorphism_1 𝒟) : Prop :=
  (∀ (d : ℤ) (r : T) (v : witt_transform_of_linear_independent B F.coord), F.scale v = 2 ^ d * (v : K) →
    φ.onFun (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * φ.map_additive_coeffs r) ⊗ₜ v) ∧
    φ.matrix = Matrix.diagonal fun i => ((t ^ (-relative_module_height F i) : Tˣ) : T)

def exists_root_translation_lifting_scaling : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : ProjectiveChartData R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : CompatibleCoordinateModel F B) (𝒟 : approximate_root_translation_type F B T)
    (h : R) [IsLocalization.Away h B] (Γ : 𝒟.CompatibleDegreeFamilies) (t : Tˣ) (σ : T →+* T),
    π.LargeParameterHypotheses 𝒟 → degree_family_compatible Γ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap B T (algebraMap R B r)) = (t : T) ^ d * algebraMap B T (algebraMap R B r)) →
      ∃ φ : 𝒟.RootTranslationMorphism_1 𝒟, φ.map_additive_coeffs = σ ∧ root_translation_condition_1 t φ

def polynomial_evaluation_condition_50 : Prop := divisor_space_polynomial_system_condition → polynomial_elimination_condition_5 → exists_root_translation_lifting_scaling

def root_translation_derivation_and_det_condition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] [CommRing T]
    [Algebra B T] (π : CompatibleCoordinateModel F B) (𝒟 : approximate_root_translation_type F B T) (μ : polynomial_index_translation_test_family 𝒟) (t : Tˣ)
    (φ : 𝒟.RootTranslationMorphism_1 𝒟), 0 < g → filtration_condition F B T → π.LargeParameterHypotheses 𝒟 → π.admissible_index_measure μ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.map_additive_coeffs (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r)) → root_translation_condition_1 t φ →
      μ.derivation_compatible_at μ φ 1 ((t ^ (F.degree_growth_parameter_bound + F.zero_value + (g - 1 : ℤ) * F.unit_value_1) :
        Tˣ) : T) ∧ φ.matrix.det = ((t ^ (-F.zero_value : ℤ) : Tˣ) : T)

def polynomial_growth_hypothesis_3 : Prop := divisor_space_polynomial_system_condition → root_translation_derivation_and_det_condition

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
