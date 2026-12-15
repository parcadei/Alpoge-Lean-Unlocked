import P.NormalizedWeightCoordinates_M71329
import P.CompatibleLevelOperators_M12611

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix

def fixed_subfield : ℕ → ℕ := ack 13
structure FixedFieldGeneratorBounds (F : ℕ → ℕ) : Prop extends GradedFractionGenerators F where
  pair_eq_code_of_equality : ∀ R, fixed_subfield R ≤ F R
def UnitRatioConditions {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) : Prop := ∃ h : intermediate_field_valuation_extension_condition_2 fixed_subfield, C = h.choose.C D
theorem UnitRatioConditions.exists_bounded_rational_witness {D D' : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {C' : D'.LevelIndexedCoordinateFamily} (h : UnitRatioConditions C) (h' : UnitRatioConditions C') : ∃ S, ExplicitInequalities_1 fixed_subfield S ∧ S.C D = C ∧ S.C D' = C' :=
  let ⟨m, e⟩ := h; let ⟨_, e'⟩ := h'; ⟨_, m.choose_spec, e.symm, e'.symm⟩
theorem exists_explicit_unit_ratio_bounds (h : intermediate_field_valuation_extension_condition_2 fixed_subfield) : ∃ S, ExplicitInequalities_1 fixed_subfield S ∧ ∀ D, UnitRatioConditions (S.C D) := ⟨_, h.choose_spec, fun _ => ⟨h, rfl⟩⟩
def extended_nat_threshold (P : ℕ → Prop) : ℕ∞ := ⨅ (R : ℕ) (_ : P R), (R : ℕ∞)
theorem least_index_le {P : ℕ → Prop} {R : ℕ} (h : P R) : extended_nat_threshold P ≤ R := iInf₂_le R h
theorem property_of_least_index_le {P : ℕ → Prop} (m : ∀ a b, a ≤ b → P a → P b) {R : ℕ} (h : extended_nat_threshold P ≤ R) : P R := by
  by_contra n
  have : ((R + 1 : ℕ) : ℕ∞) ≤ extended_nat_threshold P := le_iInf₂ fun a p => Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun l => n (m _ _ l p)))
  exact absurd (Nat.cast_le.1 (this.trans h)) (Nat.not_succ_le_self R)

variable (F : ℕ → ℕ)
def local_section_map_property (P : ∀ D : IsHypersurfacePresentation, D.LevelIndexedCoordinateFamily → ℕ → ℕ → Prop) : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M R, HeightGrowthBounds D R → UnitRatioConditions C → Ari_100 M R → P D C M R
def bounded_rational_parameter_existence : Prop := local_section_map_property fun D C M R => PolynomialMethods.F.ModularDivisibilityData D M (C.θ M) (F R) (exists_auxiliary_polynomial_degree_bound D.n (F R))
def eventual_bounded_theta_family : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, PolynomialMethods.F.ModularDivisibilityData D M (C.θ M) b (exists_auxiliary_polynomial_degree_bound D.n b)
def radius_degree_condition : Prop := local_section_map_property fun _ C _ R => graded_analytic_condition C (F R) ∧ theta_frame_condition_2 C (F R) ∧ arithmetic_analytic_bound C (F R)
def eventual_theta_arithmetic_bound : Prop := local_section_map_property fun D C M R => PolynomialMethods.F.arithmetic_analytic_bound_1 D M (C.θ M) (F R)
def explicit_constants_of_matrix_conditions : Prop := ∀ F, FixedFieldGeneratorBounds F → radius_degree_condition F → eventual_theta_arithmetic_bound (mem_succ_of_bounded_iteration F)
def exists_compatible_level_operators : Prop := local_section_map_property fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ProjectiveImageCriterion D.L D.y₀ θ' M (F R) ζ' ∧ PolynomialMethods.F.CompatibleLevelOperators D (C.θ M) θ' ζ' a
def intermediate_field_matrix_condition_2 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ J' ∈ prime_quotient_substitution_relations L J, (∀ Γ s c, (sta_100 L J Γ s → sta_100 L J' Γ s) ∧
  (uniform_genus_bound L J' Γ c → uniform_genus_bound L J Γ c)) ∧ ∀ M R r (θ' : Fin r → DifferentialGeneratingSystem L J' → ℂ) ζ c k, ProjectiveImageCriterion L J' θ' M R ζ → derivation_scalar_integrality L J' θ' M ζ c k →
    ∃ θ : Fin r → DifferentialGeneratingSystem L J → ℂ, ProjectiveImageCriterion L J θ M R ζ ∧ derivation_scalar_integrality L J θ M ζ c k
structure EffectiveMatrixTransfer : Prop where
  transfer_invariant_valuation_predicate : FixedFieldGeneratorBounds F ∧ ∀ R, ContainsSpecialLinear_1 R → F R ≤ ack 18 R
  dyadic_quadratic_valuation_bound : intermediate_field_valuation_extension_condition_2 fixed_subfield
  frame_residual : pol_105 F
  exists_limit_polynomial_system : bounded_rational_parameter_existence F
  complex_of_rooted_direction_system : eventual_theta_arithmetic_bound F
def rational_witness_intermediate_field_matrix_cond : Prop := PolynomialMethods.F.field_matrix_condition → PolynomialMethods.F.projective_image_growth_condition_1 → intermediate_field_matrix_condition_2 → ∀ F, EffectiveMatrixTransfer F → exists_compatible_level_operators F → residue_model_polynomial_vector_condition ∧ zilber_pink_height_condition_1
def intermediate_field_matrix_condition_13 : Prop := PolynomialMethods.F.field_matrix_condition → PolynomialMethods.F.projective_image_growth_condition_1 → PolynomialMethods.F.eventual_theta_arithmetic_bound → PolynomialMethods.F.exists_compatible_level_operators → (∃ S, finite_scale_index.theta_relations_field_condition S) → eventual_bounded_theta_family → ExplicitConstantsForm_1

end PolynomialMethods
