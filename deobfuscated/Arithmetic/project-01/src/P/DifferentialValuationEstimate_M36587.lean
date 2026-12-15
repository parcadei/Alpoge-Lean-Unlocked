import P.FieldRangeLeOfRatiosGenerate_M86899
import P.FiltrationBreakpoints_M41797
import P.WeightedIrreducibilityBounds_M34828

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1
open MvPolynomial IntermediateField Set GT
open UniformBounds_1 (uniform_local_cover_condition uniform_hypersurface_condition)
open UniformBounds_1.GeneralPosition_1 (CutOutInWeight_1 poi_100)
open SmoothHypersurfaces_1.EffectiveForm_1 (val_166)
def recursive_degree_bound_1 (k : Type) [Field k] (σ C : ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w, Fintype.card ι + Fintype.card κ ≤ σ →
  (∀ a, (q a).totalDegree ≤ σ) → w.totalDegree ≤ σ → evaluation_unit_subgroup.PolynomialLocusMeasures.has_normalized_inverse_data C ((· ∘ π) '' evaluation_unit_subgroup.PolynomialLocusMeasures.integral_matrix_candidates q w)
def algebraic_specialization_condition_1 : Prop := val_166 (recursive_degree_bound_1 ℂ)
def differential_intermediate_field_polynomial_cond : Prop := val_166 fun σ C => uniform_hypersurface_condition fun k _ => recursive_degree_bound_1 k σ C
def differential_valuation_field_generation_condition : Prop := algebraic_specialization_condition_1 → differential_intermediate_field_polynomial_cond
def intermediate_field_continuity_condition : Prop := differential_intermediate_field_polynomial_cond → general_type_finite_sup_condition
def differential_valuation_field_relation_condition : Prop := ∀ μ : ℕ → ℕ, Computable μ → Uniformly_1 fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ poi_100 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, DynamicalSetting_1.Irred_1 X Z ∧ ∃ e ≤ B, σ ≤ e ∧ CutOutInWeight_1 e Z ∧ ¬ Dominates_1 (μ e) Z
def intermediate_field_relation : Prop := general_type_finite_sup_condition → Uniform_1 → differential_valuation_field_relation_condition
def differential_valuation_polynomial_condition : Prop := uniform_local_cover_condition fun k K σ _ _ _ _ _ _ D => UniformBounds_1.GeometricReductionHypotheses k K → ∀ m > 0, UniformBounds_1.Ari_100 k K m → ∀ w ≥ (Fintype.card σ + 2) * (m + 1) ^ 2, UniformBounds_1.ideal_set_condition k (UniformBounds_1.ThetaAdditionLaw D w : Set K)
def dominance_of_cut_out_and_row_conditions : Prop := val_166 fun σ C => uniform_hypersurface_condition fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), CutOutInWeight_1 σ X → matrix_row_condition σ X → Dominates_1 C X
def intermediate_field_polynomial_condition_85 : Prop := dominance_of_cut_out_and_row_conditions → Uniform_1 → differential_valuation_field_relation_condition → complex_realization_of_matrix_row ∧ homogeneous_separator_condition
def intermediate_field_degree_bound_1 : Prop := UniformBounds_1.GeneralPosition_1.Bounded_1 → FiltrationBreakpoints
def differential_valuation_subfield_polynomial_cond : Prop := Uniform_1 → filtration_number_field_extension_condition
theorem differential_valuation_estimate_1 (u : Uniform_1) (cmp : general_type_finite_sup_condition) (field_coordinate_relations_map : intermediate_field_relation) (bne : dominance_of_cut_out_and_row_conditions) (exists_bounded_polynomial_constant : intermediate_field_polynomial_condition_85) (uniform_points_of_ideal_extension_1 : intermediate_field_degree_bound_1) (b : UniformBounds_1.GeneralPosition_1.Bounded_1) (successor_submodule_condition : differential_valuation_subfield_polynomial_cond) : extension_separator_and_filtration_conditions :=
  have l := exists_bounded_polynomial_constant bne u (field_coordinate_relations_map cmp u)
  ⟨l.1, l.2, uniform_points_of_ideal_extension_1 b, successor_submodule_condition u⟩
end UniformPoints_1
