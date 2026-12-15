module
public import P.TendstoSingleDepthWeight_M75561
import P.AppFiniteSup_M31160
import P.ContinuousDepthEstimate_M28212
import P.FinitePrefixPermutation_M36112

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def finite_lattice_configuration (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace SaturatedSiegelFamilyData
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedSiegelFamilyData M) (c : CoreHypotheses M)
include hg
theorem multiplier_eq_minor_criterion : Fin_101.eta_100 (𝔟.matrix_action_value g c) = 𝔟.exi_111 := PolynomialMatrixIntegration.multiplier_eq_minor_criterion hg 𝔟 c
omit hg in
theorem matrix_action_value_le {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟 ≤ h_loc_9128) : 𝔟.matrix_action_value g c ≤ h_loc_9128.matrix_action_value g c :=
  PolynomialMatrixIntegration.matrix_action_value_le h g c
theorem constant_model_value_of_det_ne_zero (S : M.Sub Unit) : (const S).matrix_action_value g c = c.submodule_value_eq_limit Unit S :=
  PolynomialMatrixIntegration.constant_model_value_of_det_ne_zero hg c S
theorem matrix_action_filtration_compatible : Mri_100.filtration_pair_compatible_1 c.z c.z' (𝔟.matrix_action_value g c) := PolynomialMatrixIntegration.matrix_action_filtration_compatible 𝔟 g c
theorem transition_sup_eq (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.matrix_action_value g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.one_le_valuation_of_integral_ratios g c.z c.R j := by
  have h := PolynomialMatrixIntegration.transition_sup_eq 𝔟 g c ⟨j, by omega⟩
  simp only [PolynomialMatrixIntegration.optional_place_transition, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one] at h
  exact h
theorem matrix_action_shift_invariant {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : CoreHypotheses M)
    (m : ℤ) (hz : c'.z = c.z.represents_ultralimit_scalar_action m) (hz' : c'.z' = c.z'.represents_ultralimit_scalar_action (-m)) :
    𝔟.matrix_action_value g' c' = 𝔟.matrix_action_value g c :=
  (PolynomialMatrixIntegration.matrix_action_value_congr hg hg' h 𝔟 c').trans (PolynomialMatrixIntegration.matrix_action_value_eq_1 hz hz' hg 𝔟)
theorem matrix_action_eq_coordinate_value (hz : c.z = 0) : 𝔟.matrix_action_value g c = 𝔟.exi_113 (matrix_coordinate_pair g) :=
  PolynomialMatrixIntegration.matrix_action_eq_coordinate_value hg 𝔟 hz
theorem matrix_action_equivariant (γ : GL (Fin 2) K) : (𝔟.exists_polynomial_mobius_transform γ).matrix_action_value (g * γ) c = 𝔟.matrix_action_value g c := by
  simp only [SaturatedSiegelFamilyData.matrix_action_value, SaturatedSiegelFamilyData.one_le_valuation_of_integral_ratios, glued_residue_data_mobius_invariant]
theorem measure_preserving_hom_extension {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (c' : CoreHypotheses N)
    (hz : c'.z = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z) (hz' : c'.z' = Fin_101.map_mem_cone_of_maps_generators φ hφ c.z') :
    (𝔟.hom φ).matrix_action_value g c' = φ.app Unit (𝔟.matrix_action_value g c) :=
  PolynomialMatrixIntegration.measure_preserving_hom_extension φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem pullback_matrix_action (Λ : ThresholdIndexedPath K) (s : OnePoint K) :
    (𝔟.pull Λ).matrix_action_value (projective_point_matrix s) (c.smul Λ.q) = 𝔟.matrix_action_value (projective_point_matrix (Λ.up 1 s)) c :=
  PolynomialMatrixIntegration.pullback_matrix_action 𝔟 c Λ s
theorem transformed_action_estimate (y : M.F) :
    𝔟.estimate_of_single_depth_weight g y - 𝔟.estimate_of_single_depth_weight g c.z ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.matrix_action_value g c)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ c.z') :=
  PolynomialMatrixIntegration.transformed_action_estimate hg 𝔟 c y
theorem filtration_eq_of_compl_steps (c' : CoreHypotheses M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, finite_lattice_configuration A B (c.z.step a) ∧ finite_lattice_configuration A B (c.z'.step a) ∧ finite_lattice_configuration A B (c'.z.step a) ∧
      finite_lattice_configuration A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    Con_101.is_term_conditional_prod (𝔟.matrix_action_value g c) (𝔟.matrix_action_value g c') ≤ 4 * Fin_101.eta_100 B := by
  refine PolynomialMatrixIntegration.filtration_eq_of_compl_steps hg 𝔟 c c' hAB (fun a S hS => ?_) he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  exacts [h₁, h₂, h₃, h₄]
end SaturatedSiegelFamilyData

theorem FixedPairDecomposition.complete_filtration_matrix_action (b : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : CoreHypotheses M) :
    IsCompleteFiltration fun a => (b.step a).matrix_action_value g c :=
  b.complete_filtration_of_step (fun 𝔟 => 𝔟.matrix_action_value g c) (fun _ _ h => PolynomialMatrixIntegration.matrix_action_value_le h g c)
    ((PolynomialMatrixIntegration.constant_model_value_of_det_ne_zero hg c ⊤).trans (c.submodule_limit_top Unit))
    ((PolynomialMatrixIntegration.constant_model_value_of_det_ne_zero hg c ⊥).trans (c.submodule_limit_bot Unit))
def FixedPairDecomposition.matrix_action_value (b : FixedPairDecomposition M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : CoreHypotheses M) : M.F :=
  (b.complete_filtration_matrix_action hg c).adjoint_sub_eq_smul_imaginary_unit
end weighted_atlas_transform
end Ari_102
