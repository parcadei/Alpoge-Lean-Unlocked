module

public import P.FrobeniusScalingOfPowMemSubring_M14359

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

abbrev TranscendentalParameter (Λ : ThresholdIndexedPath K) (M : Fin_101.{0} K) := Mri_100 (IterateGrowthBounds Λ M)

namespace TranscendentalParameter
def exi_113 (ξ : TranscendentalParameter Λ M) (s : OnePoint K) : M.F := Mri_100.ultraproduct_order_hom_transfer (IterateGrowthBounds.ev s) (IterateGrowthBounds.eval_aeval_eq s) (IterateGrowthBounds.top_filtration_apply s) ξ
theorem val_specialization_relation (S : M.Sub Unit) : val (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) = val S := rfl
def algebraic_relation_of_cofinite_specializations (Λ : ThresholdIndexedPath K) (z : M.F) : TranscendentalParameter Λ M :=
  Mri_100.ultraproduct_order_hom_transfer (⟨IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ, OrderHomClass.mono (IterateGrowthBounds.iterate_growth_lattice_hom Λ M)⟩ : M.Sub Unit →o IterateGrowthBounds Λ M) val_specialization_relation IterateGrowthBounds.map_top_unit z
def estimate_of_single_depth_weight (s : OnePoint K) (z : M.F) (ξ : TranscendentalParameter Λ M) : ℝ := Mri_100.filtration_degree (IterateGrowthBounds.estimate_of_single_depth_weight s z) ξ
def ideal_tuple_condition (ξ : TranscendentalParameter Λ M) : ℝ≥0∞ := ∫⁻ a, IterateGrowthBounds.coefficient_bound_of_algebraic_independence (ξ.step a)
def transcendental_parameter_condition (ξ : TranscendentalParameter Λ M) : Prop := ξ.ideal_tuple_condition ≠ ∞
def coefficient_bound_of_algebraic_independence (ξ : TranscendentalParameter Λ M) : ℝ := ξ.ideal_tuple_condition.toReal
def PolynomialGrowthFiltration (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : TranscendentalParameter Λ M) : ℝ := ∑ v ∈ N, estimate_of_single_depth_weight v (z v) ξ - ξ.coefficient_bound_of_algebraic_independence
def hom {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (ξ : TranscendentalParameter Λ M) : TranscendentalParameter Λ N :=
  Mri_100.ultraproduct_order_hom_transfer (IterateGrowthBounds.hom φ hφ) (IterateGrowthBounds.map_mem_valuation_subring_of_integral φ hφ) (IterateGrowthBounds.theta_hom_of_hom_top φ hφ) ξ
def exists_polynomial_mobius_transform [DecidableEq K] (γ : GL (Fin 2) K) (ξ : TranscendentalParameter Λ M) : TranscendentalParameter Λ M :=
  Mri_100.ultraproduct_order_hom_transfer (IterateGrowthBounds.exists_polynomial_mobius_transform γ).toOrderEmbedding.toOrderHom (IterateGrowthBounds.val_mobius_transform γ) (IterateGrowthBounds.exists_polynomial_mobius_transform γ).map_top ξ
def frobenius_scaling_of_pow_mem_subring (ξ : TranscendentalParameter Λ M) : TranscendentalParameter Λ M := Mri_100.ultraproduct_order_hom_transfer IterateGrowthBounds.frobenius_scaling_of_pow_mem_subring.toOrderEmbedding.toOrderHom IterateGrowthBounds.val_frobenius_scaling IterateGrowthBounds.frobenius_scaling_of_pow_mem_subring.map_top ξ
def siegel_value_le_of_polynomial_map {N : Fin_101.{0} K} (d : Fin_101.MeasurePreservingSubmoduleMap M N) (ξ : TranscendentalParameter Λ M) : TranscendentalParameter Λ N :=
  Mri_100.ultraproduct_order_hom_transfer (IterateGrowthBounds.siegel_value_le_of_polynomial_map d) (IterateGrowthBounds.val_siegel_value d) (IterateGrowthBounds.siegel_map_top d) ξ
end TranscendentalParameter
theorem FixedPairDecomposition.complete_generated_filtration (c : FixedPairDecomposition M) (Λ : ThresholdIndexedPath K) (f : ℕ) : IsCompleteFiltration fun a => IterateGrowthBounds.gen Λ f (c.step a) (c.deg a) := by
  have const : ∀ a S, c.step a = SaturatedSiegelFamilyData.const S → IterateGrowthBounds.gen Λ f (c.step a) (c.deg a) = IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S := fun a S h =>
    IterateGrowthBounds.ext fun s => (congrArg (fun 𝔟 => SaturatedSiegelFamilyData.at 𝔟 Λ f s) h).trans (SaturatedSiegelFamilyData.const_fiber S _)
  refine IsCompleteFiltration.complete_filtration_of_local_constancy (fun a b h s => SaturatedSiegelFamilyData.fiber_bound_mono (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans IterateGrowthBounds.map_top_unit) (c.high.imp fun a h => (const a _ h).trans IterateGrowthBounds.relation_bot_eq_bot)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => IterateGrowthBounds.ext fun s => congrArg (fun 𝔟 => SaturatedSiegelFamilyData.at 𝔟 Λ f s) (h b hb)⟩
def FixedPairDecomposition.backward_orbit_parameter (c : FixedPairDecomposition M) (Λ : ThresholdIndexedPath K) (f : ℕ) : TranscendentalParameter Λ M := (c.complete_generated_filtration Λ f).adjoint_sub_eq_smul_imaginary_unit

end weighted_atlas_transform
end Ari_102
