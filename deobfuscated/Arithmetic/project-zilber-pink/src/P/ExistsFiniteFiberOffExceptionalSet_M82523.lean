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
theorem val_specialization_relation (S : M.Sub Unit) : val (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S) = val S :=
  (IterateGrowthBounds.eval_aeval_eq OnePoint.infty (IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S)).symm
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
  have algebraic_relation_of_cofinite_specializations : ∀ S (h : (SaturatedSiegelFamilyData.const S : SaturatedSiegelFamilyData M).polynomial_measure_principle), IterateGrowthBounds.gen Λ f _ h = IterateGrowthBounds.algebraic_relation_of_cofinite_specializations Λ S := fun S _ =>
    IterateGrowthBounds.ext fun _ => SaturatedSiegelFamilyData.const_fiber S _
  let F : SaturatedSiegelFamilyData M → IterateGrowthBounds Λ M := fun x => ⨆ (y : SaturatedSiegelFamilyData M) (hy : y.polynomial_measure_principle) (_ : y ≤ x), IterateGrowthBounds.gen Λ f y hy
  have hF : ∀ x hx, F x = IterateGrowthBounds.gen Λ f x hx := fun x hx => le_antisymm
    (iSup_le fun _ => iSup_le fun _ => iSup_le fun h s => SaturatedSiegelFamilyData.fiber_bound_mono h _)
    (le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le le_rfl le_rfl)))
  convert c.complete_filtration_of_step F
    (fun x y hxy => iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun h => ⟨h.trans hxy, le_rfl⟩)
    (by rw [hF (SaturatedSiegelFamilyData.const ⊤) (c.low.choose_spec ▸ c.deg _), algebraic_relation_of_cofinite_specializations, IterateGrowthBounds.map_top_unit])
    (by rw [hF (SaturatedSiegelFamilyData.const ⊥) (c.high.choose_spec ▸ c.deg _), algebraic_relation_of_cofinite_specializations, IterateGrowthBounds.relation_bot_eq_bot]) using 2 with a
  exact (hF _ (c.deg a)).symm
def FixedPairDecomposition.backward_orbit_parameter (c : FixedPairDecomposition M) (Λ : ThresholdIndexedPath K) (f : ℕ) : TranscendentalParameter Λ M := (c.complete_generated_filtration Λ f).adjoint_sub_eq_smul_imaginary_unit

end weighted_atlas_transform
end Ari_102
