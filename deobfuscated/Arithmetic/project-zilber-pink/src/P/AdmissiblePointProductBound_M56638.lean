module
public import P.EmbeddingFamilyDescent_M85910
public import P.ConfigurationLatticeEmbedding_M45170
public import P.GaloisSumMass_M49347
public import P.FiltrationDegreeFinsetSum_M35144
public import P.GeneratedSublatticeMono_M12969

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem star (I J : Finset prime_measure_index) (hIJ : Disjoint I J) (S T : h.W.M.Sub Unit)
    (hS : int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit S) (hT : int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F J) Unit T) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, Fin_101.eta_100 (S ⊓ h.exists_independent_descent σ Unit T) = Fintype.card h.D * Fin_101.eta_100 S * Fin_101.eta_100 T := by
  have hd : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact_mod_cast Fintype.card_pos
  have h1 := ContinuousGaloisActions.galois_sum_mass h S T
  have h2 := configuration_measure_condition_1.alg_100 h.A.prod hIJ (h.e Unit S) (ContinuousGaloisActions.configuration_lattice_embedding h I S hS) (h.e Unit T)
    (ContinuousGaloisActions.configuration_lattice_embedding h J T hT)
  rw [h2, h.rank_map_eq_card_mul, h.rank_map_eq_card_mul] at h1
  have h3 : (Fintype.card h.D : ℝ) * ∑ᶠ σ : L ≃ₐ[ℚ] L, Fin_101.eta_100 (S ⊓ h.exists_independent_descent σ Unit T) =
      Fintype.card h.D * (Fintype.card h.D * Fin_101.eta_100 S * Fin_101.eta_100 T) := by
    rw [← h1]; ring
  exact mul_left_cancel₀ hd.ne' h3

theorem generated_sublattice_comparison (I J : Finset prime_measure_index) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.type_a_weight_parity_condition y) (hu : h.type_a_weight_parity_condition u)
    (hyI : ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F I) Unit (y.step a))
    (h_mem_1419 : ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, matrix_family_bilinear_form y (h.embedding_family_descent σ u) = Fintype.card h.D * y.mul_volume_ball_le_lintegral_of_circle_average * u.mul_volume_ball_le_lintegral_of_circle_average := by
  exact ContinuousGaloisActions.descent_finsum_bound h (fun I J hIJ S T hS hT => h.star I J hIJ S T hS hT) I J hIJ y u hy hu hyI h_mem_1419

theorem admissible_point_product_bound (p : h.W.M.F) (hp : admissible_point p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, matrix_family_bilinear_form y (h.embedding_family_descent σ p) = Fintype.card h.D * y.mul_volume_ball_le_lintegral_of_circle_average * p.mul_volume_ball_le_lintegral_of_circle_average := by
  exact ContinuousGaloisActions.disjoint_support_inner_product h (fun I J hIJ y u hy hu hyI h_mem_1419 => h.generated_sublattice_comparison I J hIJ y u hy hu hyI h_mem_1419) p hp y

end Ext

end com_125.Field
