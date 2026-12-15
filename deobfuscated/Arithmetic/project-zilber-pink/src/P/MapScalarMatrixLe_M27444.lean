module
public import P.ExistsAevalCompatibleSpecialization_M07066
public import P.EmbeddingFamilyDescent_M85910
public import P.PowMemWittEvaluationSubmodule_M83657

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace com_125.Field.GaloisExtension
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace GaloisLevelOperators

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {W : Type} [AddCommGroup W] [Module ℚ W]

theorem scalar_base_change_apply (b : Module.Basis D ℚ L) (a : L) (z : Unit × D → W) (p : Unit × D) :
    arithmeticAction_1 W (derivation_frame_base_change b (a • (1 : Matrix Unit Unit L))) z p = ∑ i : D, b.repr (a * b i) p.2 • z ((), i) := by
  rw [binary_map_apply_eq_sum, Fintype.sum_prod_type]
  simp [derivation_frame_base_change]

theorem galois_base_change_apply (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (p : Unit × D) (σ : L ≃ₐ[ℚ] L) :
    arithmeticAction_1 W (exists_aeval_compatible_specialization b) x (p, σ) = ∑ i : D, ∑ c : D, b.repr (σ (b c) * b i) p.2 • x (((), i), ((), c)) := by
  rw [binary_map_apply_eq_sum, Fintype.sum_prod_type]
  simp [exists_aeval_compatible_specialization, Fintype.sum_prod_type]

theorem repr_automorphism_eq_sum_column (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (z : L) (p : D) :
    ∑ q : D, b.repr (σ (b q)) p * b.repr z q = b.repr (σ z) p := by
  symm
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_rat_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem base_change_action_column (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => arithmeticAction_1 W (exists_aeval_compatible_specialization b) x (r, σ)) =
      ∑ c : D, arithmeticAction_1 W (derivation_frame_base_change b (σ (b c) • (1 : Matrix Unit Unit L))) (fun i => x (i, ((), c))) := by
  funext p
  rw [galois_base_change_apply, Finset.sum_apply]
  simp only [scalar_base_change_apply]
  exact Finset.sum_comm

theorem inverse_basis_action_sum (b : Module.Basis D ℚ L)
    (x : (Unit × D) × (Unit × D) → W) (σ : L ≃ₐ[ℚ] L) :
    (fun r => arithmeticAction_1 W (exists_aeval_compatible_specialization b) x (r, σ)) =
      arithmeticAction_1 W ((1 : Matrix Unit Unit ℚ) ⊗ₖ automorphism_matrix b σ)
        (∑ i : D, arithmeticAction_1 W (derivation_frame_base_change b (σ.symm (b i) • (1 : Matrix Unit Unit L))) (fun k => x (((), i), k))) := by
  funext ⟨⟨⟩, p⟩
  rw [galois_base_change_apply, binary_map_apply_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.univ_punit, Finset.sum_singleton, Finset.sum_apply, scalar_base_change_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, automorphism_matrix, Finset.smul_sum, smul_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul, repr_automorphism_eq_sum_column, map_mul, AlgEquiv.apply_symm_apply, mul_comm]

end GaloisLevelOperators

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

namespace GaloisLevelOperators

theorem map_scalar_matrix_le (S : h.W.M.Sub Unit) (a : L) : S.map (a • (1 : Matrix Unit Unit L)) ≤ S := by
  rw [int_102.Sub.le_iff_pointwise]
  intro v wed_100
  obtain ⟨u, hu, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 wed_100
  rw [matrix_action_smul, one_matrix_action]
  exact S.1.smul_mem a hu

theorem scalar_base_change_mem (S : h.W.M.Sub Unit) (a : L) {z} (hz : z ∈ (h.e Unit S).1) :
    arithmeticAction_1 _ (derivation_frame_base_change h.b (a • (1 : Matrix Unit Unit L))) z ∈ (h.e Unit S).1 := by
  have hle : (h.e Unit S).map (derivation_frame_base_change h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
    rw [← h.e_map]
    exact OrderHomClass.mono (h.e Unit) (map_scalar_matrix_le h S a)
  exact int_102.Sub.le_iff_pointwise.1 hle (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨z, hz, rfl⟩)

end GaloisLevelOperators

theorem descent_measure_eq_sum (S T : h.W.M.Sub Unit) :
    ((h.e Unit S).sum_bilinear_columns_mul_transpose (h.e Unit T)).map (exists_aeval_compatible_specialization h.b) ≤
      int_102.Sub.wei_100 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.exists_independent_descent σ Unit T) := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  obtain ⟨hcol, height_bihomogeneous_le⟩ := int_102.Sub.mem_bilinear_columns_iff.1 hx
  refine int_102.Sub.mem_weighted_product_iff.2 fun σ => ?_
  rw [map_inf, int_102.Sub.inf_val, h.integer_ring_compatibility]
  refine ⟨?_, ?_⟩
  · rw [GaloisLevelOperators.base_change_action_column]
    exact Submodule.sum_mem _ fun c _ => GaloisLevelOperators.scalar_base_change_mem h S _ (hcol ((), c))
  · rw [GaloisLevelOperators.inverse_basis_action_sum]
    exact int_102.Sub.variable_pow_eq_sum_iff_map.2
      ⟨_, Submodule.sum_mem _ fun i _ => GaloisLevelOperators.scalar_base_change_mem h T _ (height_bihomogeneous_le ((), i)), rfl⟩

end com_125.Field.GaloisExtension
