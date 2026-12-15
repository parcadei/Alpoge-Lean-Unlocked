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

namespace GaloisCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

theorem repr_eq_trace_mul (b : Module.Basis D ℚ L) (z : L) (i : D) :
    b.repr z i = Algebra.trace ℚ L (z * galois_basis_transform b i) := by
  have h1 : (galois_basis_transform b).traceDual = b := Module.Basis.traceDual_traceDual (b := b)
  have h2 := Module.Basis.traceDual_repr_apply (b := galois_basis_transform b) z i
  rw [h1] at h2
  rw [h2, Algebra.traceForm_apply]

theorem sum_repr_mul (b : Module.Basis D ℚ L) (x y : L) (i : D) :
    ∑ p, b.repr (x * b p) i * b.repr y p = b.repr (x * y) i := by
  have e := congrArg (fun z => b.repr (x * z) i) (b.sum_repr y)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul] at e
  rw [← e]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem exists_nonzero_coeff_expansion (b : Module.Basis D ℚ L) (σ : L ≃ₐ[ℚ] L) (c q i : D) :
    b.repr (σ (galois_basis_transform b c) * σ (b q)) i = b.repr (σ.symm (galois_basis_transform b i) * b q) c := by
  rw [repr_eq_trace_mul, repr_eq_trace_mul]
  have : σ (galois_basis_transform b c) * σ (b q) * galois_basis_transform b i = σ (galois_basis_transform b c * b q * σ.symm (galois_basis_transform b i)) := by
    simp [map_mul]
  rw [this, Algebra.trace_eq_of_algEquiv]
  congr 1
  ring

end GaloisCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem GaloisCoordinates.expanded_subspace_stable_under_scalars (S : h.W.M.Sub Unit) (a : L) :
    (h.e Unit S).map (derivation_frame_base_change h.b (a • (1 : Matrix Unit Unit L))) ≤ h.e Unit S := by
  rw [← h.e_map]
  apply OrderHomClass.mono (h.e Unit)
  rw [int_102.Sub.le_iff_pointwise]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hx
  rw [matrix_action_smul, one_matrix_action]
  exact S.1.smul_mem a hy

theorem inf_descent_family (S T : h.W.M.Sub Unit) :
    (int_102.Sub.wei_100 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.exists_independent_descent σ Unit T)).map (galois_basis_matrix h.b) ≤
      (h.e Unit S).sum_bilinear_columns_mul_transpose (h.e Unit T) := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, h.e Unit (S ⊓ h.exists_independent_descent σ Unit T) =
      h.e Unit S ⊓ (h.e Unit T).map ((1 : Matrix Unit Unit ℚ) ⊗ₖ automorphism_matrix h.b σ) := fun σ => by
    rw [map_inf, h.integer_ring_compatibility]
  rw [int_102.Sub.le_iff_pointwise]
  rintro _ hx
  obtain ⟨y, hy, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hx
  rw [int_102.Sub.mem_weighted_product_iff] at hy
  have h_loc_20036 : ∀ σ : L ≃ₐ[ℚ] L, (fun p => y (p, σ)) ∈ (h.e Unit S).1 := fun σ => by
    have := hy σ; rw [hσ, int_102.Sub.inf_val] at this; exact this.1
  have h_loc_7960 : ∀ σ : L ≃ₐ[ℚ] L, ∃ w ∈ (h.e Unit T).1,
      arithmeticAction_1 _ ((1 : Matrix Unit Unit ℚ) ⊗ₖ automorphism_matrix h.b σ) w = fun p => y (p, σ) := fun σ => by
    have := hy σ; rw [hσ, int_102.Sub.inf_val] at this; exact int_102.Sub.variable_pow_eq_sum_iff_map.1 this.2
  choose w h_loc_9693 hw using h_loc_7960
  rw [int_102.Sub.mem_bilinear_columns_iff]
  constructor
  · intro k
    have hk : (fun i => arithmeticAction_1 _ (galois_basis_matrix h.b) y (i, k)) =
        ∑ σ : L ≃ₐ[ℚ] L, arithmeticAction_1 _ (derivation_frame_base_change h.b (σ (galois_basis_transform h.b k.2) • (1 : Matrix Unit Unit L))) (fun p => y (p, σ)) := by
      funext i
      simp only [binary_map_apply_eq_sum, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨⟨⟩, i⟩ := i
      obtain ⟨⟨⟩, p⟩ := p
      simp [galois_basis_matrix, derivation_frame_base_change]
    rw [hk]
    exact Submodule.sum_mem _ fun σ _ =>
      GaloisCoordinates.expanded_subspace_stable_under_scalars h S _ (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, h_loc_20036 σ, rfl⟩)
  · rintro ⟨⟨⟩, i⟩
    have hr : (fun k => arithmeticAction_1 _ (galois_basis_matrix h.b) y (((), i), k)) =
        ∑ σ : L ≃ₐ[ℚ] L, arithmeticAction_1 _ (derivation_frame_base_change h.b (σ.symm (galois_basis_transform h.b i) • (1 : Matrix Unit Unit L))) (w σ) := by
      funext k
      obtain ⟨⟨⟩, c⟩ := k
      simp only [binary_map_apply_eq_sum, Finset.sum_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hyw : ∀ p, y (p, σ) = ∑ q, ((1 : Matrix Unit Unit ℚ) ⊗ₖ automorphism_matrix h.b σ) p q • w σ q := fun p => by
        rw [← congrFun (hw σ) p, binary_map_apply_eq_sum]
      simp_rw [hyw, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      obtain ⟨⟨⟩, q⟩ := q
      rw [Fintype.sum_prod_type]
      simp only [Fintype.univ_unit, Finset.sum_singleton, galois_basis_matrix, Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq, one_mul, automorphism_matrix, derivation_frame_base_change, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [GaloisCoordinates.sum_repr_mul, GaloisCoordinates.exists_nonzero_coeff_expansion]
    rw [hr]
    exact Submodule.sum_mem _ fun σ _ =>
      GaloisCoordinates.expanded_subspace_stable_under_scalars h T _ (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, h_loc_9693 σ, rfl⟩)

end com_125.Field.GaloisExtension
