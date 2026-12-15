import P.TransferInvariantValuationPredicate_M34189
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix finite_scale_index.L LieModule LieAlgebra
section SchemeSetting_1
variable {n : ℕ} (L : IntegralLieBracket n)
end SchemeSetting_1
section Decomp
variable {n : ℕ} (L : IntegralLieBracket n)
variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Decomp
section Roots
open LieAlgebra.IsKilling
variable {n : ℕ} {L : IntegralLieBracket n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Roots
section eigenspace_rank_and_decomposition_laws
open Polynomial
variable {n : ℕ}
end eigenspace_rank_and_decomposition_laws
section Delta
open Polynomial
variable {n : ℕ} (δ : transform_compatible n ℚ)
end Delta
section BoundedCoefficientFamily
variable {n : ℕ}
end BoundedCoefficientFamily
section Setup
open Polynomial
variable {n : ℕ} (L : IntegralLieBracket n) (δ : transform_compatible n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))
variable {L δ 𝔱}
end Setup
section binary_value_condition_2
open Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end binary_value_condition_2
section padic_operator_condition
open Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end padic_operator_condition
section Pos
open Complex
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pos
section Pair
open finite_scale_index
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pair
section valuation_extension_property_5
open finite_scale_index
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end valuation_extension_property_5
section Maps
open finite_scale_index Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Maps
section indexed_field_extension_principle
open finite_scale_index Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end indexed_field_extension_principle
section h_arg_3470
open finite_scale_index Polynomial
variable {n : ℕ} {δ : transform_compatible n ℚ} {N : ℕ} {A : transform_compatible n ℤ}
end h_arg_3470
section Res
open finite_scale_index Polynomial
variable {n : ℕ} {δ : transform_compatible n ℚ} {N : ℕ} {A : transform_compatible n ℤ}
end Res
section h_arg_14768
open finite_scale_index Polynomial
variable {n : ℕ} {δ : transform_compatible n ℚ} {N : ℕ} {A : transform_compatible n ℤ}
end h_arg_14768
section GradedFractionGenerators
open finite_scale_index
variable {n : ℕ} {L : IntegralLieBracket n} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end GradedFractionGenerators
section complex_matrix_function_condition
open finite_scale_index Polynomial
variable {n : ℕ} {L : IntegralLieBracket n} {δ : transform_compatible n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end complex_matrix_function_condition
section Main
open finite_scale_index Polynomial
theorem integral_polynomial_of_reduction_bounds [PolynomialMethods.T.Sc] [PolynomialMethods.T.Sized_1 IsHypersurfacePresentation] [ReductionBounds] : finite_scale_index.finitary_prime_condition.T.hypersurface_size_condition := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, center_eq_comap_1, h_arg_12750⟩, ⟨hhom, ⟨N, h_loc_24907, h_exists_127⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (scaled_mul_mem_filtration D.L ℚ).det ≠ 0 := killing_det_ne_zero D.mem
  have det_ne_zero_1 : (scaled_mul_mem_filtration D.L ℂ).det ≠ 0 := killing_det_ne_zero D.mem
  obtain ⟨lie_103, dif_105, A, -, hA, -⟩ := h_exists_127
  have hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation D.L δ 𝔱 := ⟨hk, hhom.1, dif_105, h_arg_12750, center_eq_comap_1, hsep, hreg, hn⟩
  have hxp : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := FinitelyGeneratedRelAlgClosedBase.exists_base_coordinates_of_galois_stable_line h_arg_12750 hadm.2.2
  have hu : ∀ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := FinitelyGeneratedRelAlgClosedBase.exists_eigenvector_of_left_eigenmatrix δ hl
    exact FinitelyGeneratedRelAlgClosedBase.eigenvalue_norm_eq_one hs x hxp hfix height_cons_one_le_sum wed_100
  have hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion D.L δ 𝔱 := ⟨hs, det_ne_zero_1, hu⟩
  obtain ⟨r, hr0, h_le_7653, h_loc_790⟩ := FinitelyGeneratedRelAlgClosedBase.exists_residue_specialization hA lie_103 hsep hn hu
  have exists_weighted_homogeneous_monic_relation : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => FinitelyGeneratedRelAlgClosedBase.mem_adjoin_minpoly_roots μ h
  have hst : ∀ i, (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map star =
      FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)) := by
    intro i
    rw [show (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map star =
      (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, FinitelyGeneratedRelAlgClosedBase.linearized_chart_projection_compatibility hs _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i),
      FinitelyGeneratedRelAlgClosedBase.lambda_paired_index_eq_star hy]
    rfl
  refine ⟨FinitelyGeneratedRelAlgClosedBase.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos lie_103 hr0, FinitelyGeneratedRelAlgClosedBase.smooth_mollifier_commutator_deriv_bound hy D.mem⟩, fun i => ?_, ?_⟩, exists_weighted_homogeneous_monic_relation, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card * (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card) := by exact_mod_cast h_le_7653
    have hd : (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card ≤ D.n := by rw [FinitelyGeneratedRelAlgClosedBase.card_chart_eq_minpoly_degree δ hsep]; exact     exists_weighted_homogeneous_monic_relation
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card * (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨FinitelyGeneratedRelAlgClosedBase.weighted_derivative_mem_adjoin _, fun p j => ?_, fun p j => FinitelyGeneratedRelAlgClosedBase.chart_coefficient_mem _ hK (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) p j, fun j => FinitelyGeneratedRelAlgClosedBase.coordinate_mem_field _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_loc_11437 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_loc_11437.mul (h_loc_790 _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) p j)
    · have hσ : σ (FinitelyGeneratedRelAlgClosedBase.lam δ i) ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ := by
        refine Finset.mem_erase.2 ⟨fun h => FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact FinitelyGeneratedRelAlgClosedBase.smul_mem_linearized_chart σ.toRingHom (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i)
      obtain ⟨j, hj⟩ := FinitelyGeneratedRelAlgClosedBase.exists_index_of_eigenvalue hσ
      refine ⟨j, ?_⟩
      show (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map σ = FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ j)
      rw [FinitelyGeneratedRelAlgClosedBase.linearized_chart_projection_compatibility hs σ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i), ← hj]
  · intro c a ha hz
    exact FinitelyGeneratedRelAlgClosedBase.transfer_invariant_valuation_predicate (FinitelyGeneratedRelAlgClosedBase.R hy) D.mem (fun i => FinitelyGeneratedRelAlgClosedBase.index_involution hy i) hst _ (fun i p j => FinitelyGeneratedRelAlgClosedBase.chart_coefficient_mem _ hK (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) p j) c a ha hz
  · intro χ hχ
    rw [FinitelyGeneratedRelAlgClosedBase.minpoly_root_set_eq_chart, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (FinitelyGeneratedRelAlgClosedBase.is_integral_of_root_integral_coeffs hA hχ)
end Main
end finite_scale_index.finitary_prime_condition
