module
public import P.IsIntegralOfMemSubalgebra_M92193
public import P.ExistsSubstitutionDifference_M49434

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem mem_of_mem_adjoin {a : K} (ha : a ∈ Algebra.adjoin F {η.T}) : a ∈ F⟮η.T⟯ :=
  algebra_adjoin_le_adjoin F {η.T} ha

private theorem plane_parametrization_condition.trace {u : K} (hu : η.plane_parametrization_condition u) :
    η.plane_parametrization_condition (Algebra.trace F⟮η.T⟯ K u : K) :=
  is_integral_trace_1 (η := η) (Algebra.adjoin F {η.T}).toSubring (fun _ ha => mem_of_mem_adjoin ha) hu

private theorem aeval_eq_coe_aeval_gen (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  (AdjoinSimple.coe_aeval_gen_apply F η.T Q).symm

theorem plane_parametrization_condition.trace_power_specialization {u : K} (hu : η.plane_parametrization_condition u) :
    Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) (η.polynomial_of_adjoin_element u) := by
  
  exact (aeval_homogeneous_substitution hu.trace).symm

theorem polynomial_of_trace_eq_aeval {u : K} {Q : F[X]}
    (h : Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) Q) : η.polynomial_of_adjoin_element u = Q := by
  
  rw [polynomial_of_adjoin_element, h, polynomial_retraction_aeval]

theorem local_value_condition.adjoin_polynomial_degree_le {D : ℕ} {u : K} (hu : η.local_value_condition D u) :
    (η.polynomial_of_adjoin_element u).natDegree ≤ D := by
  
  refine nat_degree_le_of_local_value (η := η) ⟨?_, ?_⟩
  · rw [aeval_eq_coe_aeval_gen, ← hu.1.trace_power_specialization]; exact hu.1.trace
  rw [aeval_eq_coe_aeval_gen, ← hu.1.trace_power_specialization]
  have hT : ((AdjoinSimple.gen F η.T ^ D)⁻¹ : F⟮η.T⟯) • u = u / η.T ^ D := by
    rw [Algebra.smul_def, map_inv₀, map_pow, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]
  have hA : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha =>
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (F⟮η.T⟯.inv_mem (mem_adjoin_simple_self F η.T))) ha
  have h := is_integral_trace_1 _ hA (u := u / η.T ^ D) hu.2
  rw [← hT, map_smul, smul_eq_mul, IntermediateField.coe_mul] at h
  rwa [div_eq_inv_mul, ← AdjoinSimple.algebraMap_gen F η.T, ← map_pow, ← map_inv₀]

theorem adjoin_polynomial_add {u w : K} (hu : η.plane_parametrization_condition u) (hw : η.plane_parametrization_condition w) :
    η.polynomial_of_adjoin_element (u + w) = η.polynomial_of_adjoin_element u + η.polynomial_of_adjoin_element w := by
  
  apply polynomial_of_trace_eq_aeval
  rw [map_add, hu.trace_power_specialization, hw.trace_power_specialization, map_add]

theorem polynomial_of_aeval_mul {u : K} (hu : η.plane_parametrization_condition u) (Q : F[X]) :
    η.polynomial_of_adjoin_element (aeval η.T Q * u) = Q * η.polynomial_of_adjoin_element u := by
  
  apply polynomial_of_trace_eq_aeval
  rw [aeval_eq_coe_aeval_gen, ← IntermediateField.algebraMap_apply, ← Algebra.smul_def, map_smul, hu.trace_power_specialization, smul_eq_mul, map_mul]

theorem polynomial_of_adjoin_smul {u : K} (hu : η.plane_parametrization_condition u) (c : F) : η.polynomial_of_adjoin_element (c • u) = c • η.polynomial_of_adjoin_element u := by
  
  have h : c • u = aeval η.T (C c) * u := by rw [aeval_C, Algebra.smul_def]
  rw [h, polynomial_of_aeval_mul hu, smul_eq_C_mul]

theorem adjoin_polynomial_sum_smul {ι : Type*} (s : Finset ι) (c : ι → F) {u : ι → K} (hu : ∀ i ∈ s, η.plane_parametrization_condition (u i)) :
    η.polynomial_of_adjoin_element (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • η.polynomial_of_adjoin_element (u i) := by
  
  apply polynomial_of_trace_eq_aeval
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.map_smul_of_tower, (hu i hi).trace_power_specialization, map_smul]

theorem adjoin_polynomial_product_expansion {m : ℕ} (c : Fin m → F) {u : Fin m → K} (hu : ∀ a, η.plane_parametrization_condition (u a)) {w : K}
    (hw : η.plane_parametrization_condition w) (j : ℕ) :
    η.polynomial_of_adjoin_element (w * (∑ a, c a • u a) ^ j) =
      ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
        η.polynomial_of_adjoin_element (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
  
  classical
  have h : w * (∑ a, c a • u a) ^ j = ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
      (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [Finset.prod_smul, ← Finset.prod_const, Finset.prod_fiberwise' Finset.univ τ u]
    rw [mul_smul_comm]
  rw [h, adjoin_polynomial_sum_smul]
  intro τ _
  exact hw.mul (IsIntegral.prod _ fun a _ => (hu a).pow _)

end Frame

end w_arith.scalar_extension_condition_1
