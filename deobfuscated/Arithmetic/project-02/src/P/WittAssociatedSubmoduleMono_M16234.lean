module
public import P.ExistsAlgClosedValuationExtension_M28047

public section

noncomputable section
namespace w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.V.is_adapted_family

namespace witt_relation_pullback_inclusion

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def witt_ghost_component (ι : Type) : WittVector p (AnalyticCoordinateData K n ι) →+* AnalyticCoordinateData K n ι :=
  (iterateFrobenius (AnalyticCoordinateData K n ι) p (n - 1)).comp WittVector.constantCoeff

theorem witt_coordinate_eq_frobenius_pow {ι : Type} (x : WittVector p (AnalyticCoordinateData K n ι)) :
    witt_ghost_component p K n ι x = x.coeff 0 ^ p ^ (n - 1) := by
  simp [witt_ghost_component, iterateFrobenius_def, WittVector.constantCoeff_apply]

theorem ghost_component_support_identity {ι : Type} (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) K (X l) = witt_ghost_component p K n ι (exists_universal_support_polynomial p (fun _ : ι => n) K l) := by
  simp [disjoint_average_norm_dist_bounds, witt_coordinate_eq_frobenius_pow]

theorem witt_pullback_monomial {σ ι : Type} (v : σ → ι) (s : σ →₀ ℕ) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) K (rename v (monomial s (1 : K))) =
      witt_ghost_component p K n ι (eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => n) K (v l)) (monomial s 1)) := by
  rw [eval₂_monomial, monomial_eq]
  simp [map_finsuppProd, ghost_component_support_identity]

omit [CharP K p] in
theorem map_support_polynomial {σ ι : Type} (e : σ → ι) (s : σ) :
    WittVector.map (pull p K n e).toRingHom (exists_universal_support_polynomial p (fun _ : σ => n) K s) = exists_universal_support_polynomial p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [exists_universal_support_polynomial, pull, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [exists_universal_support_polynomial, h]

omit [CharP K p] in
theorem witt_eval_pullback {σ ι α : Type} (e : σ → ι) (x : α → WittVector p (AnalyticCoordinateData K n σ))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom (witt_vector_mv_polynomial_eval p K x P) =
      eval₂ (WittVector.map C) (fun l => WittVector.map (pull p K n e).toRingHom (x l)) P := by
  rw [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  ext y j
  simp [WittVector.map_coeff, algebraMap_eq]

omit [Fact p.Prime] [CharP K p] in
theorem witt_associated_submodule_mono {ι κ : Type} {k₀ k : ℕ} (h : k₀ ≤ k) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) :
    associated_submodule_2 p K n k₀ r ≤ associated_submodule_2 p K n k r :=
  Submodule.map_mono (inf_le_inf_left _ (restrictSupport_mono K
    (Set.ofPred_subset_ofPred.2 fun _ ha => ha.trans (by exact_mod_cast h))))

end witt_relation_pullback_inclusion

open witt_relation_pullback_inclusion in
theorem multivariate_polynomial_identity_11 : polynomial_substitution_of_growth_and_measure := by
  intro growth_duality_hypotheses_of_size_bounds h_arg_10425 p _ K α β σ μ _ _ _ _ _ n d k a E den num e u mon hn hk i
  have hb := fun q => h_arg_10425 p K n k (witt_coordinate_system p K n den num e u a E mon) q hn hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hb (.inr (.inl false), i)
    rw [← witt_coordinate_eq_frobenius_pow] at h
    simp only [witt_coordinate_system, auxiliary_relation_polynomial, eval₂_sub, eval₂_mul, eval₂_X, eval₂_rename, map_sub, map_mul] at h
    simp only [integral_model_variable, denominator_coordinate, ghost_component_support_identity, ← witt_coordinate_eq_frobenius_pow]
    convert h using 3
    rfl
  · have h := hb (.inr (.inl true), i)
    rw [← witt_coordinate_eq_frobenius_pow] at h
    simp only [witt_coordinate_system, auxiliary_relation_polynomial, eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, map_sub, map_mul, map_pow] at h
    simp only [integral_model_variable, ghost_component_support_identity]
    exact h
  · intro b j
    have h := hb (.inr (.inr (b, j)), i)
    rw [← witt_coordinate_eq_frobenius_pow] at h
    simp only [witt_coordinate_system, auxiliary_relation_polynomial, eval₂_sub, eval₂_mul, eval₂_add, eval₂_X, eval₂_rename, map_sub, map_mul,
      map_add] at h
    simp only [integral_model_variable, renamed_polynomial_coordinate, ghost_component_support_identity, witt_pullback_monomial]
    convert h using 4
    rfl
  · intro k₀ hk₀
    have hinj : Function.Injective fun l : α ⊕ β => ((.inl l : parameter_index_type α β μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    have h_inj_67 : Function.Injective fun l : β => ((.inl l : β ⊕ Bool ⊕ μ × μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    refine le_trans (((growth_duality_hypotheses_of_size_bounds p K n).2.2.2.1 _ hinj).2.2.2.2 _ (rel p K n (den i) (num i))
      (witt_coordinate_system p K n den num e u a E mon) k₀ h_inj_67 fun l j _ => ?_) (witt_associated_submodule_mono p K n hk₀ _)
    congr 1
    simp only [rel, map_sub, map_mul, witt_eval_pullback, map_support_polynomial, witt_coordinate_system, auxiliary_relation_polynomial, eval₂_sub, eval₂_mul,
      eval₂_X, eval₂_rename]
    rfl

end w_arith.Variants_1.height_bound_with_error.number_field_polynomial_condition_177
