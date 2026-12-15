import P.MappedPolynomialMemWittRelationSpan_M63488
import P.WeightSingle_M81211

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm
open Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1 (map_val_1 eval_universal_eq_rename map_rename_universal_witt rename_mem_weight_filtration weight_rename_of_proportional)

section projective_valuation_criterion
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_loc_2562 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

theorem eval_comp_rename (φ : κ → ι) (h : ∀ k, h_loc_2562 k = dep (φ k)) (z : WittCoordinateLift p ι S) :
    ev K h_loc_2562 (fun k => z (φ k)) = (ev K dep z).comp (rename (map_val_1 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_variable, ev_variable]
  rfl

theorem rename_mem_weighted_submodule (φ : κ → ι) (h : ∀ k, h_loc_2562 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : Pol_101 K h_loc_2562}
    (hQ : Q ∈ weighted_polynomial_submodule_1 p h_loc_2562 K (fun k => ω (φ k)) γ) : rename (map_val_1 φ h) Q ∈ weighted_polynomial_submodule_1 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ finrank_adjoin_le_card_of_galois_labels p ω _
  rw [weight_rename_of_proportional]
  exact hQ (mem_support_iff.2 hb)

end projective_valuation_criterion

section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

theorem rename_presentation_polynomial :
    box_slices p K d r m i = rename (map_val_1 (fun y : IntegralLieBracketBasis r => (y, i)) (h_loc_2562 := block_index r m) (dep := presentation_degree d r m) fun _ => rfl) :=
  eval_universal_eq_rename (p := p) _

theorem presentation_polynomial_eq_universal (y : IntegralLieBracketBasis r) :
    WittVector.map (box_slices p K d r m i).toRingHom (exists_universal_support_polynomial p (block_index r m) K y) = exists_universal_support_polynomial p (presentation_degree d r m) K (y, i) := by
  rw [rename_presentation_polynomial]
  exact map_rename_universal_witt _ y

theorem box_slice_witt_lift_1 :
    WittCoordinateLift.map (box_slices p K d r m i : Pol_101 K (block_index r m) →+* Pol_101 K (presentation_degree d r m)) (witt_lift_of_constraints p K r m) = fun j => polynomial_presentation_data p K d r m (j, i) := by
  funext j
  simp only [WittCoordinateLift.map, witt_lift_of_constraints, polynomial_presentation_data]
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact presentation_polynomial_eq_universal p K d r m i y

theorem map_box_slice_span_le (k : ℕ) : (witt_relation_span p K r m k).map (box_slices p K d r m i).toLinearMap ≤ witt_polynomial_span p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (map_val_1 (fun j : Fin 7 => (j, i))
    (h_loc_2562 := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_mem_weighted_submodule (ω := 1) _ _ hA'.1, rename_mem_weight_filtration (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [map_coordinate_eval, box_slice_witt_lift_1, eval_comp_rename (h_loc_2562 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (polynomial_presentation_data p K d r m),
    AlgHom.comp_apply]

theorem box_slice_eq_rename (f : MvPolynomial (IntegralLieBracketBasis r) K) :
    box_slices p K d r m i (disjoint_average_norm_dist_bounds p (block_index r m) K f) = disjoint_average_norm_dist_bounds p (presentation_degree d r m) K (rename (fun y => (y, i)) f) := by
  have key : (box_slices p K d r m i).comp (disjoint_average_norm_dist_bounds p (block_index r m) K) = (disjoint_average_norm_dist_bounds p (presentation_degree d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow,
      ← presentation_polynomial_eq_universal p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem box_slice_mem_weight_filtration_1 (τ : IntegralLieBracketBasis r → ℝ) (x : ℝ) (Q : Pol_101 K (block_index r m)) (hQ : Q ∈ weight_filtration_1 p (block_index r m) K τ x) :
    box_slices p K d r m i Q ∈ weight_filtration_1 p (presentation_degree d r m) K (fun y => τ y.1) x := by
  rw [rename_presentation_polynomial]
  exact rename_mem_weight_filtration (ω := fun y : IntegralLieBracketBasis r × Fin d => τ y.1) _ hQ

end copy

theorem multivariate_polynomial_expansion : mv_polynomial_expansion := fun p _ d r m k i =>
  ⟨map_box_slice_span_le p _ d r m i k, box_slice_eq_rename p _ d r m i, fun τ x Q hQ => box_slice_mem_weight_filtration_1 p _ d r m i τ x Q hQ⟩

end w_arith.A
