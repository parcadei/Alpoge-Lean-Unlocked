module
public import P.MappedPolynomialMemWittRelationSpan_M98386
public import P.WeightSingle_M81211

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition
open Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomials_1 (map_val_1 eval_universal_eq_rename map_rename_universal_witt rename_mem_weight_filtration weight_rename_of_proportional)

namespace mv_polynomial_expansion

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

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
theorem box_slices_eq_rename :
    box_slices p K d r m i =
      rename (map_val_1 (fun y : SevenIndexConstraint r => (y, i)) (h_loc_2562 := block_index r m) (dep := polynomial_multi_index d r m) fun _ => rfl) :=
  eval_universal_eq_rename (p := p) _

theorem support_polynomial_slice (y : SevenIndexConstraint r) :
    WittVector.map (box_slices p K d r m i).toRingHom (exists_universal_support_polynomial p (block_index r m) K y) = exists_universal_support_polynomial p (polynomial_multi_index d r m) K (y, i) := by
  rw [box_slices_eq_rename]
  exact map_rename_universal_witt _ y

theorem witt_vector_map_identity :
    (WittVector.map (p := p) (box_slices p K d r m i).toRingHom).comp (WittVector.map (p := p) (C : K →+* Pol_101 K (block_index r m))) =
      WittVector.map (p := p) (C : K →+* Pol_101 K (polynomial_multi_index d r m)) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (box_slices p K d r m i).commutes (x.coeff n)

theorem box_slice_witt_lift (ρ : Fin d → Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) :
    WittCoordinateLift.map (box_slices p K d r m i : Pol_101 K (block_index r m) →+* Pol_101 K (polynomial_multi_index d r m)) (witt_lift_of_constraints p K r m (ρ i)) =
      fun j => witt_coordinate_lift p K d r m ρ (j, i) := by
  funext j
  simp only [WittCoordinateLift.map, witt_lift_of_constraints, witt_coordinate_lift]
  rw [eval₂_comp_left]
  have h := witt_vector_map_identity p K d r m i
  simp only [AlgHom.toRingHom_eq_coe] at h
  rw [h]
  congr 1
  funext y
  exact support_polynomial_slice p K d r m i y

theorem map_box_slice_le_witt_span (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) :
    (witt_relation_span p K r m k (ρ i)).map (box_slices p K d r m i).toLinearMap ≤ witt_polynomial_span p K d r m k ρ := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (map_val_1 (fun j : Fin 5 => (j, i))
    (h_loc_2562 := fun _ : Fin 5 => m + 1) (dep := fun _ : Fin 5 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_mem_weighted_submodule (ω := 1) _ _ hA'.1, rename_mem_weight_filtration (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [map_coordinate_eval, box_slice_witt_lift, eval_comp_rename (h_loc_2562 := fun _ : Fin 5 => m + 1)
    (dep := fun _ : Fin 5 × Fin d => m + 1) (fun j : Fin 5 => (j, i)) (fun _ => rfl) (witt_coordinate_lift p K d r m ρ),
    AlgHom.comp_apply]

theorem average_norm_rename (f : MvPolynomial (SevenIndexConstraint r) K) :
    box_slices p K d r m i (disjoint_average_norm_dist_bounds p (block_index r m) K f) = disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K (rename (fun y => (y, i)) f) := by
  have key : (box_slices p K d r m i).comp (disjoint_average_norm_dist_bounds p (block_index r m) K) =
      (disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, disjoint_average_norm_dist_bounds, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_pow,
      ← support_polynomial_slice p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
theorem box_slice_mem_weight_filtration (τ : SevenIndexConstraint r → ℝ) (x : ℝ) (Q : Pol_101 K (block_index r m)) (hQ : Q ∈ weight_filtration_1 p (block_index r m) K τ x) :
    box_slices p K d r m i Q ∈ weight_filtration_1 p (polynomial_multi_index d r m) K (fun y => τ y.1) x := by
  rw [box_slices_eq_rename]
  exact rename_mem_weight_filtration (ω := fun y : SevenIndexConstraint r × Fin d => τ y.1) _ hQ

end mv_polynomial_expansion

open mv_polynomial_expansion in
theorem multivariate_polynomial_expansion : mv_polynomial_expansion := fun p _ K _ d r m k ρ i =>
  ⟨map_box_slice_le_witt_span p K d r m i k ρ, average_norm_rename p K d r m i,
    fun τ x Q hQ => box_slice_mem_weight_filtration p K d r m i τ x Q hQ⟩

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
