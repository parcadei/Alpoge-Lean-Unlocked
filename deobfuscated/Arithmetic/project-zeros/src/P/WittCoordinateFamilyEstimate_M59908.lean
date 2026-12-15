module

public import P.PairedCoordinateValue_M45825

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem witt_coordinate_family_estimate (E : BlowupSequenceOpenCover L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') (infinite_place_bounds_1 : ℕ) (hF : E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses) (r N : ℕ)
    (hq : q' = N * E.P ^ r) : isi_100 (E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses) ≤ 2 * E.Z ^ infinite_place_bounds_1 := by
  obtain ⟨hm1, h_loc_17113, hU, -, -, h_arg_1943, h_arg_10161, -⟩ := hF
  have hcard : ∀ (n : ℕ) [NeZero n], Fintype.card (mem_of_coordinate_extension E.w.D n) = n ^ Fintype.card E.w.D := by
    intro n _
    simp only [mem_of_coordinate_extension, Fintype.card_fun, ZMod.card]
  have h_le_6741 : siegel_uniformization_1 (fun o => fun b => SiegelGeometryCoreHypotheses b o) :=
    uniformization_right (E := fun o => fun k => X k o) (E' := fun o => fun b => SiegelGeometryCoreHypotheses b o) hU
  have eA : (fun o => fun k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) =
      (fun u : (κ → mem_of_coordinate_extension E.w.D q) × (ι → mem_of_coordinate_extension E.w.D q') =>
        fun k => translate_coordinates (E.w.is_transcendence_basis_sum_elim 1) (u.1 k) (-exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (u.2 (eval_sum_elim_eq_algebra_map_mul k)))) ∘
        (fun o => ((fun k => X k o), fun b => SiegelGeometryCoreHypotheses b o)) := rfl
  have lie_adjoint_matrix : (fun o => fun b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)) =
      (fun t : ι → mem_of_coordinate_extension E.w.D q' => fun b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (t b))) ∘
        (fun o => fun b => SiegelGeometryCoreHypotheses b o) := rfl
  have hA : Loc (fun o => fun k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) := by
    rw [eA]; exact Loc.comp hU.1 _
  have hN : Loc (fun o => fun b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)) := by
    rw [lie_adjoint_matrix]; exact Loc.comp h_le_6741.1 _
  have hle_101 : H (fun o => fun b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)) ≤ E.galois_weight_bound_3 ι q' := by
    have hf : observable_relation (fun o => fun b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)) (fun o => fun b => SiegelGeometryCoreHypotheses b o) := by
      rw [lie_adjoint_matrix]
      exact fun ω ω' h =>
        congrArg (fun t : ι → mem_of_coordinate_extension E.w.D q' => fun b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (t b))) h
    refine (entropy_le_of_observable h_le_6741.1 hf).trans (le_of_eq ?_)
    rw [h_le_6741.H, BlowupSequenceOpenCover.galois_weight_bound_3, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hle_122 : H (fun o => fun k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) ≤ E.galois_weight_bound_3 κ q := by
    obtain ⟨I, hI⟩ := id hA
    rw [entropy_eq_finite_restriction hI]
    refine (complex_function_condition_2.entropy_le_log_card_of_loc _).trans (le_of_eq ?_)
    rw [BlowupSequenceOpenCover.galois_weight_bound_3, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hsq : isi_100 (E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses) ^ 2 ≤ 2 * E.Z ^ infinite_place_bounds_1 := by
    have e : E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses = witt_lift_matrix_condition E.w.W (exi_114 (fun o => fun b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o))
        (fun o => fun k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o)) := rfl
    rw [e, local_value_sq_eq (Loc.exi_114 hN hA)]
    linarith [joint_entropy_le_add hN hA]
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hm1) h_loc_17113
  have h_lt_1098 : (1 : ℝ) ≤ E.Z ^ infinite_place_bounds_1 := one_le_pow₀ map_zeta_ratio
  by_contra hc
  push_neg at hc
  have h2 := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * E.Z ^ infinite_place_bounds_1) hc
  nlinarith

end ExtendedRiemannHypothesis_1.GaloisMeasure

end
