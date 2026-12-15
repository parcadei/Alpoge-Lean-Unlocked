module

public import P.WeightedMatrixConditionResidue_M40657

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisAutomorphism
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}
  (S : EquivariantResidueModel h c p)

theorem pairing_eq_of_masked_bounds {u u' x t : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u') (h_loc_8599 : Mri_100.compatible_ring_filtrations u u')
    (hx : Mri_100.weighted_witt_matrix_condition u u' x) (ht : Mri_100.weighted_witt_matrix_condition u u' t) (e : matrix_family_bilinear_form (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error t) = matrix_family_bilinear_form x t) :
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error (t ⊞₂ u)) = matrix_family_bilinear_form x (t ⊞₂ u) := by
  obtain ⟨kt, -, definable_coordinate_bounds⟩ := weighted_matrix_condition_residue_1 S hu hu' h_loc_8599 ht
  obtain ⟨admissible_of_bounded_matrix_tests, reindex_sigma_of_admissible, -⟩ := weighted_matrix_condition_residue_1 S hu hu' h_loc_8599 hx
  rw [definable_coordinate_bounds, (masked_pair_compatibility S hu hu' h_loc_8599).pairing_box_add_of_opposite kt admissible_of_bounded_matrix_tests, h_loc_8599.pairing_box_add_of_opposite ht hx, e, reindex_sigma_of_admissible]

theorem foldr_add_mem_2 {n n' : h.W.M.F} (h_loc_8599 : Mri_100.compatible_ring_filtrations n n') {σ : Type} (u : σ → h.W.M.F) :
    ∀ l : List σ, (∀ i ∈ l, Mri_100.weighted_witt_matrix_condition n n' (u i)) → Mri_100.weighted_witt_matrix_condition n n' ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], _ => h_loc_8599.weighted_condition_const 0
  | a :: l, hl => h_loc_8599.weighted_matrix_condition_add_2 (hl a List.mem_cons_self)
      (foldr_add_mem_2 h_loc_8599 u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

theorem weighted_matrix_condition_list {σ : Type} (u u' : σ → h.W.M.F) (x : h.W.M.F) :
    ∀ l : List σ, l ≠ [] → (∀ i ∈ l, Quantitative_1.satisfies_masked_bounds h (u i) ∧ Quantitative_1.satisfies_masked_bounds h (u' i) ∧ Mri_100.compatible_ring_filtrations (u i) (u' i) ∧
      Mri_100.weighted_witt_matrix_condition (u i) (u' i) x ∧ ∀ j ∈ l, Mri_100.weighted_witt_matrix_condition (u i) (u' i) (u j)) →
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error ((l.map u).foldr (· ⊞₂ ·) 0)) = matrix_family_bilinear_form x ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], h0, _ => absurd rfl h0
  | [a], _, hl => by
      obtain ⟨hu, hu', h_loc_8599, hx, -⟩ := hl a List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero_eq_top]
      exact (weighted_matrix_condition_residue_1 S hu hu' h_loc_8599 hx).2.1
  | a :: b :: l, _, hl => by
      obtain ⟨hu, hu', h_loc_8599, hx, hj⟩ := hl a List.mem_cons_self
      have ht : Mri_100.weighted_witt_matrix_condition (u a) (u' a) (((b :: l).map u).foldr (· ⊞₂ ·) 0) :=
        foldr_add_mem_2 h_loc_8599 u (b :: l) fun j hj' => hj j (List.mem_cons_of_mem _ hj')
      have ih := weighted_matrix_condition_list u u' x (b :: l) (List.cons_ne_nil _ _) fun i hi => by
        obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := hl i (List.mem_cons_of_mem _ hi)
        exact ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, fun j hj' => closed_pair_orbit_bound j (List.mem_cons_of_mem _ hj')⟩
      rw [List.map_cons, List.foldr_cons, binary_sum_comm (u a)]
      exact pairing_eq_of_masked_bounds S hu hu' h_loc_8599 hx ht ih

theorem exists_compatible_weighted_pairs {σ : Type} (s : Finset σ) (u u' : σ → h.W.M.F) (x : h.W.M.F) (hs : s.Nonempty)
    (hg : ∀ i ∈ s, Quantitative_1.satisfies_masked_bounds h (u i) ∧ Quantitative_1.satisfies_masked_bounds h (u' i) ∧ Mri_100.compatible_ring_filtrations (u i) (u' i) ∧ Mri_100.weighted_witt_matrix_condition (u i) (u' i) x ∧
      ∀ j ∈ s, Mri_100.weighted_witt_matrix_condition (u i) (u' i) (u j)) :
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error (prime_power_fiber_scaling_finset_sum s u)) = matrix_family_bilinear_form x (prime_power_fiber_scaling_finset_sum s u) := by
  unfold prime_power_fiber_scaling_finset_sum
  refine weighted_matrix_condition_list S u u' x s.toList (fun h0 => hs.ne_empty (Finset.toList_eq_nil.1 h0)) fun i hi => ?_
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := hg i (Finset.mem_toList.1 hi)
  exact ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, fun j hj => closed_pair_orbit_bound j (Finset.mem_toList.1 hj)⟩

end ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisAutomorphism

end
