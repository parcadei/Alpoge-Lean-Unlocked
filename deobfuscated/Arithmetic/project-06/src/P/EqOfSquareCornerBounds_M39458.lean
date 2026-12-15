import P.CoordinatePairWeight_M72494
import P.ChartMapAdd_M14953
import P.HasDerivAtChartAffineLine_M67678
import P.LiftedFieldBasisOne_M81831

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.identity_matrix_witness

variable {p : ℕ} [Fact p.Prime]

theorem ideal_tuple_condition_hom_le {M M' : Fin_101.{0} (padic_matrix_set_transform p)} {Λ : weighted_atlas_transform.ThresholdIndexedPath (padic_matrix_set_transform p)} (φ : M.toint_102.Hom M'.toint_102) (hφ : Fin_101.is_measure_preserving φ)
    (c : weighted_atlas_transform.TranscendentalParameter Λ M) : (c.hom φ (hφ Unit)).ideal_tuple_condition ≤ c.ideal_tuple_condition :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [weighted_atlas_transform.TranscendentalParameter.hom, Mri_100.map_filtration_step]
    exact weighted_atlas_transform.IterateGrowthBounds.coefficient_bound_hom_le _ _ _

theorem iterate_frobenius_teichmuller (k : ℕ) (u : padic_matrix_set_transform p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) = WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul, ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem iterate_frobenius_teichmuller_transform (k : ℕ) (t : padic_matrix_set_transform p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (pam_100 k t)) = WittVector.teichmuller p t := by
  rw [iterate_frobenius_teichmuller, pam_100, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem eq_of_square_corner_bounds_1 (lim : prime_measure_square_corner_bounds) {M : Fin_101.{0} (padic_matrix_set_transform p)} {x y : M.F} (h : filtration_converges_at_prime p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using SquareCornerBounds.exists_root_reflection_matrix x le_rfl⟩ h

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.identity_matrix_witness

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open identity_matrix_witness PrimeResidues_2 PrimeCongruence PrimeIdeal_1

open Classical in
theorem identity_matrix_witness_holds : identity_matrix_witness := by
  intro lim mem_of_iterate_smul_relation p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ int_109
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (prime_power_residue_coordinate Z α γ) (uniformization_of_distinct_indices int_109 hαγ)
  set X := b.X ()
  have hX : submodule_prime_residue_condition X := mem_of_iterate_smul_relation p _ _ _ X hp
  have exists_alg_hom_of_relations : ((X.energy_gap_le_perturbed_norm_sq 0).map (b.eta_100 ())).up = induced_element_map (b.eta_100 ()) (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) := by
    simp [Sig_100.map, EquivariantPrimeFamily.base_change_linear_combination, Pri_101.homogeneous_gluing_base_change]
  have fibre : ∀ t : padic_matrix_set_transform p, induced_element_map (b.eta_100 ()) (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (t : OnePoint (padic_matrix_set_transform p))) =
      ξ Z (witt_row_operation α γ (WittVector.teichmuller p t) 1) (coordinate_pair_weight α γ j) := by
    intro t
    rw [coordinate_row_add_weight fr int_109 hαγ, ← prime_coordinate_weight_formula b fr int_109]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : induced_element_map (b.eta_100 ()) (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) =
          ξ (prime_power_residue_coordinate Z α γ) (witt_coordinate_row () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine eq_of_square_corner_bounds_1 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
        rwa [lie_weight_zero, map_one, one_smul, exists_alg_hom_of_relations] at this
      rw [projective_residue_zero, induced_element_map, Fin_101.map_binary_sum, ← induced_element_map, ← induced_element_map, h0]
    · obtain ⟨c₁, hc₁⟩ := zeta_add_prime_multiple X hp hX (Units.mk0 t ht)
      refine (eq_of_square_corner_bounds_1 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (iterate_frobenius_teichmuller_transform (D + j) t)).symm.box (SquareCornerBounds.exists_root_reflection_matrix (induced_element_map (b.eta_100 ())
        ((b.X ()).ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ ((j : ℕ) + 1))) • lie_preservation_equations 1)))) le_rfl)
      have e₁ := (square_corner_bounds_map_iff (b.eta_100 ())).2 h₁
      rw [induced_element_map, Fin_101.map_binary_sum, ← induced_element_map, ← induced_element_map, weight_condition_map_of_integral_eigenvalues, ← exists_alg_hom_of_relations] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have valuation_extension_from_projection : witt_row_operation α γ (WittVector.teichmuller p (0 : padic_matrix_set_transform p)) (1 : Matrix A A (witt_vector_ring p)) = 1 := by
    ext x l
    simp [witt_row_operation, paired_row_transform, WittVector.teichmuller_zero]
  have exists_weighted_homogeneous_polynomial : induced_element_map (b.eta_100 ()) (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) = ξ Z 1 (coordinate_pair_weight α γ j) := by
    rw [fibre, valuation_extension_from_projection]
  have unit_of_fixed_residue_congruence : isi_100 (PrimeCongruence.has_100 X) = isi_100 (ξ Z 1 (coordinate_pair_weight α γ j)) := by
    rw [← exists_weighted_homogeneous_polynomial, induced_element_map, local_scale_map, ← PrimeCongruence.affine_line_eq_zero_one, weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1]
  have h_loc_20307 : ∀ x y : (b.Ω ()).F, matrix_family_bilinear_form x y = matrix_family_bilinear_form (induced_element_map (b.eta_100 ()) x) (induced_element_map (b.eta_100 ()) y) := fun x y =>
    (Fin_101.pairing_map_map _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := coordinate_bilinear_identity (j := j) fr int_109 hαγ
  have hsum : matrix_family_bilinear_form (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) +
      matrix_family_bilinear_form (X.padic_value_prime_zpow 0).exi_145 (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) ≤ κ := by
    have adj_100 : matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) (X.padic_value_prime_zpow 0).up + matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) (X.padic_value_prime_zpow 0).exi_145 ≤ 0 := by
      have := pairing_box_add_of_opposite (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) (X.padic_value_prime_zpow 0).up (X.padic_value_prime_zpow 0).exi_145
      rwa [(X.padic_value_prime_zpow 0).adj_100, bilinear_form_zero_right] at this
    rw [matrix_family_pairing_comm (X.padic_value_prime_zpow 0).exi_145, h_loc_20307, EquivariantPrimeFamily.padic_value_prime_zpow_up, pullback_single_eq b fr int_109, exists_weighted_homogeneous_polynomial, g₁]
    rw [matrix_family_pairing_comm, h_loc_20307 (X.padic_value_prime_zpow 0).up, EquivariantPrimeFamily.padic_value_prime_zpow_up, pullback_single_eq b fr int_109, zeta_linearized_decomposition, paired_coordinate_formula b fr int_109, g₂] at adj_100
    rw [zeta_linearized_decomposition]
    linarith
  have hgen : ∃ a c : padic_matrix_set_transform p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ isi_100 (PrimeCongruence.has_100 X) ^ 2 - matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (a : padic_matrix_set_transform p)) (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (c : padic_matrix_set_transform p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (padic_matrix_set_transform p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (padic_matrix_set_transform p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [h_loc_20307, fibre, fibre, row_operation_pairing fr int_109 hαγ (Ne.symm hc.2.2), unit_of_fixed_residue_congruence, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := PrimeCongruence.residue_chart_at_infinity X (zeta_linearized_decomposition X) hsum hgen
  have h_loc_2606 := ideal_tuple_condition_hom_le (b.φ ()) (b.eta_100 ()) (PrimeCongruence.has_100 X)
  refine ⟨(PrimeCongruence.has_100 X).hom (b.φ ()) (b.eta_100 () Unit), ne_top_of_le_ne_top fin h_loc_2606, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [coordinate_pair_weight_sum hαγ]
    exact (ENNReal.toReal_mono fin h_loc_2606).trans dg
  · have hf : ((PrimeCongruence.has_100 X).hom (b.φ ()) (b.eta_100 () Unit)).exi_113 (t : OnePoint (padic_matrix_set_transform p)) =
        ξ Z (witt_row_operation α γ t' 1) (coordinate_pair_weight α γ j) := by
      rw [weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, PrimeCongruence.affine_line_eq_zero_one, ← induced_element_map, fibre, teichmuller_row_operation_weight fr int_109 hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : isi_100 (PrimeCongruence.has_100 X) ^ 2 ≤
        ((PrimeCongruence.has_100 X).hom (b.φ ()) (b.eta_100 () Unit)).estimate_of_single_depth_weight t (((PrimeCongruence.has_100 X).hom (b.φ ()) (b.eta_100 () Unit)).exi_113 t) := by
      rw [weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, weighted_atlas_transform.TranscendentalParameter.depth_weight_map]
      exact con t
    rw [hf, unit_of_fixed_residue_congruence] at key
    exact key

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
