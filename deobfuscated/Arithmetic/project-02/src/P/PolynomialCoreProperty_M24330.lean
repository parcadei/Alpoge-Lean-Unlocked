import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837

open scoped NNReal BigOperators
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem prime_weight_smul {g : Nat.Primes → ℝ} {X : ℝ} (h : prime_weight_threshold_condition g X) {k : ℝ}
    (hk : 0 ≤ k) : prime_weight_threshold_condition (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem prime_weight_condition_mono {g : Nat.Primes → ℝ} {X X' : ℝ} (h : prime_weight_threshold_condition g X) (hX : X ≤ X') :
    prime_weight_threshold_condition g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem polynomial_core_property : index_block_hypothesis := by
  intro mk A n S y y' hy hy'
  obtain ⟨exists_map_of_commuting_action, ly, derivation_y_eq⟩ := hy
  obtain ⟨h_loc_5030, h_arg_12282, h_loc_11471⟩ := hy'
  have hc := S.exists_bihomogeneous_coordinates.nonneg
  have hR : (1 : ℝ) ≤ S.ThetaAdditionLaw := by exact_mod_cast S.one_le
  have hη := S.inv_sq_pos
  obtain ⟨hcol, hdist, hip⟩ := S.exists_bihomogeneous_coordinates.box.box y y' S.ThetaAdditionLaw S.one_le exists_map_of_commuting_action h_loc_5030 ly h_arg_12282
  have padic_field_derivation := A.degree_nonneg_of_rank_zero exists_map_of_commuting_action
  have h_loc_22042 := A.degree_nonneg_of_rank_zero h_loc_5030
  have h_loc_18627 := A.degree_nonneg_of_rank_zero (exists_map_of_commuting_action.box h_loc_5030)
  have exh_100 : Real.log (2 * S.ThetaAdditionLaw) ≤ 2 * S.ThetaAdditionLaw :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have exists_homogeneous_specialization : S.c₀ * S.ThetaAdditionLaw * Real.log (2 * S.ThetaAdditionLaw) ≤ S.scaled_observable_preserves_invariant_tensors := by
    calc S.c₀ * S.ThetaAdditionLaw * Real.log (2 * S.ThetaAdditionLaw) ≤ S.c₀ * S.ThetaAdditionLaw * (2 * S.ThetaAdditionLaw) := by gcongr
      _ = S.scaled_observable_preserves_invariant_tensors := by rw [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors]; ring
  have h_le_406 : 0 ≤ S.scaled_observable_preserves_invariant_tensors := by rw [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors]; positivity
  have hX : prime_weight_threshold_condition (fun ℓ => A.B.homogeneous_gradient_estimate ℓ y y') (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors) := prime_weight_condition_mono hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h_loc_9582 : 0 < 8 * (S.ThetaAdditionLaw : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.ThetaAdditionLaw : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).small_outside_exception hdist (prime_weight_smul hX (k := 8 * S.ThetaAdditionLaw) (by positivity)) h_loc_9582
  have m₃ := (mk S).small_outside_exception hip (prime_weight_smul hX (k := 4 * S.ThetaAdditionLaw) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.ThetaAdditionLaw * (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors)) / (8 * S.ThetaAdditionLaw * S.η) =
        2 * (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.ThetaAdditionLaw * (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors)) / (4 * S.ThetaAdditionLaw * S.η) =
        2 * (2 * S.auxiliary_matrix_minor + S.scaled_observable_preserves_invariant_tensors) / S.η := by
      field_simp
    rw [e₈, e₄, SubobjectIntervalQuotient.prime_density_constant, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have trace_bound_of_entry_bounds : S.trdeg_of_independent_coordinate_polynomials ^ 2 = 8 * (S.ThetaAdditionLaw : ℝ) * S.η := Real.sq_sqrt h_loc_9582.le
    have h_le_5602 : 0 ≤ S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.map_105 P y) (y := A.map_105 P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [MetricCone.matrix_family_bilinear_form, MaskedCoefficientBounds.integrality_test_map_residue] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.map_105 P y) (A.map_105 P y') ^ 2 + S.trdeg_of_independent_coordinate_polynomials ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ h_le_5602]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
