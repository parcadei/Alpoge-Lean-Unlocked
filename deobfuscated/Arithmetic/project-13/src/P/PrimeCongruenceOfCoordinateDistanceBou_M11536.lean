import P.PrimeResidueOfResidueMeasure_M44110

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.exists_bounded_backward_orbit_witness
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

theorem prime_congruence_of_coordinate_distance_bound : secondary_condition := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_loc_2605, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r int_109 hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (⌈(a x : ℝ) * S.residue_parameter_eq⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.galois_integral_label) ∧
      ∀ P ∈ S.W, ∀ E, modular_observable_condition ((P : ℕ) ^ n) Z E p →
        dist (A.map_105 P y) (S.ζ P E (Pi.single x (a x))) ≤
            a x * (S.eL + S.exists_uniform_approximation_exponent (S.weight_eq_inv_fourth + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (int_109 x.1).1 (int_109 x.1).2 hπ
  choose y exists_map_of_commuting_action ly derivation_y_eq ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.ThetaAdditionLaw := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, prime_power_place_element, hY⟩ := exists_bounded_scalar_retraction d y S.hA (r := r) S.one_le exists_map_of_commuting_action
      (fun x => (ly x).hei_100 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at prime_power_place_element
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2) ≤ backward_orbit_weight_2 S z a := by
    rw [Finset.card_univ, backward_orbit_weight_2]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => derivation_y_eq x
    linarith
  have h_mem_1528 := d.degree_nonneg_of_rank_zero hY.fin
  have hM := h_loc_2605 S err (backward_orbit_weight_2 S z a) S.η hY.error_bound_nonneg S.inv_sq_pos fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, prime_power_place_element, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, hlo_168⟩ := hM
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  have hlo_101 := hlo_168 P hP h_loc_24806
  have hz := S.moment_bounds_of_normalization P hP
  have pair_eq_code_of_equality : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) pair_eq_code_of_equality
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have h_loc_5629 : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
      dist (A.map_105 P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.exists_uniform_approximation_exponent (S.weight_eq_inv_fourth + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.ThetaAdditionLaw : ℝ) * err P) ≤ S.trdeg_of_independent_coordinate_polynomials :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlo_101 (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq
      (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have exists_basis_with_inverse_coordinates : dist (A.map_105 P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
          dist (A.map_105 P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.ThetaAdditionLaw : ℝ) * err P) := red
  rw [Finset.card_univ] at exists_basis_with_inverse_coordinates
  calc dist (A.map_105 P Y) (S.ζ P E a) ≤ _ := exists_basis_with_inverse_coordinates
    _ ≤ _ := add_le_add h_loc_5629 hcs
    _ = _ := by ring

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.exists_bounded_backward_orbit_witness
