module

public import P.ReductionOfIntervalQuotients_M89986

public import P.NormalizedMomentBounds_M89833

import P.ExistsSimultaneousValuationWitness_M95214

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

open MetricCone Had_100 PrimeResidueMeasures

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, HomogeneousEliminationData p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → specialize_at_vanishing_parameter η l ≤ lo η l')
  (T : ∀ l : Λ, SubobjectIntervalQuotient D n η l)

include h hd

omit h hd in
private def exists_nonsingular_derivative_matrix [NeZero p] (h : SeparatedPrimeScales p η Λ) (hp : 3 ≤ p) : NormalizedMomentBounds W n η Λ where
  comb := exists_simultaneous_valuation_witness T
  weierstrass_operator_add _ a b hE := weighted_construction_add T h hE a b
  valuation_witness_smul E t a _ := by
    rw [exists_simultaneous_valuation_witness, exists_simultaneous_valuation_witness, smul_finset_sum_character]
    exact finset_sum_character_congr_1 fun α _ => valuation_witness_smul T t _ _
  gram _ a b hE := pairing_eq_sum_min_indices T h hE a b
  sub _ i _ hE ha := valuation_witness_reindex_1 T h hE i ha
  modular_action_equivariance E a g hE := by
    rw [exists_simultaneous_valuation_witness, smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun α _ => (interval_reduction_equivariant T h _).eqv g _ ((joint_iff_marginals_and_independence.1 hE).1 α)
  valuation_transfer_of_scalar_tower _ _ _ _ _ e := finset_sum_character_congr_1 fun α _ => interval_reduction_congr T _ (e α)
  finite_polynomial_system_estimate _ a _ _ β χ i e hE ha := witness_update_of_weight_le T h hE a β χ i e ha
  independent_residue_law E Z κ a ϱ hE ind ha := by
    rw [simultaneous_witness_unit, simultaneous_witness_unit]
    exact independent_shift_identity (interval_reduction_equivariant T h _).eqv (interval_reduction_le_smul_valuation T h _ ha) hE ind κ
  mass E a hE := by rw [simultaneous_witness_unit, valuation_pairing_eq_weighted_sum T hE h]
  independent_uniform_condition E Z a hE ind := by
    have x := polar_and_bounded_of_mem_cone hE h (convex_combination_mem_unit_interval T E fun q => a ((), q))
    have prod := polar_cone_of_indep ind x.1 (mem_polar_cone_of_local hE.1)
      (polar_and_bounded_of_mem_cone hE h ((additive_pairing_cone T hE h).box _ (convex_combination_mem_unit_interval T E _) _ (smul_differential_mem_top T E))).1 x.2
      (bounded_parameter_set_of_loc hE.1) (box_cone_and_is_closed_of_bounded_parameters Z).1.zero (bounded_parameter_set_of_loc ind.2.1)
    rw [simultaneous_witness_unit, (independent_sum_and_orthogonality ind).1, ← valuation_pairing_eq_weighted_sum T hE h fun q => a ((), q)]
    simpa using prod.2.1
  target_mem_of_evaluation _ _ _ _ := NormalizedMeasureAction.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := dist_sum_sq_eq T h hE ind a b hy.2 hy'.2
  pos E Z a y hE int_109 hy := by
    rw [simultaneous_witness_unit]
    exact bilinear_form_nonneg_of_equivariant (interval_reduction_equivariant T h _) (interval_quotient_le_refl T h _) hE (hy.2.parameter_condition_of_local int_109)
  moment _ a k hE := even_moment_double_factorial_bound T h hE hp a k
  exists_coprime_common_cube_multiple E E' a ϱ hE hle_121 ha := by
    rw [simultaneous_witness_unit, simultaneous_witness_unit]
    simpa using dist_le_of_observable_family_close (interval_reduction_equivariant T h _).eqv (valuation_le_iff_inv_mul_mem_comap.1 (interval_reduction_le_smul_valuation T h _ ha)) hE hle_121
  mean _ a hE := (simultaneous_witness_bounds T h hE a).1.mul_volume_ball_le_lintegral_of_circle_average
  unit _ _ β hE := finset_sum_character_congr_1 fun α _ => interval_reduction_scale T _ (β α) ((joint_iff_marginals_and_independence.1 hE).1 α)

omit [W.IsDense] h hd in
private theorem first_iterate_eq_joint_value {n : ℕ} (x y : ReductionCompatible W n) : exists_iterate_close_to_constant x y 1 = y := by
  funext E; simp [exists_iterate_close_to_constant]

open Classical in
theorem comb_single_eq_step [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) :
    ∃ 𝒥 : NormalizedMomentBounds W n η Λ, 𝒥.normalized_moment_condition_1 ∧
    ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  have hw : SeparatedPrimeScales p η Λ := ⟨h, hd⟩
  have hp3 : 3 ≤ p := by omega
  refine ⟨exists_nonsingular_derivative_matrix T hw hp3, fun l j E₁ E₂ N s hE hN => ?_, fun l j E hE => ?_⟩
  · have curve_point_vanishing_of_fiber_hypotheses : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
    obtain ⟨h1, h2, -⟩ := (T l).estimate_of_card_lower_bound    j j.2 1 le_rfl N E₁ E₂ s hE (by
      have := (HomogeneousEliminationData.abs_entry_list_prod_le (h l l.2)).2.2
      push_cast; linarith [hη.2])
    have key : ∀ v,
        (exists_nonsingular_derivative_matrix T hw hp3).projective_residue_value l j E₁ E₂ v = scaled_pair_sum ((T l).G (j + 1)) ((T l).G j) E₁ E₂ v := by
      intro v
      obtain ⟨u, -⟩ := uniformization_projective_transform (p := p) hE v
      have ind : ∀ E, siegel_uniformization_1 E → ∀ k ≤ n,
          reduction_of_interval_quotients T (fun q => if q.1 = l ∧ (q.2 : ℕ) + 1 = k then 1 else 0) E = (T l).G k E := by
        rintro E hle_121 (_ | k) hk
        · simpa [reduction_of_interval_quotients, (T l).residue_sum_zero_index] using
            finset_sum_character_eq_zero (s := Finset.univ) (u := fun _ : Λ × Fin n => (0 : W.M.F)) fun _ _ => rfl
        · rw [eval_single_eq_coordinate T hle_121 hw (l, ⟨k, by omega⟩) fun q e => if_neg fun h' =>
            e (Prod.ext h'.1 (Fin.ext (by simpa using h'.2)))]
          simp
      have wed_100 : siegel_uniformization_1 fun ω α => ![projective_linear_combination E₁ E₂ v, projective_cases E₁ E₂ v] α ω := by
        convert u.comp (uniform_fibers_of_equiv (finTwoArrowEquiv (ZMod (p ^ n))).symm) using 2 with ω
        ext α; fin_cases α <;> rfl
      suffices key : exists_simultaneous_valuation_witness T ![projective_linear_combination E₁ E₂ v, projective_cases E₁ E₂ v]
          (fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0) = scaled_pair_sum _ _ E₁ E₂ v by
        cases v <;> exact key
      rw [sum_erase_pair_bound T hw wed_100 (show (0 : Fin 2) ≠ 1 by decide)]
      have e2 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
      simp only [scaled_pair_sum, Matrix.cons_val_zero, Matrix.cons_val_one, e2, sum_character_empty, box_zero_eq_top,
        ← ind _ (uniform_pair_iff.1 u).1 (j + 1) j.2, ← ind _ (uniform_pair_iff.1 u).2.1 j j.2.le]
      congr 2; funext q; simp
    simp only [key]
    obtain ⟨u, -⟩ := uniformization_projective_transform (p := p) hE s
    obtain ⟨hL, hL', h_le_2234⟩ := uniform_pair_iff.1 u
    rw [first_iterate_eq_joint_value] at h1 h2
    have exists_complex_extension_of_integral : 0 ≤ lo η l := by unfold lo; nlinarith [(h l l.2).exists_square_decomposition_of_quartic, (h l l.2).eta_lt_quarter]
    simp only [real_place_factor] at h1 h2
    refine ⟨?_, by rw [mul_smul]; exact h2⟩
    rw [h1, gauss_valuation_smul, mul_pow, scaled_pair_sum, norm_add_sq_1, bilinear_form_eq_zero_of_indep h_le_2234
      (((T l).equivariant_filtration_of_le _ j.2).preserved_under_nonneg_shift _ hL) (((T l).equivariant_filtration_of_le _ j.2).eqv.exists_base_coordinates_of_galois_stable_line hL)
      (((T l).equivariant_filtration_of_le _ j.2.le).eqv.exists_base_coordinates_of_galois_stable_line hL'), ((T l).pairing_eq_index_mul _ j.2 _ hL).2,
      ((T l).pairing_eq_index_mul _ j.2.le _ hL').2]
    simp [Real.coe_toNNReal _ exists_complex_extension_of_integral]; ring
  · rw [show (exists_nonsingular_derivative_matrix T hw hp3).comb = exists_simultaneous_valuation_witness T from rfl, simultaneous_witness_unit]
    exact (eval_single_eq_coordinate T hE hw (l, j) fun q e => if_neg fun h' => e h').trans (by simp)

end Ari_102.PrimeLocalAnalysis
