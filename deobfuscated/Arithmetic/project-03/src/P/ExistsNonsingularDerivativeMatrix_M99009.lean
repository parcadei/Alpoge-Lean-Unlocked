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
    have prod := polar_cone_of_indep ind x.1 (mem_polar_cone_of_local hE.1) (polar_and_bounded_of_mem_cone hE h ((additive_pairing_cone T hE h).box _ (convex_combination_mem_unit_interval T E _) _
      (smul_differential_mem_top T E))).1 x.2 (bounded_parameter_set_of_loc hE.1) (box_cone_and_is_closed_of_bounded_parameters Z).1.zero (bounded_parameter_set_of_loc ind.2.1)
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

omit h hd in
private theorem bounded_lattice_coordinates [NeZero p] (h : SeparatedPrimeScales p η Λ) (hp : 3 ≤ p) (l : Λ) (j : Fin n) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (exists_nonsingular_derivative_matrix T h hp).projective_residue_value l j E₁ E₂ s = scaled_pair_sum ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (uniformization_projective_transform hE s).1
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 line
  have two : siegel_uniformization_1 fun ω α => ![projective_linear_combination E₁ E₂ s, projective_cases E₁ E₂ s] α ω := by
    convert line.comp (uniform_fibers_of_equiv (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e : (exists_nonsingular_derivative_matrix T h hp).projective_residue_value l j E₁ E₂ s = exists_simultaneous_valuation_witness T ![projective_linear_combination E₁ E₂ s, projective_cases E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, sum_erase_pair_bound T h two zero_ne_one, show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide, sum_character_empty,
    box_zero_eq_top, scaled_pair_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [eval_single_eq_coordinate T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).residue_sum_zero_index, ← valuation_witness_zero T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [eval_single_eq_coordinate T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp

omit h hd in
private theorem normalized_moment_of_three_le [NeZero p] (h : SeparatedPrimeScales p η Λ) (hp : 3 ≤ p) : (exists_nonsingular_derivative_matrix T h hp).normalized_moment_condition_1 := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have exists_complex_extension_of_integral : 0 ≤ lo η l := mul_nonneg (by linarith [par.exists_square_decomposition_of_quartic]) (by linarith [par.eta_lt_quarter])
  have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
  have h_loc_13541 := (T l).estimate_of_card_lower_bound j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.abs_entry_list_prod_le.2.2, par.eta_lt_quarter])
  have one : exists_iterate_close_to_constant ((T l).G j) ((T l).G (j + 1)) 1 = (T l).G (j + 1) := funext fun E => by simp [exists_iterate_close_to_constant]
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 (uniformization_projective_transform hE s).1
  have top := (T l).equivariant_filtration_of_le (j + 1) j.2
  have low := (T l).equivariant_filtration_of_le j j.2.le
  have norm : isi_100 (scaled_pair_sum ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s) ^ 2 = (2 * j + 1) * det_scaled_evaluations_eq_smul η := by
    rw [scaled_pair_sum, norm_add_sq_1, bilinear_form_eq_zero_of_indep ind (top.preserved_under_nonneg_shift _ h₁) (top.eqv.exists_base_coordinates_of_galois_stable_line h₁) (low.eqv.exists_base_coordinates_of_galois_stable_line h₂),
      ((T l).pairing_eq_index_mul _ j.2 _ h₁).2, ((T l).pairing_eq_index_mul _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, gauss_valuation_smul, mul_pow, norm, Real.coe_toNNReal _ exists_complex_extension_of_integral, NNReal.coe_one, mul_one, smul_smul] at h_loc_13541
  simp only [bounded_lattice_coordinates T h hp l j hE]
  exact ⟨h_loc_13541.1.trans (by ring), h_loc_13541.2.1⟩

set_option linter.unusedVariables false in
open Classical in
theorem comb_single_eq_step [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) : ∃ 𝒥 : NormalizedMomentBounds W n η Λ, 𝒥.normalized_moment_condition_1 ∧
    ∀ (l : Λ) (j : Fin n) E, siegel_uniformization_1 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  refine ⟨exists_nonsingular_derivative_matrix T ⟨h, hd⟩ (by omega), normalized_moment_of_three_le T _ _, fun l j E hE => ?_⟩
  simp only [exists_nonsingular_derivative_matrix]
  rw [simultaneous_witness_unit, eval_single_eq_coordinate T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]

end Ari_102.PrimeLocalAnalysis
