import P.PrimePowerConditionOfResidueConditions_M39488

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ResidueIndices.InseparableResidueComparison.ApproximateRootTranslations
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.ResidueIndices

theorem uniform_polynomial_criterion_of_affine_relations : prime_reduction_condition_1 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = cast_int_matrix ℚ (PrimeResidues_4.prime_ideal_extension_step (N v)) := by rw [F.E.cast v, F.exists_factorial_unit_threshold_of_std v]
  have hl := PrimeResidues_4.linear_fraction_pair_apply F.E.toData_1 hg s.1 s.2
  change F.E.toData_1.polynomial_expression_bound_map_of_monomials v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

theorem matrix_measure_comparison : prime_reduction_of_residue_conditions_1 := fun _ _ _ => uniform_polynomial_criterion_of_affine_relations

theorem update_index_pair_identity {σ : Type} [DecidableEq σ] (Z : σ → augmented_index_sum) (α γ : σ) : update_index_pair Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [update_index_pair]
  · simp [update_index_pair, Function.update_of_ne h]

theorem finite_exp_of_residue_measure (hV : residue_measure_condition_3) : mordell_prime_power_condition := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_13884,
      h_arg_266, h_loc_4299⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (update_index_pair Z α γ 1 (N v))
      (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := h_arg_266 Z z π hC α γ hαγ (N v)
    have h_loc_15339 : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have parabolic_lie_automorphism_exp_of_nilpotent_ad := Real.exp_pos (z γ - z α)
    have h2 := h_loc_13884 _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right h_loc_15339 parabolic_lie_automorphism_exp_of_nilpotent_ad.le])
    obtain ⟨g, hg⟩ := h_loc_4299 Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose symmetric_shear_conjugation hg0 using key
  let g : Fin k → configuration_permutation_subgroup := fun v => if N v = 0 then 1 else symmetric_shear_conjugation v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k :=
    { g := fun v => cast_int_matrix ℚ (PrimeResidues_4.prime_ideal_extension_step (N v))
      det := fun v => by simp [cast_int_matrix, Matrix.det_fin_two]
      exists_uniform_weight_relation := fun v w hvw e => hvw (hinj (by
        simp [cast_int_matrix] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => RealScaleEstimates.bounded_filtration_permute (A := A.toNormalizedMeasureAction) hint (g v)
      exists_factorial_unit_threshold_of_std := fun v => PrimeResidues_4.prime_ideal_extension_step (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.aeval_preserves_congruence (g v)
      H := H
      bound := fun v => by
        unfold valued_linear_size
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [PrimeResidues_4.prime_ideal_extension_step, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
      hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [thi_100]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, update_index_pair_identity]
    change thi_100 (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [thi_100] using h0
  · have e : g v = symmetric_shear_conjugation v := if_neg h
    rw [e]
    exact hg0 v

theorem matrix_measure_estimate : prime_power_condition_of_residue_conditions := fun hV _ _ => finite_exp_of_residue_measure hV

end w_arith.E.ResidueIndices.InseparableResidueComparison.ApproximateRootTranslations
