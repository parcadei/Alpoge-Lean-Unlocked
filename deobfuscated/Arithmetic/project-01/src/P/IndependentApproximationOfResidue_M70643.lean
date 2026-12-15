import P.AdmissiblePairOfWeightNonpos_M74285

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace independent_approximation_bound

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

theorem dist_smul_le_of_small_disagreement {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : RankLevelSizeBounds p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : characteristic_locus → ZMod Q} (hA : siegel_uniformization_1 A) (hB : siegel_uniformization_1 B)
    (hAB : thi_100 (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • witt_lift_matrix_condition W A) (l • witt_lift_matrix_condition W B) ≤ 1 := by
  have blo_104 : 16 ≤ J := by nlinarith [hN.exists_uniform_residue_bound.2.1, hN.exists_uniform_residue_bound.2.2]
  have complex_real_data : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) blo_104 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have h_le_4907 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := estimate_of_small_disagreement (x := fun E : characteristic_locus → ZMod Q => l • witt_lift_matrix_condition W E) (frame_smul_equiv valuation_assignment_equivariant l) (valuation_le_iff_inv_mul_mem_comap.1 (valuation_matrix_le_self.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.exists_uniform_approximation_exponent, mul_le_mul_of_nonneg_left hs hl]

end independent_approximation_bound

open independent_approximation_bound in
theorem independent_approximation_of_residue (h_arg_5958 : admissible_pair_residue_condition) : independent_approximation_bound := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V tuple_closure_hom hV E successor_subspace hat
  obtain ⟨g, h_loc_19474, h_loc_19458⟩ := h_arg_5958 tuple_closure_hom successor_subspace.1
  have h_loc_3626 : siegel_uniformization_1 (prime_power_lift_condition_reindex g E) := successor_subspace.prime_power_lift_condition_reindex g
  have h_loc_18718 : thi_100 (fun ω => prime_power_lift_condition_reindex g E ω ≠ derivation_residue_set _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ derivation_residue_set (p ^ j) V ω := (successor_subspace.1.exi_114 tuple_closure_hom.1).smooth_curve_pair_function (by analytic_polynomial_condition_holds_2)
    rw [← h_loc_19474]
    exact (frame_matrix_reindex_eq g loc).trans_le hat
  have red : dist (scaled_integer_observable Z x a l V) (Y E) = dist (scaled_integer_observable Z x a l V) (Y (prime_power_lift_condition_reindex g E)) := by
    have weighted_polynomial_value : g • scaled_integer_observable Z x a l V = scaled_integer_observable Z x a l V := bounded_filtration_map_mem V _ g h_loc_19474
    rw [← hY.1 g E successor_subspace, ← _root_.dist_smul g, weighted_polynomial_value]
  rw [red, hY.2 _ h_loc_3626 (ModularMeasure_3.indep_of_observable_left h_loc_19458 (ModularMeasure_3.observable_relation_prime_power_zero_one _ _))]
  clear red hat
  generalize prime_power_lift_condition_reindex g E = E' at h_loc_3626 h_loc_18718 h_loc_19458
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = derivation_residue_set _ V ω → S (exi_114 E' V ω) = V ω - exists_uniform_adjoint_residual_bound E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, h_loc_20222⟩, ha⟩ := hP (exi_114 E' V) S h_loc_19458 fun ω => by
    have hm := hS.size.1
    have wed_100 := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = derivation_residue_set _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [exists_uniform_adjoint_residual_bound]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - exists_uniform_adjoint_residual_bound E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, ModularMeasure_3.integer_lift_mod, e, derivation_residue_set, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (exi_114 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have hle_121 : prime_power_lift_condition_reindex h E' = E' := reindex_eq_of_observable hT (ModularMeasure_3.observable_relation_prime_power_zero_one _ _)
  have iX : Indep (x ∘ Z) (exi_114 E' V) := ModularMeasure_3.indep_of_observable_left h_loc_19458.symm fun _ _ e => congrArg x e
  obtain ⟨eval_det_mul_det_mem, -⟩ := ModularMeasure_3.uniform_indep_shift_of_observable (V := exists_uniform_adjoint_residual_bound E') hS.eventually_norm_sub_fderiv_le_second_variable iX (by analytic_polynomial_condition_holds_2)
  obtain ⟨h_loc_23199, -⟩ := ModularMeasure_3.uniform_indep_shift_of_observable (V := V) hS.eventually_norm_sub_fderiv_le_second_variable iX (by analytic_polynomial_condition_holds_2)
  have homogeneous_component_mem_move : prime_power_lift_condition_reindex h (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E')) = valuation_of_directional_difference (prime_power_lift_condition_reindex h (x ∘ Z)) (exists_uniform_adjoint_residual_bound E') := by
    conv_rhs => rw [← hle_121]
    rfl
  have nonproportional_of_distinct_unit_residues : thi_100 (fun ω => valuation_of_directional_difference (prime_power_lift_condition_reindex h (x ∘ Z)) (exists_uniform_adjoint_residual_bound E') ω ≠ valuation_of_directional_difference (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have blo_104 : 1 ≤ J := by nlinarith [hN.exists_uniform_residue_bound.2.1, hN.exists_uniform_residue_bound.2.2]
    have h_loc_24111 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ blo_104) (by norm_num)
    refine (ModularMeasure_3.measure_le_add_of_cover h_loc_20222 h_loc_18718 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [valuation_of_directional_difference] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E')))) (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) V)) ≤ d + 1 := by
    rw [smul_box_add, smul_comm h l, valuation_assignment_equivariant h _ eval_det_mul_det_mem, homogeneous_component_mem_move]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add ha
      (dist_smul_le_of_small_disagreement hN hS.size.2.2 (homogeneous_component_mem_move ▸ eval_det_mul_det_mem.prime_power_lift_condition_reindex h) h_loc_23199 nonproportional_of_distinct_unit_residues))
  have f₁ : bou_100 (exi_114 Z E') (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E'))) :=
    exists_uniform_witt_bound_1 (hS.fix.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _)) (bounded_and_zero_smul ((valuation_assignment_equivariant.exists_base_coordinates_of_galois_stable_line eval_det_mul_det_mem).mono (by analytic_polynomial_condition_holds_2)) l)
  have f₂ : bou_100 (exi_114 Z V) (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) V)) :=
    exists_uniform_witt_bound_1 (hS.fix.mono (ModularMeasure_3.observable_relation_prime_power_zero_one _ _)) (bounded_and_zero_smul ((valuation_assignment_equivariant.exists_base_coordinates_of_galois_stable_line h_loc_23199).mono (by analytic_polynomial_condition_holds_2)) l)
  have p₁ := bounded_filtration_map_eq h_loc_19458.symm (ModularMeasure_3.observable_relation_prime_power_zero_one _ _) f₁
  rw [filtration_map_eq_of_mutual_observability (ModularMeasure_3.observable_residual_right E') (by analytic_polynomial_condition_holds_2)] at p₁
  have p₂ := bounded_filtration_map_eq h_loc_19458.symm (ModularMeasure_3.coordinate_pair_relation _ _) f₂
  have p₃ := smul_bounded_filtration_map h (exi_114 E' V) (a ⊞₂ l • witt_lift_matrix_condition W (valuation_of_directional_difference (x ∘ Z) (exists_uniform_adjoint_residual_bound E')))
  rw [hT, bounded_filtration_map_mem _ _ h hT] at p₃
  unfold scaled_integer_observable
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (dist_filtration_map_le_1 _ _ _).trans hu

end w_arith.E.PrimePowerResidues
