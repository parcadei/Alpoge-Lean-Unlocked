module

public import P.CommonModulusApproximation_M69268

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures (uniform_pair_bounded_comparison dist_eq_of_siegel_uniformization frame_smul_equiv exists_disjoint_reindexing indep_coordinate_complement equivariant_bound_of_indep)
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures (residue_approximation_smul projector_value_le_add_dist uniformization_add_left reindex_inv_cancel_1)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasures
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (indep_dist_and_assoc scaled_projection_difference dist_filtration_map_le valuation_assignment_equivariant valuation_matrix_le_self smul_bounded_filtration_map)
export _root_.Ari_102.PrimeLocalAnalysis (equivariant_extension_spec independent_shift_identity local_component_lifting)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone ModularMeasure_3 ModularMeasures

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {Γ Δ : Type} {n : ℕ}

theorem HomogeneousMonomialCircuit.mab_100 {lam η : ℝ} {T : Tow_100 W n lam η} {q : ℕ} [NeZero q] {j δ e}
    {yo h_mem_90 : (characteristic_locus → ZMod q) → W.M.F} (h : HomogeneousMonomialCircuit T j δ yo) (h' : Eqv h_mem_90) {X : characteristic_locus → ZMod q}
    (hX : siegel_uniformization_1 X) (hd : dist (yo X) (h_mem_90 X) ≤ e) : HomogeneousMonomialCircuit T j (δ + 2 * e) h_mem_90 := by
  have d : ∀ X', siegel_uniformization_1 X' → dist (yo X') (h_mem_90 X') ≤ e := fun X' hX' =>
    (dist_eq_of_siegel_uniformization h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · set a := T.q j fun ω => E ω + ((X' ω).val : ZMod (p ^ n))
    linarith [h.exi_145 X' hX' E hE hi, dist_triangle4 (a ⊞₂ h_mem_90 X') (a ⊞₂ yo X') (T.q j E ⊞₂ yo X')
      (T.q j E ⊞₂ h_mem_90 X'), uniform_pair_bounded_comparison a (h_mem_90 X') (yo X'),
      uniform_pair_bounded_comparison (T.q j E) (yo X') (h_mem_90 X'), d X' hX', dist_comm (yo X') (h_mem_90 X')]
  · set F := nonnegative_scale_3 η lam • witt_lift_matrix_condition W E'
    set y := yo fun ω => E ω + E' ω
    linarith [h.up E E' hE, dist_triangle4 (h_mem_90 (fun ω => E ω + E' ω) ⊞₂ F) (y ⊞₂ F) (yo E ⊞₂ F)
      (h_mem_90 E ⊞₂ F), dist_add_right_le (h_mem_90 fun ω => E ω + E' ω) y F, dist_add_right_le (yo E) (h_mem_90 E) F,
      d _ (uniformization_add_left hE), d E (uniform_pair_iff.1 hE).1, dist_comm y (h_mem_90 fun ω => E ω + E' ω)]

namespace ModularMeasures
open _root_.Ari_102.PrimeLocalAnalysis.ModularMeasures
variable [W.IsDense]
private theorem definable_of_prime_presentations {q q' m : ℕ} (B : Box q q') (E : characteristic_locus → ZMod m) :
    (∀ v, observable_relation (complex_vector_action B v) (exi_114 B.X (exi_114 E B.Y))) ∧ observable_relation E (exi_114 B.X (exi_114 E B.Y)) :=
  ⟨observable_relation_complex_action B (observable_relation_prime_power_zero_one _ _) fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2,
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩

omit [NeZero p] in
theorem bounded_parameter_relation [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (h_loc_1054 : θ + ϱ = 3 * l)
    {X₀ C : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h₀ : siegel_uniformization_1 X₀) (hi : Indep X₀ Z) (hC : observable_relation C Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v)) {g : residue_coordinate_space} (g₀ : prime_power_lift_condition_reindex g X₀ = X₀)
    (scaled_degree_difference_correction : prime_power_lift_condition_reindex g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • witt_lift_matrix_condition W X₀ ⊞₂ y v) = l • witt_lift_matrix_condition W X₀ ⊞₂ y v) :
    g • filtration_level_condition_bounded_filtration_map C (weighted_triple_value θ y) ⊞₂ ϱ • witt_lift_matrix_condition W X₀ = filtration_level_condition_bounded_filtration_map C (weighted_triple_value θ y) ⊞₂ ϱ • witt_lift_matrix_condition W X₀ := by
  have key : g • (ϱ • witt_lift_matrix_condition W X₀ ⊞₂ weighted_triple_value θ y) = ϱ • witt_lift_matrix_condition W X₀ ⊞₂ weighted_triple_value θ y := by
    have split : weighted_triple_value θ (fun v => l • witt_lift_matrix_condition W X₀ ⊞₂ y v) = ϱ • witt_lift_matrix_condition W X₀ ⊞₂ weighted_triple_value θ y := by
      rw [weighted_triple_value, independent_parameter_bound_1 (int_cast_injective_of_seven_le hp) h₀ hi hy, Nat.cast_ofNat, scaled_projection_difference h₀ hi (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy 6)
        (by rw [← h_loc_1054]; exact le_self_add), ← h_loc_1054, add_tsub_cancel_left]
    rw [← split, weighted_triple_invariant hp (h₀.1.exi_114 hi.2.1) fun v =>
      exists_uniform_witt_bound_1 (bounded_and_zero_smul ((bounded_parameter_set_of_loc h₀.1).mono (observable_relation_prime_power_zero_one _ _)) _) ((hy v).mono (coordinate_pair_relation _ _))]
    simp only [gy]
  have proj := filtration_map_independent_sum hi hC ((mem_polar_cone_of_local h₀.1).smul ϱ) (bounded_and_zero_smul (bounded_parameter_set_of_loc h₀.1) ϱ)
    (bounded_parameter_combination hp hi.2.1 hy θ)
  have e := congrArg (g • ·) proj
  rw [smul_bounded_filtration_map, key, show prime_power_lift_condition_reindex g (exi_114 X₀ C) = exi_114 (prime_power_lift_condition_reindex g X₀) (prime_power_lift_condition_reindex g C) from rfl, g₀, scaled_degree_difference_correction,
    filtration_map_eq_of_mutual_observability (Z' := exi_114 X₀ C) ?_ ?_, proj, smul_box_add, smul_comm g ϱ, smul_local_observable g h₀.1, g₀] at e
  · rw [binary_sum_comm, ← e, binary_sum_comm]
  · analytic_polynomial_condition_holds_2
  · intro ω ω' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    simp only [exi_114, h₁] at h₂ ⊢
    rw [add_right_cancel h₂]

variable {s : Sc} {T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy} {κ ℓ : ℝ}
  (ok : AffineRelationSystem (p ^ n) s.lam s.weight_pairing_of_twisted_conjugacy (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : CommonModulusApproximation_1 s (p ^ n) q q')
include ok hj
omit hp in
theorem scaled_distance_le {E E' : characteristic_locus → ZMod (p ^ n)} {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V) (h' : prime_power_residue_family_condition s E' V) :
    dist (s.height_one_prime_weight • T.G j E) (s.height_one_prime_weight • T.G j E') ≤ s.lam * κ := by
  have := ok.exists_uniform_approximation_exponent.uniformized_family_estimate (frame_smul_equiv (T.equivariant_filtration_of_le j hj.le).eqv s.height_one_prime_weight) ((T.g_mono_of_inseparable_residue_comparison j hj.le).smul s.height_one_prime_weight) h.1 h'.1
    (residue_disagreement_le_div h h')
  rwa [Sc.height_one_prime_weight, ok.coe_lambda_to_nnreal] at this

include hp sz
section AdmissibleSequenceBounds
variable {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (hi : Indep B.X (exi_114 E B.Y)) {distinguished_filtration : W.M.F}
  (uniform_points_of_torsion_orbit_sum : distinguished_filtration = weighted_triple_value (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) fun v => s.height_one_prime_weight • witt_lift_matrix_condition W (complex_vector_action B (polynomial_bound_by_sixth_power v)) ⊞₂ s.height_one_prime_weight • T.G j E)
include hE hi uniform_points_of_torsion_orbit_sum
theorem prime_measure_error_bound (h_loc_17103 : thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π) :
    finite_group_approximation_condition (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (complex_vector_action B 6)
      (fun x => (x.val : ZMod (p ^ n))) (filtration_level_condition_bounded_filtration_map (complex_vector_action B 6) distinguished_filtration) := by
  obtain ⟨h_loc_5661, hD⟩ := definable_of_prime_presentations B E
  have hV : observable_relation (derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound B.X)) (exi_114 B.X (exi_114 E B.Y)) := fun _ _ e => by
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, (Prod.mk.inj e).1]
  have tau : ∀ v : ℕ, v ≤ 6 →
      thi_100 (fun ω => homogeneous_gluing_base_change (derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound B.X)) E v ω ≠ derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (complex_vector_action B v)) ω) ≤ 2 * s.J⁻¹ ^ 4 :=
    fun v wed_100 => by
    linarith [sz.gluing_exception_measure_bound B (E₁ := derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound B.X)) (a := 0) (by simp [thi_100]) h_loc_17103 wed_100, sz.share,
      sz.exception_bound_nonneg]
  refine observable_triple_relation ok hp hj (.inl rfl) (hi.1.exi_114 hi.2.1) hE hD hV
    (c := fun v => s.height_one_prime_weight • witt_lift_matrix_condition W (complex_vector_action B (polynomial_bound_by_sixth_power v))) (δ := s.lam * κ)
    (fun v => bounded_and_zero_smul ((bounded_parameter_set_of_loc (uniform_pair_iff.1 (sz.uniformization_of_vector_action B _)).1.1).mono (h_loc_5661 _)) _)
    (fun v L hL h_loc_23611 => ?_) uniform_points_of_torsion_orbit_sum hπ (h_loc_5661 6) ?_
  rotate_left
  · have h_loc_24444 := tau 6 le_rfl
    simp only [Nat.cast_ofNat] at h_loc_24444
    exact (event_functional_mono fun ω h e => h (by rw [e]; simp [derivation_residue_set, exists_uniform_adjoint_residual_bound])).trans h_loc_24444
  have hx := frame_smul_equiv (T.filtration_assignment_equivariant j hj).eqv s.height_one_prime_weight
  have hl := (T.valuation_eval_le_one j hj).smul s.height_one_prime_weight
  have exists_subst_hom_preserving_constant := independent_shift_identity hx hl hL (indep_of_observable_relation h_loc_23611 (h_loc_5661 (polynomial_bound_by_sixth_power v))) fun x => (x.val : ZMod (p ^ n))
  have exists_uniform_approximation_exponent := ok.exists_uniform_approximation_exponent.uniformized_family_estimate hx hl (shift hL h_loc_23611 (observable_relation_glue hV hD (polynomial_bound_by_sixth_power v))).1
    (shift (f := fun ω => ((complex_vector_action B (polynomial_bound_by_sixth_power v) ω).val : ZMod (p ^ n))) hL h_loc_23611 fun ω ω' e => by
      simp only [h_loc_5661 (polynomial_bound_by_sixth_power v) ω ω' e]).1
    ((event_functional_mono fun ω h e => h (by rw [e]; simp [derivation_residue_set, exists_uniform_adjoint_residual_bound])).trans (tau _ (polynomial_bound_le_six v)))
  simp only [Sc.height_one_prime_weight, ok.coe_lambda_to_nnreal] at exists_subst_hom_preserving_constant exists_uniform_approximation_exponent ⊢
  rw [← exists_subst_hom_preserving_constant]
  exact (dist_add_right_le _ _ _).trans exists_uniform_approximation_exponent

theorem weighted_pairing_bound : observable_family_close 0 (transport_along_observable (complex_vector_action B 6) (filtration_level_condition_bounded_filtration_map (complex_vector_action B 6) distinguished_filtration)) fun X => nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • witt_lift_matrix_condition W X := by
  obtain ⟨h_loc_5661, hD⟩ := definable_of_prime_presentations B E
  have hG := T.equivariant_filtration_of_le j hj.le
  have unflatten_column : ∀ v, siegel_uniformization_1 (complex_vector_action B v) := fun v => (uniform_pair_iff.1 (sz.uniformization_of_vector_action B v)).1
  obtain ⟨hx, h₆⟩ := equivariant_extension_spec (unflatten_column 6) (bounded_filtration_map_mem (complex_vector_action B 6) distinguished_filtration)
  obtain ⟨X₀, u₀, i₀⟩ := exists_independent_subset_rank_bound (ZMod q) (hi.1.exi_114 hi.2.1)
  obtain ⟨g, coordinate_variable, coordinate_directional_data⟩ := exists_group_morphism_mul (uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable sz.two sz.neg_eq_of_pairing_le_neg_two)).1
    (indep_coordinate_complement hi i₀.symm) (coordinate_pair_relation _ _)
  have exists_uniform_exponent_for_matrix_coefficients := reindex_vector_action_add B coordinate_variable (funext fun ω => congrArg (·.1.2) (congrFun coordinate_directional_data ω))
  have g₀ : prime_power_lift_condition_reindex g X₀ = X₀ := funext fun ω => congrArg Prod.snd (congrFun coordinate_directional_data ω)
  have key := bounded_parameter_relation hp (l := s.height_one_prime_weight) ok.scale_add_eq_three_mul u₀ i₀ (h_loc_5661 6)
    (fun v => exists_uniform_witt_bound_1 (bounded_and_zero_smul ((bounded_parameter_set_of_loc (unflatten_column (polynomial_bound_by_sixth_power v)).1).mono (h_loc_5661 _)) s.height_one_prime_weight)
      (bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line hE).mono hD) s.height_one_prime_weight)) g₀ (exists_uniform_exponent_for_matrix_coefficients 6) fun v => by
    rw [(indep_dist_and_assoc (indep_of_observable_relation i₀ (observable_relation_pair_1 (h_loc_5661 _) hD)) ((mem_polar_cone_of_local u₀.1).smul _)
      (bounded_and_zero_smul (bounded_parameter_set_of_loc u₀.1) _) (bounded_and_zero_smul ((bounded_parameter_set_of_loc (unflatten_column _).1).mono (observable_relation_prime_power_zero_one _ _)) _)
      (bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line hE).mono (coordinate_pair_relation _ _)) _)).2, smul_box_add, smul_box_add, smul_comm g _ (witt_lift_matrix_condition W X₀),
      smul_local_observable g u₀.1, g₀, smul_comm g _ (witt_lift_matrix_condition W _), smul_local_observable g (unflatten_column _).1, exists_uniform_exponent_for_matrix_coefficients, smul_comm g _ (T.G j E),
      hG.eqv g E hE, show prime_power_lift_condition_reindex g E = E from funext fun ω => congrArg (·.1.1) (congrFun coordinate_directional_data ω),
      binary_sum_comm (_ • witt_lift_matrix_condition W X₀), ((valuation_matrix_le_self (W := W) (Γ := ZMod q)).smul s.height_one_prime_weight) _ X₀
        (uniformization_of_pair_transform (unflatten_column _) u₀ (indep_of_observable_relation i₀ (h_loc_5661 _)).symm)]
    exact congrArg (· ⊞₂ _) (binary_sum_comm _ _)
  rw [← uniform_points_of_torsion_orbit_sum] at key
  refine equivariant_bound_of_indep hx (frame_smul_equiv valuation_assignment_equivariant _) (uniformization_of_pair_transform (unflatten_column 6) u₀ (indep_of_observable_relation i₀ (h_loc_5661 6)).symm) ?_
  rw [← exists_uniform_exponent_for_matrix_coefficients, ← hx g _ (unflatten_column 6), h₆, key, dist_self]

theorem transport_observable_bound (h_loc_17103 : thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π) :
    HomogeneousMonomialCircuit T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (transport_along_observable (complex_vector_action B 6) (filtration_level_condition_bounded_filtration_map (complex_vector_action B 6) distinguished_filtration)) := by
  have u₆ : siegel_uniformization_1 (complex_vector_action B 6) := (uniform_pair_iff.1 (sz.uniformization_of_vector_action B 6)).1
  obtain ⟨hx, h₆⟩ := equivariant_extension_spec u₆ (bounded_filtration_map_mem (complex_vector_action B 6) distinguished_filtration)
  refine ⟨hx, fun X hX => ?_, fun E₁ E₂ h => (weighted_pairing_bound ok hp hj B sz hE hi uniform_points_of_torsion_orbit_sum E₁ E₂ h).trans
    (by linarith [mul_nonneg ok.node_value_nonneg ok.kappa_nonneg, Real.sqrt_nonneg (20 * s.lam * ℓ * π)])⟩
  obtain ⟨g, rfl⟩ := exists_disjoint_reindexing u₆ hX
  have exi_145 := residue_approximation_smul (T.transfer_eq j hj).eqv (prime_measure_error_bound ok hp hj B sz hE hi uniform_points_of_torsion_orbit_sum h_loc_17103 hπ) g
  rw [← hx g _ u₆, h₆]
  exact fun E' hle_121 hi' => (exi_145 E' hle_121 hi').trans (le_of_eq (by ring))

end AdmissibleSequenceBounds

theorem valuation_coefficient_estimate : ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
    (∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist z (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) ≤ π →
      HomogeneousMonomialCircuit T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (transport_along_observable B.box_residue (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z))) := by
  rw [show B.box_residue = complex_vector_action B 6 from rfl]
  have uXY := B.eventually_norm_sub_fderiv_le_second_variable sz.two sz.neg_eq_of_pairing_le_neg_two
  obtain ⟨h_loc_6993, h_loc_7414, h_arg_3530⟩ := uniform_pair_iff.1 uXY
  have hG := T.equivariant_filtration_of_le j hj.le
  obtain ⟨E₀, u₀, p₀⟩ := sz.exists_invariant_lift_mod_submodule B.Y h_loc_7414
  obtain ⟨E, hE, hi, pE⟩ := exists_independent_uniform_coupling (V := derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound B.Y)) h_arg_3530.symm
    (fun _ _ e => by simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, e]) u₀
  have hat : prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) := ⟨hE, by linarith [pE.trans p₀, sz.share, sz.exception_bound_nonneg]⟩
  set u := s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E
  have mab_100 : ∀ E', prime_power_residue_family_condition s E' (exists_uniform_adjoint_residual_bound B.Y) →
      dist (filtration_level_condition_bounded_filtration_map (exi_114 B.X B.Y) u) (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' hle_121 => ((dist_triangle_left _ _ u).trans (add_le_add
    (dist_filtration_map_le _ u fun g hg => by
      rw [smul_box_add, smul_comm g, smul_local_observable g h_loc_6993.1, reindex_eq_of_observable hg (observable_relation_prime_power_zero_one _ _), smul_comm g,
        hG.eqv g E hE]
      exact (uniform_pair_bounded_comparison _ _ _).trans (scaled_distance_le ok hj (prime_power_condition_reindex hat uXY.1 (by analytic_polynomial_condition_holds_2) hg) hat))
    ((uniform_pair_bounded_comparison _ _ _).trans (scaled_distance_le (T := T) ok hj hat hle_121)))).trans_eq (two_mul _).symm
  refine ⟨_, bounded_filtration_map_mem _ _, mab_100, fun π hπ => ?_⟩
  obtain ⟨h_loc_5661, hD⟩ := definable_of_prime_presentations B E
  set distinguished_filtration := weighted_triple_value (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) fun v => s.height_one_prime_weight • witt_lift_matrix_condition W (complex_vector_action B (polynomial_bound_by_sixth_power v)) ⊞₂ s.height_one_prime_weight • T.G j E with uniform_points_of_torsion_orbit_sum
  have close : dist distinguished_filtration (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B (filtration_level_condition_bounded_filtration_map (exi_114 B.X B.Y) u)) ≤ 6 * (s.lam * κ) :=
    (dist_weighted_triple_le_sum hp (hi.2.1.exi_114 hi.1) uXY.1 (fun v => exists_uniform_witt_bound_1
      (bounded_and_zero_smul ((bounded_parameter_set_of_loc (uniform_pair_iff.1 (sz.uniformization_of_vector_action B _)).1.1).mono (h_loc_5661 _)) _)
      (bounded_and_zero_smul ((hG.eqv.exists_base_coordinates_of_galois_stable_line hE).mono hD) _)) (fun v => parameter_set_smul B (bounded_filtration_map_mem _ _) _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => by
        have := mab_100 _ (sz.residue_condition_reindex B hat (polynomial_bound_by_sixth_power v))
        rwa [← _root_.dist_smul (B.g (polynomial_bound_by_sixth_power v)), smul_box_add, smul_comm (B.g _), smul_comm (B.g _),
          smul_local_observable _ h_loc_6993.1, hG.eqv _ _ (hE.prime_power_lift_condition_reindex _), reindex_inv_cancel_1, dist_comm] at this).trans_eq (by simp; ring))
  have u₆ : siegel_uniformization_1 (complex_vector_action B 6) := (uniform_pair_iff.1 (sz.uniformization_of_vector_action B 6)).1
  have e₁ := equivariant_extension_spec u₆ (bounded_filtration_map_mem _ distinguished_filtration)
  have e₂ := equivariant_extension_spec u₆ (bounded_filtration_map_mem (complex_vector_action B 6) (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B (filtration_level_condition_bounded_filtration_map (exi_114 B.X B.Y) u)))
  refine ((transport_observable_bound ok hp hj B sz hE hi.symm uniform_points_of_torsion_orbit_sum (pE.trans p₀) ((projector_value_le_add_dist _ _).trans
    (add_le_add hπ close))).mab_100 e₂.1 u₆ (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [e₁.2, e₂.2]
  exact (dist_filtration_map_le_1 _ _ _).trans close

end ModularMeasures
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
