module

public import P.CommonModulusApproximation_M11284

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone ModularMeasure_3 ModularMeasures

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {Γ Δ : Type} {n : ℕ}

theorem HomogeneousMonomialCircuit.mab_100 {lam η : ℝ} {T : Tow_100 W n lam η} {q : ℕ} [NeZero q] {j δ e} {yo h_mem_90 : (characteristic_locus → ZMod q) → W.M.F}
    (h : HomogeneousMonomialCircuit T j δ yo) (h' : Eqv h_mem_90) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) (hd : dist (yo X) (h_mem_90 X) ≤ e) :
    HomogeneousMonomialCircuit T j (δ + 2 * e) h_mem_90 := by
  have all : ∀ X', siegel_uniformization_1 X' → dist (yo X') (h_mem_90 X') ≤ e := fun X' hX' => (dist_eq_of_siegel_uniformization h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((uniform_pair_bounded_comparison _ _ _).trans
      (dist_comm (yo X') _ ▸ all X' hX')) (h.exi_145 X' hX' E hE hi)
      ((uniform_pair_bounded_comparison _ _ _).trans (all X' hX'))).trans_eq ?_)
    ring
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_add_right_le _ _ _).trans
      (dist_comm (yo _) _ ▸ all _ (uniformization_add_left hE))) (h.up E E' hE)
      ((dist_add_right_le _ _ _).trans (all E (uniform_pair_iff.1 hE).1))).trans_eq ?_)
    ring

namespace ModularMeasures
variable [W.IsDense]
omit [NeZero p] in
theorem bounded_parameter_relation [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (h_loc_1054 : θ + ϱ = 3 * l) {X₀ C : characteristic_locus → Γ}
    {Z : characteristic_locus → Δ} (h₀ : siegel_uniformization_1 X₀) (hi : Indep X₀ Z) (hC : observable_relation C Z) {y : Fin 3 → W.M.F} (hy : ∀ v, bou_100 Z (y v))
    {g : residue_coordinate_space} (g₀ : prime_power_lift_condition_reindex g X₀ = X₀) (scaled_degree_difference_correction : prime_power_lift_condition_reindex g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • witt_lift_matrix_condition W X₀ ⊞₂ y v) = l • witt_lift_matrix_condition W X₀ ⊞₂ y v) :
    g • filtration_level_condition_bounded_filtration_map C (weighted_triple_value θ y) ⊞₂ ϱ • witt_lift_matrix_condition W X₀ = filtration_level_condition_bounded_filtration_map C (weighted_triple_value θ y) ⊞₂ ϱ • witt_lift_matrix_condition W X₀ := by
  have arithmetic_parameter_bound_3 : ∀ c : ℝ≥0, bou_100 X₀ (c • witt_lift_matrix_condition W X₀) := bounded_and_zero_smul (bounded_parameter_set_of_loc h₀.1)
  have split : (weighted_triple_value θ fun v => l • witt_lift_matrix_condition W X₀ ⊞₂ y v) = ϱ • witt_lift_matrix_condition W X₀ ⊞₂ weighted_triple_value θ y := by
    rw [weighted_triple_value, independent_parameter_bound_1 (int_cast_injective_of_seven_le hp) h₀ hi hy, Nat.cast_ofNat, ← h_loc_1054, scaled_projection_difference h₀ hi (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hy 6) le_self_add,
      add_tsub_cancel_left]
  have keep := weighted_triple_invariant hp (h₀.1.exi_114 hi.2.1) (y := fun v => l • witt_lift_matrix_condition W X₀ ⊞₂ y v)
    (fun v => exists_uniform_witt_bound_1 ((arithmetic_parameter_bound_3 l).mono (observable_relation_prime_power_zero_one _ _)) ((hy v).mono (coordinate_pair_relation _ _))) θ g
  simp only [gy, split] at keep
  have part : prime_power_lift_condition_reindex g (exi_114 X₀ C) = exi_114 X₀ fun ω => C ω + X₀ ω := 
    funext fun ω => Prod.ext (congrFun g₀ ω) (congrFun scaled_degree_difference_correction ω)
  have := dist_smul_filtration_le (g := g) (Z := exi_114 X₀ C) (part ▸ by analytic_polynomial_condition_holds_2) (part ▸ fun ω ω' e => ?_)
    (ϱ • witt_lift_matrix_condition W X₀ ⊞₂ weighted_triple_value θ y)
  · rw [keep, dist_self, dist_le_zero, filtration_map_independent_sum hi hC ((mem_polar_cone_of_local h₀.1).smul ϱ) (arithmetic_parameter_bound_3 ϱ) (bounded_parameter_combination hp hi.2.1 hy θ),
      smul_box_add, arithmetic_parameter_bound_3 ϱ g g₀] at this
    rw [binary_sum_comm, this, binary_sum_comm]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

variable {s : Sc} {T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy} {κ ℓ : ℝ} (ok : AffineRelationSystem (p ^ n) s.lam s.weight_pairing_of_twisted_conjugacy (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : CommonModulusApproximation_1 s (p ^ n) q q')
include ok hj
omit hp in
theorem scaled_distance_le {E E' : characteristic_locus → ZMod (p ^ n)} {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V) (h' : prime_power_residue_family_condition s E' V) :
    dist (s.height_one_prime_weight • T.G j E) (s.height_one_prime_weight • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.height_one_prime_weight, ok.coe_lambda_to_nnreal] using ok.exists_uniform_approximation_exponent.uniformized_family_estimate (frame_smul_equiv (T.equivariant_filtration_of_le j hj.le).eqv s.height_one_prime_weight)
    ((T.g_mono_of_inseparable_residue_comparison j hj.le).smul s.height_one_prime_weight) h.1 h'.1 (residue_disagreement_le_div h h')

include hp sz
section AdmissibleSequenceBounds
variable {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) (hi : Indep B.X (exi_114 E B.Y)) {distinguished_filtration : W.M.F}
  (uniform_points_of_torsion_orbit_sum : distinguished_filtration = weighted_triple_value (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) fun v => s.height_one_prime_weight • witt_lift_matrix_condition W (complex_vector_action B (polynomial_bound_by_sixth_power v)) ⊞₂ s.height_one_prime_weight • T.G j E)
include hE hi uniform_points_of_torsion_orbit_sum
theorem prime_measure_error_bound (h_loc_17103 : thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π) :
    finite_group_approximation_condition (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (complex_vector_action B 6)
      (fun x => (x.val : ZMod (p ^ n))) (filtration_level_condition_bounded_filtration_map (complex_vector_action B 6) distinguished_filtration) := by
  have h_loc_20766 := observable_relation_complex_action B (observable_relation_prime_power_zero_one B.X (exi_114 E B.Y)) (observable_relation_trans (coordinate_pair_relation _ _) (coordinate_pair_relation _ _))
  have h_loc_12528 : observable_relation E (exi_114 B.X (exi_114 E B.Y)) := by analytic_polynomial_condition_holds_2
  have h_loc_14942 : observable_relation (derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound B.X)) (exi_114 B.X (exi_114 E B.Y)) := by analytic_polynomial_condition_holds_2
  have small : ∀ v : ℕ, v ≤ 6 →
      thi_100 (fun ω => homogeneous_gluing_base_change (derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.X)) E v ω ≠ ((complex_vector_action B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v wed_100 => by
    have := sz.gluing_exception_measure_bound B (measure_eq_zero_of_forall_not_1 (A := fun ω => derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound B.X) ω ≠ _) fun _ h => h rfl).le h_loc_17103 wed_100
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.exception_bound_nonneg]
  have h_loc_19007 := small 6 le_rfl
  rw [Nat.cast_ofNat] at h_loc_19007
  refine observable_triple_relation ok hp hj (.inl rfl) (hi.1.exi_114 hi.2.1) hE h_loc_12528 h_loc_14942 (c := fun v => s.height_one_prime_weight • witt_lift_matrix_condition W (complex_vector_action B (polynomial_bound_by_sixth_power v)))
    (fun v => bounded_and_zero_smul ((bounded_parameter_set_of_loc (hi.1.prime_power_lift_condition_reindex _)).mono (h_loc_20766 _)) _) (fun v L hL iL => ?_) uniform_points_of_torsion_orbit_sum hπ (h_loc_20766 6) h_loc_19007
  have hf := frame_smul_equiv (T.filtration_assignment_equivariant j hj).eqv s.height_one_prime_weight
  have le := (T.valuation_eval_le_one j hj).smul s.height_one_prime_weight
  have inu_100 := independent_shift_identity hf le hL (indep_of_observable_relation iL (h_loc_20766 (polynomial_bound_by_sixth_power v))) fun x => (x.val : ZMod (p ^ n))
  have submodule_dimension_bound_of_span := ok.exists_uniform_approximation_exponent.uniformized_family_estimate hf le (shift hL iL (observable_relation_glue h_loc_14942 h_loc_12528 (polynomial_bound_by_sixth_power v))).1
    (shift (f := fun ω => ((complex_vector_action B (polynomial_bound_by_sixth_power v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [h_loc_20766 _ _ _ e]).1
    ((event_functional_mono fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (polynomial_bound_le_six v)))
  rw [show (s.height_one_prime_weight : ℝ) = s.lam from ok.coe_lambda_to_nnreal] at submodule_dimension_bound_of_span
  exact le_trans (inu_100 ▸ dist_add_right_le _ _ _) submodule_dimension_bound_of_span

theorem weighted_pairing_bound : observable_family_close 0 (transport_along_observable (complex_vector_action B 6) (filtration_level_condition_bounded_filtration_map (complex_vector_action B 6) distinguished_filtration)) fun X => nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • witt_lift_matrix_condition W X := by
  have h_loc_20766 := observable_relation_complex_action B (observable_relation_prime_power_zero_one B.X (exi_114 E B.Y)) (observable_relation_trans (coordinate_pair_relation _ _) (coordinate_pair_relation _ _))
  have h_loc_6993 : ∀ v, siegel_uniformization_1 (complex_vector_action B v) := fun v => (uniform_pair_iff.1 (sz.uniformization_of_vector_action B v)).1
  have arithmetic_parameter_bound_3 : ∀ v, bou_100 (exi_114 B.X (exi_114 E B.Y)) (s.height_one_prime_weight • witt_lift_matrix_condition W (complex_vector_action B v)) := fun v =>
    bounded_and_zero_smul ((bounded_parameter_set_of_loc (h_loc_6993 v).1).mono (h_loc_20766 v)) _
  have evaluate_relation_family : bou_100 (exi_114 B.X (exi_114 E B.Y)) (s.height_one_prime_weight • T.G j E) :=
    bounded_and_zero_smul (((T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line hE).mono (by analytic_polynomial_condition_holds_2)) _
  obtain ⟨X₀, h₀, i₀⟩ := exists_independent_subset_rank_bound (ZMod q) (hi.1.exi_114 hi.2.1)
  obtain ⟨g, coordinate_variable, image_mem_span⟩ := exists_group_morphism_mul (f := X₀) (uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable sz.two sz.neg_eq_of_pairing_le_neg_two)).1 (i₀.indep_pair_reassoc hi).2
    (observable_relation_prime_power_zero_one _ _)
  have g₀ : prime_power_lift_condition_reindex g X₀ = X₀ := reindex_eq_of_observable image_mem_span (observable_relation_prime_power_zero_one _ _)
  have pow_mul_pow_mem : prime_power_lift_condition_reindex g E = E := reindex_eq_of_observable image_mem_span (by analytic_polynomial_condition_holds_2)
  have exists_uniform_exponent_for_matrix_coefficients := reindex_vector_action_add B coordinate_variable (reindex_eq_of_observable image_mem_span (by analytic_polynomial_condition_holds_2))
  have h_loc_10475 : ∀ v, siegel_uniformization_1 (exi_114 (complex_vector_action B v) X₀) := fun v => uniformization_of_pair_transform (h_loc_6993 v) h₀ (indep_of_observable_relation i₀ (h_loc_20766 v)).symm
  have keep := bounded_parameter_relation hp ok.scale_add_eq_three_mul h₀ i₀ (h_loc_20766 6) (fun v => exists_uniform_witt_bound_1 (arithmetic_parameter_bound_3 (polynomial_bound_by_sixth_power v)) evaluate_relation_family) g₀ (exists_uniform_exponent_for_matrix_coefficients 6) fun v => by
    rw [(indep_dist_and_assoc i₀ ((mem_polar_cone_of_local h₀.1).smul _) (bounded_and_zero_smul (bounded_parameter_set_of_loc h₀.1) _) (arithmetic_parameter_bound_3 _) evaluate_relation_family).2, smul_box_add, Sc.height_one_prime_weight, ← smul_metric_cone_box,
      smul_comm g, smul_comm g, smul_box_add, smul_local_observable g h₀.1, smul_local_observable g (h_loc_6993 _).1, (T.equivariant_filtration_of_le j hj.le).eqv g _ hE, g₀, pow_mul_pow_mem, exists_uniform_exponent_for_matrix_coefficients,
      binary_sum_comm (witt_lift_matrix_condition W X₀), valuation_matrix_le_self _ _ (h_loc_10475 _), binary_sum_comm (witt_lift_matrix_condition W X₀)]
  obtain ⟨eqv, base⟩ := equivariant_extension_spec (h_loc_6993 6) (bounded_filtration_map_mem (complex_vector_action B 6) distinguished_filtration)
  refine equivariant_bound_of_indep eqv (frame_smul_equiv valuation_assignment_equivariant _) (h_loc_10475 6) ?_
  rw [← exists_uniform_exponent_for_matrix_coefficients, residue_reindex_eq_smul (bounded_filtration_map_mem _ distinguished_filtration), base, uniform_points_of_torsion_orbit_sum, keep, dist_self]

theorem transport_observable_bound (h_loc_17103 : thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : isi_100 (exi_148 distinguished_filtration) ≤ π) :
    HomogeneousMonomialCircuit T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (transport_along_observable (complex_vector_action B 6) (filtration_level_condition_bounded_filtration_map (complex_vector_action B 6) distinguished_filtration)) := by
  have h_loc_6993 := (uniform_pair_iff.1 (sz.uniformization_of_vector_action B 6)).1
  refine ⟨(equivariant_extension_spec h_loc_6993 (bounded_filtration_map_mem _ distinguished_filtration)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (weighted_pairing_bound ok hp hj B sz hE hi uniform_points_of_torsion_orbit_sum X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := exists_disjoint_reindexing h_loc_6993 hX'
    rw [residue_reindex_eq_smul (bounded_filtration_map_mem _ distinguished_filtration)]
    exact (residue_approximation_smul (T.transfer_eq j hj).eqv (prime_measure_error_bound ok hp hj B sz hE hi uniform_points_of_torsion_orbit_sum h_loc_17103 hπ) g L hL iL).trans_eq (by ring)
  · have := ok.node_value_nonneg
    have := ok.kappa_nonneg
    positivity
end AdmissibleSequenceBounds

theorem valuation_coefficient_estimate : ∃ z : W.M.F, bou_100 (exi_114 B.X B.Y) z ∧
    (∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist z (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, isi_100 (exi_148 (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z)) ≤ π →
      HomogeneousMonomialCircuit T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (transport_along_observable B.box_residue (filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z))) := by
  have uXY := B.eventually_norm_sub_fderiv_le_second_variable sz.two sz.neg_eq_of_pairing_le_neg_two
  obtain ⟨h_loc_6993, h_loc_7414, h_arg_3530⟩ := uniform_pair_iff.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.exists_invariant_lift_mod_submodule B.Y h_loc_7414
  obtain ⟨E, hE, hi, pE⟩ := exists_independent_uniform_coupling (V := derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.Y)) h_arg_3530.symm (by analytic_polynomial_condition_holds_2) h₀
  have hat : prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.exception_bound_nonneg])⟩
  set z := filtration_level_condition_bounded_filtration_map (exi_114 B.X B.Y) (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E)
  have finite_of_separating_valuations : bou_100 (exi_114 B.X B.Y) z := bounded_filtration_map_mem _ _
  have mab_100 : ∀ E', prime_power_residue_family_condition s E' (exists_uniform_adjoint_residual_bound B.Y) → dist z (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' hle_121 => by
      have h₁ := dist_filtration_map_le (exi_114 B.X B.Y) (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [smul_box_add, bounded_and_zero_smul (bounded_parameter_set_of_loc h_loc_6993.1) _ g (reindex_eq_of_observable hg (observable_relation_prime_power_zero_one _ _)), smul_comm g,
          (T.equivariant_filtration_of_le j hj.le).eqv g _ hE]
        exact (uniform_pair_bounded_comparison _ _ _).trans (scaled_distance_le ok hj (prime_power_condition_reindex hat uXY.1 (by analytic_polynomial_condition_holds_2) hg) hat)
      have h₂ := (uniform_pair_bounded_comparison (s.height_one_prime_weight • witt_lift_matrix_condition W B.X) _ _).trans (scaled_distance_le (T := T) ok hj hat hle_121)
      linarith [dist_triangle_left z (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E') (s.height_one_prime_weight • witt_lift_matrix_condition W B.X ⊞₂ s.height_one_prime_weight • T.G j E)]
  refine ⟨z, finite_of_separating_valuations, mab_100, fun π hπ => ?_⟩
  set distinguished_filtration := weighted_triple_value (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) fun v => s.height_one_prime_weight • witt_lift_matrix_condition W (complex_vector_action B (polynomial_bound_by_sixth_power v)) ⊞₂ s.height_one_prime_weight • T.G j E with uniform_points_of_torsion_orbit_sum
  have h_loc_7815 := (uniform_pair_iff.1 (sz.uniformization_of_vector_action B 6)).1
  have close : dist distinguished_filtration (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (dist_weighted_triple_le_sum hp (uXY.1.exi_114 hE.1) uXY.1 (fun v => exists_uniform_witt_bound_1 (bounded_and_zero_smul ((bounded_parameter_set_of_loc (h_loc_6993.1.prime_power_lift_condition_reindex _)).mono
      (observable_relation_trans (observable_relation_complex_action B (observable_relation_prime_power_zero_one _ _) (coordinate_pair_relation _ _) _) (observable_relation_prime_power_zero_one _ _))) _)
      (bounded_and_zero_smul (((T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line hE).mono (coordinate_pair_relation _ _)) _)) (fun v => parameter_set_smul B finite_of_separating_valuations _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := mab_100 _ (sz.residue_condition_reindex B hat (polynomial_bound_by_sixth_power v))
    rwa [← _root_.dist_smul (B.g (polynomial_bound_by_sixth_power v)), smul_box_add, smul_comm (B.g _), smul_comm (B.g _), smul_local_observable _ h_loc_6993.1,
      (T.equivariant_filtration_of_le j hj.le).eqv _ _ (hE.prime_power_lift_condition_reindex _), reindex_inv_cancel_1, dist_comm] at this
  have main := transport_observable_bound ok hp hj B sz hE hi.symm uniform_points_of_torsion_orbit_sum (pE.trans p₀) ((projector_value_le_add_dist _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := equivariant_extension_spec h_loc_7815 (bounded_filtration_map_mem (complex_vector_action B 6) (differential_coefficient_eval (nonnegative_scale_1 s.weight_pairing_of_twisted_conjugacy s.lam) B z))
  refine (main.mab_100 eqv h_loc_7815 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (equivariant_extension_spec h_loc_7815 (bounded_filtration_map_mem _ distinguished_filtration)).2]
  exact (dist_filtration_map_le_1 _ _ _).trans close

end ModularMeasures
end Ari_102.PrimeLocalAnalysis
