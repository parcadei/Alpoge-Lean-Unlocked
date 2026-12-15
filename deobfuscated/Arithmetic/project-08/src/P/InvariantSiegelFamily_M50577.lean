module
public import P.SqrtLePrimeMeasureBound_M37473
import P.EventuallyFiltrationDistLe_M15416
import P.ParameterCornerBound_M07574
import P.ObservableRelationPrimePowerZeroOne_M72875
import P.MapPreservesBilinearForm_M69934
import P.BoundedFiltration_M26432
public import P.EvalAppendRenameRight_M50171
public import P.ExistsRationalApproximationStep_M28058
public import P.ThetaBoundOfRationalCoordinates_M40593
public import P.InvariantSiegelFamily_M88393

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.w_arith.Pri_100.Inv_100 (A : DenseRationalPlaceSystem) (n C₀ : ℕ) (s : Sc) := ∀ p : TupleClosureAxioms C₀ s.J, EquivariantResidueModel (p := p.1) (A.res p.1) n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)
def _root_.w_arith.Pri_100.CompatibleReductionLift {s : Sc} (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : TupleClosureAxioms C₀ s.J, (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : characteristic_locus → ℤ) : Prop :=
  hol_101 ς fun p => ∀ E, prime_power_residue_family_condition s E V → dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {lam η : ℝ} (S : EquivariantResidueModel OrbitChartFamily n lam η)
end Inc
namespace CompatibleReductionLift
variable {s : Sc} {𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : TupleClosureAxioms C₀ s.J, (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : characteristic_locus → ℤ}
theorem _root_.w_arith.Pri_100.CompatibleReductionLift.mono (h : w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e y x V) {h_arg_6303 e' : ℝ} (h_arg_11528 : ς ≤ h_arg_6303) (he : e ≤ e') : w_arith.Pri_100.CompatibleReductionLift 𝒮 h_arg_6303 e' y x V :=
  hol_101.mono h h_arg_11528 fun _ H E hE => (H E hE).trans he
theorem _root_.w_arith.Pri_100.CompatibleReductionLift.g (h : w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : residue_coordinate_space) :
    w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e (g • y) x (prime_power_lift_condition_reindex g V) := hol_101.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : characteristic_locus → Γ), prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z ∧ prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.prime_power_lift_condition_reindex (hV.prime_power_lift_condition_reindex g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, EquivariantResidueModel.relation_map_smul, map_to_residue_field_smul, _root_.dist_smul]
  exact H _ hat
end CompatibleReductionLift
private theorem _root_.w_arith.Pri_100.eventually_log_card_zmod_le (n C₀ : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [w_arith.Pri_100.log_index_upper_bound,
    w_arith.Pri_100.aeval_bind_of_aeval_eq (n * (C₀ + 1)) 1 (w_arith.Pri_100.linear_bound_le_threshold n C₀) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eventually_le_scale 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s h_le_8402 hl ⟨ht, _, blo_104⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (w_arith.Pri_100.hom_200 s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left h_le_8402 (by positivity))
    _ = n * (C₀ + 1) * (w_arith.Pri_100.hom_200 s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans blo_104
set_option linter.unusedVariables false in
theorem _root_.w_arith.Pri_100.exists_uniform_siegel_bound_1 (h₀ : 10 ≤ C₀) (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_loc_7519 : 4 * c + 5 ≤ w_arith.Pri_100.Ari_100.be) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : characteristic_locus → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (witt_lift_matrix_condition (𝒮 p).W)) → EncodingSizeBounds s n C₀ V' →
    thi_100 (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e y x V → w_arith.Pri_100.CompatibleReductionLift 𝒮 ς (e + s.inu_100 c) y x V' := by
  filter_upwards [w_arith.Pri_100.eventually_bin_entropy_bound (c + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_log_card_zmod_le n C₀,
    w_arith.Pri_100.eventually_le_scale 4 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_le_scale_parameter 4 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pos_and_antitone]
    with s exists_uniform_approximation_exponent card blo_104 hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx lie_representation_subquotient h_loc_6616 h
  clear h_loc_7519
  refine hol_101.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, eventually_norm_sub_fderiv_le_second_variable, mab_100⟩ := lie_representation_subquotient.2 p
  have eventually_eq_of_equal_invariants : 0 ≤ s.J⁻¹ := by positivity
  have coordinate_ratio_bound : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : prime_power_residue_family_condition s E₀ V := by
    refine ⟨eventually_norm_sub_fderiv_le_second_variable, (ModularMeasure_3.measure_le_add_of_cover mab_100 h_loc_6616 fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, derivation_residue_set, derivation_residue_set, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left coordinate_ratio_bound (pow_nonneg eventually_eq_of_equal_invariants 4)]
  have exists_uniform_weight_relation : thi_100 (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (ModularMeasure_3.measure_le_add_of_cover mab_100 hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left coordinate_ratio_bound (pow_nonneg eventually_eq_of_equal_invariants 4), mul_le_mul_of_nonneg_left coordinate_ratio_bound (pow_nonneg eventually_eq_of_equal_invariants 3),
        pow_nonneg eventually_eq_of_equal_invariants 3]
  have mat_110 : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ eventually_eq_of_equal_invariants coordinate_ratio_bound 3).trans (by norm_num)
  have le : observable_family_close 0 (x p) fun E => (1 : ℝ≥0) • witt_lift_matrix_condition (𝒮 p).W E := by simpa only [one_smul] using valuation_le_iff_inv_mul_mem_comap.1 (hx p).2
  have move := siegel_uniformization_comparison_2 (hx p).1 le eventually_norm_sub_fderiv_le_second_variable hE.1 exists_uniform_weight_relation mat_110
  have submodule_dimension_bound_of_span := (exists_uniform_approximation_exponent _ _ (pow_nonneg eventually_eq_of_equal_invariants 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [EquivariantResidueModel.dist_embedding_eq]
  refine move.trans (le_trans ?_ submodule_dimension_bound_of_span)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w_arith.Pri_100.exists_integrable_prime_family (c : ℕ)
    (h_loc_7519 : 4 * c + 5 ≤ w_arith.Pri_100.Ari_100.be) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : characteristic_locus → ℤ),
    (∀ p E, siegel_uniformization_1 E → filtration_integrability_condition (x p E) ∧ isi_100 (x p E) ≤ 1 ∧ (x p E).mul_volume_ball_le_lintegral_of_circle_average = 0) → EncodingSizeBounds s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((w_arith.Pri_100.hom_200 s) + 1) B ∧ w_arith.Pri_100.CompatibleReductionLift 𝒮 ς (e + s.inu_100 c) y' x V := by
  filter_upwards [w_arith.Pri_100.eventually_dist_bound_of_integrable (c + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.exists_prime_power_residue_map,
    w_arith.Pri_100.eventually_prime_weight_pos h₀,
    w_arith.Pri_100.eval_threshold_atom 100 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eventually_scaled_shift_le 2 0 0 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pos_and_antitone]
    with s clip hat hn ht ⟨_, tendsto_coeff_sum_smul, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx lie_representation_subquotient h_arg_11528 he hy h
  clear h_loc_7519
  set a := (w_arith.Pri_100.hom_200 s).toNNReal
  have ha : (a : ℝ) = (w_arith.Pri_100.hom_200 s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(w_arith.Pri_100.hom_200 s) ≤ (w_arith.Pri_100.hom_200 s) := by
    have : 10 ≤ √(w_arith.Pri_100.hom_200 s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (w_arith.Pri_100.hom_200 s) by linarith)]
  have mab_100 : ∀ p E, siegel_uniformization_1 E → dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (x p E)) ≤ e →
      dist (A.map_105 p.1 (y.prime_weight_bound_of_uniform_estimate a)).exists_maximal_ideal_of_valuation ((𝒮 p).exi_102 (x p E)) ≤ e + s.inu_100 (c + 1) ∧
        |(y.prime_weight_bound_of_uniform_estimate a).mul_volume_ball_le_lintegral_of_circle_average| ≤ e + s.inu_100 (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (tendsto_coeff_sum_smul.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (Mri_100.lipschitz_scaled_projection a).dist_le_mul (A.map_105 p.1 y) ((𝒮 p).exi_102 (x p E))
    rw [← EquivariantResidueModel.dist_embedding_eq, EquivariantResidueModel.relation_prime_weight_bound, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← DenseRationalPlaceSystem.map_prime_weight_bound] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := dist_normalize_le_of_zero (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.map_105 p.1 (y.prime_weight_bound_of_uniform_estimate a))
      (((𝒮 p).projection_preserves_invariants _).1.trans mean)
    rw [DenseRationalPlaceSystem.residue_map_preserves_invariants] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := hol_101.weighted_finset_estimate h h_arg_11528 hn
  obtain ⟨E, hE⟩ := hat lie_representation_subquotient p
  have mean := (mab_100 p E hE.1 (hp E hE)).2
  have mat_110 : s.inu_100 (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.inu_100, Sc.inu_100, pow_zero] at small
    rw [Sc.inu_100, Sc.inu_100] at this
    rw [Sc.inu_100]
    linarith
  refine ⟨_, (hy.prime_weight_bound_of_uniform_estimate hA a).mono (by linarith) le_rfl, hol_101.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.map_residue_centered]
  exact (mab_100 p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.w_arith.Pri_100.exists_eventual_scale_bound (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 30 * c + 49 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) {Γ : Type} (Z : characteristic_locus → Γ) (v : A.M.F)
    (R B : ℝ) (exists_witness_of_auxiliary_minor : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (filtration_level_condition_bounded_filtration_map Z v) ≤ s.inu_100 c ∧ hol_101 (s.inu_100 c) fun p =>
      dist (A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map Z (exists_witness_of_auxiliary_minor p))) ≤ dist (A.map_105 p.1 v) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p)) + s.inu_100 c) := by
  obtain ⟨C', h_arg_5657, hC'⟩ := w_arith.Pri_100.exists_rational_approximation_step hA h₀ (c + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    w_arith.Pri_100.eventually_scaled_shift_le 3 0 c (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pos_and_antitone]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B exists_witness_of_auxiliary_minor int_109 wed_100 hR hB
  clear h_loc_7519 h_arg_5657
  rw [pow_zero, mul_one, add_zero] at small
  have h_lt_532 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.eventually_filtration_dist_le_1 int_109 v h_lt_532).and
    (eventually_all.2 fun p => Lift.eventually_filtration_dist_le_1 int_109 (exists_witness_of_auxiliary_minor p) h_lt_532)).exists
  have := Lift.finite_coordinate_stabilizer_finite Z I
  obtain ⟨w, hw, mab_100, h_arg_9088⟩ := mean (Lift.finite_coordinate_stabilizer Z I) v R B wed_100 (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add mab_100 hI).trans (by linarith)),
    h_arg_9088.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.subgroup_average_nonexpansive (Lift.finite_coordinate_stabilizer Z I) (A.map_105 p.1 v) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p))
  have h₃ := hIP p
  rw [← EquivariantResidueModel.dist_embedding_eq, EquivariantResidueModel.fixed_point_relation] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.w_arith.Pri_100.eventually_distance_bound_of_rationality (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 30 * c + 79 ≤ w_arith.Pri_100.Ari_100.be) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (v : A.M.F) (R B : ℝ) (exists_witness_of_auxiliary_minor : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → hol_101 (s.inu_100 c) fun p =>
      isi_100 (exi_148 (exists_witness_of_auxiliary_minor p)) ≤ dist (A.map_105 p.1 v) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p)) + s.inu_100 c := by
  obtain ⟨C', h_arg_5657, hC'⟩ := w_arith.Pri_100.exists_eventual_scale_bound (n := n) hA h₀ (c + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  filter_upwards [hC',
    w_arith.Pri_100.eventually_scaled_shift_le 2 0 c (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pos_and_antitone]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B exists_witness_of_auxiliary_minor wed_100 hR hB
  clear h_loc_7519 h_arg_5657
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, mab_100, h_arg_9088⟩ := proj 𝒮 (fun _ => ()) v R B exists_witness_of_auxiliary_minor ⟨∅, fun _ _ _ => rfl⟩ wed_100
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [bounded_filtration_map_const, (mem_polar_cone_iff_pairing_eq_zero v).1 (mem_polar_cone_of_action_eq_zero wed_100.mean)] at mab_100
  refine h_arg_9088.mono (anti c.le_succ) fun p h => ?_
  rw [bounded_filtration_map_const] at h
  have := dist_triangle_left ((𝒮 p).exi_102 (exi_148 (exists_witness_of_auxiliary_minor p))) 0 (A.map_105 p.1 w)
  rw [← isi_100, ← isi_100, ((𝒮 p).projection_preserves_invariants _).2, (residue_map_preserves_invariants p.1 w).2, isi_100.eq_1 w] at this
  linarith
theorem _root_.w_arith.Pri_100.siegel_family_level_comparison (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 36 * c + 183 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (nonpos_of_binary_coordinates : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (w_arith.Pri_100.hom_200 s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, bou_100 (exi_114 B.X B.Y) (nonpos_of_binary_coordinates p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (w_arith.Pri_100.hom_200 s) ^ 2) (3 * D + s.lam ^ C') ∧ dist w (filtration_level_condition_bounded_filtration_map B.X w) ≤ s.inu_100 c ∧
      isi_100 w ≤ 3 * isi_100 z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ hol_101 (s.inu_100 c) fun p =>
        let e := 3 * dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) + 20
        let u := differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B (nonpos_of_binary_coordinates p)
        dist (B.g 6 • A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map B.box_residue u)) ≤ e ∧ isi_100 (exi_148 u) ≤ e ∧ isi_100 (exi_148 (filtration_level_condition_bounded_filtration_map B.box_residue u)) ≤ e) := by
  obtain ⟨C₁, h_arg_5657, pre⟩ := w_arith.Pri_100.theta_bound_of_rational_coordinates hA h₀ (c + 3) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, h_arg_1518, proj⟩ := w_arith.Pri_100.exists_eventual_scale_bound (n := n) hA h₀ (c + 3) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    w_arith.Pri_100.eventually_distance_bound_of_rationality (n := n) hA h₀ (c + 3) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.prime_parameter_ge_seven h₀,
    w_arith.Pri_100.eventually_le_scale_parameter 18 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.aeval_bind_of_aeval_eq 1 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eval_threshold_atom 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 3 m (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_le_scale 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_scaled_shift_le 5 0 c (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_pos_and_antitone]
    with s pre proj eventually_distance_bound_of_rationality place_mul_norm_pow_le_one hl tendsto_coeff_sum_smul ht hm blo_104 small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D nonpos_of_binary_coordinates hq hq' exists_uniform_residue_bound hz hR hD fix
  clear h_loc_7519 h_arg_5657 h_arg_1518
  have h1 : 1 ≤ s.lam := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_le_5033 : s.inu_100 (c + 3) ≤ 1 := by simpa [Sc.inu_100] using anti (Nat.zero_le (c + 3))
  have h_le_4 : 5 * s.inu_100 (c + 3) ≤ s.inu_100 c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨exists_uniform_valuation_bound_of_is_algebraic (by omega), exists_uniform_valuation_bound_of_is_algebraic (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (w_arith.Pri_100.hom_200 s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), exists_uniform_valuation_bound_of_is_algebraic (show c + 1 ≤ c + 2 by omega), exists_uniform_valuation_bound_of_is_algebraic (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendsto_coeff_sum_smul (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.projection_entropy_eq_log_add B hq hq'] at exists_uniform_residue_bound ⊢
  obtain ⟨v, h_arg_10662, h_arg_4464, h_arg_7459⟩ := pre (fun i => B.g (polynomial_bound_by_sixth_power i) • z) R D B.I (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) (fun _ => hz.g hA _)
    (hR.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega))) hD exists_uniform_residue_bound (w_arith.Pri_100.scale_le_twice (by linarith))
  obtain ⟨u, h_arg_4897, h_loc_20153, h_arg_13869⟩ := proj 𝒮 (fin_110 B.I) v _ _ (fun p => int_109 p.1 (fun i => (polynomial_bound_by_sixth_power i : ℤ))
    (fun i => B.g (polynomial_bound_by_sixth_power i) • nonpos_of_binary_coordinates p) 6 ⊞₂ nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • finite_coordinate_element (𝒮 p).W B.I) (finite_projection_uniformization _).1 h_arg_10662 (by linarith)
    (by linarith)
  have h_loc_8200 : Loc B.box_residue := Loc.prime_power_lift_condition_reindex ⟨_, depends_on_single_prime_index q B.prime_level⟩ _
  obtain ⟨w, h_arg_13371, h_arg_8608, h_arg_12008⟩ := proj 𝒮 B.box_residue u _ _ (fun p => differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B (nonpos_of_binary_coordinates p)) h_loc_8200 h_arg_4897
    (by linarith) (by linarith)
  have h_loc_19337 := eventually_distance_bound_of_rationality 𝒮 u _ _ (fun p => differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B (nonpos_of_binary_coordinates p)) h_arg_4897 (by linarith) (by linarith)
  have h_loc_610 := eventually_distance_bound_of_rationality 𝒮 w _ _ (fun p => filtration_level_condition_bounded_filtration_map B.box_residue (differential_coefficient_eval (nonnegative_scale_1 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam) B (nonpos_of_binary_coordinates p))) h_arg_13371 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (h_arg_13371.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((h_arg_7459.eve_100 h_arg_13869).eve_100 h_arg_12008).eve_100 h_loc_19337).eve_100 h_loc_610).mono (by linarith) ?_⟩
  ·
    have cc := (box_cone_and_is_closed_of_bounded_parameters (X := A.M.F) B.box_residue).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters B.box_residue).2
    rw [← _root_.dist_smul (B.g 6), smul_bounded_filtration_map, smul_inv_smul]
    exact ((Had_100.dist_proj_le cc w (Had_100.proj_mem cc u)).trans h_arg_8608).trans (by linarith [pos (c + 3)])
  · have adjoin_image_eq_top_of_base_change : ∀ (g : residue_coordinate_space) (y : A.M.F), isi_100 (g • y) = isi_100 y := fun g y => by
      rw [isi_100, isi_100, ← _root_.dist_smul g y, pri_109]
    have h₁ := Lift.parameter_corner_bound B.box_residue u
    have h₂ := Lift.parameter_corner_bound (fin_110 B.I) v
    simp only [adjoin_image_eq_top_of_base_change, Fin.sum_univ_three] at h_arg_4464 ⊢
    unfold isi_100 at h₁ h₂ h_arg_4464 ⊢
    linarith [dist_triangle w (filtration_level_condition_bounded_filtration_map B.box_residue u) 0, dist_triangle u (filtration_level_condition_bounded_filtration_map (fin_110 B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).exi_102 (B.g (polynomial_bound_by_sixth_power i) • nonpos_of_binary_coordinates p)
    rw [← Lift.sixth_power_filtration_bound B hq hq' (place_mul_norm_pow_le_one p) _ (fix p), EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_finite_coordinate_element,
      EquivariantResidueModel.map_interpolate_filtration_at_int _ (int_cast_injective_of_seven_le (place_mul_norm_pow_le_one p))] at h₂
    have scaled_pair_sum : ∀ g : residue_coordinate_space, dist (A.map_105 p.1 (g • z)) ((𝒮 p).exi_102 (g • nonpos_of_binary_coordinates p)) = dist (A.map_105 p.1 z) ((𝒮 p).exi_102 (nonpos_of_binary_coordinates p)) :=
      fun g => by rw [map_to_residue_field_smul, EquivariantResidueModel.relation_map_smul, _root_.dist_smul]
    simp only [scaled_pair_sum, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [map_to_residue_field_smul, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end Ari_102.PrimeLocalAnalysis
