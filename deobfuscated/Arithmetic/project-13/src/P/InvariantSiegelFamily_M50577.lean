import P.SqrtLePrimeMeasureBound_M37473
import P.EventuallyFiltrationDistLe_M15416
import P.ParameterCornerBound_M07574
import P.ObservableRelationPrimePowerZeroOne_M72875
import P.MapPreservesBilinearForm_M69934
import P.BoundedFiltration_M26432
import P.EvalAppendRenameRight_M50171
import P.ExistsRationalApproximationStep_M28058
import P.ThetaBoundOfRationalCoordinates_M40593
import P.InvariantSiegelFamily_M88393

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.w_arith.Pri_100.Inv_100 (A : DenseRationalPlaceSystem) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : TupleClosureAxioms C₀ s.J, EquivariantResidueModel (p := p.1) (A.res p.1) n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)
def _root_.w_arith.Pri_100.CompatibleReductionLift {s : Sc} (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : TupleClosureAxioms C₀ s.J, (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : characteristic_locus → ℤ) : Prop :=
  hol_101 ς fun p => ∀ E, prime_power_residue_family_condition s E V → dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (x p E)) ≤ e
namespace CompatibleReductionLift
variable {s : Sc} {𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : TupleClosureAxioms C₀ s.J, (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : characteristic_locus → ℤ}
theorem _root_.w_arith.Pri_100.CompatibleReductionLift.mono (h : w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e y x V) {h_arg_6303 e' : ℝ}
    (h_arg_11528 : ς ≤ h_arg_6303) (he : e ≤ e') : w_arith.Pri_100.CompatibleReductionLift 𝒮 h_arg_6303 e' y x V :=
  hol_101.mono h h_arg_11528 fun _ H E hE => (H E hE).trans he
theorem _root_.w_arith.Pri_100.CompatibleReductionLift.g (h : w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p))
    (hV : Loc V) (g : residue_coordinate_space) :
    w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e (g • y) x (prime_power_lift_condition_reindex g V) := hol_101.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : characteristic_locus → Γ), prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z ∧ prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω =>
        congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.prime_power_lift_condition_reindex (hV.prime_power_lift_condition_reindex g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, EquivariantResidueModel.relation_map_smul, map_to_residue_field_smul, _root_.dist_smul]
  exact H _ hat
end CompatibleReductionLift
private theorem _root_.w_arith.Pri_100.eventually_log_card_zmod_le (n C₀ : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ p :
        TupleClosureAxioms C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [w_arith.Pri_100.log_index_upper_bound,
    w_arith.Pri_100.aeval_bind_of_aeval_eq (n * (C₀ + 1)) 1 (w_arith.Pri_100.linear_bound_le_threshold n C₀)
        (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eventually_le_scale 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s h_le_8402 hl ⟨ht, _, blo_104⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (w_arith.Pri_100.hom_200 s)) := by
        gcongr; exact this.trans (mul_le_mul_of_nonneg_left h_le_8402 (by positivity))
    _ = n * (C₀ + 1) * (w_arith.Pri_100.hom_200 s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans blo_104
set_option linter.unusedVariables false in
theorem _root_.w_arith.Pri_100.exists_uniform_siegel_bound_1 (h₀ : 10 ≤ C₀) (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_loc_7519 : 4 * c + 5 ≤ w_arith.Pri_100.Ari_100.be) :
        ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : characteristic_locus → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (witt_lift_matrix_condition (𝒮 p).W)) → EncodingSizeBounds s n C₀ V' →
    thi_100 (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e y x V →
             w_arith.Pri_100.CompatibleReductionLift 𝒮 ς (e + s.inu_100 c) y x V' := by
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
    · nlinarith [mul_le_mul_of_nonneg_left coordinate_ratio_bound (pow_nonneg eventually_eq_of_equal_invariants 4),
          mul_le_mul_of_nonneg_left coordinate_ratio_bound (pow_nonneg eventually_eq_of_equal_invariants 3),
        pow_nonneg eventually_eq_of_equal_invariants 3]
  have mat_110 : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ eventually_eq_of_equal_invariants coordinate_ratio_bound 3).trans (by norm_num)
  have le : observable_family_close 0 (x p) fun E => (1 : ℝ≥0) • witt_lift_matrix_condition (𝒮 p).W E := by
    simpa only [one_smul] using valuation_le_iff_inv_mul_mem_comap.1 (hx p).2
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
    (h_loc_7519 : 4 * c + 5 ≤ w_arith.Pri_100.Ari_100.be) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data,
        ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : characteristic_locus → ℤ),
    (∀ p E, siegel_uniformization_1 E → filtration_integrability_condition (x p E) ∧ isi_100 (x p E) ≤ 1 ∧ (x p E).mul_volume_ball_le_lintegral_of_circle_average = 0) → EncodingSizeBounds s n C₀ V → ς < 1 →
        e ≤ 1 / 2 →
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
    have h₁ := clip (x p E) a sub (ha.trans_le
        (tendsto_coeff_sum_smul.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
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
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 30 * c + 49 ≤ w_arith.Pri_100.Ari_100.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧
        (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) {Γ : Type} (Z : characteristic_locus → Γ)
            (v : A.M.F)
    (R B : ℝ) (exists_witness_of_auxiliary_minor : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (filtration_level_condition_bounded_filtration_map Z v) ≤ s.inu_100 c ∧ hol_101 (s.inu_100 c) fun p =>
      dist (A.map_105 p.1 w) ((𝒮 p).exi_102 (filtration_level_condition_bounded_filtration_map Z (exists_witness_of_auxiliary_minor p))) ≤
          dist (A.map_105 p.1 v) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p)) + s.inu_100 c) := by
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
  obtain ⟨w, hw, mab_100, h_arg_9088⟩ := mean (Lift.finite_coordinate_stabilizer Z I) v R B wed_100
      (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add mab_100 hI).trans (by linarith)),
    h_arg_9088.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.subgroup_average_nonexpansive (Lift.finite_coordinate_stabilizer Z I) (A.map_105 p.1 v) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p))
  have h₃ := hIP p
  rw [← EquivariantResidueModel.dist_embedding_eq, EquivariantResidueModel.fixed_point_relation] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.w_arith.Pri_100.eventually_distance_bound_of_rationality (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_loc_7519 : 30 * c + 79 ≤ w_arith.Pri_100.Ari_100.be) : ∀ᶠ s :
        Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (v : A.M.F) (R B : ℝ)
            (exists_witness_of_auxiliary_minor : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → hol_101 (s.inu_100 c) fun p =>
      isi_100 (exi_148 (exists_witness_of_auxiliary_minor p)) ≤ dist (A.map_105 p.1 v) ((𝒮 p).exi_102 (exists_witness_of_auxiliary_minor p)) + s.inu_100 c := by
  obtain ⟨C', h_arg_5657, hC'⟩ := w_arith.Pri_100.exists_eventual_scale_bound (n := n) hA h₀ (c + 1)
      (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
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
end Ari_102.PrimeLocalAnalysis
