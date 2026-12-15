module
public import P.WeightedScalarBound_M27192
import P.ValueDirectSumGeLogCard_M14570
import P.FiltrationLevelOfBoundedIntegral_M00348
import P.ResidualValueEqInf_M40697
import P.ResidualValueEqInf_M40697
public import P.EvalAppendRenameRight_M50171
public import P.ExistsUniformScaleInterval_M09196
public import P.InjectiveFinCastOfLeChar_M52607

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone WeightFiltrationSplitting
private theorem injective_fin_cast_of_le_char (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem _root_.w_arith.Pri_100.residue_lift_estimate (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) (L : RankPreservingEvaluation W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) →
    ∃ χ : Mri_100 L.S, filtration_level_condition χ (s.lam ^ 2) ∧ L.filtration_mass χ ≠ ∞ ∧ (L.filtration_mass χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.eval_bind_1 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (homogeneous_gluing_base_change E₁ E₂ i) ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [w_arith.Pri_100.exists_uniform_scale_interval n C₀,
    w_arith.Pri_100.eventually_coefficient_and_scale_bounds,
    w_arith.Pri_100.uniform_small_parameter_bounds,
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.aeval_bind_of_aeval_eq 2 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_le_scale_parameter 3 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, blo_104⟩ hl₂ h_arg_239 p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast h_arg_239.trans k₁
  have valuation_specialization_of_integral_generator : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (sq_le_tuple_index h₀ (by linarith) p))
  have R₂ : (⌈s.lam * (w_arith.Pri_100.hom_200 s)⌉₊ : ℝ) ≤ 2 * (s.lam * (w_arith.Pri_100.hom_200 s)) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * (w_arith.Pri_100.hom_200 s) by positivity), show 1 ≤ s.lam * (w_arith.Pri_100.hom_200 s) by nlinarith]
  have R₃ : (⌈s.lam * (w_arith.Pri_100.hom_200 s)⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, mab_100⟩ := perfect_field_injective_family L p.1 (by omega) (injective_fin_cast_of_le_char _ p.1 valuation_specialization_of_integral_generator) (projective_residue_value T j E₁ E₂) ⌈s.lam * (w_arith.Pri_100.hom_200 s)⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.dist_interpolate_le_2 j hj _ _ c E₁ E₂ k₃ (injective_fin_cast_of_le_char _ p.1 valuation_specialization_of_integral_generator) hE).trans <|
      calc 7 * s.lam * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (mab_100 i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * (w_arith.Pri_100.hom_200 s))) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * (w_arith.Pri_100.hom_200 s) ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem _root_.w_arith.Pri_100.exists_residue_basis_lifts (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_ne_zero_218 : 2 * a + 3 ≤ w_arith.Pri_100.Ari_100.al) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1)
    [W.IsDense] (T : Tow_100 W n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) (L : RankPreservingEvaluation W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) (Y : characteristic_locus → ZMod q') (E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : Mri_100 L.S), HomogeneousMonomialCircuit T j δ yo → siegel_uniformization_1 X → siegel_uniformization_1 E → Indep X (exi_114 Y E) → bou_100 E y →
    dist y (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • T.G j E) ≤ s.inu_100 17 →
    (∀ v ≤ s.scale_cutoff_1 C₀ + 1, thi_100 (fun ω => exists_residue_specialization p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      exists_residue_specialization p.1 n (valuation_of_directional_difference X (fun ω => v * exists_uniform_adjoint_residual_bound Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.scale_cutoff_1 C₀ + 1) => yo (valuation_of_directional_difference X fun ω => ((i : ℕ) + 1 : ℕ) * exists_uniform_adjoint_residual_bound Y ω) ⊞₂ y
    (∀ i, filtration_level_condition (z i) (s.lam ^ 5) ∧ isi_100 (z i) ≤ 2 * (w_arith.Pri_100.hom_200 s) ^ 2 * s.lam) → L.weighted_filtration_condition (field_sample_point _) (s.inu_100 16) z ξ →
    filtration_level_condition ξ (s.lam ^ 5) → HomogeneousMonomialCircuit T j (δ + (w_arith.Pri_100.eval_append_rename_right s) a * s.lam) (transport_along_observable X (filtration_level_condition_bounded_filtration_map X (L.eval_bind_1 0 ξ))) := by
  filter_upwards [w_arith.Pri_100.finite_observable_approximation,
    w_arith.Pri_100.sample_point_zero_set_bounds h₀,
    w_arith.Pri_100.residue_lift_estimate n h₀,
    w_arith.Pri_100.exists_uniform_scale_interval n C₀,
    w_arith.Pri_100.tower_bound_of_dense n C₀,
    w_arith.Pri_100.prime_weight_bound_le,
    w_arith.Pri_100.log_vanishing_bound_le n h₀ (ex n 0 + 1) (by unfold ex; omega),
    w_arith.Pri_100.eventually_coefficient_and_scale_bounds,
    w_arith.Pri_100.uniform_small_parameter_bounds,
    w_arith.Pri_100.prime_measure_scale_bound_1 a (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.lambda_power_bounds,
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.aeval_bind_of_aeval_eq 2 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))] with s splits eventually_transfer_to_alg_closed_fields has_100
    h_arg_8150 mod h_arg_3234 log ⟨_, hi⟩ ⟨_, con_105, _, hτ, _⟩ finite_step_measure ⟨theta_pos_1, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX exists_map_of_commuting_action hy wrap z hz hξ range
  clear h_ne_zero_218
  let f : Fin (s.scale_cutoff_1 C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have h_loc_5030 : bou_100 (exi_114 Y E) y := exists_map_of_commuting_action.mono coordinate_pair_relation
  have finite_of_separating_valuations : ∀ i, bou_100 (exi_114 X (exi_114 Y E)) (z i) := fun i =>
    exists_uniform_witt_bound_1 ((h.eqv.exists_base_coordinates_of_galois_stable_line (exists_independent_directional_difference hX iX (f i)).1).mono (directional_difference_relation (f i))) (h_loc_5030.mono coordinate_pair_relation)
  have hs : finite_lattice_configuration L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (eventually_transfer_to_alg_closed_fields p) (fun i => ⟨finite_of_separating_valuations i, hz i⟩) hξ range
  have hu := weighted_scalar_bound L theta_pos_1.le finite_of_separating_valuations hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * (w_arith.Pri_100.hom_200 s) ≤ s.lam ^ 2 := by nlinarith
  have h_loc_15002 : ((s.lam * (w_arith.Pri_100.hom_200 s)).toNNReal : ℝ) = s.lam * (w_arith.Pri_100.hom_200 s) := Real.coe_toNNReal _ (by nlinarith)
  have h_loc_8185 : (((w_arith.Pri_100.hom_200 s) ^ 2).toNNReal : ℝ) = (w_arith.Pri_100.hom_200 s) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(equivariant_extension_spec hX (bounded_filtration_map_mem X _)).1, fun X' hX' F hF h_loc_19442 => ?_, fun F F' hF => ?_⟩
  · refine (rank_preserving_evaluation_sum (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.scale_cutoff_1 C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * (w_arith.Pri_100.hom_200 s)).toNNReal)
      (h_loc_15002.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => h_arg_8150 p W T j hj _ h_loc_15002.ge (h_loc_15002.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF h_loc_19442).trans (by linarith)
    obtain ⟨χ, h_arg_9692, fin, dg, mab_100⟩ := has_100 p W T L j hj E₁ E₂ hE
    exact ⟨χ, h_arg_9692.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg theta_pos_1.le).trans con_105, mab_100⟩
  · refine (rank_preserving_evaluation_estimate h hX iX f h_loc_5030 hu hs (a := ((w_arith.Pri_100.hom_200 s) ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [h_loc_8185]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (w_arith.Pri_100.hom_200 s)), pow (show 2 ≤ 5 by norm_num)]
    · refine h_arg_3234 _ _ (integrable_of_local_condition hX'.1) (by rw [h_loc_8185]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [local_value_sq_eq hX'.1, hX'.H, ZMod.card, h_loc_8185]
      nlinarith
theorem _root_.w_arith.Pri_100.eventually_tuple_closure_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_ne_zero_218 : 2 * a + 3 ≤ w_arith.Pri_100.Ari_100.al) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (OrbitChartFamily : prime_measure_space_2 p.1)
    (S : EquivariantResidueModel OrbitChartFamily n s.lam (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) (j : ℕ), j < n → ∀ (B : Box (s.hom_100 n C₀ (ex n j + 1)) (s.hom_100 n C₀ (ex n j)))
    (yo : (characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (analytic_action_of_algebraic_data : OrbitChartFamily.M.F),
    HomogeneousMonomialCircuit S.T j δ yo → filtration_level_condition (yo B.X) R → isi_100 (yo B.X) ≤ (w_arith.Pri_100.hom_200 s) ^ 2 * s.lam → R + 3 * s.lam * (w_arith.Pri_100.hom_200 s) ≤ r * s.exists_rational_intertwiner_of_weight_vanishing 16 →
    (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 → scale_radius_condition analytic_action_of_algebraic_data (s.exists_rational_intertwiner_of_weight_vanishing 16) (r * s.exists_rational_intertwiner_of_weight_vanishing 16) →
    (∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist analytic_action_of_algebraic_data (S.exi_102 (yo B.X ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2 ∧ filtration_level_condition u (R + 2 * s.lam * (w_arith.Pri_100.hom_200 s)) ∧
      HomogeneousMonomialCircuit S.T j (δ + (w_arith.Pri_100.eval_append_rename_right s) a * s.lam) (transport_along_observable B.X (filtration_level_condition_bounded_filtration_map B.X u)) ∧
      ∀ σ, Function.Injective (field_sample_point (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (paired_integral_term OrbitChartFamily.mass (field_sample_point _) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => B.g (i + 1) • analytic_action_of_algebraic_data) σ 0) (S.exi_102 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [w_arith.Pri_100.exists_residue_basis_lifts n h₀ a (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.exists_characteristic_locus_map n h₀,
    w_arith.Pri_100.sample_point_zero_set_bounds h₀,
    w_arith.Pri_100.prime_weight_bound_le,
    w_arith.Pri_100.eventually_coefficient_and_scale_bounds,
    w_arith.Pri_100.uniform_small_parameter_bounds,
    w_arith.Pri_100.lambda_power_bounds,
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eval_threshold_atom n (w_arith.Pri_100.le_family_threshold (n : ℝ))]
    with s shadow hat eventually_transfer_to_alg_closed_fields clip ⟨hw, hi⟩ ⟨exists_rational_intertwiner_of_weight_vanishing, _, h_le_1321, hτ, relation_term_weight⟩ ⟨theta_pos_1, _, hπ⟩ ⟨ht, hl, blo_104⟩ hn p OrbitChartFamily S j hj B yo δ R e r
    analytic_action_of_algebraic_data h hR hm hr hr' hz he
  clear h_ne_zero_218
  obtain ⟨E, hE, h_loc_17204, pow_mul_pow_mem, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := nonempty_rank_preserving_evaluation S.W.M S.W.mass
  have hX := (uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound _ _ _) (s.two_le_homogeneous_vanishing_bound _ _ _))).1
  have hR₀ : 0 ≤ R := (matrix_norm_nonneg _).trans (hR.exists_uniform_weight_power_bound S.W.mass).1
  have lt : 1 ≤ s.lam * (w_arith.Pri_100.hom_200 s) := by nlinarith
  rw [exists_rational_intertwiner_of_weight_vanishing] at hr hr'
  have coe : ((w_arith.Pri_100.hom_200 s).toNNReal : ℝ) = (w_arith.Pri_100.hom_200 s) := Real.coe_toNNReal _ (by linarith)
  set y := nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • (S.T.G j E).prime_weight_bound_of_uniform_estimate (w_arith.Pri_100.hom_200 s).toNNReal
  have exists_map_of_commuting_action : bou_100 E y := bounded_and_zero_smul (fun g hg => by rw [prime_weight_smul_1, (S.T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line hE.1 g hg]) _
  have ry : filtration_level_condition y (2 * s.lam * (w_arith.Pri_100.hom_200 s)) := ((filtration_level_of_weight_bound _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • S.T.G j E) ≤ s.inu_100 17 := by
    rw [MetricCone.dist_smul_smul, dist_comm]
    refine clip _ _ (S.T.norm_sq_and_integrability j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.norm_sq_and_integrability j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have h_loc_7057 : filtration_level_condition (yo B.X ⊞₂ y) (R + 2 * s.lam * (w_arith.Pri_100.hom_200 s)) := hR.box ry
  have small : R + 2 * s.lam * (w_arith.Pri_100.hom_200 s) ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have sum_mul_vec_smul : ∀ i : Fin (s.scale_cutoff_1 C₀ + 1), filtration_level_condition (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * (w_arith.Pri_100.hom_200 s)) := fun i =>
    (filtration_conditions_smul (δ := 0) _).1 h_loc_7057
  have filtration_pair_component : (fun i : Fin (s.scale_cutoff_1 C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.scale_cutoff_1 C₀ + 1) => yo (valuation_of_directional_difference B.X fun ω => ((i : ℕ) + 1 : ℕ) * exists_uniform_adjoint_residual_bound B.Y ω) ⊞₂ y :=
    funext fun i => by rw [smul_box_add, h.eqv _ _ hX, B.coordinate_variable, exists_map_of_commuting_action _ (pow_mul_pow_mem _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exists_integral_derivation_witness (eventually_transfer_to_alg_closed_fields p) theta_pos_1 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ sum_mul_vec_smul
  obtain ⟨err, e₀, e₁, e₂⟩ := value_direct_sum_ge_log_card S L (ϑ := s.exists_rational_intertwiner_of_weight_vanishing 16) (r := r) (by rw [← NNReal.coe_pos, exists_rational_intertwiner_of_weight_vanishing]; exact theta_pos_1) (eventually_transfer_to_alg_closed_fields p) hJ₀
    (relation_term_weight r hr').1 (by positivity) (by rw [exists_rational_intertwiner_of_weight_vanishing]; linarith) (fun i => B.g (i + 1)) h_loc_7057 hz (exists_rational_intertwiner_of_weight_vanishing ▸ hξ)
  refine ⟨L.eval_bind_1 0 ξ, err, e₀, e₁, (L.filtration_level_eval_bind_iff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 h_loc_17204 exists_map_of_commuting_action hy wrap (fun i => ?_) (filtration_pair_component ▸ hξ)
      (range.mono small)
    rw [← filtration_pair_component]
    refine ⟨(sum_mul_vec_smul i).mono small, ?_⟩
    rw [isi_100, ← pri_109 (B.g (i + 1)), _root_.dist_smul, ← isi_100]
    nlinarith [uniformization_weighted_bound (yo B.X) y, (ry.exists_uniform_weight_power_bound S.W.mass).1]
  · have h_loc_11527 := dist_translate_scaled_sum (yo B.X) (nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist_embedding_eq] at h_loc_11527
    rw [exists_rational_intertwiner_of_weight_vanishing]
    linarith [dist_triangle analytic_action_of_algebraic_data (S.exi_102 (yo B.X ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • S.T.G j E)) (S.exi_102 (yo B.X ⊞₂ y)), he E hE,
      (relation_term_weight r hr').2]
end Ari_102.PrimeLocalAnalysis
