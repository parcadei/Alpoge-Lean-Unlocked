module

public import P.WeightedScalarBound_M27192
import P.ValueDirectSumGeLogCard_M14570
import P.FiltrationLevelOfBoundedIntegral_M00348
import P.ResidualValueEqInf_M40697

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone WeightFiltrationSplitting

private theorem injective_fin_cast_of_le_char (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := by
  intro a b h
  simp only [Int.cast_natCast] at h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast A p).1 h)
    (a.2.trans_le hk) (b.2.trans_le hk))

theorem residue_lift_estimate (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J)
    (W : prime_measure_space_2 p.1) [W.IsDense] (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy) (L : RankPreservingEvaluation W.M W.mass) (j : ℕ),
    j < n → ∀ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) →
    ∃ χ : Mri_100 L.S, filtration_level_condition χ (s.lam ^ 2) ∧ L.filtration_mass χ ≠ ∞ ∧ (L.filtration_mass χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.eval_bind_1 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (homogeneous_gluing_base_change E₁ E₂ i) ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [exists_uniform_scale_interval n C₀, aeval_bind_of_aeval_eq 2 2, eventually_scale_bounds, eventually_coefficient_and_scale_bounds] with s h_le_3629 hl hpos h_mem_156
  intro p W _ T L j hj E₁ E₂ hE
  obtain ⟨ht, core_of_structural_hypotheses, h_le_2706⟩ := hpos
  have l1 : 1 ≤ s.lam := by linarith
  set k := ⌈s.lam⌉₊
  set R := ⌈s.lam * s.t⌉₊
  have valuation_specialization_of_integral_generator : k ≤ (p.1 : ℕ) :=
    Nat.ceil_le.2 (h_le_2706.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ s.lam by nlinarith).trans (Nat.le_ceil _)
  have mul_add_one_le_mul_succ : (k : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have h_loc_18602 : (R : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by nlinarith),
      show 1 ≤ s.lam * s.t by nlinarith]
  have has_prescribed_valuation_weights_1 : (R : ℝ) ≤ s.lam ^ 2 := by nlinarith
  have hw : √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) ≤ 1 / 10 := (Real.sqrt_le_sqrt h_mem_156.1).trans_eq (by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  obtain ⟨χ, h_arg_3095, h_loc_9567, h_arg_2219, h_diff_32⟩ := perfect_field_injective_family L (p.1 : ℕ) (k := k) (by omega) (injective_fin_cast_of_le_char _ _ valuation_specialization_of_integral_generator)
    (fun i : ℤ => T.q j (homogeneous_gluing_base_change E₁ E₂ i) ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E₂) R (τ := s.inu_100 17) (β := 7 / 10)
    (fun i => h_le_3629 p W T j hj R (by simpa using Nat.le_ceil _)
      (by simpa using has_prescribed_valuation_weights_1.trans (pow_le_pow_right₀ l1 (by norm_num))) E₁ E₂ i hE)
    (fun i => (T.dist_interpolate_le_2 j hj k _ i E₁ E₂ ad_mul_vec_eq_inclusion_mul_ad_mul_projection (injective_fin_cast_of_le_char _ _ valuation_specialization_of_integral_generator) hE).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ s.lam by linarith), Nat.le_ceil s.lam]))
  have ti1 : s.inu_100 17 ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ l1)
  refine ⟨χ, h_arg_3095.mono has_prescribed_valuation_weights_1, h_loc_9567, h_arg_2219.trans ?_, fun i => (h_diff_32 i).trans (by linarith)⟩
  have := mul_le_mul mul_add_one_le_mul_succ (pow_le_pow_left₀ (Nat.cast_nonneg R) h_loc_18602 2) (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl (pow_nonneg (show 0 ≤ s.lam by linarith) 3)]

private theorem exists_residue_basis_lifts (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense] (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy)
    (L : RankPreservingEvaluation W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) (Y : characteristic_locus → ZMod q')
    (E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : Mri_100 L.S), HomogeneousMonomialCircuit T j δ yo → siegel_uniformization_1 X → siegel_uniformization_1 E → Indep X (exi_114 Y E) → bou_100 E y →
    dist y (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E) ≤ s.inu_100 17 →
    (∀ v ≤ s.scale_cutoff_1 C₀ + 1, thi_100 (fun ω => exists_residue_specialization p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      exists_residue_specialization p.1 n (valuation_of_directional_difference X (fun ω => v * exists_uniform_adjoint_residual_bound Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.scale_cutoff_1 C₀ + 1) => yo (valuation_of_directional_difference X fun ω => ((i : ℕ) + 1 : ℕ) * exists_uniform_adjoint_residual_bound Y ω) ⊞₂ y
    (∀ i, filtration_level_condition (z i) (s.lam ^ 5) ∧ isi_100 (z i) ≤ 2 * s.t ^ 2 * s.lam) →
    L.weighted_filtration_condition (field_sample_point _) (s.inu_100 16) z ξ →
    filtration_level_condition ξ (s.lam ^ 5) → HomogeneousMonomialCircuit T j (δ + s.eval_append_rename_right a * s.lam) (transport_along_observable X (filtration_level_condition_bounded_filtration_map X (L.eval_bind_1 0 ξ))) := by
  filter_upwards [finite_observable_approximation, sample_point_zero_set_bounds h₀, residue_lift_estimate n h₀, exists_uniform_scale_interval n C₀, tower_bound_of_dense n C₀,
      prime_weight_bound_le, log_vanishing_bound_le n h₀ (ex n 0 + 1), eventually_coefficient_and_scale_bounds, uniform_small_parameter_bounds, prime_measure_scale_bound_1 a, lambda_power_bounds, eventually_scale_bounds,
      aeval_bind_of_aeval_eq 2 2]
    with s commuting_matrix_polynomial_relation h_mem_1245 hme_108 nonvanishing_on_closed_ball_of_frequently orbit_height hhi exh_100 h_mem_156 h_loc_2841 h_loc_17654 h_exists_53 hpos exc_100
  intro p W _ T L j hj q' X Y E yo δ y ξ h_loc_20222 hX hE h_loc_15161 hfy hy hwr z hz stable_subspace_of_commuting_span h_loc_21209
  obtain ⟨-, h_loc_19977⟩ := h_mem_156
  obtain ⟨-, exists_weighted_homogeneous_monic_relation, -, h_loc_7572, -⟩ := h_loc_2841
  obtain ⟨h_lt_382, -, -⟩ := h_exists_53
  have l1 : 1 ≤ s.lam := by linarith [hpos.1, hpos.2.1]
  have h_loc_16430 : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := fun h => pow_le_pow_right₀ l1 h
  let f : Fin (s.scale_cutoff_1 C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ :=
    fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have h_loc_5379 : bou_100 (exi_114 Y E) y := hfy.mono coordinate_pair_relation
  have finite_of_separating_valuations : ∀ i, bou_100 (exi_114 X (exi_114 Y E)) (z i) := fun i =>
    exists_uniform_witt_bound_1 ((h_loc_20222.eqv.exists_base_coordinates_of_galois_stable_line (exists_independent_directional_difference hX h_loc_15161 (f i)).1).mono (directional_difference_relation (f i))) (h_loc_5379.mono coordinate_pair_relation)
  have hsplit : finite_lattice_configuration L _ _ _ _ _ _ z _ :=
    commuting_matrix_polynomial_relation W L _ _ _ z ξ (h_mem_1245 p) (fun i => ⟨finite_of_separating_valuations i, hz i⟩) stable_subspace_of_commuting_span h_loc_21209
  have hu : bou_100 (exi_114 X (exi_114 Y E)) (L.eval_bind_1 0 ξ) := weighted_scalar_bound L h_lt_382.le finite_of_separating_valuations stable_subspace_of_commuting_span 0
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith [hpos.2.1]
  have isa_101 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t :=
    Real.coe_toNNReal _ (by nlinarith [hpos.1])
  have coordinate_transform : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(equivariant_extension_spec hX (bounded_filtration_map_mem X _)).1, fun X' hX' F hF h_loc_19442 => ?_, fun F F' hF => ?_⟩
  · have bound := rank_preserving_evaluation_sum (ε := Prod.snd) hj h_loc_20222 hX h_loc_15161 hE
      (fun i : Fin (s.scale_cutoff_1 C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hsplit hy (a := (s.lam * s.t).toNNReal)
      (isa_101.trans_le (lt.trans (h_loc_16430 (by norm_num))))
      (fun E₁ E₂ c => nonvanishing_on_closed_ball_of_frequently p W T j hj _ isa_101.ge (isa_101.trans_le (lt.trans (h_loc_16430 (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hle_121 => by
        obtain ⟨χ, hχ, hfin, con_105, h_loc_19040⟩ := hme_108 p W T L j hj E₁ E₂ hle_121
        exact ⟨χ, hχ.mono (h_loc_16430 (by norm_num)), hfin,
          (mul_le_mul_of_nonneg_left con_105 h_lt_382.le).trans exists_weighted_homogeneous_monic_relation, h_loc_19040⟩)
      (fun i => hwr _ i.2) (orbit_height p W T j hj) X' hX' F hF h_loc_19442
    linarith
  · have generator_u_ne_zero : (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) * ((s.t ^ 2).toNNReal : ℝ) ≤ s.lam ^ 5 := by
      rw [coordinate_transform]
      nlinarith [mul_le_mul_of_nonneg_right h_loc_19977 (sq_nonneg s.t), h_loc_16430 (show 2 ≤ 5 by norm_num)]
    have bound := rank_preserving_evaluation_estimate h_loc_20222 hX h_loc_15161 f h_loc_5379 hu hsplit generator_u_ne_zero (by linarith) (fun X' hX' => by
      refine hhi _ _ (integrable_of_local_condition hX'.1) (by rw [coordinate_transform]; nlinarith [hpos.2.1, hpos.1]) ?_
      have hq := exh_100 (ex n j + 1) (by unfold ex; omega)
      rw [local_value_sq_eq hX'.1, hX'.H, ZMod.card, coordinate_transform]
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ s.t by linarith [hpos.1])]) F F' hF
    linarith

theorem eventually_tuple_closure_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (p : TupleClosureAxioms C₀ s.J) (OrbitChartFamily : prime_measure_space_2 p.1) (S : EquivariantResidueModel OrbitChartFamily n s.lam s.weight_pairing_of_twisted_conjugacy) (j : ℕ), j < n →
    ∀ (B : Box (s.hom_100 n C₀ (ex n j + 1)) (s.hom_100 n C₀ (ex n j)))
    (yo : (characteristic_locus → ZMod (s.hom_100 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (analytic_action_of_algebraic_data : OrbitChartFamily.M.F),
    HomogeneousMonomialCircuit S.T j δ yo → filtration_level_condition (yo B.X) R → isi_100 (yo B.X) ≤ s.t ^ 2 * s.lam →
    R + 3 * s.lam * s.t ≤ r * s.exists_rational_intertwiner_of_weight_vanishing 16 →
    (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 → scale_radius_condition analytic_action_of_algebraic_data (s.exists_rational_intertwiner_of_weight_vanishing 16) (r * s.exists_rational_intertwiner_of_weight_vanishing 16) →
    (∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) → dist analytic_action_of_algebraic_data (S.exi_102 (yo B.X ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2 ∧ filtration_level_condition u (R + 2 * s.lam * s.t) ∧
      HomogeneousMonomialCircuit S.T j (δ + s.eval_append_rename_right a * s.lam) (transport_along_observable B.X (filtration_level_condition_bounded_filtration_map B.X u)) ∧
      ∀ σ, Function.Injective (field_sample_point (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (paired_integral_term OrbitChartFamily.mass (field_sample_point _) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => B.g (i + 1) • analytic_action_of_algebraic_data) σ 0) (S.exi_102 u) ≤
          √(err σ) + e + 1 := by
  filter_upwards [exists_residue_basis_lifts n h₀ a, eventually_prime_power_residue_condition n h₀, sample_point_zero_set_bounds h₀, prime_weight_bound_le, eventually_coefficient_and_scale_bounds, uniform_small_parameter_bounds,
      lambda_power_bounds, eventually_scale_bounds, eval_threshold_atom n]
    with s h_arg_939 h_loc_11213 h_mem_1245 hhi h_mem_156 h_loc_2841 h_exists_53 hpos height_comparison_of_auxiliary_hypotheses
  intro p OrbitChartFamily S j hj B yo δ R e r analytic_action_of_algebraic_data h_loc_20222 hR h_loc_6445 h_loc_15205 h_loc_20398 hzb h_loc_19040
  have := S.dense
  obtain ⟨hw, h_loc_19977⟩ := h_mem_156
  obtain ⟨h_loc_3150, -, h_arg_1868, h_loc_7572, h_loc_16964⟩ := h_loc_2841
  obtain ⟨h_lt_382, -, hπ⟩ := h_exists_53
  obtain ⟨height_pair_one, core_of_structural_hypotheses, htJ⟩ := hpos
  rw [h_loc_3150] at h_loc_15205 h_loc_20398
  obtain ⟨h_arg_1219, h_loc_4411⟩ := h_loc_16964 r h_loc_20398
  obtain ⟨E, hE, hXE, h_loc_2252, hwr⟩ := h_loc_11213 p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := nonempty_rank_preserving_evaluation S.W.M S.W.mass
  have hX := (uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound _ _ _) (s.two_le_homogeneous_vanishing_bound _ _ _))).1
  have local_pair_relation : 0 ≤ R := (matrix_norm_nonneg _).trans (hR.exists_uniform_weight_power_bound S.W.mass).1
  have valuation_eval_var_lt_one : 1 ≤ s.lam * s.t := by nlinarith
  have matrix_reduction_of_auxiliary_bounds : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • (S.T.G j E).prime_weight_bound_of_uniform_estimate s.t.toNNReal
  have exists_map_of_commuting_action : bou_100 E y :=
    bounded_and_zero_smul (fun g hg => by rw [prime_weight_smul_1, (S.T.equivariant_filtration_of_le j hj.le).eqv.exists_base_coordinates_of_galois_stable_line hE.1 g hg]) _
  have ry : filtration_level_condition y (2 * s.lam * s.t) := by
    refine ((filtration_level_of_weight_bound _ _).smul _).mono ?_
    rw [matrix_reduction_of_auxiliary_bounds]
    exact mul_le_mul_of_nonneg_right h_loc_19977 (by linarith)
  have exists_gl_of_dyadic_inverse : dist y (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • S.T.G j E) ≤ s.inu_100 17 := by
    rw [MetricCone.dist_smul_smul, dist_comm]
    have hG := S.T.norm_sq_and_integrability j hj.le E hE.1
    refine hhi _ _ hG.2 (by rw [matrix_reduction_of_auxiliary_bounds]; nlinarith) ?_
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.2 hj.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) j))
      (show (0 : ℝ) ≤ 100 * s.t by linarith)
    rw [hG.1, matrix_reduction_of_auxiliary_bounds]
    nlinarith
  set w := yo B.X ⊞₂ y with h_arg_482
  have h_loc_7057 : filtration_level_condition w (R + 2 * s.lam * s.t) := hR.box ry
  have polynomial_comparison : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    have := pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)
    nlinarith
  have sum_mul_vec_smul : ∀ i : Fin (s.scale_cutoff_1 C₀ + 1), filtration_level_condition (B.g (i + 1) • w) (R + 2 * s.lam * s.t) :=
    fun i => (filtration_conditions_smul (δ := 0) _).1 h_loc_7057
  have finite_polynomial_system_estimate : (fun i : Fin (s.scale_cutoff_1 C₀ + 1) => B.g (i + 1) • w) =
      fun i : Fin (s.scale_cutoff_1 C₀ + 1) => yo (valuation_of_directional_difference B.X fun ω => ((i : ℕ) + 1 : ℕ) * exists_uniform_adjoint_residual_bound B.Y ω) ⊞₂ y := by
    funext i
    rw [h_arg_482, smul_box_add, h_loc_20222.eqv _ _ hX, B.coordinate_variable, exists_map_of_commuting_action _ (h_loc_2252 _)]
  obtain ⟨ξ, hξ, h_loc_11378⟩ := L.exists_integral_derivation_witness (h_mem_1245 p) h_lt_382 (by linarith)
    (by
      have : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
      nlinarith [pow_nonneg (show 0 ≤ s.lam by linarith) 5]) _ sum_mul_vec_smul
  obtain ⟨err, e0, e1, e2⟩ := value_direct_sum_ge_log_card S L (ϑ := s.exists_rational_intertwiner_of_weight_vanishing 16) (r := r)
    (by rw [← NNReal.coe_pos, h_loc_3150]; exact h_lt_382)
    (h_mem_1245 p) (inv_nonneg.2 (by linarith)) h_arg_1219 (by linarith)
    (by rw [h_loc_3150]; linarith) (fun i => B.g (i + 1)) h_loc_7057 hzb (h_loc_3150 ▸ hξ)
  refine ⟨L.eval_bind_1 0 ξ, err, e0, e1, (L.filtration_level_eval_bind_iff 0).2 h_loc_11378, ?_, fun σ hσ => (e2 σ hσ).trans ?_⟩
  · rw [finite_polynomial_system_estimate] at hξ
    refine h_arg_939 p S.W S.T L j hj B.X B.Y E yo δ y ξ h_loc_20222 hX hE.1 hXE exists_map_of_commuting_action exists_gl_of_dyadic_inverse hwr (fun i => ?_) hξ
      (h_loc_11378.mono polynomial_comparison)
    dsimp only
    rw [← congrFun finite_polynomial_system_estimate i, isi_100, ← pri_109 (B.g (i + 1)), _root_.dist_smul, ← isi_100]
    exact ⟨(sum_mul_vec_smul i).mono polynomial_comparison, by nlinarith [uniformization_weighted_bound (yo B.X) y, (ry.exists_uniform_weight_power_bound S.W.mass).1]⟩
  · have d1 := dist_translate_scaled_sum (yo B.X) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist_embedding_eq] at d1
    rw [h_loc_3150]
    linarith [dist_triangle analytic_action_of_algebraic_data (S.exi_102 (yo B.X ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • S.T.G j E)) (S.exi_102 w),
      h_loc_19040 E hE]

end Ari_102.PrimeLocalAnalysis
