module

public import P.CoprimeSumHypotheses_M25581
public import P.InjectiveFinCastOfLeChar_M52607
import P.ScaledModulusPrimeCardLe_M42158
import P.PairingSingletonEqIntegral_M94734
import P.DiscreteScaleBounds_M85479

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone SiegelGeneratorStep

theorem hol_101.simultaneous_expectation_bound {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → TupleClosureAxioms C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : hol_101 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ hol_101 (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (TupleClosureAxioms C₀ J)
  set good : Finset (TupleClosureAxioms C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  let F : Θ → ℝ := fun θ => 𝔼 p ∈ good, f θ p
  have F₀ : ∀ θ, 0 ≤ F θ := fun θ => Finset.expect_nonneg fun p _ => h θ p
  have mean : (𝔼 θ, F θ) ≤ B := by
    rw [Finset.expect_comm]
    rcases good.eq_empty_or_nonempty with hg | hg
    · simpa [hg] using hB0
    · exact Finset.expect_le hg fun p hp => (Finset.mem_filter.1 hp).2
  have both : (𝔼 θ, (f₀ θ + τ * F θ)) ≤ B₀ + τ * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    gcongr
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty both
  refine ⟨θ, by linarith [mul_nonneg hτ.le (F₀ θ)], ?_⟩
  have small : F θ ≤ B + (B₀ + m) / τ := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
    linarith [h₀ θ]
  have card : ((good.filter fun p => (B + (B₀ + m) / τ) / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    refine RationalUltrascale.card_filter_lt_le _ _ (fun p _ => h θ p) (div_nonneg ((F₀ θ).trans small) hε.le) (by positivity) ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne', ← Finset.card_mul_expect, mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)
  have abs_weighted_coefficient_le : hol_101 ε fun p => p ∈ good → f θ p ≤ (B + (B₀ + m) / τ) / ε := by
    refine dyadic_window_representation _ (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact TupleClosureAxioms.elliptic_relation_descent good
  exact (abs_weighted_coefficient_le.eve_100 hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_arithmetic_family_estimate (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : modular_scale_family s n C₀ j) (G : A.M.F), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) → dist G (filtration_level_condition_bounded_filtration_map B.Y G) ≤ 3 * s.eval_append_rename_right a := by
  filter_upwards [residue_map_expands_distance hA h₀ 1, eventually_encoding_size_bounds_1 n (le_trans (by norm_num) h₀), EncodingSizeBounds.hat, eventually_prime_weight_pos h₀, eventually_scale_multiple_le 1 a,
    eventually_pos_and_antitone, eval_threshold_atom 4, aeval_bind_of_aeval_eq 2 1, eventually_mul_pow_le_scale 1 c, eventually_le_scale 1] with s hd lie_representation_subquotient hat hP inu_100 eval_append_rename_right ht hl blo_104 hJ₁ 𝒮 j hj B G hG
  have size : s.exists_valuation_adapted_coordinates n C₀ ≤ s.hom_100 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 B.Y := (uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound ..) (s.two_le_homogeneous_vanishing_bound ..))).2.1
  have h_loc_24147 := lie_representation_subquotient _ B.Y size eventually_norm_sub_fderiv_le_second_variable
  refine dist_filtration_map_le B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.equivariant_filtration_of_le j hj.le).eqv) h_loc_24147.1 g
  rw [show prime_power_lift_condition_reindex g (exists_uniform_adjoint_residual_bound B.Y) = exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have linear_height_estimate : s.eval_append_rename_right a ≤ 1 / 4 := (eval_append_rename_right.2.1 ha).trans (by rw [Sc.eval_append_rename_right, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.eve_100 hG.lift).eve_100 read).weighted_finset_estimate (by linarith) hP
  obtain ⟨E, hE⟩ := hat h_loc_24147 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.map_105 p.1 (g • G)) (A.map_105 p.1 G) ((𝒮 p).exi_102 ((𝒮 p).T.G j E))]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem box_approximation_bound {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hG : G.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_20036 : dist y (filtration_level_condition_bounded_filtration_map B.X y) ≤ κ)
    (h_loc_23661 : dist G (filtration_level_condition_bounded_filtration_map B.Y G) ≤ ε) (off : ∃ I, supported_on_variables I G ∧ sum_sq_norm_inner_matrix_mul_vec_eq q B.prime_level ∉ I) (hz : dist z₀ (y ⊞₂ ϱ • G) ≤ κ)
    (pos : matrix_family_bilinear_form z₀ (filtration_level_condition_bounded_filtration_map B.Y G) ≤ matrix_family_bilinear_form u (filtration_level_condition_bounded_filtration_map B.Y G)) (hu : |u.mul_volume_ball_le_lintegral_of_circle_average| ≤ κ) (hκ : κ ≤ 1) (hm : isi_100 y + ϱ * isi_100 G + 1 ≤ m) :
    isi_100 (filtration_level_condition_bounded_filtration_map B.X u) ^ 2 ≤ isi_100 y ^ 2 - (isi_100 z₀ ^ 2 - isi_100 u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  have indep : Indep B.X B.Y := (uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable hq hq')).2.2
  have infinite_place_bounds_1 : 0 ≤ κ := dist_nonneg.trans hz
  have h_loc_3802 : (0 : ℝ) ≤ ϱ := ϱ.2
  obtain ⟨total_degree_X_and_coeff_le_one, h_arg_12315⟩ := box_cone_and_is_closed_of_bounded_parameters (X := A.M.F) B.X
  obtain ⟨weierstrass_coordinate_data, h_arg_1466⟩ := box_cone_and_is_closed_of_bounded_parameters (X := A.M.F) B.Y
  have ske_100 : ∀ x : A.M.F, matrix_family_bilinear_form x (filtration_level_condition_bounded_filtration_map B.X y) = 0 → |matrix_family_bilinear_form x y| ≤ isi_100 x * κ := fun x hx => by
    simpa [hx] using (pairing_sub_profile_bound x y (filtration_level_condition_bounded_filtration_map B.X y)).trans (mul_le_mul_of_nonneg_left h_loc_20036 (matrix_norm_nonneg x))
  have h_loc_24887 : |matrix_family_bilinear_form G y| ≤ isi_100 G * κ := by
    obtain ⟨I, hI, hX⟩ := off
    exact ske_100 G (bilinear_eq_zero_of_disjoint_support (Finset.disjoint_singleton_right.2 hX) (mem_polar_cone_of_action_eq_zero hG) hI
      (bounded_filtration_map_supported (depends_on_single_prime_index q B.prime_level) y))
  have h_loc_2789 := ske_100 _ (bilinear_form_eq_zero_of_indep indep.symm (mem_polar_cone_of_action_eq_zero (projection_zero_bounded_map B.Y hG)) (bounded_filtration_map_mem _ _) (bounded_filtration_map_mem _ _))
  have dist_add_le : isi_100 (filtration_level_condition_bounded_filtration_map B.Y G) ^ 2 = isi_100 G ^ 2 - dist G (filtration_level_condition_bounded_filtration_map B.Y G) ^ 2 := norm_proj_sq_eq_sub_dist_sq weierstrass_coordinate_data h_arg_1466 G
  have short : isi_100 (filtration_level_condition_bounded_filtration_map B.Y G) ≤ isi_100 G := projection_norm_mono weierstrass_coordinate_data h_arg_1466 G
  have low : ϱ * isi_100 (filtration_level_condition_bounded_filtration_map B.Y G) ^ 2 - 2 * κ * isi_100 (filtration_level_condition_bounded_filtration_map B.Y G) ≤ matrix_family_bilinear_form u (filtration_level_condition_bounded_filtration_map B.Y G) := by
    have self : matrix_family_bilinear_form G (filtration_level_condition_bounded_filtration_map B.Y G) = isi_100 (filtration_level_condition_bounded_filtration_map B.Y G) ^ 2 := (closed_cone_projection_spec weierstrass_coordinate_data h_arg_1466 G).2.1
    have box := pairing_box_add_of_opposite (filtration_level_condition_bounded_filtration_map B.Y G) y (ϱ • G)
    have exists_eval_growth_lipschitz := (pairing_sub_le_dist_mul_norm (filtration_level_condition_bounded_filtration_map B.Y G) (y ⊞₂ ϱ • G) z₀).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hz) (matrix_norm_nonneg _))
    rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ G, self] at box
    rw [matrix_family_pairing_comm _ z₀] at exists_eval_growth_lipschitz
    linarith [(abs_le.1 h_loc_2789).1]
  have evaluate_invariant_family : _ ≤ isi_100 (filtration_level_condition_bounded_filtration_map B.Y u) ^ 2 := projection_integral_lower_bound weierstrass_coordinate_data h_arg_1466 (bounded_filtration_map_mem B.Y G) h_loc_3802 (by positivity) low
  have split : isi_100 (filtration_level_condition_bounded_filtration_map B.X u) ^ 2 + isi_100 (filtration_level_condition_bounded_filtration_map B.Y u) ^ 2 ≤ isi_100 u ^ 2 + isi_100 (exi_148 u) ^ 2 :=
    exists_rescaled_parameter_bounds isc_100.1 isc_100.2 total_degree_X_and_coeff_le_one h_arg_12315 weierstrass_coordinate_data h_arg_1466 (fun x hx => by
      rw [show Had_100.proj _ x = exi_148 x from bounded_filtration_map_projection indep hx]
      exact (closed_cone_projection_spec isc_100.1 isc_100.2 x).1) u
  have inv : isi_100 (exi_148 u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) ((projector_value_le_add_dist u).trans hu) 2
  have h_loc_5575 := norm_add_sq_1 y (ϱ • G)
  have h_loc_5484 := uniformization_weighted_bound y (ϱ • G)
  rw [gauss_valuation_smul] at h_loc_5575 h_loc_5484
  rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm y] at h_loc_5575
  have up : isi_100 z₀ ^ 2 ≤ (isi_100 (y ⊞₂ ϱ • G) + κ) ^ 2 :=
    pow_le_pow_left₀ (matrix_norm_nonneg _) ((cone_norm_le_add_dist _ _).trans (add_le_add_right hz _)) 2
  have hε : dist G (filtration_level_condition_bounded_filtration_map B.Y G) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ dist_nonneg h_loc_23661 2
  have y₀ := matrix_norm_nonneg y
  have G₀ : 0 ≤ ϱ * isi_100 G := mul_nonneg h_loc_3802 (matrix_norm_nonneg G)
  have e₁ : κ * (ϱ * isi_100 (filtration_level_condition_bounded_filtration_map B.Y G)) ≤ κ * m := by gcongr; nlinarith
  have e₂ : κ * isi_100 (y ⊞₂ ϱ • G) ≤ κ * m := by gcongr; linarith
  have e₃ : ϱ * matrix_family_bilinear_form G y ≤ κ * m := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 h_loc_24887).2 h_loc_3802
    have : κ * (ϱ * isi_100 G) ≤ κ * m := by gcongr; linarith
    linarith
  have e₄ : κ * κ ≤ κ * m := by gcongr; linarith
  have e₅ := mul_le_mul_of_nonneg_left hε (sq_nonneg (ϱ : ℝ))
  have e₆ : 0 ≤ κ * m := le_trans (mul_self_nonneg κ) e₄
  rw [dist_add_le] at evaluate_invariant_family
  linarith
omit hA in
private theorem scale_cutoff_weight_bound : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (r : ℕ) (z : Fin (s.scale_cutoff_1 C₀ + 1) → A.M.F)
    (err : TupleClosureAxioms C₀ s.J → (Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)) → ℝ), (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 →
    (∀ i, scale_radius_condition (z i) (s.exists_rational_intertwiner_of_weight_vanishing 16) (r * s.exists_rational_intertwiner_of_weight_vanishing 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (field_sample_point ℚ ∘ σ) ∧
      isi_100 (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ 0) ^ 2 -
        (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ (field_sample_point ℚ i))) ≤ 1 ∧
      hol_101 (s.inu_100 1) fun p => err p σ ≤ 1 ∧ Function.Injective (field_sample_point (prime_field_alg_closure p.1) ∘ σ) ∧
        ∀ v, field_sample_point (prime_field_alg_closure p.1) (σ v) ≠ 0 := by
  filter_upwards [eventually_scale_cutoff_bounds h₀, eventually_le_scale_parameter 11, eventually_prime_weight_pos h₀, eventually_pos_and_antitone] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.exists_rational_intertwiner_of_weight_vanishing 16 := by rw [← NNReal.coe_pos, coe_weight_eq l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (field_sample_point ℚ : Fin (s.scale_cutoff_1 C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have relation_term_weight : 5 * r * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2 ≤ 5 * s.inu_100 12 :=
    calc 5 * r * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2 = 5 * (s.exists_rational_intertwiner_of_weight_vanishing 16 * (r * s.exists_rational_intertwiner_of_weight_vanishing 16)) := by ring
      _ ≤ 5 * (s.exists_rational_intertwiner_of_weight_vanishing 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.inu_100 12 := by rw [coe_weight_eq l₀.le, inverse_scale_add_mul_pow l₀ 12 4]
  have exists_coordinate_basis_extension := (paired_integral_second_moment A.mass pos (zero_set_bounds_of_injective inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans relation_term_weight
  have low : ∀ σ, -s.lam ^ 8 ≤ isi_100 (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ 0) ^ 2 -
      (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ (field_sample_point ℚ i))) +
      weighted_moment A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ := fun σ => by
    have : (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ (field_sample_point ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (abs_bilinear_form_le_1 _ _)).trans
        (mul_le_mul (((hz i).2.exists_uniform_weight_power_bound A.mass).1.trans hr) (((paired_integral_filtration_level A.mass σ _).exists_uniform_weight_power_bound A.mass).1.trans hr)
          (matrix_norm_nonneg _) (by positivity))
    linarith [integral_bound_nonneg A.mass (ν := field_sample_point ℚ) (ϑ := s.exists_rational_intertwiner_of_weight_vanishing 16) (z := z) σ,
      sq_nonneg (isi_100 (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ 0))]
  have mean : ∀ p : TupleClosureAxioms C₀ s.J, (𝔼 σ, (err p σ + 2 * tuple_support_weight (field_sample_point (prime_field_alg_closure p.1)) σ)) ≤ 6 * s.inu_100 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have h_loc_23718 : (𝔼 σ : Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1), tuple_support_weight (field_sample_point (prime_field_alg_closure p.1)) σ) ≤ _ :=
      expect_tuple_support_weight_le (integral_zero_set_bound_of_char (K := prime_field_alg_closure p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.inu_100 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.inu_100 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.inu_100; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans relation_term_weight, h_loc_23718.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := hol_101.simultaneous_expectation_bound _ (fun σ p => err p σ + 2 * tuple_support_weight (field_sample_point (prime_field_alg_closure p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (tuple_support_weight_nonneg σ))) exists_coordinate_basis_extension (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (hol_101.pri_100 le_rfl mean)
  have t₁ : s.inu_100 12 * s.lam ^ 11 = s.inu_100 1 := inverse_scale_add_mul_pow l₀ 1 11
  have t₂ : s.inu_100 1 * s.lam = 1 := by rw [Sc.inu_100, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.inu_100 12 ≤ s.inu_100 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.inu_100 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.inu_100 12 + (5 * s.inu_100 12 + s.lam ^ 8) / s.lam ^ 11) / s.inu_100 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.inu_100 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : hol_101 (s.inu_100 1) fun p => err p σ ≤ 1 ∧ Function.Injective (field_sample_point (prime_field_alg_closure p.1) ∘ σ) ∧
      ∀ v, field_sample_point (prime_field_alg_closure p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [tuple_support_weight_nonneg (ν := field_sample_point (prime_field_alg_closure p.1)) σ], injective_nonzero_of_support_weight_lt_one (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.weighted_finset_estimate (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [integral_bound_nonneg A.mass (ν := field_sample_point ℚ) (ϑ := s.exists_rational_intertwiner_of_weight_vanishing 16) (z := z) σ]
omit hA in
private theorem uniform_siegel_family_bound (a' : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : modular_scale_family s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), SupportedRationalLift d 𝒮 B G ς D' → RationalShadowApproximation d 𝒮 B y R D ε →
    DiscreteScaleBounds d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → isi_100 y ≤ 2 * s.t * s.lam → (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : TupleClosureAxioms C₀ s.J → (Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2) ∧ hol_101 (ε + ς + s.inu_100 16) fun p =>
        filtration_level_condition (u p) (R + 2 * s.lam * s.t) ∧
        HomogeneousMonomialCircuit (𝒮 p).T j (ε * s.lam + s.eval_append_rename_right a' * s.lam) (transport_along_observable B.X (filtration_level_condition_bounded_filtration_map B.X (u p))) ∧
        ∀ σ, Function.Injective (field_sample_point (prime_field_alg_closure p.1) ∘ σ) →
          dist (paired_integral_term (A.res p.1).mass (field_sample_point _) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => B.g (i + 1) • A.map_105 p.1 z₀) σ 0)
            ((𝒮 p).exi_102 (u p)) ≤ √(err p σ) + (ε * s.lam + nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * ς + 3 * s.inu_100 16) + 1 := by
  classical
  filter_upwards [eventually_tuple_closure_bound n h₀ a', eval_threshold_atom 3, eventually_le_scale_parameter 0] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  obtain ⟨reduction_of_canonical_height_hypotheses, card, good⟩ := (hy.shadow.eve_100 hG.lift).eve_100 hz.red
  have one : ∀ p : TupleClosureAxioms C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ reduction_of_canonical_height_hypotheses →
        filtration_level_condition u (R + 2 * s.lam * s.t) ∧ HomogeneousMonomialCircuit (𝒮 p).T j (ε * s.lam + s.eval_append_rename_right a' * s.lam) (transport_along_observable B.X (filtration_level_condition_bounded_filtration_map B.X u)) ∧
        ∀ σ, Function.Injective (field_sample_point (prime_field_alg_closure p.1) ∘ σ) →
          dist (paired_integral_term (A.res p.1).mass (field_sample_point _) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => B.g (i + 1) • A.map_105 p.1 z₀) σ 0)
            ((𝒮 p).exi_102 u) ≤ √(err σ) + (ε * s.lam + nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * ς + 3 * s.inu_100 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ reduction_of_canonical_height_hypotheses
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, mab_100⟩, lift⟩, red⟩ := good p hp
    have size : isi_100 (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := cone_norm_le_add_dist ((𝒮 p).exi_102 (yo B.X)) (A.map_105 p.1 y)
      rw [((𝒮 p).projection_preserves_invariants _).2, (residue_map_preserves_invariants p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * ς + 3 * s.inu_100 16) r (A.map_105 p.1 z₀) sh range size hz.low hr
      ((scale_radius_map_residue p.1).2 hz.relation_term_weight) fun E hE => by
        have box := dist_translate_scaled_sum (A.map_105 p.1 y) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 G) ((𝒮 p).exi_102 (yo B.X))
          (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • (𝒮 p).exi_102 ((𝒮 p).T.G j E))
        rw [MetricCone.dist_smul_smul] at box
        rw [(𝒮 p).map_pair_add, (𝒮 p).map_nnreal_smul]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, reduction_of_canonical_height_hypotheses, card, e₂⟩
private theorem eventually_arithmetic_family_bound (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : modular_scale_family s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) →
    RationalShadowApproximation d 𝒮 B y R D ε → DiscreteScaleBounds d C₀ s y G R D' r z₀ → isi_100 y ≤ 2 * s.t * s.lam → isi_100 u ≤ s.lam ^ 4 →
    u.mul_volume_ball_le_lintegral_of_circle_average = z₀.mul_volume_ball_le_lintegral_of_circle_average → matrix_family_bilinear_form z₀ (filtration_level_condition_bounded_filtration_map B.Y G) ≤ matrix_family_bilinear_form u (filtration_level_condition_bounded_filtration_map B.Y G) → dist y' (filtration_level_condition_bounded_filtration_map B.X u.exists_maximal_ideal_of_valuation) ≤ s.inu_100 16 →
    Ψ ≤ isi_100 z₀ ^ 2 - isi_100 u ^ 2 + 2 → isi_100 y' ^ 2 ≤ isi_100 y ^ 2 - Ψ + 40 * s.eval_append_rename_right a * s.lam ^ 2 := by
  filter_upwards [eventually_arithmetic_family_estimate hA h₀ a c ha, eval_threshold_atom 3, aeval_bind_of_aeval_eq 140 1, eventually_le_scale_parameter 10, eventually_one_le_scaled_weight a, eventually_pos_and_antitone]
    with s eventually_exists_prime_measure_data ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos mab_100 hΨ
  have l₀ : 0 < s.lam := by linarith
  have ϱ := twisted_pairing_le l₀.le (by linarith)
  have t₁ : s.inu_100 1 * s.lam = 1 := by rw [Sc.inu_100, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.inu_100 2 * s.lam = s.inu_100 1 := by simpa using inverse_scale_add_mul_pow l₀ 1 1
  have t₃ : s.inu_100 3 * s.lam = s.inu_100 2 := by simpa using inverse_scale_add_mul_pow l₀ 2 1
  have t₄ : s.inu_100 16 ≤ s.inu_100 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.inu_100 16 * s.lam ^ 4 ≤ s.inu_100 1 := (inverse_scale_add_mul_pow l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have h_loc_3599 := anti.2.2.1 16
  have h_le_2332 : 10 * s.inu_100 1 ≤ 1 := by nlinarith
  have relation_term_weight : 3 * s.inu_100 16 ≤ s.inu_100 2 := by nlinarith
  have h_le_391 : isi_100 G ≤ s.t + 1 := (hG.rat.range.exists_uniform_weight_power_bound A.mass).1
  have total : isi_100 y + nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * isi_100 G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ h_le_391 (matrix_norm_nonneg G) (by positivity)
    nlinarith
  have wedge_derivative_formula := box_approximation_bound B (s.two_le_homogeneous_vanishing_bound ..) (s.two_le_homogeneous_vanishing_bound ..) hy.rat.mean hG.rat.mean hy.dist_map_le (eventually_exists_prime_measure_data 𝒮 j hj B G hG)
    hG.off (hz.mab_100.trans relation_term_weight) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.inu_100 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.inu_100 2 * (7 * s.t * s.lam) = s.inu_100 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.inu_100 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) ^ 2 * (3 * s.eval_append_rename_right a) ^ 2 ≤ 36 * s.eval_append_rename_right a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) ^ 2 * (9 * s.eval_append_rename_right a * s.eval_append_rename_right a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.eval_append_rename_right a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.eval_append_rename_right a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.eval_append_rename_right a * s.lam ^ 2 := by nlinarith
  have close : isi_100 y' ≤ isi_100 (filtration_level_condition_bounded_filtration_map B.X u) + 3 * s.inu_100 16 := by
    have h₁ := (dist_filtration_map_le_2 B.X u.exists_maximal_ideal_of_valuation u).trans_eq (dist_normalized_eq_abs_shift u)
    rw [mean] at h₁
    linarith [cone_norm_le_add_dist y' (filtration_level_condition_bounded_filtration_map B.X u.exists_maximal_ideal_of_valuation), cone_norm_le_add_dist (filtration_level_condition_bounded_filtration_map B.X u.exists_maximal_ideal_of_valuation) (filtration_level_condition_bounded_filtration_map B.X u), hz.mean]
  have short : isi_100 (filtration_level_condition_bounded_filtration_map B.X u) ≤ s.lam ^ 4 := (projection_norm_mono (box_cone_and_is_closed_of_bounded_parameters B.X).1 (box_cone_and_is_closed_of_bounded_parameters B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (matrix_norm_nonneg _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short h_loc_3599.le
  have e₆ : s.inu_100 16 * s.inu_100 16 ≤ s.inu_100 1 * s.inu_100 1 :=
    mul_self_le_mul_self h_loc_3599.le (anti.2.2.2 (by norm_num))
  have e₇ : s.inu_100 1 * (10 * s.inu_100 1) ≤ s.inu_100 1 * 1 := by gcongr
  linarith
theorem exists_successor_arithmetic_bound (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : modular_scale_family s n C₀ j) (G y : A.M.F) (R D ε : ℝ), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) → RationalShadowApproximation d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → isi_100 y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ RationalShadowApproximation d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.eval_append_rename_right a') ∧
      isi_100 y' ^ 2 ≤ isi_100 y ^ 2 - Ψ + s.eval_append_rename_right a' * s.lam ^ 2 ∧ TranslatedFrame B y G (s.eval_append_rename_right a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := eventually_exists_uniform_filtration_bound hA h₀ c
  obtain ⟨C₂, proj⟩ := exists_eventual_scale_bound (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 43, ?_⟩
  filter_upwards [label, proj, uniform_siegel_family_bound (d := d) (n := n) h₀ a', scale_cutoff_weight_bound (A := A) h₀, residue_coordinate_scale_bound hA h₀,
    eventually_arithmetic_family_bound (n := n) hA h₀ (a' + 1) c (by omega), eventually_scale_cutoff_bounds h₀, eval_threshold_atom 2, aeval_bind_of_aeval_eq 4 1, eventually_le_scale_parameter 10, eventually_mul_pow_le_scale 3 (C₁ + 42),
    eventually_le_scale 2, eventually_pos_and_antitone, eventually_weighted_shift_le 40 0 a', eventually_one_le_scaled_weight (a' + 1), eventually_scale_multiple_le 4 (a' + 1)]
    with s label proj h_arg_4783 nodes fiber_card_prod_le_card_fin drop sizes ht hl hl' blo_104 hJ' anti eval_append_rename_right one inu_100
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.exists_rational_intertwiner_of_weight_vanishing 16 := by rw [← NNReal.coe_pos, coe_weight_eq l₀.le]; exact anti.2.2.1 16
  have h_le_2332 : ∀ k, 1 ≤ k → s.inu_100 k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.inu_100, pow_one, one_div]; gcongr)
  have h_loc_6905 := h_le_2332 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at eval_append_rename_right hl
  have h_loc_1429 := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, exists_uniform_valuation_bound_of_is_algebraic (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := h_arg_4783 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (filtration_conditions_smul _).2 hz.relation_term_weight) e₀ e₁
  have c₁ := exists_uniform_valuation_bound_of_is_algebraic (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := exists_uniform_valuation_bound_of_is_algebraic (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := fiber_card_prod_le_card_fin r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.relation_term_weight hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := even_moment_orbit_estimate (W := A.toNormalizedMeasureAction) (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).mul_volume_ball_le_lintegral_of_circle_average = z₀.mul_volume_ball_le_lintegral_of_circle_average := paired_integral_projection_eq A.mass pos inj z₀ hz.relation_term_weight (fun i a => A.ratio_multiplier_eq _ _ _) 0
  have small : |(ξ 0).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * s.inu_100 16 := mean ▸ hz.mean
  have range : filtration_level_condition (ξ 0) (r * s.exists_rational_intertwiner_of_weight_vanishing 16) := paired_integral_filtration_level A.mass σ 0
  obtain ⟨y', rat, mab_100, lift⟩ := proj 𝒮 B.X (ξ 0).exists_maximal_ideal_of_valuation _ _ uo ⟨_, depends_on_single_prime_index _ _⟩ (IsRat.exists_maximal_ideal_of_valuation hA fin range)
    (by linarith [exists_uniform_valuation_bound_of_is_algebraic (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.scale_cutoff_1 C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (field_sample_point ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, exists_uniform_valuation_bound_of_is_algebraic (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), exists_uniform_valuation_bound_of_is_algebraic (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (Had_100.dist_proj_le ((box_cone_and_is_closed_of_bounded_parameters B.X).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters B.X).2) y' (bounded_filtration_map_mem B.X _)).trans
      (mab_100.trans (anti.2.2.2 (by norm_num)))
  ·
    have eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 B.X := (uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound ..) (s.two_le_homogeneous_vanishing_bound ..))).1
    refine (((shadow.eve_100 good).eve_100 red).eve_100 lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (equivariant_extension_spec eventually_norm_sub_fderiv_le_second_variable (bounded_filtration_map_mem B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.filtration_level_condition_bounded_filtration_map B.X).mono (by linarith)
    have d₁ := (dist_map_to_residue_field_le p.1 (ξ 0).exists_maximal_ideal_of_valuation (ξ 0)).trans_eq (dist_normalized_eq_abs_shift _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have h_le_4040 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have h_loc_18788 := mul_le_mul_of_nonneg_right (twisted_pairing_le l₀.le (by linarith)) h_loc_1429.le
    have h_loc_3906 := mul_le_mul_of_nonneg_right eval_append_rename_right l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [h_le_2332 21 (by norm_num)]
  ·
    have product : matrix_family_bilinear_form z₀ (filtration_level_condition_bounded_filtration_map B.Y G) ≤ matrix_family_bilinear_form (ξ 0) (filtration_level_condition_bounded_filtration_map B.Y G) :=
      paired_integral_pairing_eq A.mass pos inj z₀ _ hz.relation_term_weight (fun i a => by
        rw [residual_step_smul, ← bilinear_form_smul_invariant_1 (B.g (i + 1)) (Mri_100.algebraic_independent_of_adjoin_eq_top (z₀.step a)), bounded_filtration_map_mem B.Y G _ (B.directional_valuation _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.exists_uniform_weight_power_bound A.mass).1.trans hr') mean product
      mab_100 (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right eval_append_rename_right (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.eve_100 red).eve_100 hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have integral_coordinate_specialization : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, exists_uniform_valuation_bound_of_is_algebraic (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := multiplicative_character_specialization p.1 integral_coordinate_specialization (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.map_105 p.1 z₀) (A.map_105 p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.map_105 p.1 z₀)]
    linarith [h_le_2332 21 (by norm_num)]

end Ari_102.PrimeLocalAnalysis
