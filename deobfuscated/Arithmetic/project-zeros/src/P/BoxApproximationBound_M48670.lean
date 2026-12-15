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

theorem hol_101.simultaneous_expectation_bound {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ
    → TupleClosureAxioms C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 <
        ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : hol_101 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ hol_101 (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (TupleClosureAxioms C₀ J)
  set good := Finset.univ.filter fun p : TupleClosureAxioms C₀ J => (𝔼 θ, f θ p) ≤ B
  have e₁ : (𝔼 θ, (f₀ θ + m) / τ) ≤ (B₀ + m) / τ := by
    rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    gcongr
  have e₂ : (𝔼 θ, (∑ p ∈ good, f θ p) / good.card) ≤ B := by
    rw [← Finset.expect_div, Finset.expect_sum_comm]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB0 ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    ((Finset.expect_add_distrib ..).trans_le (add_le_add e₁ e₂))
  have u₀ : 0 ≤ (f₀ θ + m) / τ := div_nonneg (by linarith [h₀ θ]) hτ.le
  have v₀ : 0 ≤ (∑ p ∈ good, f θ p) / good.card :=
    div_nonneg (Finset.sum_nonneg fun p _ => h θ p) (Nat.cast_nonneg _)
  refine ⟨θ, ?_, ?_⟩
  · have : (f₀ θ + m) / τ ≤ B + (B₀ + m) / τ := by linarith
    rw [div_le_iff₀ hτ, add_mul, div_mul_cancel₀ _ hτ.ne'] at this
    linarith
  set M := B + (B₀ + m) / τ
  have M₀ : 0 ≤ M := by linarith
  have wed_100 : ∑ p ∈ good, f θ p ≤ M / ε * (ε * good.card) := by
    rw [show M / ε * (ε * good.card) = M * good.card by field_simp]
    rcases (Nat.cast_nonneg (α := ℝ) good.card).eq_or_lt with h₁ | h₁
    · rw [← h₁, Nat.cast_eq_zero.1 h₁.symm |> Finset.card_eq_zero.1]
      simp
    · rw [← div_le_iff₀ h₁]
      linarith
  have card := RationalUltrascale.card_filter_lt_le good (f θ) (fun p _ => h θ p) (div_nonneg M₀ hε.le)
    (by positivity) wed_100
  refine ((hol_101.dyadic_window_representation (Q := fun p => p ∈ good → f θ p ≤ M / ε) (good.filter fun p => M / ε < f
      θ p)
    (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)).eve_100
        hB).mono
    le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
  gcongr
  exact TupleClosureAxioms.elliptic_relation_descent good
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ} (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_arithmetic_family_estimate (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : modular_scale_family s n C₀ j) (G : A.M.F), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) → dist G (filtration_level_condition_bounded_filtration_map B.Y G) ≤ 3 *
        s.eval_append_rename_right a := by
  filter_upwards [residue_map_expands_distance hA h₀ 1, eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega), EncodingSizeBounds.hat, eventually_prime_weight_pos h₀,
      aeval_bind_of_aeval_eq 2 1,
    eventually_mul_pow_le_scale 1 c, eventually_le_scale 1, eval_threshold_atom 4, eventually_scale_multiple_le 1 a, eventually_pos_and_antitone] with s mab_100 lie_representation_subquotient hat prime_measure_cutoff hl blo_104 hJ₁ ht inu_100
        ⟨_, anti, _⟩
    𝒮 j hj B G hG
  have hY := (uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound _ _ _) (s.two_le_homogeneous_vanishing_bound _ _ _))).2.1
  have valuation_cutoff_1 := lie_representation_subquotient _ B.Y ((Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)) hY
  have e₁ : s.eval_append_rename_right a ≤ 1 / 4 := (anti ha).trans (by rw [Sc.eval_append_rename_right, pow_one, inv_eq_one_div]; gcongr)
  have hR : s.t + 1 ≤ s.lam ^ 1 := by rw [pow_one] at hl ⊢; linarith
  have hB : s.lam ^ c ≤ s.J ^ 3 := by linarith [le_self_pow₀ hJ₁ (show 3 ≠ 0 by norm_num)]
  refine dist_filtration_map_le B.Y G fun g hg => ?_
  have keep : prime_power_lift_condition_reindex g (exists_uniform_adjoint_residual_bound B.Y) = exists_uniform_adjoint_residual_bound B.Y := by rw [show prime_power_lift_condition_reindex g (exists_uniform_adjoint_residual_bound B.Y) = exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex g B.Y) from rfl, hg]
  have L := keep ▸ hG.lift.g (fun p => ((𝒮 p).T.equivariant_filtration_of_le j hj.le).eqv) (hY.1.comp fun x => (x.val :
      ℤ)) g
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((L.eve_100 hG.lift).eve_100 (mab_100 _ _ _ _ (hG.rat.g hA g) hG.rat hR
      hB)).weighted_finset_estimate
    (by linarith) prime_measure_cutoff
  obtain ⟨E, hE⟩ := hat valuation_cutoff_1 p
  linarith [dist_triangle_right (A.map_105 p.1 (g • G)) (A.map_105 p.1 G) ((𝒮 p).exi_102 ((𝒮 p).T.G j E)), h₁
      E hE,
    h₂ E hE]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem box_approximation_bound {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G
    z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hG : G.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_20036 : dist y (filtration_level_condition_bounded_filtration_map B.X y) ≤ κ)
    (h_loc_23661 : dist G (filtration_level_condition_bounded_filtration_map B.Y G) ≤ ε) (off : ∃ I, supported_on_variables I G ∧ sum_sq_norm_inner_matrix_mul_vec_eq q B.prime_level ∉ I) (hz : dist z₀ (y ⊞₂ ϱ •
        G) ≤ κ)
    (pos : matrix_family_bilinear_form z₀ (filtration_level_condition_bounded_filtration_map B.Y G) ≤ matrix_family_bilinear_form u (filtration_level_condition_bounded_filtration_map B.Y G)) (hu : |u.mul_volume_ball_le_lintegral_of_circle_average| ≤ κ) (hκ : κ ≤ 1) (hm : isi_100 y + ϱ *
        isi_100 G + 1 ≤ m) :
    isi_100 (filtration_level_condition_bounded_filtration_map B.X u) ^ 2 ≤ isi_100 y ^ 2 - (isi_100 z₀ ^ 2 - isi_100 u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  obtain ⟨-, -, ind⟩ := uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable hq hq')
  obtain ⟨I, hI, h_diff_62⟩ := off
  have infinite_place_bounds_1 : 0 ≤ κ := (abs_nonneg _).trans hu
  have h_loc_3802 : (0 : ℝ) ≤ ϱ := ϱ.2
  have total_degree_X_and_coeff_le_one := box_cone_and_is_closed_of_bounded_parameters (X := A.M.F) B.X
  have weierstrass_coordinate_data := box_cone_and_is_closed_of_bounded_parameters (X := A.M.F) B.Y
  have c₀ := isc_100 (X := A.M.F)
  set g := filtration_level_condition_bounded_filtration_map B.Y G
  have directional_valuation : bou_100 B.Y g := (closed_cone_projection_spec weierstrass_coordinate_data.1 weierstrass_coordinate_data.2 G).1
  have function_subring_on : matrix_family_bilinear_form G g = isi_100 g ^ 2 := (closed_cone_projection_spec weierstrass_coordinate_data.1 weierstrass_coordinate_data.2 G).2.1
  have hN : mem_polar_cone_1 (filtration_level_condition_bounded_filtration_map B.X y) := mem_polar_cone_of_eq_zero A.prod (projection_zero_bounded_map B.X hy)
  have i₀ : matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map B.X y) g = 0 := by
    simpa using (polar_cone_of_indep ind hN (x' := 0) (y := 0) (fun p _ => (bilinear_form_zero_left p).le)
        (by simpa using hN)
      (bounded_filtration_map_mem B.X y) total_degree_X_and_coeff_le_one.1.zero weierstrass_coordinate_data.1.zero directional_valuation).2.1
  have i₁ : matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map B.X y) G = 0 :=
    bilinear_eq_zero_of_disjoint_support (Finset.disjoint_singleton_left.2 h_diff_62) hN (bounded_filtration_map_supported (depends_on_single_prime_index q B.prime_level) y) hI
  have split : isi_100 (filtration_level_condition_bounded_filtration_map B.X u) ^ 2 + isi_100 (filtration_level_condition_bounded_filtration_map B.Y u) ^ 2 ≤ isi_100 u ^ 2 + isi_100 (exi_148 u) ^ 2 :=
    exists_rescaled_parameter_bounds c₀.1 c₀.2 total_degree_X_and_coeff_le_one.1 total_degree_X_and_coeff_le_one.2 weierstrass_coordinate_data.1 weierstrass_coordinate_data.2 (fun v wed_100 => by
      change filtration_level_condition_bounded_filtration_map B.X v ∈ _
      rw [bounded_filtration_map_projection ind wed_100]
      exact (closed_cone_projection_spec c₀.1 c₀.2 v).1) u
  have p₀ : isi_100 (exi_148 u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) ((projector_value_le_add_dist u).trans hu) 2
  have h_loc_17297 := matrix_norm_nonneg g
  have d₁ := pairing_sub_le_dist_mul_norm g (y ⊞₂ ϱ • G) z₀
  have d₂ := pairing_sub_le_dist_mul_norm g (filtration_level_condition_bounded_filtration_map B.X y) y
  have d₃ := pairing_box_add_of_opposite g y (ϱ • G)
  rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm g G, function_subring_on] at d₃
  rw [dist_comm] at d₁ d₂
  have low : (ϱ : ℝ) * isi_100 g ^ 2 - 2 * κ * isi_100 g ≤ matrix_family_bilinear_form u g := by
    linarith [matrix_family_pairing_comm g z₀, matrix_family_pairing_comm g (filtration_level_condition_bounded_filtration_map B.X y), mul_le_mul_of_nonneg_left hz h_loc_17297,
      mul_le_mul_of_nonneg_left h_loc_20036 h_loc_17297]
  have sq : (ϱ : ℝ) ^ 2 * isi_100 g ^ 2 - 2 * (2 * κ) * ϱ * isi_100 g ≤ isi_100 (filtration_level_condition_bounded_filtration_map B.Y u) ^ 2 :=
    projection_integral_lower_bound weierstrass_coordinate_data.1 weierstrass_coordinate_data.2 directional_valuation h_loc_3802 (by linarith) low
  have dist_add_le : (ϱ : ℝ) ^ 2 * isi_100 g ^ 2 = ϱ ^ 2 * isi_100 G ^ 2 - ϱ ^ 2 * dist G g ^ 2 := by
    rw [show isi_100 g ^ 2 = isi_100 G ^ 2 - dist G g ^ 2 from norm_proj_sq_eq_sub_dist_sq weierstrass_coordinate_data.1 weierstrass_coordinate_data.2 G]
    ring
  have nhds_within_eq_of_generation_bounds := norm_add_sq_1 y (ϱ • G)
  rw [gauss_valuation_smul, matrix_family_bilinear_form_smul_right] at nhds_within_eq_of_generation_bounds
  have h_loc_2936 : matrix_family_bilinear_form y G ≤ κ * isi_100 G := by
    linarith [pairing_sub_le_dist_mul_norm G y (filtration_level_condition_bounded_filtration_map B.X y), matrix_family_pairing_comm G y, matrix_family_pairing_comm G (filtration_level_condition_bounded_filtration_map B.X y),
      mul_le_mul_of_nonneg_left h_loc_20036 (matrix_norm_nonneg G)]
  have weight_add_degree_le : isi_100 (y ⊞₂ ϱ • G) ≤ isi_100 y + ϱ * isi_100 G := (uniformization_weighted_bound y _).trans_eq (by rw [gauss_valuation_smul])
  have padic_matrix_norm_le_one := pow_le_pow_left₀ (matrix_norm_nonneg _)
    (show isi_100 z₀ ≤ isi_100 (y ⊞₂ ϱ • G) + κ by linarith [cone_norm_le_add_dist z₀ (y ⊞₂ ϱ • G)]) 2
  have gen_le_of_range_subset : (ϱ : ℝ) * isi_100 g ≤ ϱ * isi_100 G := mul_le_mul_of_nonneg_left (projection_norm_mono weierstrass_coordinate_data.1 weierstrass_coordinate_data.2 G) h_loc_3802
  have m₁ : 1 ≤ m := by linarith [matrix_norm_nonneg y, mul_nonneg h_loc_3802 (matrix_norm_nonneg G)]
  have t₁ : ϱ * isi_100 G ≤ m := by linarith [matrix_norm_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left (gen_le_of_range_subset.trans t₁) infinite_place_bounds_1, mul_le_mul_of_nonneg_left t₁ infinite_place_bounds_1,
    mul_le_mul_of_nonneg_left (weight_add_degree_le.trans (show isi_100 y + ϱ * isi_100 G ≤ m by linarith)) infinite_place_bounds_1,
        mul_le_mul_of_nonneg_left (hκ.trans m₁) infinite_place_bounds_1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h_loc_23661 2) (sq_nonneg (ϱ : ℝ)),
    mul_le_mul_of_nonneg_left h_loc_2936 (by positivity : (0 : ℝ) ≤ 2 * ϱ), mul_nonneg infinite_place_bounds_1
        (zero_le_one.trans m₁)]
omit hA in
private theorem scale_cutoff_weight_bound : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (r : ℕ) (z : Fin (s.scale_cutoff_1 C₀ + 1) → A.M.F)
    (err : TupleClosureAxioms C₀ s.J → (Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)) → ℝ), (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 →
    (∀ i, scale_radius_condition (z i) (s.exists_rational_intertwiner_of_weight_vanishing 16) (r * s.exists_rational_intertwiner_of_weight_vanishing 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (field_sample_point ℚ ∘ σ) ∧
      isi_100 (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ 0) ^ 2 -
        (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ (field_sample_point ℚ i))) ≤ 1 ∧
      hol_101 (s.inu_100 1) fun p => err p σ ≤ 1 ∧ Function.Injective (field_sample_point (prime_field_alg_closure p.1) ∘ σ) ∧
        ∀ v, field_sample_point (prime_field_alg_closure p.1) (σ v) ≠ 0 := by
  filter_upwards [eventually_scale_cutoff_bounds h₀, eventually_le_scale_parameter 100, eventually_pos_and_antitone] with s sizes hl ⟨_, _, i₀, _⟩ r z err hr
      hz e₀ e₁
  obtain ⟨-, -, exi_138, prim⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : ∀ k : ℕ, s.lam ^ k * x ^ k = 1 := fun k => by
    rw [hx, ← mul_pow, mul_inv_cancel₀ l₀.ne', one_pow]
  have x₁ : x ≤ 1 / 100 := by rw [hx, inv_eq_one_div]; gcongr
  have exists_rational_intertwiner_of_weight_vanishing : (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) = x ^ 16 := by rw [hx]; exact coe_weight_eq l₀.le 16
  have h_loc_17853 : (r : ℝ) * x ^ 20 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg x₀.le 4)
    rw [exists_rational_intertwiner_of_weight_vanishing, xl] at this
    linarith [show (r : ℝ) * x ^ 20 = r * x ^ 16 * x ^ 4 by ring]
  have sq₁ : ((r : ℝ) * x ^ 20) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h_loc_17853
  have x₂ := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 10 by norm_num)
  have h_loc_22421 := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 12 by norm_num)
  have indexed_univariate_polynomial : x ^ 2 ≤ x / 100 := by nlinarith
  have small : (r : ℝ) * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2 ≤ x ^ 12 := by
    rw [exists_rational_intertwiner_of_weight_vanishing]; nlinarith [pow_pos x₀ 12, show (r : ℝ) * (x ^ 16) ^ 2 = r * x ^ 20 * x ^ 12 by ring]
  have r₁ : (r : ℝ) ≤ r ^ 2 ∧ (r : ℝ) ^ 2 ≤ r ^ 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h
      constructor <;> nlinarith
  have hν := zero_set_bounds_of_injective (ν := field_sample_point ℚ) (ι := Fin (s.scale_cutoff_1 C₀ + 1)) fun i j h =>
    Fin.ext (by simpa [field_sample_point] using h)
  rw [Fintype.card_fin, Nat.cast_succ] at hν
  have N₀ : (0 : ℝ) < s.scale_cutoff_1 C₀ + 1 := by positivity
  have h_loc_18741 : 0 < s.exists_rational_intertwiner_of_weight_vanishing 16 := by rw [← NNReal.coe_pos, exists_rational_intertwiner_of_weight_vanishing]; positivity
  have lo := paired_integral_second_moment A.mass h_loc_18741 hν (by rw [mul_one_div, div_le_one N₀]; exact exi_138) hz
  have norm_sq_mul_pow_le_sum_of_squares := AverageEstimates.expected_reduction_le hν (r := r)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : (Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)) → ℝ, ∀ σ, f₀ σ =
      isi_100 (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ 0) ^ 2 -
        (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ (field_sample_point ℚ i))) +
        weighted_moment A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ + AverageEstimates.reduction_of_canonical_height_hypotheses (field_sample_point ℚ) σ := ⟨_, fun _ => rfl⟩
  have h_loc_21291 : ∀ σ : Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1), 0 ≤ AverageEstimates.reduction_of_canonical_height_hypotheses (field_sample_point ℚ) σ := fun σ => by
    unfold AverageEstimates.reduction_of_canonical_height_hypotheses; split_ifs <;> norm_num
  have h_loc_6519 := fun σ => integral_bound_nonneg A.mass (ν := field_sample_point ℚ) (ϑ := s.exists_rational_intertwiner_of_weight_vanishing 16) (r := r) (z := z) σ
  have low : ∀ σ, -((r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16) ^ 2 ≤ f₀ σ := fun σ => by
    have : (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ (field_sample_point ℚ i))) ≤
        ((r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16) * ((r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16) :=
      Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans ((abs_bilinear_form_le_1 _ _).trans
        (mul_le_mul ((hz i).2.exists_uniform_weight_power_bound A.mass).1 (AverageEstimates.paired_integral_term_le A.mass σ _) (matrix_norm_nonneg _)
            (by positivity)))
    rw [hf₀]
    nlinarith [sq_nonneg (isi_100 (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r z σ 0)), h_loc_6519 σ, h_loc_21291 σ]
  have h_le_362 : (𝔼 σ, f₀ σ) ≤ 1 / 8 := by
    simp only [hf₀, Finset.expect_add_distrib] at lo ⊢
    have : 2 * (r : ℝ) ^ 2 * (1 / (s.scale_cutoff_1 C₀ + 1)) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_iff₀ N₀]; linarith [r₁.2]
    linarith [pow_le_of_le_one x₀.le (show x ≤ 1 by linarith) (show 12 ≠ 0 by norm_num)]
  have mean : hol_101 0 fun p => (𝔼 σ, (err p σ + 2 * tuple_support_weight (field_sample_point (prime_field_alg_closure p.1)) σ)) ≤ 6 * x ^ 12 :=
    hol_101.pri_100 le_rfl fun p => by
    have P₀ : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
    have hP : 16 * (r : ℝ) ^ 2 ≤ (p.1 : ℕ) * x ^ 12 := by
      have := mul_le_mul_of_nonneg_right (prim p).1 (pow_nonneg x₀.le 52)
      rw [mul_assoc, xl] at this
      refine le_of_mul_le_mul_right ?_ (pow_pos x₀ 40)
      linarith [show (r : ℝ) ^ 2 * x ^ 40 = (r * x ^ 20) ^ 2 by ring]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    refine add_le_add (e₁ p) (mul_le_mul_of_nonneg_left ((expect_tuple_support_weight_le (ν := field_sample_point (prime_field_alg_closure p.1))
      (integral_zero_set_bound_of_char (p.1 : ℕ) p.1.2.pos (by have := (prim p).2; omega)) (2 * r)).trans
      (?_ : _ ≤ x ^ 12 / 2)) zero_le_two) |>.trans (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ P₀ two_pos]
    push_cast
    linarith [r₁.1]
  obtain ⟨σ, h_ne_zero_819, hσ⟩ := hol_101.simultaneous_expectation_bound f₀ (fun σ p => err p σ + 2 * tuple_support_weight (field_sample_point (prime_field_alg_closure p.1)) σ) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg zero_le_two (tuple_support_weight_nonneg σ))) h_le_362 (i₀ 1)
        (pow_pos l₀ 10)
    (by positivity) mean
  rw [show s.lam ^ 10 * (6 * x ^ 12) = 6 * x ^ 2 by linear_combination (6 * x ^ 2) * xl 10] at h_ne_zero_819
  have good : Function.Injective (field_sample_point ℚ ∘ σ) := by
    by_contra h
    have : f₀ σ = 1 := by
      rw [hf₀]; simp [AverageEstimates.paired_integral_eq_zero A.mass h, AverageEstimates.term_eq_zero_of_not_injective_1 A.mass h, AverageEstimates.reduction_of_canonical_height_hypotheses, h]
    linarith
  refine ⟨σ, good, by linarith [hf₀ σ, h_loc_6519 σ, h_loc_21291 σ], hσ.mono (add_zero _).le fun p hp => ?_⟩
  have hp' : err p σ + 2 * tuple_support_weight (field_sample_point (prime_field_alg_closure p.1)) σ ≤ 1 := hp.trans (by
    rw [show s.inu_100 1 = x by rw [hx]; exact pow_one _, div_le_one x₀, exists_rational_intertwiner_of_weight_vanishing,
      div_eq_mul_one_div _ (s.lam ^ 10), show 1 / s.lam ^ 10 = x ^ 10 by
      rw [hx, inv_pow, one_div]]
    nlinarith [mul_le_of_le_one_left (sq_nonneg x) sq₁, show ((r : ℝ) * x ^ 16) ^ 2 * x ^ 10 =
      (r * x ^ 20) ^ 2 * x ^ 2 by ring])
  have := tuple_support_weight_nonneg (ν := field_sample_point (prime_field_alg_closure p.1)) σ
  exact ⟨by linarith [e₀ p σ], injective_nonzero_of_support_weight_lt_one (ν := field_sample_point (prime_field_alg_closure p.1)) (by linarith [e₀ p σ])⟩
set_option maxHeartbeats 800000 in
theorem exists_successor_arithmetic_bound (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j :
    ℕ), j < n →
    ∀ (B : modular_scale_family s n C₀ j) (G y : A.M.F) (R D ε : ℝ), SupportedRationalLift d 𝒮 B G (s.eval_append_rename_right a) (s.lam ^ c) → RationalShadowApproximation d 𝒮
        B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → isi_100 y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ RationalShadowApproximation d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.eval_append_rename_right
        a') ∧
      isi_100 y' ^ 2 ≤ isi_100 y ^ 2 - Ψ + s.eval_append_rename_right a' * s.lam ^ 2 ∧ TranslatedFrame B y G (s.eval_append_rename_right a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := eventually_exists_uniform_filtration_bound hA h₀ c
  obtain ⟨C₂, proj⟩ := exists_eventual_scale_bound (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 42 + 1, ?_⟩
  filter_upwards [label, proj, scale_cutoff_weight_bound h₀, eventually_tuple_closure_bound n h₀ a', residue_coordinate_scale_bound hA h₀, eventually_arithmetic_family_estimate hA h₀
      (a' + 1) c
    (by omega), eventually_scale_cutoff_bounds h₀, eval_threshold_atom 40, aeval_bind_of_aeval_eq 200 1, eventually_mul_pow_le_scale 1 (C₁ + C₂ + 42), eventually_le_scale 4, eventually_scale_multiple_le 6 a',
    eventually_one_le_scaled_weight (a' + 1), eventually_weighted_shift_le 40 0 a', eventually_pos_and_antitone] with s label proj nodes loc fiber_card_prod_le_card_fin mab_100 sizes ht
        hl blo_104 h_arg_1578 hti one hE
    ⟨e₀, anti, i₀, h_arg_14733⟩ 𝒮 j hj B G y R D ε hG hy hR hD hε hny
  rw [pow_one] at hl
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : x * s.lam = 1 := by rw [hx, inv_mul_cancel₀ l₀.ne']
  have integer_matrix_certificate_spec : ∀ k, s.inu_100 k = x ^ k := fun k => by rw [hx]; rfl
  have x₈ : x ≤ 1 / 8000 := by
    linarith [mul_le_mul_of_nonneg_left (show 8000 ≤ s.lam by linarith) x₀.le]
  have x₁ : ∀ k, k ≠ 0 → x ^ k ≤ x := fun k => pow_le_of_le_one x₀.le (by linarith)
  have x₃ : x ^ 16 ≤ x ^ 2 / 8000 := by
    linarith [pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 3 ≤ 16 by norm_num),
      mul_le_mul_of_nonneg_right x₈ (sq_nonneg x)]
  have indexed_univariate_polynomial := mul_le_mul_of_nonneg_left x₈ x₀.le
  have h_le_1661 : 40 * s.eval_append_rename_right (a' + 1) ≤ s.eval_append_rename_right a' := by simpa using hE
  have h_loc_20867 := mul_le_mul_of_nonneg_right hti l₀.le
  rw [integer_matrix_certificate_spec, pow_one, mul_assoc, xl] at h_loc_20867
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ (by linarith) h
  have lt : 160 ≤ s.lam * s.t := by nlinarith
  have h_loc_3118 : (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) ≤ 2 * s.lam := twisted_pairing_le l₀.le (by linarith)
  have t₁ : s.inu_100 1 ≤ 1 / 8000 := by rw [integer_matrix_certificate_spec, pow_one]; exact x₈
  have h_loc_6905 : s.inu_100 16 ≤ s.inu_100 1 := h_arg_14733 (by norm_num)
  have h_le_2135 : s.inu_100 21 ≤ s.inu_100 1 := h_arg_14733 (by norm_num)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have h_loc_338 : (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 := by
    have : s.lam ^ 3 * 5 ≤ s.lam ^ 4 := by
      rw [show s.lam ^ 4 = s.lam ^ 3 * s.lam by ring]; gcongr; linarith
    nlinarith [hz.high, one_le_pow₀ (n := 3) (show 1 ≤ s.lam by linarith), exists_uniform_valuation_bound_of_is_algebraic (show 2 ≤ 3
        by norm_num)]
  obtain ⟨b, hb, g_of_lefschetz_and_symmetric_operators⟩ := (hy.shadow.eve_100 hG.lift).eve_100 hz.red
  have pick : ∀ p : TupleClosureAxioms C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (e : (Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ e σ) ∧ (𝔼 σ, e σ) ≤ 5 * r * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ b →
      filtration_level_condition u (R + 2 * s.lam * s.t) ∧ HomogeneousMonomialCircuit (𝒮 p).T j (ε * s.lam + s.eval_append_rename_right a' * s.lam) (transport_along_observable B.X (filtration_level_condition_bounded_filtration_map
          B.X u)) ∧
        ∀ σ, Function.Injective (field_sample_point (prime_field_alg_closure p.1) ∘ σ) →
          dist (paired_integral_term (A.res p.1).mass (field_sample_point _) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => B.g (i + 1) • A.map_105 p.1 z₀)
              σ 0)
            ((𝒮 p).exi_102 u) ≤ √(e σ) + (ε * s.lam + nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * s.eval_append_rename_right (a' + 1) + 3 * s.inu_100 16) +
                1) := fun p => by
    by_cases hp : p.1.1 ∈ b
    · exact ⟨0, 0, fun _ => le_rfl,
        by simp only [Pi.zero_apply, Finset.expect_const_zero]; positivity,
        fun h => (h hp).elim⟩
    obtain ⟨⟨⟨yo, sh, weierstrass_invariants_and_torsion_mem, d⟩, lift⟩, red⟩ := g_of_lefschetz_and_symmetric_operators p hp
    have n₁ := cone_norm_le_add_dist ((𝒮 p).exi_102 (yo B.X)) (A.map_105 p.1 y)
    rw [((𝒮 p).projection_preserves_invariants _).2, (residue_map_preserves_invariants p.1 y).2, dist_comm] at n₁
    obtain ⟨u, e, e₀, e₁, h⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * s.eval_append_rename_right (a' + 1) + 3 * s.inu_100 16) r _ sh weierstrass_invariants_and_torsion_mem
      (by nlinarith [mul_le_mul_of_nonneg_right hε l₀.le,
            mul_nonneg (sub_nonneg.2 ht) (mul_nonneg (by linarith : (0 : ℝ) ≤ s.t) l₀.le)])
      hz.low h_loc_338 ((scale_radius_map_residue p.1).2 hz.relation_term_weight) fun E hE => by
        rw [EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul]
        have box := dist_translate_scaled_sum (A.map_105 p.1 y) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 G) ((𝒮 p).exi_102 (yo B.X))
          (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • (𝒮 p).exi_102 ((𝒮 p).T.G j E))
        rw [MetricCone.dist_smul_smul] at box
        exact ((dist_triangle _ _ _).trans (add_le_add red (box.trans (add_le_add d
          (mul_le_mul_of_nonneg_left (lift E hE) (NNReal.coe_nonneg _)))))).trans_eq (by ring)
    exact ⟨u, e, e₀, e₁, fun _ => h⟩
  choose u err h_arg_765 e₁' sh using pick
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err h_loc_338 (fun i => (filtration_conditions_smul
      _).2 hz.relation_term_weight)
    h_arg_765 e₁'
  have hC₁ := exists_uniform_valuation_bound_of_is_algebraic (show C₁ ≤ C₁ + C₂ + 42 by omega)
  have h₄₂ := exists_uniform_valuation_bound_of_is_algebraic (show 42 ≤ C₁ + C₂ + 42 by omega)
  obtain ⟨fin, h_arg_9490, fib⟩ := fiber_card_prod_le_card_fin r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.relation_term_weight h_loc_338
      (by nlinarith [hz.ht]) inj
  have h_loc_18741 : 0 < s.exists_rational_intertwiner_of_weight_vanishing 16 := by rw [← NNReal.coe_pos, coe_weight_eq l₀.le]; exact i₀ 16
  have h_loc_21451 := paired_integral_projection_eq A.mass (z := fun i : Fin (s.scale_cutoff_1 C₀ + 1) => B.g (i + 1) • z₀) h_loc_18741 inj z₀
      hz.relation_term_weight
    (fun i a => by
      have e := congrArg Mri_100.mul_volume_ball_le_lintegral_of_circle_average (residual_step_smul (B.g (i + 1)) z₀ a)
      rwa [NormalizedMeasureAction.smul_eq_left_mul_matrix (y := Mri_100.algebraic_independent_of_adjoin_eq_top (z₀.step a)), NormalizedMeasureAction.projection_coloring_invariant, Mri_100.residual_total_eq_val,
          Mri_100.residual_total_eq_val] at e) 0
  have hpos := paired_integral_pairing_eq A.mass (z := fun i : Fin (s.scale_cutoff_1 C₀ + 1) => B.g (i + 1) • z₀) h_loc_18741 inj z₀ (filtration_level_condition_bounded_filtration_map
      B.Y G)
    hz.relation_term_weight (fun i a => by conv_lhs => rw [residual_step_smul, ← bounded_filtration_map_mem B.Y G _ (B.directional_valuation (i + 1)), bilinear_form_smul_invariant_1]) 0
  have wed_100 := IsRat.exists_maximal_ideal_of_valuation hA fin (paired_integral_filtration_level A.mass σ 0)
  have h_loc_9708 := even_moment_orbit_estimate (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i : Fin (s.scale_cutoff_1 C₀ + 1) => B.g (i + 1)) z₀ σ
  dsimp only at h_loc_9708
  set ξ := paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i : Fin (s.scale_cutoff_1 C₀ + 1) => B.g (i + 1) • z₀) σ
  have m₀ : |(ξ 0).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * s.inu_100 16 := by rw [h_loc_21451]; exact hz.mean
  have nu : isi_100 (ξ 0) ≤ s.lam ^ 4 := (AverageEstimates.paired_integral_term_le A.mass σ 0).trans h_loc_338
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = 𝔼 i : Fin (s.scale_cutoff_1 C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (field_sample_point ℚ i)) ^ 2 :=
      ⟨_, rfl⟩
  obtain ⟨w, hw, h_mem_432, hwP⟩ := proj 𝒮 B.X _ _ _ u
    (uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound _ _ _) (s.two_le_homogeneous_vanishing_bound _ _ _))).1.1 wed_100 (by
      have : s.lam ^ 4 * 2 ≤ s.lam ^ 5 := by
        rw [show s.lam ^ 5 = s.lam ^ 4 * s.lam by ring]; gcongr; linarith
      linarith [exists_uniform_valuation_bound_of_is_algebraic (show 5 ≤ 16 by norm_num), one_le_pow₀ (n := 4) (show 1 ≤ s.lam by linarith)])
    (by nlinarith [hz.ht])
  refine ⟨w, Ψ, hΨ ▸ Finset.expect_nonneg fun i _ => sq_nonneg _, ⟨hw.mono (by linarith [hz.high])
      ?_,
    (Had_100.dist_proj_le ((box_cone_and_is_closed_of_bounded_parameters B.X).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters B.X).2) w (bounded_filtration_map_mem B.X _)).trans
      (h_mem_432.trans (h_arg_14733 (by norm_num))), ?_⟩, ?_, ?_⟩
  · linarith [hz.ht, exists_uniform_valuation_bound_of_is_algebraic (show C₂ ≤ C₁ + C₂ + 42 by omega), pow_succ s.lam (C₁ + C₂ + 42),
      mul_le_mul_of_nonneg_left (show 3 ≤ s.lam by linarith) (pow_nonneg l₀.le (C₁ + C₂ + 42))]
  · refine ((hol_101.eve_100 ⟨b, hb, sh⟩ hwP).eve_100 (good.eve_100 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨⟨⟨weierstrass_invariants_and_torsion_mem, exists_weighted_intertwiner, mab_100⟩, hw'⟩, ⟨h_arg_7235, h_arg_6703, nz⟩, h_arg_9859⟩ := hp
    have transformed_chart_value : transport_along_observable B.X (filtration_level_condition_bounded_filtration_map B.X (u p)) B.X = filtration_level_condition_bounded_filtration_map B.X (u p) := by
      unfold transport_along_observable
      split_ifs with h
      exacts [bounded_filtration_map_mem B.X (u p) _ h.choose_spec, rfl]
    refine ⟨transport_along_observable B.X (filtration_level_condition_bounded_filtration_map B.X (u p)), by rw [add_mul]; exact exists_weighted_intertwiner,
      by rw [transformed_chart_value]; exact (filtration_level_condition.filtration_level_condition_bounded_filtration_map B.X weierstrass_invariants_and_torsion_mem).mono (by nlinarith), ?_⟩
    rw [transformed_chart_value]
    have d₂ := h_arg_9859 h_arg_6703 0 fun v h => nz v (by rw [← h, Nat.cast_zero])
    simp only [Nat.cast_zero] at d₂
    have := (dist_triangle4 _ _ _ _).trans (add_le_add_three ((dist_map_to_residue_field_le p.1 (ξ 0).exists_maximal_ideal_of_valuation (ξ 0)).trans
      ((dist_normalized_eq_abs_shift _).trans_le m₀)) d₂ (mab_100 σ h_arg_6703))
    linarith [Real.sqrt_le_one.mpr h_arg_7235, mul_le_mul_of_nonneg_right h_loc_3118 (e₀ (a' + 1)).le,
      mul_le_mul_of_nonneg_left h_le_1661 l₀.le]
  ·
    have h_le_391 := (hG.rat.range.exists_uniform_weight_power_bound A.mass).1
    have wedge_derivative_formula := box_approximation_bound B (s.two_le_homogeneous_vanishing_bound _ _ _) (s.two_le_homogeneous_vanishing_bound _ _ _) hy.rat.mean hG.rat.mean hy.dist_map_le
      (mab_100 𝒮 j hj B G hG) hG.off (hz.mab_100.trans (by rw [integer_matrix_certificate_spec, integer_matrix_certificate_spec]; linarith [sq_nonneg x])) hpos
      (by rw [h_loc_21451, integer_matrix_certificate_spec]; exact hz.mean.trans (by rw [integer_matrix_certificate_spec]; linarith [sq_nonneg x]))
          (by rw [integer_matrix_certificate_spec]; linarith) le_rfl
    have h_loc_12123 : isi_100 w ≤ isi_100 (filtration_level_condition_bounded_filtration_map B.X (ξ 0)) + 3 * s.inu_100 16 := by
      linarith [cone_norm_le_add_dist w (filtration_level_condition_bounded_filtration_map B.X (ξ 0)), dist_triangle w (filtration_level_condition_bounded_filtration_map B.X (ξ 0).exists_maximal_ideal_of_valuation) (filtration_level_condition_bounded_filtration_map B.X (ξ
          0)),
        (dist_filtration_map_le_2 B.X (ξ 0).exists_maximal_ideal_of_valuation (ξ 0)).trans_eq (dist_normalized_eq_abs_shift (ξ 0))]
    have measure_element : isi_100 (filtration_level_condition_bounded_filtration_map B.X (ξ 0)) ≤ s.lam ^ 4 := (projection_norm_mono (box_cone_and_is_closed_of_bounded_parameters B.X).1 (box_cone_and_is_closed_of_bounded_parameters B.X).2
        _).trans nu
    have T₁ := mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) h_loc_3118 2)
      (show (3 * s.eval_append_rename_right (a' + 1)) ^ 2 ≤ s.eval_append_rename_right (a' + 1) / 4 by
        nlinarith [e₀ (a' + 1), anti (Nat.zero_le a'), show s.eval_append_rename_right 0 = 1 from pow_zero _]) (sq_nonneg
            _) (by positivity)
    have m₁ : isi_100 y + nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * isi_100 G + 1 ≤ 4 * s.t * s.lam + 2 * s.lam + 1 := by
      linarith [mul_le_mul h_loc_3118 h_le_391 (matrix_norm_nonneg G) (by linarith : (0 : ℝ) ≤ 2 * s.lam)]
    have T₂ : 20 * s.inu_100 2 * (isi_100 y + nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * isi_100 G + 1) ≤ 1 := by
      rw [integer_matrix_certificate_spec]
      have e : x ^ 2 * (4 * s.t * s.lam + 2 * s.lam + 1) = 4 * (x * s.t) + 2 * x + x ^ 2 := by
        linear_combination (4 * s.t * x + 2 * x) * xl
      linarith [mul_le_mul_of_nonneg_left m₁ (sq_nonneg x), mul_le_mul_of_nonneg_left hl x₀.le]
    have T₃ : s.inu_100 16 * isi_100 (filtration_level_condition_bounded_filtration_map B.X (ξ 0)) ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left measure_element (pow_nonneg x₀.le 16)
      rw [show x ^ 16 * s.lam ^ 4 = x ^ 12 * (x * s.lam) ^ 4 by ring, xl, one_pow, mul_one, ← integer_matrix_certificate_spec]
          at this
      linarith [x₁ 12 (by norm_num)]
    have h_loc_6573 := mul_le_mul one (show 1 ≤ s.lam by linarith) zero_le_one (by linarith)
    have h_le_7547 : s.inu_100 16 ^ 2 ≤ 1 := pow_le_one₀ (by rw [integer_matrix_certificate_spec]; positivity) (by linarith)
    linarith [pow_le_pow_left₀ (matrix_norm_nonneg _) h_loc_12123 2, mul_le_mul_of_nonneg_right h_le_1661 (sq_nonneg
        s.lam),
      show Ψ ≤ isi_100 z₀ ^ 2 - isi_100 (ξ 0) ^ 2 + 2 by rw [hΨ, h_loc_9708]; linarith [Q₁]]
  · refine (hz.red.eve_100 (good.eve_100 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨red, ⟨-, h_arg_6703, -⟩, h_arg_9859⟩ := hp
    obtain ⟨lie_102, -, -, prim⟩ := sizes r h_loc_338
    have := multiplicative_character_specialization p.1 (k := 2 * r) ((Nat.cast_le (α := ℝ)).1 (by
      push_cast; linarith [(prim p).1, exists_uniform_valuation_bound_of_is_algebraic (show 20 ≤ 52 by norm_num)])) (prim p).2 B.g_add z₀ ξ _
      (field_sample_point (prime_field_alg_closure p.1) ∘ σ) (h_arg_9859 h_arg_6703)
    rw [← hΨ] at this
    refine (dist_triangle4 _ (B.g p.1 • A.map_105 p.1 z₀) (A.map_105 p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.map_105 p.1 z₀)]
    linarith
end Ari_102.PrimeLocalAnalysis
