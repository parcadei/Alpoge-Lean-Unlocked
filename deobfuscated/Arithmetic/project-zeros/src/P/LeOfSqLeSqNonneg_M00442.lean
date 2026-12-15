module
public import P.WittGaloisParameters_M21911
public import P.GaloisFieldMeasureCondition_M09036
public import P.EquivariantResidueCondition_M80840
public import P.ConePairingEq_M89077
public import P.PairingActionInvariant_M21962
public import P.ResidueAlgebraMapMul_M37888
public import P.UniformizationOfEncodingBounds_M69489
public import P.MemRealSliceIff_M14346
public import P.AbsSqSubSqLe_M70639
public import P.SiegelUniformizationApply_M10850
public import P.ProjectionSumEqZero_M98436
public import P.UniformizationOfLt_M24775
public import P.UniformBasisCoordinates_M00621
public import P.ScaleYNonneg_M11952
public import P.FiniteBallConditionOfLe_M17259

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.NumberFieldMeasure_9
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_prime_compatibility_mono {w : Quantitative_1.FlatUltrafilterModel L} {G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset} {c c' : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {p₀ : PadicComplexValuation L}
    {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)} (hc : c ≤ c') (h : GaloisPrimeCompatibility w G c' sc g p₀ scaled_pair_sum) : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  obtain ⟨⟨⟨⟨he, h_mem_1684⟩, hW⟩, h_mem_374⟩, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156⟩ := h
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  refine ⟨⟨⟨⟨le_trans he ?_, h_mem_1684⟩, AdmissibleScale.finite_ball_condition_of_le hW hT hc⟩, com_125.Field.Quantitative_1.FlatUltrafilterModel.finite_ball_scale_bound.finite_ball_condition_of_le w h_mem_374 hT hc⟩,
    h2, h3, h4, h5, le_trans (pow_le_pow_right₀ hT hc) abv_100, h7, h_loc_9582, ?_, hlo_156⟩
  · exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_2083 hc) (pow_nonneg sc.scale_y_nonneg_1 _)) h_loc_102

theorem fixed_tripotent_equivariance {h : MaskedCoefficientBounds L} {cp : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} (S : EquivariantResidueModel h cp p) {y y' : h.W.M.F}
    (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hy' : y'.mul_volume_ball_le_lintegral_of_circle_average = 0) {t₀ : ℝ≥0} (ht : 0 < t₀) {w : ℝ}
    (hw : dist (S.exists_fixed_tripotent_of_idempotent (t₀ • y)) (S.exists_fixed_tripotent_of_idempotent (t₀ • y')) ≤ w) :
    dist (S.dist_le_of_rare_residue_error y) (S.dist_le_of_rare_residue_error y') ^ 2 ≤ (isi_100 y + isi_100 y') * (w + 2) / t₀ := by
  have h1 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.residue_map_dist_bound S.res hy hy' ht hw
  have h2 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.residue_map_dist_bound S.res hy' hy ht (w := w) (by rw [dist_comm]; exact hw)
  have h3 : dist (S.dist_le_of_rare_residue_error y) (S.dist_le_of_rare_residue_error y') = dist (S.dist_le_of_rare_residue_error y') (S.dist_le_of_rare_residue_error y) := dist_comm _ _
  have e : (isi_100 y + isi_100 y') * (w + 2) / (t₀ : ℝ) =
      (2 * isi_100 y * (w + 2) / t₀ + 2 * isi_100 y' * (w + 2) / t₀) / 2 := by ring
  change dist (S.dist_le_of_rare_residue_error y) (S.dist_le_of_rare_residue_error y') ^ 2 ≤ isi_100 y' ^ 2 - isi_100 y ^ 2 + 2 * isi_100 y * (w + 2) / t₀ at h1
  change dist (S.dist_le_of_rare_residue_error y') (S.dist_le_of_rare_residue_error y) ^ 2 ≤ isi_100 y ^ 2 - isi_100 y' ^ 2 + 2 * isi_100 y' * (w + 2) / t₀ at h2
  rw [e]; rw [← h3] at h2; linarith

theorem bilinear_form_inv_smul {X : Type} [MetricSpace X] [MetricCone X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X] (g : residue_coordinate_space)
    (a b : X) (ha : isi_100 (g⁻¹ • a) = isi_100 a) (hb : isi_100 (g • b) = isi_100 b) : matrix_family_bilinear_form (g⁻¹ • a) b = matrix_family_bilinear_form a (g • b) := by
  have hd : dist (g⁻¹ • a) b = dist a (g • b) := by
    rw [← dist_smul g (g⁻¹ • a) b, smul_inv_smul]
  unfold matrix_family_bilinear_form; rw [ha, hb, hd]

theorem scaled_pair_difference_bound (k : ℕ) {Z T n e β x x' w : ℝ} (int_109 : 100 ≤ Z) (hT : Z ^ (2 * k + 20) ≤ T) (form_nonneg_of_mem : 0 ≤ n)
    (hn : n ≤ Z ^ 3) (he0 : 0 ≤ e) (he : e ≤ 1 / T) (hβ : T ≤ β) (hx0 : 0 ≤ x) (hx : x ≤ Z ^ 4) (h_loc_24277 : 0 ≤ x')
    (hx' : x' ≤ Z ^ 4) (hw0 : 0 ≤ w) (hw : w ≤ 2 * n * β / T + 20 * n * e * β) :
    (x + x') * (w + 2) / β ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
  have map_zeta_ratio : (1 : ℝ) ≤ Z := by linarith
  have h_diff : (0 : ℝ) < Z := by linarith
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_ne_zero_1056 : 0 < β := lt_of_lt_of_le adj_101 hβ
  have h_loc_23581 : (1 : ℝ) ≤ Z ^ 3 := one_le_pow₀ map_zeta_ratio
  have hq : (w + 2) / β ≤ 24 * Z ^ 3 / T := by
    rw [div_le_div_iff₀ h_ne_zero_1056 adj_101]
    have h1 : w * T ≤ 2 * n * β + 20 * n * e * β * T := by
      calc w * T ≤ (2 * n * β / T + 20 * n * e * β) * T := mul_le_mul_of_nonneg_right hw adj_101.le
        _ = 2 * n * β + 20 * n * e * β * T := by rw [add_mul, div_mul_cancel₀ _ adj_101.ne']
    have h2 : e * T ≤ 1 := (le_div_iff₀ adj_101).1 he
    have h3 : n * β * (e * T) ≤ n * β * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg form_nonneg_of_mem h_ne_zero_1056.le)
    have h5 : n * β ≤ Z ^ 3 * β := mul_le_mul_of_nonneg_right hn h_ne_zero_1056.le
    have abv_100 : β ≤ Z ^ 3 * β := le_mul_of_one_le_left h_ne_zero_1056.le h_loc_23581
    nlinarith
  have h_loc_7837 : (48 : ℝ) ≤ Z ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by norm_num) int_109 3
    norm_num at this; linarith
  calc (x + x') * (w + 2) / β = (x + x') * ((w + 2) / β) := mul_div_assoc _ _ _
    _ ≤ (2 * Z ^ 4) * (24 * Z ^ 3 / T) :=
        mul_le_mul (by linarith) hq (div_nonneg (by linarith) h_ne_zero_1056.le) (by positivity)
    _ = 48 * Z ^ 7 / T := by ring
    _ ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
        rw [div_le_iff₀ adj_101, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 48 * Z ^ 7 * Z ^ ((k + 5) * 2) = 48 * Z ^ (2 * k + 17) := by ring
          _ ≤ Z ^ 3 * Z ^ (2 * k + 17) := mul_le_mul_of_nonneg_right h_loc_7837 (by positivity)
          _ = Z ^ (2 * k + 20) := by ring
          _ ≤ T := hT

theorem perturbation_le_inv_pow_third (k : ℕ) {Z δ a b : ℝ} (int_109 : 100 ≤ Z) (hδ : δ = (Z ^ (k + 5))⁻¹) (ha0 : 0 ≤ a) (ha : a ≤ Z)
    (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb : b ≤ Z ^ 4) : (2 * δ) * (a + 2 * b + 2 * δ) ≤ (Z ^ k)⁻¹ / 3 := by
  have map_zeta_ratio : (1 : ℝ) ≤ Z := by linarith
  have h_diff : (0 : ℝ) < Z := by linarith
  rw [hδ, pow_add, mul_inv]
  set u := (Z ^ k)⁻¹ with hu
  set v := (Z ^ 5)⁻¹ with wed_100
  have hu0 : 0 < u := by positivity
  have height_cons_one_le_sum : 0 < v := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ map_zeta_ratio)
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ map_zeta_ratio)
  have h_le_5155 : u * v ≤ 1 := mul_le_one₀ hu1 height_cons_one_le_sum.le hv1
  have h_loc_478 : Z ≤ Z ^ 4 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have h2 : (2 : ℝ) ≤ Z ^ 4 := le_trans (by linarith) h_loc_478
  have hs : a + 2 * b + 2 * (u * v) ≤ 4 * Z ^ 4 := by linarith
  have h_le_4431 : v * Z ^ 5 = 1 := inv_mul_cancel₀ (by positivity)
  have h_loc_8470 : v * Z ^ 4 * Z = 1 := by rw [← h_le_4431]; ring
  have h_le_6369 : 0 ≤ v * Z ^ 4 := by positivity
  have h_le_5965 : v * Z ^ 4 ≤ 1 / 100 := by nlinarith [mul_nonneg h_le_6369 (sub_nonneg.2 int_109)]
  calc 2 * (u * v) * (a + 2 * b + 2 * (u * v)) ≤ 2 * (u * v) * (4 * Z ^ 4) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * u * (v * Z ^ 4) := by ring
    _ ≤ 8 * u * (1 / 100) := mul_le_mul_of_nonneg_left h_le_5965 (by positivity)
    _ ≤ u / 3 := by linarith

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.NumberFieldMeasure_9

namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.NumberFieldMeasure_9
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_sq_le_sq_nonneg_1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ t ^ 2) : x ≤ t := by
  nlinarith

theorem local_test_sum_le {E : BlowupSequenceOpenCover L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.cone_sum_le_add _ _).trans (add_le_add le_rfl ih)

theorem character_sum_size_le {E : BlowupSequenceOpenCover L} (n : ℕ) (u : ℕ → E.w.W.M.F) {Z : ℝ}
    (hu : ∀ k < n, isi_100 (u k) ≤ Z) : isi_100 (prime_power_fiber_scaling_finset_sum (Finset.range n) u) ≤ n * Z := by
  refine (local_test_sum_le _ _).trans ?_
  have := Finset.sum_le_card_nsmul (Finset.range n) (fun k => isi_100 (u k)) Z
    (fun k hk => hu k (Finset.mem_range.mp hk))
  simpa [Finset.card_range, nsmul_eq_mul] using this

theorem residue_error_size_eq (E : BlowupSequenceOpenCover L) (g : residue_coordinate_space) (x : E.w.W.M.F) : isi_100 (g • E.S.dist_le_of_rare_residue_error x) = isi_100 (E.S.dist_le_of_rare_residue_error x) := by
  rw [← ExtendedRiemannHypothesis_1.EquivariantResidueModel.compatible_valuation_smul (S := E.S) g x, ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value, ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value,
    com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.ArithmeticIntegration_2.prime_local_test_smul]

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.NumberFieldMeasure_9

namespace ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.PositiveDefiniteLatticeData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtered_submodule_uniform_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r F → ∀ h_loc_20758 : ℕ, cF ≤ h_loc_20758 → ∀ (K : WittGaloisParameters E m r F h_loc_20758) (j : Fin 2),
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (galois_weight_sum_1 E.ℛ K.G K.C.frame_vanishing_and_independence)) (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω))) - (E.Z ^ k)⁻¹ / 3 ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence)) (K.g j • (E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)))) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ExtendedRiemannHypothesis_1.GaloisAction.exists_equivariant_residue_bound hH
  obtain ⟨valuation_det_le_of_span, hb⟩ := ExtendedRiemannHypothesis_1.GaloisAction.exists_integral_basis_bound (L := L) c₀
  obtain ⟨cs, hs⟩ := ExtendedRiemannHypothesis_1.GaloisAction.exists_galois_basis_bound (L := L) c₀
  obtain ⟨cn, hn⟩ := BlowupSequenceOpenCover.exists_uniform_different_bound_1 (L := L)
  refine ⟨max cn (2 * k + 20), max valuation_det_le_of_span cs, ?_⟩
  intro E hE m r F hm1 h_loc_17113 hmn hr1 h_linIndep_34 hch h_loc_20758 hcF K j
  have h_loc_1323 := hn E (hE.mono (le_max_left _ _))
  have h_loc_852 := hE.mono (le_max_right _ _)
  have hZT : E.Z ^ (2 * k + 20) ≤ E.sc.T := h_loc_852.2.1
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) ≤ E.Z := by linarith
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_mem_2083 : E.sc.T ≤ E.g.β := by
    have h1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
    exact (le_self_pow₀ pol_110 (by omega)).trans E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have hnr : (K.G.n : ℝ) ≤ E.Z ^ 3 := by rw [K.n_eq]; exact h_linIndep_34
  have form_nonneg_of_mem : (0 : ℝ) ≤ K.G.n := Nat.cast_nonneg _
  have h_mem_1067 : ∀ i ≤ K.G.n, galois_weight_type.power_series_evaluation_condition E.g m (K.C.frame_vanishing_and_independence i) := by
    intro i hi
    rw [K.frame_eq_eigenvalue_data i hi]
    have hir : i ≤ r := K.n_eq ▸ hi
    exact ExtendedRiemannHypothesis_1.NumberFieldMeasures.power_series_condition_of_eigenvalue E ⟨F, ⟨hch.1, fun j hj => hch.2.1 j (by omega),
      fun j hj => hch.2.2 j (by omega)⟩, rfl⟩
  have hXm : ∀ i < K.G.n, (E.ℛ.pow_100 (K.C.frame_vanishing_and_independence (K.G.n - i)) (K.G.MonotoneOrbitBounds i) (K.G.X i)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      isi_100 (E.ℛ.pow_100 (K.C.frame_vanishing_and_independence (K.G.n - i)) (K.G.MonotoneOrbitBounds i) (K.G.X i)) ≤ E.Z := by
    intro i hi
    have hu := com_125.Field.IntegralBasisPrimeParameters.ArithmeticGaloisAction_1.ResidueFieldReduction.uniformization_of_lt K.G hi
    have ht := K.inertia_action_of_finite_order (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).1
    refine ⟨mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (E.ℛ.preserved_under_nonneg_shift _ ht ha hu), NumberFieldMeasure_9.le_of_sq_le_sq_nonneg_1 (matrix_norm_nonneg _) h_diff ?_⟩
    exact h_loc_1323 m _ _ _ ⟨hm1, hmn, h_loc_17113, h_mem_1067 _ (Nat.sub_le _ _), ha⟩ hu
  have weight_le : ∀ i < K.G.n, (E.ℛ.pow_100 (K.C.frame_vanishing_and_independence (K.G.n - i)) (K.G.M i)
      (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M i) (K.G.exi_138 i ω))).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      isi_100 (E.ℛ.pow_100 (K.C.frame_vanishing_and_independence (K.G.n - i)) (K.G.M i) (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M i) (K.G.exi_138 i ω))) ≤ E.Z := by
    intro i hi
    have hu := K.G.uniform_basis_coordinates hi.le
    have ht := K.inertia_action_of_finite_order (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).2
    refine ⟨mem_polar_cone_1.mul_volume_ball_le_lintegral_of_circle_average (E.ℛ.preserved_under_nonneg_shift _ ht ha hu), NumberFieldMeasure_9.le_of_sq_le_sq_nonneg_1 (matrix_norm_nonneg _) h_diff ?_⟩
    exact h_loc_1323 m _ _ _ ⟨hm1, hmn, h_loc_17113, h_mem_1067 _ (Nat.sub_le _ _), ha⟩ hu
  set X := galois_weight_series E.ℛ K.G K.C.frame_vanishing_and_independence with h_loc_21112
  set TorsionUniformization_1 := galois_weight_sum_1 E.ℛ K.G K.C.frame_vanishing_and_independence with h_arg_4920
  set frame_residual := E.commute_or_bounded_common_multiple (E.exists_multiple_of_eigenvalue_mem (F r)) (K.G.M 0) (fun ω => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (K.G.M 0) (K.G.exi_138 0 ω)) with hy0
  have h_loc_24386 : X.mul_volume_ball_le_lintegral_of_circle_average = 0 := com_125.Field.Quantitative_1.FlatUltrafilterModel.projection_sum_eq_zero_1 E.w _ _ fun i hi => (hXm i (Finset.mem_range.mp hi)).1
  have hB0 : TorsionUniformization_1.mul_volume_ball_le_lintegral_of_circle_average = 0 := com_125.Field.Quantitative_1.FlatUltrafilterModel.projection_sum_eq_zero_1 E.w _ _ fun i hi => (weight_le i (Finset.mem_range.mp hi)).1
  have h_loc_22134 : isi_100 X ≤ E.Z ^ 4 := by
    refine (NumberFieldMeasure_9.character_sum_size_le (E := E) _ _ fun i hi => (hXm i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr h_diff
      _ = E.Z ^ 4 := by ring
  have h_le_952 : isi_100 TorsionUniformization_1 ≤ E.Z ^ 4 := by
    refine (NumberFieldMeasure_9.character_sum_size_le (E := E) _ _ fun i hi => (weight_le i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr h_diff
      _ = E.Z ^ 4 := by ring
  have h_loc_20450 : isi_100 frame_residual ≤ E.Z := by
    have hr0 : 0 < K.G.n := by rw [K.n_eq]; omega
    have hu := K.G.uniform_basis_coordinates (Nat.zero_le K.G.n)
    have ha := (K.adm 0 hr0).2
    rw [hy0, BlowupSequenceOpenCover.commute_or_bounded_common_multiple, ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value]
    refine NumberFieldMeasure_9.le_of_sq_le_sq_nonneg_1 (matrix_norm_nonneg _) h_diff ?_
    exact h_loc_1323 m _ _ _ ⟨hm1, hmn, h_loc_17113, ExtendedRiemannHypothesis_1.NumberFieldMeasures.power_series_condition_of_eigenvalue E ⟨F, hch, rfl⟩, ha⟩ hu
  have hfb := NumberFieldMeasure_9.galois_prime_compatibility_mono (le_trans (le_max_left _ _) hcF) K.val_111
  have pairing_sub_left := NumberFieldMeasure_9.galois_prime_compatibility_mono (le_trans (le_max_right _ _) hcF) K.val_111
  have h_loc_15676 := hb E.w E.cp E.p E.S E.sc E.g K.scaled_pair_sum K.G m K.C E.nat_matrix_to_real E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) hfb
    K.inertia_action_of_finite_order K.adm
  have h_loc_20222 := hs E.w E.cp E.p E.S E.sc E.g K.scaled_pair_sum K.G m K.C E.nat_matrix_to_real E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) pairing_sub_left
    K.inertia_action_of_finite_order K.adm (K.G.admissible_parameter_pair j.1) (Or.inr ⟨j.1, by rw [K.level_eq_mul_next]; exact j.2, rfl⟩) (K.g j) (K.mv j)
  have exc_101 : 0 < E.g.β.toNNReal := Real.toNNReal_pos.2 h_ne_zero_1056
  have hc0 : ((E.g.β.toNNReal : ℝ≥0) : ℝ) = E.g.β := Real.coe_toNNReal _ h_ne_zero_1056.le
  have he0 : 0 ≤ E.sc.e := E.sc.ramification_index_pos.le
  have he1 : E.sc.e ≤ 1 / E.sc.T := E.sc.linear_count_le_log_cube
  have exists_norm_reduction : 0 ≤ 2 * (K.G.n : ℝ) * E.g.β / E.sc.T + 20 * K.G.n * E.sc.e * E.g.β := by positivity
  set δ : ℝ := (E.Z ^ (k + 5))⁻¹ with hδ
  have prime_bound_le : 0 ≤ δ := by positivity
  have exists_normalized_moment_derivative : dist (E.S.dist_le_of_rare_residue_error X) (E.S.dist_le_of_rare_residue_error TorsionUniformization_1) ≤ δ := by
    have h := NumberFieldMeasure_9.fixed_tripotent_equivariance E.S h_loc_24386 hB0 exc_101 (w := K.G.n * E.g.β / E.sc.T) (by rw [dist_comm]; exact h_loc_15676)
    rw [hc0] at h
    refine NumberFieldMeasure_9.le_of_sq_le_sq_nonneg_1 dist_nonneg prime_bound_le (h.trans ?_)
    refine NumberFieldMeasure_9.scaled_pair_difference_bound k int_109 hZT form_nonneg_of_mem hnr he0 he1 h_mem_2083 (matrix_norm_nonneg _) h_loc_22134 (matrix_norm_nonneg _) h_le_952 (by positivity) ?_
    have : 0 ≤ 20 * (K.G.n : ℝ) * E.sc.e * E.g.β := by positivity
    have : (K.G.n : ℝ) * E.g.β / E.sc.T ≤ 2 * K.G.n * E.g.β / E.sc.T := by
      apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    linarith
  have has_deriv_at_linear_mul_difference : dist (E.S.dist_le_of_rare_residue_error (K.g j • X)) (E.S.dist_le_of_rare_residue_error X) ≤ δ := by
    have hm' : (K.g j • X).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.projection_coloring_invariant (K.g j) X).trans h_loc_24386
    have h := NumberFieldMeasure_9.fixed_tripotent_equivariance E.S hm' h_loc_24386 exc_101 h_loc_20222
    rw [hc0, com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.ArithmeticIntegration_2.prime_local_test_smul] at h
    refine NumberFieldMeasure_9.le_of_sq_le_sq_nonneg_1 dist_nonneg prime_bound_le (h.trans ?_)
    exact NumberFieldMeasure_9.scaled_pair_difference_bound k int_109 hZT form_nonneg_of_mem hnr he0 he1 h_mem_2083 (matrix_norm_nonneg _) h_loc_22134 (matrix_norm_nonneg _) h_loc_22134 exists_norm_reduction le_rfl
  have hΦ : dist (E.S.dist_le_of_rare_residue_error TorsionUniformization_1) ((K.g j)⁻¹ • E.S.dist_le_of_rare_residue_error X) ≤ 2 * δ := by
    have e1 : dist (E.S.dist_le_of_rare_residue_error X) ((K.g j)⁻¹ • E.S.dist_le_of_rare_residue_error X) = dist (E.S.dist_le_of_rare_residue_error (K.g j • X)) (E.S.dist_le_of_rare_residue_error X) := by
      rw [← dist_smul (K.g j) (E.S.dist_le_of_rare_residue_error X) ((K.g j)⁻¹ • E.S.dist_le_of_rare_residue_error X), smul_inv_smul,
        ExtendedRiemannHypothesis_1.EquivariantResidueModel.compatible_valuation_smul (S := E.S)]
    calc dist (E.S.dist_le_of_rare_residue_error TorsionUniformization_1) ((K.g j)⁻¹ • E.S.dist_le_of_rare_residue_error X)
        ≤ dist (E.S.dist_le_of_rare_residue_error TorsionUniformization_1) (E.S.dist_le_of_rare_residue_error X) + dist (E.S.dist_le_of_rare_residue_error X) ((K.g j)⁻¹ • E.S.dist_le_of_rare_residue_error X) := dist_triangle _ _ _
      _ ≤ δ + δ := by rw [e1, dist_comm]; exact add_le_add exists_normalized_moment_derivative has_deriv_at_linear_mul_difference
      _ = 2 * δ := by ring
  have hip := bilinear_form_perturbation_lower_bound (Φ := (K.g j)⁻¹ • E.S.dist_le_of_rare_residue_error X) (Φ' := E.S.dist_le_of_rare_residue_error TorsionUniformization_1) (y := frame_residual) (y' := frame_residual) (δ₂ := 0)
    (G := matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error TorsionUniformization_1) frame_residual) (ε := 0) hΦ (by simp) (by simp)
  have heq : matrix_family_bilinear_form ((K.g j)⁻¹ • E.S.dist_le_of_rare_residue_error X) frame_residual = matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error X) (K.g j • frame_residual) :=
    NumberFieldMeasure_9.bilinear_form_inv_smul (K.g j) _ _ (NumberFieldMeasure_9.residue_error_size_eq E _ _) (NumberFieldMeasure_9.residue_error_size_eq E _ _)
  have hlo_101 := NumberFieldMeasure_9.perturbation_le_inv_pow_third k (a := isi_100 frame_residual) (b := isi_100 (E.S.dist_le_of_rare_residue_error TorsionUniformization_1)) int_109 hδ (matrix_norm_nonneg frame_residual) h_loc_20450 (matrix_norm_nonneg _)
    (by rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value]; exact h_le_952)
  rw [heq] at hip
  linarith [hip, hlo_101]

end ExtendedRiemannHypothesis_1.NumberFieldMeasure_4.PositiveDefiniteLatticeData

end
