module

public import P.OnePointFactorNeZero_M10330
public import P.FinitePointModificationZero_M91008
public import P.PolynomialRadiusEstimate_M41890
public import P.FiltrationLevelOfBoundedIntegral_M00348

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.matrix_measure_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.PrimeResidues_8

def exists_pow_bound_entries (w : com_125.FlatUltrafilterModel) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M m) (T : ℝ) : ℝ :=
  2 * D.arithmetic_compatibility_of_three_comparisons * (∑ v, w.d.D (D.z v) + 2000 * (D.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.arithmetic_compatibility_of_three_comparisons)))

def weighted_transform_scale (w : com_125.FlatUltrafilterModel) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M m) (T : ℝ) : ℝ :=
  ∑ v, w.d.D (D.z v) + (D.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * T ^ 2 + 2000 * (D.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.arithmetic_compatibility_of_three_comparisons))

private theorem cast_ne_in_prime_closure (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : prime_field_alg_closure P) ≠ (b : prime_field_alg_closure P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (prime_field_alg_closure P)).injective
  simpa [map_intCast] using hab

private theorem projective_residue_tuple_injective (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (projective_residue_tuple P cs) := by
  intro a b hab
  by_contra eva_108
  exact cast_ne_in_prime_closure P (fun h => eva_108 (hinj h)) (OnePoint.coe_injective hab)

private theorem log_double_product_le_1 {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_arg_678 : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have h_lt_1015 : (0 : ℝ) < H := by exact_mod_cast hH
  have h_lt_205 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul h_lt_1015.ne' (by positivity)]
  linarith

private theorem sq_mul_log_le {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_arg_678 : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (log_double_product_le_1 hH h_arg_678 hpos) (by positivity)

private theorem exists_unimodular_tuple_preserving_column (w : com_125.FlatUltrafilterModel) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = gal_200 (cs v)) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ}
    (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A m, E.toData_1 = D ∧ (∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let exists_factorial_unit_threshold_of_std : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let finite_feature_condition : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨DenseRationalPlaceSystem.IntegralUnimodularTuple.mk D exists_factorial_unit_threshold_of_std ?_ ?_ hfin finite_feature_condition ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [exists_factorial_unit_threshold_of_std, gal_200, cast_int_matrix]
  · intro v
    simp [exists_factorial_unit_threshold_of_std, Matrix.det_fin_two]
  · intro v
    unfold valued_linear_size
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have wed_100 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [exists_factorial_unit_threshold_of_std] <;> omega
  · simp [finite_feature_condition]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | eva_108
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, wed_100⟩ := Finset.exists_mem_eq_sup _ eva_108 (fun v => (cs v).natAbs)
      rw [wed_100]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact exh_100 v

private theorem uniform_criterion_of_avoiding_integers {A : DenseRationalPlaceSystem} {m : ℕ} (D : weighted_atlas_transform.Data_1 A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = gal_200 (cs v)) (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.uniform_polynomial_criterion ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
  intro h'
  apply h
  simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg v, gal_200] at h'
  simp at h'
  linear_combination h'

open Classical in
theorem log_coordinate_height_bound (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = gal_200 (cs v)) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ}
    (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.hol_101 (exists_pow_bound_entries w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_tuple P cs v) = w.A.map_105 P (D.z v)) →
        dist (w.A.map_105 P (D.exi_107.exi_113 ((s : ℚ), 1)))
          (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P cs)) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ^ 2 ≤
            4 * D.arithmetic_compatibility_of_three_comparisons * K := by
  classical
  obtain ⟨E, hE, h_ne_zero_105, hle_101, h_arg_678⟩ := exists_unimodular_tuple_preserving_column w D cs hg hfin exh_100
  subst hE
  obtain ⟨eventually_common_zero_condition, h_arg_2681, hsum, h_loc_10644⟩ := w.exists_bihomogeneous_coordinates.goodReduction E
  have hbound : ∑ P ∈ ω.S, eventually_common_zero_condition P * Real.log P ≤ exists_pow_bound_entries w E.toData_1 T := by
    refine (hsum ω.S).trans ?_
    unfold exists_pow_bound_entries
    have h2 := sq_mul_log_le (R := E.arithmetic_compatibility_of_three_comparisons) hle_101 h_arg_678
    have h3 : 0 ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := indexed_polynomial_family_parameter_condition.weighted_markov_bound ω eventually_common_zero_condition h_arg_2681 hK hbound
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := projective_residue_tuple_injective P hinj
  have height_bihomogeneous_le : ∀ v, homogeneous_polynomial_of_coeffs (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (projective_residue_tuple P cs v)) = 0 := by
    intro v
    simp [homogeneous_polynomial_of_coeffs, h_ne_zero_105 v, weighted_atlas_transform.field_range_le_of_ratios_generate, projective_residue_tuple]
  have h_le_313 : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  obtain ⟨E', hle_121⟩ := E.exists_valuation_ring_specialization P (pairwise_distinct_mod_prime E P (projective_residue_tuple P cs) hnd height_bihomogeneous_le)
  have h1 : finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P cs)) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
      E'.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) := by
    refine finite_point_modification_eq_data (P : ℕ) (Finset.univ.image (projective_residue_tuple P cs)) z _ E' (projective_residue_tuple P cs) ?_ ?_ ?_
    · intro v; simp
    · intro v
      have := height_bihomogeneous_le v
      simp only [homogeneous_polynomial_of_coeffs] at this
      simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1 v, cast_int_matrix, Matrix.map_apply]
      exact this
    · intro v; rw [hle_121.2.1 v, hz v]
  have h_loc_8203 : E'.uniform_polynomial_criterion (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    intro h'
    apply cast_ne_in_prime_closure P (fun h => hsne v h.symm)
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1 v, cast_int_matrix, Matrix.map_apply, h_ne_zero_105 v] at h'
    simp at h'
    linear_combination h'
  have hd := (h_loc_10644 P E' hle_121).2 (s, 1) h_loc_8203
  have hq : eventually_bounded_family_relation_of_mem_adjoin (s, 1) = ((s : ℚ), 1) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
  rw [hq, ← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 (uniform_criterion_of_avoiding_integers E.toData_1 cs hg s h_le_313)] at hd
  have exists_ad_nilpotent_eigenvector_of_row_pairings : weighted_atlas_transform.field_range_le_of_ratios_generate ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = ((s : prime_field_alg_closure P), 1) := by simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  have h_loc_13125 : E'.uniform_polynomial_criterion ((s : prime_field_alg_closure P), 1) := by simpa using h_loc_8203
  rw [h1, exists_ad_nilpotent_eigenvector_of_row_pairings, weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E' h_loc_13125]
  have hd' : dist (w.A.map_105 P (E.toData_1.exi_107.exi_113 ((s : ℚ), 1))) (E'.exi_113 ((s : prime_field_alg_closure P), 1)) ^ 2 ≤
      4 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition P := by simpa using hd
  refine hd'.trans ?_
  have := h_arg_2681 P
  have h_loc_4634 : (0 : ℝ) ≤ 4 * E.arithmetic_compatibility_of_three_comparisons := by positivity
  nlinarith [hPK.le]

theorem log_coefficient_residue_estimate (w : com_125.FlatUltrafilterModel) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = gal_200 (cs v)) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ}
    (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_loc_23497 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (h_loc_21451 : ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    IsRat w.d (D.exi_107.exi_113 ((s : ℚ), 1)) D.arithmetic_compatibility_of_three_comparisons (weighted_transform_scale w D T) := by
  obtain ⟨E, hE, h_ne_zero_105, hle_101, h_arg_678⟩ := exists_unimodular_tuple_preserving_column w D cs hg hfin exh_100
  subst hE
  have hoff := uniform_criterion_of_avoiding_integers E.toData_1 cs hg s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  refine ⟨DenseRationalPlaceSystem.weight_parity_of_ne_zero E.toData_1 E.fin hp0, ?_, ?_, ?_⟩
  · rw [weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 E.toData_1 hp0]; exact h_loc_21451
  · exact Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting.filtration_level_of_bounded_integral (weighted_atlas_transform.Data_1.integral_filtration_at_infty E.toData_1 hp0)
  · have hfh := w.exists_bihomogeneous_coordinates.log_bound_5 E (s, 1) isCoprime_one_right (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using hoff)
    have hq : eventually_bounded_family_relation_of_mem_adjoin (s, 1) = ((s : ℚ), 1) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
    rw [hq] at hfh
    rw [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 hoff]
    have h_loc_19600 : ht (s, 1) ≤ T ^ 2 := by
      unfold ht
      refine le_trans ?_ h_loc_23497
      apply Real.log_le_log (by simp)
      simp only [Int.natAbs_one]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      · simp
    have h2 := sq_mul_log_le (R := E.arithmetic_compatibility_of_three_comparisons) hle_101 h_arg_678
    have h5 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * ht (s, 1) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left h_loc_19600 (by positivity)
    unfold weighted_transform_scale
    nlinarith [h2, h5]

theorem real_place_pairing (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) (Y : (w.core P).W'.M.F) :
    matrix_family_bilinear_form (real_place_factor (P : ℕ) C Z r) Y = matrix_family_bilinear_form (finite_point_modification (P : ℕ) (C.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)))
      (fun t => (w.core P).exi_102 (Z (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) t)))
        (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) r)) ((w.core P).exi_102 Y) := by
  rw [← ((w.core P).preserves_pairing_and_invariant (real_place_factor (P : ℕ) C Z r) Y).1]
  unfold real_place_factor Core.exi_102
  rw [measure_hom_of_singleton_bounds]

open Classical in
theorem logarithmic_coordinate_estimate (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = gal_200 (cs v)) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ}
    (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_loc_23497 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (h_loc_21451 : ∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average = 0)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.WeightedFiberEstimate y R B e) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : (D.arithmetic_compatibility_of_three_comparisons : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.hol_101 ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_tuple P cs v) = w.A.map_105 P (D.z v)) →
        b ≤ matrix_family_bilinear_form (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P cs)) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) (w.A.map_105 P y))
    (hε : ε + exists_pow_bound_entries w D T / (K * ω.Λ) + (weighted_transform_scale w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.arithmetic_compatibility_of_three_comparisons * K) * isi_100 y - ((isi_100 (D.exi_107.exi_113 ((s : ℚ), 1)) + isi_100 y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) y := by
  classical
  have h_loc_22659 := log_coefficient_residue_estimate w D cs hg hfin exh_100 s hs h_loc_23497 h_loc_21451
  have hx : w.WeightedFiberEstimate (D.exi_107.exi_113 ((s : ℚ), 1)) D.arithmetic_compatibility_of_three_comparisons (weighted_transform_scale w D T) 0 := ⟨_, h_loc_22659, by simp⟩
  have h_loc_19040 := log_coordinate_height_bound w ω D cs hg hfin exh_100 s hK
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h h_loc_19040
  have hb : ω.hol_101 (ε + exists_pow_bound_entries w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.arithmetic_compatibility_of_three_comparisons * K) * isi_100 y ≤ matrix_family_bilinear_form (w.A.map_105 P (D.exi_107.exi_113 ((s : ℚ), 1))) (w.A.map_105 P y) := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, hei_109⟩, hnr⟩
    have hnd := projective_residue_tuple_injective P hinj
    let z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F :=
      Function.extend (projective_residue_tuple P cs) (fun v => w.A.map_105 P (D.z v)) 0
    have hz : ∀ v, z (projective_residue_tuple P cs v) = w.A.map_105 P (D.z v) := fun v => hnd.extend_apply _ _ v
    have h1 := hei_109 z hz
    have h2 := hnr hinj hsne z hz
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := pairing_sub_profile_bound (w.A.map_105 P y) (w.A.map_105 P (D.exi_107.exi_113 ((s : ℚ), 1)))
      (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P cs)) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
    rw [DenseRationalPlaceSystem.integrality_test_map_residue, matrix_family_pairing_comm (w.A.map_105 P y), matrix_family_pairing_comm (w.A.map_105 P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (matrix_norm_nonneg y)
    have h5 := (abs_le.mp h3).1
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (SubspaceDegree.degree_nonneg_of_rank_zero w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ weighted_transform_scale w D T := (SubspaceDegree.degree_nonneg_of_rank_zero w.d h_loc_22659.fin).trans h_loc_22659.ht
  have hS0 : 0 ≤ S := by have := Nat.cast_nonneg (α := ℝ) D.arithmetic_compatibility_of_three_comparisons; linarith
  have h_le_72 : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos
  have h_loc_5629 : 0 ≤ (weighted_transform_scale w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ h_le_72.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have congruent_one_pow : ε + exists_pow_bound_entries w D T / (K * ω.Λ) < 1 := by linarith
  have hD := ExtendedRiemannHypothesis_1.BlockNormalForm.RealEstimates.polynomial_radius_estimate w hx hy hδ hS hS' hK ω hb congruent_one_pow hε
  rw [zero_add] at hD
  linarith [hD]

end ExtendedRiemannHypothesis_1.BlockNormalForm.matrix_measure_condition
