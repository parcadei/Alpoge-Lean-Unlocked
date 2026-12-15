module

public import P.ExistsPowBoundEntries_M37435
public import P.FiltrationLevelOfBoundedIntegral_M00348

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeResidue_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.PrimeResidues_8 ExtendedRiemannHypothesis_1.BlockNormalForm.matrix_measure_condition

private def binary_integer_matrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

private theorem cast_matrix_eq_infty : cast_int_matrix ℚ binary_integer_matrix = weighted_atlas_transform.projective_point_matrix (OnePoint.infty : OnePoint ℚ) := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [binary_integer_matrix, cast_int_matrix, weighted_atlas_transform.projective_point_matrix]

private theorem cast_ne_of_zmod_ne (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : prime_field_alg_closure P) ≠ (b : prime_field_alg_closure P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (prime_field_alg_closure P)).injective
  simpa [map_intCast] using hab

private def projective_coefficient_points (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) : Fin (m + 1) → OnePoint (prime_field_alg_closure P) :=
  Fin.snoc (α := fun _ => OnePoint (prime_field_alg_closure P)) (projective_residue_tuple P cs) OnePoint.infty

private theorem projective_points_injective (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (projective_coefficient_points P cs) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b => simp [projective_coefficient_points, projective_residue_tuple] at hab
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [projective_coefficient_points, projective_residue_tuple] at hab
    | cast b =>
      simp only [projective_coefficient_points, Fin.snoc_castSucc, projective_residue_tuple] at hab
      by_contra eva_108
      exact cast_ne_of_zmod_ne P (fun h => eva_108 (congrArg _ (hinj h))) (OnePoint.coe_injective hab)

open Classical in
private theorem mem_insert_infty_iff (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) (t : OnePoint (prime_field_alg_closure P)) :
    t ∈ insert OnePoint.infty (Finset.univ.image (projective_residue_tuple P cs)) ↔ t ∈ Set.range (projective_coefficient_points P cs) := by
  constructor
  · intro ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨Fin.last m, by simp [projective_coefficient_points]⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨u.castSucc, by simp [projective_coefficient_points]⟩
  · rintro ⟨u, rfl⟩
    induction u using Fin.lastCases with
    | last => simp [projective_coefficient_points]
    | cast u => simp [projective_coefficient_points]

private theorem log_twice_mul_le {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_arg_678 : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have h_lt_1015 : (0 : ℝ) < H := by exact_mod_cast hH
  have h_lt_205 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul h_lt_1015.ne' (by positivity)]
  linarith

private theorem log_height_product_le {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_arg_678 : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (log_twice_mul_le hH h_arg_678 hpos) (by positivity)

private theorem projective_parity_of_finite_points (w : com_125.FlatUltrafilterModel) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = gal_200 (cs v)) (hgl : D.g (Fin.last m) = weighted_atlas_transform.projective_point_matrix OnePoint.infty)
    (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ} (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A (m + 1), E.toData_1 = D ∧ (∀ v : Fin m, E.exists_factorial_unit_threshold_of_std v.castSucc = !![1, -cs v; 0, 1]) ∧
      E.exists_factorial_unit_threshold_of_std (Fin.last m) = binary_integer_matrix ∧ 1 ≤ E.H ∧ Real.log E.H ≤ T ^ 2 := by
  classical
  let finite_feature_condition : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  have hH : ∀ v, 1 + (cs v).natAbs ≤ finite_feature_condition := by
    intro v
    have wed_100 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    simp only [finite_feature_condition]
    omega
  have h_le_7456 : valued_linear_size binary_integer_matrix ≤ finite_feature_condition := by
    unfold valued_linear_size
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases i <;> fin_cases l <;> simp [binary_integer_matrix, finite_feature_condition]
  let exists_factorial_unit_threshold_of_std : Fin (m + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => !![1, -cs v; 0, 1]) binary_integer_matrix
  refine ⟨DenseRationalPlaceSystem.IntegralUnimodularTuple.mk D exists_factorial_unit_threshold_of_std ?_ ?_ hfin finite_feature_condition ?_, rfl, fun v => by simp [exists_factorial_unit_threshold_of_std], by simp [exists_factorial_unit_threshold_of_std], by simp [finite_feature_condition], ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simp [exists_factorial_unit_threshold_of_std, hgl, cast_matrix_eq_infty]
    | cast v =>
      rw [hg v]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [exists_factorial_unit_threshold_of_std, gal_200, cast_int_matrix]
  · intro v
    induction v using Fin.lastCases with
    | last => simp [exists_factorial_unit_threshold_of_std, binary_integer_matrix, Matrix.det_fin_two]
    | cast v => simp [exists_factorial_unit_threshold_of_std, Matrix.det_fin_two]
  · intro v
    induction v using Fin.lastCases with
    | last => simpa [exists_factorial_unit_threshold_of_std] using h_le_7456
    | cast v =>
      unfold valued_linear_size
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, l⟩ := q
      have := hH v
      fin_cases i <;> fin_cases l <;> simp [exists_factorial_unit_threshold_of_std] <;> omega
  show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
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

private theorem projective_evaluation_away_from_nodes {A : DenseRationalPlaceSystem} {m : ℕ} (D : weighted_atlas_transform.Data_1 A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = gal_200 (cs v)) (hgl : D.g (Fin.last m) = weighted_atlas_transform.projective_point_matrix OnePoint.infty)
    (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.uniform_polynomial_criterion ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  induction v using Fin.lastCases with
  | last =>
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hgl, weighted_atlas_transform.projective_point_matrix]
  | cast v =>
    have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
    intro h'
    apply h
    simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg v, gal_200] at h'
    simp at h'
    linear_combination h'

open Classical in
theorem projective_transform_of_parameters (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = gal_200 (cs v)) (hgl : D.g (Fin.last m) = weighted_atlas_transform.projective_point_matrix OnePoint.infty)
    (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.hol_101 (exists_pow_bound_entries w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_tuple P cs v) = w.A.map_105 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.map_105 P (D.z (Fin.last m)) →
        dist (w.A.map_105 P (D.exi_107.exi_113 ((s : ℚ), 1)))
          (finite_point_modification (P : ℕ) (insert OnePoint.infty (Finset.univ.image (projective_residue_tuple P cs))) z
            ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ^ 2 ≤ 4 * D.arithmetic_compatibility_of_three_comparisons * K := by
  classical
  obtain ⟨E, hE, h_ne_zero_105, h_arg_14789, hle_101, h_arg_678⟩ := projective_parity_of_finite_points w D cs hg hgl hfin exh_100
  subst hE
  obtain ⟨eventually_common_zero_condition, h_arg_2681, hsum, h_loc_10644⟩ := w.exists_bihomogeneous_coordinates.goodReduction E
  have hbound : ∑ P ∈ ω.S, eventually_common_zero_condition P * Real.log P ≤ exists_pow_bound_entries w E.toData_1 T := by
    refine (hsum ω.S).trans ?_
    unfold exists_pow_bound_entries
    have h2 := log_height_product_le (R := E.arithmetic_compatibility_of_three_comparisons) hle_101 h_arg_678
    have h3 : 0 ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := indexed_polynomial_family_parameter_condition.weighted_markov_bound ω eventually_common_zero_condition h_arg_2681 hK hbound
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz hzi
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := projective_points_injective P hinj
  have height_bihomogeneous_le : ∀ v, homogeneous_polynomial_of_coeffs (E.exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (projective_coefficient_points P cs v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [homogeneous_polynomial_of_coeffs, h_arg_14789, binary_integer_matrix, weighted_atlas_transform.field_range_le_of_ratios_generate, projective_coefficient_points]
    | cast v => simp [homogeneous_polynomial_of_coeffs, h_ne_zero_105 v, weighted_atlas_transform.field_range_le_of_ratios_generate, projective_coefficient_points, projective_residue_tuple]
  obtain ⟨E', hle_121⟩ := E.exists_valuation_ring_specialization P (pairwise_distinct_mod_prime E P (projective_coefficient_points P cs) hnd height_bihomogeneous_le)
  have h1 : finite_point_modification (P : ℕ) (insert OnePoint.infty (Finset.univ.image (projective_residue_tuple P cs))) z
      ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = E'.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) := by
    refine finite_point_modification_eq_data (P : ℕ) (insert OnePoint.infty (Finset.univ.image (projective_residue_tuple P cs))) z _ E' (projective_coefficient_points P cs)
      (mem_insert_infty_iff P cs) ?_ ?_
    · intro v
      have := height_bihomogeneous_le v
      simp only [homogeneous_polynomial_of_coeffs] at this
      simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1 v, cast_int_matrix, Matrix.map_apply]
      exact this
    · intro v
      induction v using Fin.lastCases with
      | last => rw [hle_121.2.1 (Fin.last m)]; simpa [projective_coefficient_points] using hzi.symm
      | cast v => rw [hle_121.2.1 v.castSucc]; simpa [projective_coefficient_points] using (hz v).symm
  have h_le_313 : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  have h_loc_8203 : E'.uniform_polynomial_criterion (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    induction v using Fin.lastCases with
    | last =>
      simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1, cast_int_matrix, Matrix.map_apply, h_arg_14789, binary_integer_matrix]
    | cast v =>
      intro h'
      apply cast_ne_of_zmod_ne P (fun h => hsne v h.symm)
      simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1 v.castSucc, cast_int_matrix, Matrix.map_apply, h_ne_zero_105 v] at h'
      simp at h'
      linear_combination h'
  have hd := (h_loc_10644 P E' hle_121).2 (s, 1) h_loc_8203
  have hq : eventually_bounded_family_relation_of_mem_adjoin (s, 1) = ((s : ℚ), 1) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
  rw [hq, ← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 (projective_evaluation_away_from_nodes E.toData_1 cs hg hgl s h_le_313)] at hd
  have exists_ad_nilpotent_eigenvector_of_row_pairings : weighted_atlas_transform.field_range_le_of_ratios_generate ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = ((s : prime_field_alg_closure P), 1) := by simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  have h_loc_13125 : E'.uniform_polynomial_criterion ((s : prime_field_alg_closure P), 1) := by simpa using h_loc_8203
  rw [h1, exists_ad_nilpotent_eigenvector_of_row_pairings, weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E' h_loc_13125]
  have hd' : dist (w.A.map_105 P (E.toData_1.exi_107.exi_113 ((s : ℚ), 1))) (E'.exi_113 ((s : prime_field_alg_closure P), 1)) ^ 2 ≤
      4 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition P := by simpa using hd
  refine hd'.trans ?_
  have := h_arg_2681 P
  have h_loc_4634 : (0 : ℝ) ≤ 4 * E.arithmetic_compatibility_of_three_comparisons := by positivity
  nlinarith [hPK.le]

theorem projective_transform_infty (w : com_125.FlatUltrafilterModel) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = gal_200 (cs v)) (hgl : D.g (Fin.last m) = weighted_atlas_transform.projective_point_matrix OnePoint.infty)
    (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_loc_23497 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    IsRat w.d ((D.exi_107.exi_113 ((s : ℚ), 1)).represents_ultralimit_scalar_action (-∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average)) (2 * (D.arithmetic_compatibility_of_three_comparisons : ℝ)) (weighted_transform_scale w D T) := by
  obtain ⟨E, hE, -, -, hle_101, h_arg_678⟩ := projective_parity_of_finite_points w D cs hg hgl hfin exh_100
  subst hE
  have hoff := projective_evaluation_away_from_nodes E.toData_1 cs hg hgl s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  have hm : (E.toData_1.exi_107.exi_113 ((s : ℚ), 1)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (E.toData_1.z v).mul_volume_ball_le_lintegral_of_circle_average := weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 E.toData_1 hp0
  have outside_exceptional_primes := weighted_atlas_transform.Data_1.integral_filtration_at_infty E.toData_1 hp0
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact w.A.mass
  refine ⟨(DenseRationalPlaceSystem.weight_parity_of_ne_zero E.toData_1 E.fin hp0).represents_ultralimit_scalar_action _, ?_, ?_, ?_⟩
  · rw [Ari_102.Mri_100.first_moment_translate, h_loc_18941, hm]; ring
  · have hr := (Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting.filtration_level_of_bounded_integral outside_exceptional_primes).represents_ultralimit_scalar_action (-∑ v, (E.toData_1.z v).mul_volume_ball_le_lintegral_of_circle_average)
    have hab : |-∑ v, (E.toData_1.z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ (E.toData_1.arithmetic_compatibility_of_three_comparisons : ℝ) := by
      rw [abs_neg, ← hm]; exact ((Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting.filtration_level_of_bounded_integral outside_exceptional_primes).exists_uniform_weight_power_bound h_loc_18941).2
    exact hr.mono (by linarith)
  · have hD1 := w.d.density_shift_smul 1 (-∑ v, (E.toData_1.z v).mul_volume_ball_le_lintegral_of_circle_average) (E.toData_1.exi_107.exi_113 ((s : ℚ), 1))
    rw [one_smul, NNReal.coe_one, one_mul] at hD1
    rw [hD1]
    have hfh := w.exists_bihomogeneous_coordinates.log_bound_5 E (s, 1) isCoprime_one_right (by simpa [eventually_bounded_family_relation_of_mem_adjoin] using hoff)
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
    have h2 := log_height_product_le (R := E.arithmetic_compatibility_of_three_comparisons) hle_101 h_arg_678
    have h5 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * ht (s, 1) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left h_loc_19600 (by positivity)
    unfold weighted_transform_scale
    nlinarith [h2, h5]


open Classical in
theorem projective_matrix_family_bound (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = gal_200 (cs v)) (hgl : D.g (Fin.last m) = weighted_atlas_transform.projective_point_matrix OnePoint.infty)
    (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_loc_23497 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.WeightedFiberEstimate y R B e) (hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : 2 * (D.arithmetic_compatibility_of_three_comparisons : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.hol_101 ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_tuple P cs v) = w.A.map_105 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.map_105 P (D.z (Fin.last m)) →
        b ≤ matrix_family_bilinear_form (finite_point_modification (P : ℕ) (insert OnePoint.infty (Finset.univ.image (projective_residue_tuple P cs))) z
          ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) (w.A.map_105 P y))
    (hε : ε + exists_pow_bound_entries w D T / (K * ω.Λ) + (weighted_transform_scale w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.arithmetic_compatibility_of_three_comparisons * K) * isi_100 y - ((isi_100 (D.exi_107.exi_113 ((s : ℚ), 1)) + isi_100 y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) y := by
  classical
  set c : ℝ := -∑ v, (D.z v).mul_volume_ball_le_lintegral_of_circle_average with hc
  have h_loc_22659 := projective_transform_infty w D cs hg hgl hfin hT exh_100 s hs h_loc_23497
  have hx : w.WeightedFiberEstimate ((D.exi_107.exi_113 ((s : ℚ), 1)).represents_ultralimit_scalar_action c) (2 * (D.arithmetic_compatibility_of_three_comparisons : ℝ)) (weighted_transform_scale w D T) 0 :=
    ⟨_, h_loc_22659, (dist_self _).le⟩
  have h_loc_19040 := projective_transform_of_parameters w ω D cs hg hgl hfin hT exh_100 s hK
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h h_loc_19040
  have hb : ω.hol_101 (ε + exists_pow_bound_entries w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.arithmetic_compatibility_of_three_comparisons * K) * isi_100 y ≤ matrix_family_bilinear_form (w.A.map_105 P ((D.exi_107.exi_113 ((s : ℚ), 1)).represents_ultralimit_scalar_action c)) (w.A.map_105 P y) := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, hei_109⟩, hnr⟩
    have h_loc_10644 : w.A.map_105 P ((D.exi_107.exi_113 ((s : ℚ), 1)).represents_ultralimit_scalar_action c) =
        (w.A.map_105 P (D.exi_107.exi_113 ((s : ℚ), 1))).represents_ultralimit_scalar_action c :=
      Mri_100.ext (funext fun a => by simp [DenseRationalPlaceSystem.map_105])
    rw [h_loc_10644, Ari_102.Mri_100.pairing_translate_left, (residue_map_preserves_invariants P y).1, hy0, mul_zero, add_zero]
    have hnd := projective_points_injective P hinj
    let z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F :=
      Function.extend (projective_coefficient_points P cs) (fun v => w.A.map_105 P (D.z v)) 0
    have hzI : ∀ v, z (projective_coefficient_points P cs v) = w.A.map_105 P (D.z v) := fun v => hnd.extend_apply _ _ v
    have hz : ∀ v, z (projective_residue_tuple P cs v) = w.A.map_105 P (D.z v.castSucc) := by
      intro v; simpa [projective_coefficient_points] using hzI v.castSucc
    have hzi : z OnePoint.infty = w.A.map_105 P (D.z (Fin.last m)) := by
      simpa [projective_coefficient_points] using hzI (Fin.last m)
    have h1 := hei_109 z hz hzi
    have h2 := hnr hinj hsne z hz hzi
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := pairing_sub_profile_bound (w.A.map_105 P y) (w.A.map_105 P (D.exi_107.exi_113 ((s : ℚ), 1)))
      (finite_point_modification (P : ℕ) (insert OnePoint.infty (Finset.univ.image (projective_residue_tuple P cs))) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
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
  rw [zero_add, Ari_102.Mri_100.pairing_translate_left, hy0, mul_zero, add_zero] at hD
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hsq : isi_100 ((D.exi_107.exi_113 ((s : ℚ), 1)).represents_ultralimit_scalar_action c) ^ 2 ≤ isi_100 (D.exi_107.exi_113 ((s : ℚ), 1)) ^ 2 := by
    rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, Ari_102.Mri_100.pairing_translate_left, h_loc_22659.mean, mul_zero, add_zero,
      Ari_102.Mri_100.pairing_translate_right, weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 D hp0]
    nlinarith [sq_nonneg c]
  have hnx : isi_100 ((D.exi_107.exi_113 ((s : ℚ), 1)).represents_ultralimit_scalar_action c) ≤ isi_100 (D.exi_107.exi_113 ((s : ℚ), 1)) := by
    nlinarith [matrix_norm_nonneg ((D.exi_107.exi_113 ((s : ℚ), 1)).represents_ultralimit_scalar_action c), matrix_norm_nonneg (D.exi_107.exi_113 ((s : ℚ), 1))]
  have he0 : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
  have h_loc_1940 : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by have := Real.sqrt_nonneg (8 * S * K); nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hnx h_loc_1940]

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeResidue_2
