module

public import P.ExistsPowBoundEntries_M37435
public import P.PolynomialRadiusEstimate_M41890
public import P.FiltrationLevelOfBoundedIntegral_M00348
public import P.DistNormalizedEqAbsShift_M98400
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeResidues_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.PrimeResidues_8 ExtendedRiemannHypothesis_1.BlockNormalForm.matrix_measure_condition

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

private theorem integer_residue_log_estimate (w : com_125.FlatUltrafilterModel) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = gal_200 (cs v)) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ}
    (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_loc_23497 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    w.A.type_a_weight_parity_condition (D.exi_107.exi_113 ((s : ℚ), 1)) ∧ filtration_level_condition (D.exi_107.exi_113 ((s : ℚ), 1)) D.arithmetic_compatibility_of_three_comparisons ∧
      w.d.D (D.exi_107.exi_113 ((s : ℚ), 1)) ≤ weighted_transform_scale w D T := by
  obtain ⟨E, hE, h_ne_zero_105, hle_101, h_arg_678⟩ := exists_unimodular_tuple_preserving_column w D cs hg hfin exh_100
  subst hE
  have hoff := uniform_criterion_of_avoiding_integers E.toData_1 cs hg s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  refine ⟨DenseRationalPlaceSystem.weight_parity_of_ne_zero E.toData_1 E.fin hp0, ?_, ?_⟩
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

private theorem projective_residue_tuple_injective_1 (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (projective_residue_tuple P cs) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro a b hab
  by_contra eva_108
  have h : ((cs a : ℤ) : ZMod P) ≠ ((cs b : ℤ) : ZMod P) := fun h => eva_108 (hinj h)
  apply h
  apply (algebraMap (ZMod P) (prime_field_alg_closure P)).injective
  simpa [map_intCast, projective_residue_tuple] using OnePoint.coe_injective hab

open Classical in
theorem parity_log_coefficient_bound (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {m : ℕ} (D : weighted_atlas_transform.Data_1 w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = gal_200 (cs v)) (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) {T : ℝ}
    (exh_100 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_loc_23497 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} (h_loc_22616 : y.mul_volume_ball_le_lintegral_of_circle_average = 0) {R B e : ℝ} (hy : w.WeightedFiberEstimate y R B e) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : (D.arithmetic_compatibility_of_three_comparisons : ℝ) + |(D.exi_107.exi_113 ((s : ℚ), 1)).mul_volume_ball_le_lintegral_of_circle_average| + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.hol_101 ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F, (∀ v, z (projective_residue_tuple P cs v) = w.A.map_105 P (D.z v)) →
        b ≤ matrix_family_bilinear_form (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P cs)) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) (w.A.map_105 P y))
    (hε : ε + exists_pow_bound_entries w D T / (K * ω.Λ) + (weighted_transform_scale w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.arithmetic_compatibility_of_three_comparisons * K) * isi_100 y - ((isi_100 (D.exi_107.exi_113 ((s : ℚ), 1)) + isi_100 y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) y := by
  classical
  obtain ⟨h_arg_11382, hxR, h_arg_6029⟩ := integer_residue_log_estimate w D cs hg hfin exh_100 s hs h_loc_23497
  have hxc := IsRat.exists_maximal_ideal_of_valuation w.exists_bihomogeneous_coordinates h_arg_11382 hxR
  have hx : w.WeightedFiberEstimate (D.exi_107.exi_113 ((s : ℚ), 1)).exists_maximal_ideal_of_valuation (D.arithmetic_compatibility_of_three_comparisons + |(D.exi_107.exi_113 ((s : ℚ), 1)).mul_volume_ball_le_lintegral_of_circle_average|) (weighted_transform_scale w D T) 0 :=
    ⟨_, ⟨hxc.fin, hxc.mean, hxc.range, hxc.ht.trans h_arg_6029⟩, by simp⟩
  have h_mem_2130 : ∀ (L : Type) [CompleteValuedLattice L] (u v : Mri_100 L), v.mul_volume_ball_le_lintegral_of_circle_average = 0 → matrix_family_bilinear_form u.exists_maximal_ideal_of_valuation v = matrix_family_bilinear_form u v := by
    intro L _ u v wed_100
    unfold Mri_100.exists_maximal_ideal_of_valuation
    rw [Mri_100.pairing_translate_left, wed_100, mul_zero, add_zero]
  have h_loc_19040 := log_coordinate_height_bound w ω D cs hg hfin exh_100 s hK
  have hM := indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h h_loc_19040
  have hb : ω.hol_101 (ε + exists_pow_bound_entries w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.arithmetic_compatibility_of_three_comparisons * K) * isi_100 y ≤ matrix_family_bilinear_form (w.A.map_105 P (D.exi_107.exi_113 ((s : ℚ), 1)).exists_maximal_ideal_of_valuation) (w.A.map_105 P y) := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, hei_109⟩, hnr⟩
    have hnd := projective_residue_tuple_injective_1 P hinj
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
    have h_mem_779 : (w.A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [(residue_map_preserves_invariants P y).1, h_loc_22616]
    rw [Lift.map_residue_centered, h_mem_2130 _ _ _ h_mem_779]
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (SubspaceDegree.degree_nonneg_of_rank_zero w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ weighted_transform_scale w D T := (SubspaceDegree.degree_nonneg_of_rank_zero w.d h_arg_11382).trans h_arg_6029
  have hS0 : 0 ≤ S := by
    have := Nat.cast_nonneg (α := ℝ) D.arithmetic_compatibility_of_three_comparisons
    have := abs_nonneg (D.exi_107.exi_113 ((s : ℚ), 1)).mul_volume_ball_le_lintegral_of_circle_average
    linarith
  have h_le_72 : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos
  have h_loc_5629 : 0 ≤ (weighted_transform_scale w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ h_le_72.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have congruent_one_pow : ε + exists_pow_bound_entries w D T / (K * ω.Λ) < 1 := by linarith
  have hD := ExtendedRiemannHypothesis_1.BlockNormalForm.RealEstimates.polynomial_radius_estimate w hx hy hδ hS hS' hK ω hb congruent_one_pow hε
  rw [zero_add, h_mem_2130 _ _ _ h_loc_22616] at hD
  have hn := Mri_100.size_le_of_bounded_filtration (paired_integrals_unit w.A) (D.exi_107.exi_113 ((s : ℚ), 1))
  have h_loc_1940 : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by
    have he : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
    have := Real.sqrt_nonneg (8 * S * K)
    linarith
  have hm := mul_le_mul_of_nonneg_right (add_le_add_right hn (isi_100 y)) h_loc_1940
  linarith [hD, hm]

end ExtendedRiemannHypothesis_1.PrimeResidues_5
