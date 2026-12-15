module

public import P.RationalBoxApproximation_M51188
public import P.DetOneFamilyEstimate_M26220
import P.EqOfRatioCoordinates_M20194
import P.FinitePointModificationCongr_M12300
import P.LogQuadraticBound_M64423
import P.ExistsFiniteFiberOffExceptionalSet_M49581
import P.LocalizedIndicatorWeightSubEq_M07097
import P.MatrixActionMemOfMapsLe_M07785
import P.CompactChartDensityGluing_M69642
import P.DistNormalizedEqAbsShift_M98400
import P.PairingSingletonEqIntegral_M94734
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.ExistsMaximalIdealOfValuation_M89781
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188
import P.IndependentSumMatrixEstimate_M99878

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureFamily

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

open Classical in
theorem unimodular_projective_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {S δ : ℝ}
    (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0)
    (h_le_6175 : 1 ≤ Hn) (exh_100 : Real.log Hn ≤ S) {homogeneous_frobenius_lift : Fin k → A.M.F} {R : ℕ}
    (hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (homogeneous_frobenius_lift v) R) (hfin : ∀ v, A.type_a_weight_parity_condition (homogeneous_frobenius_lift v)) (hρ : (k : ℝ) * R ≤ S)
    (hB : ∑ v, d.D (homogeneous_frobenius_lift v) ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    A.type_a_weight_parity_condition ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap homogeneous_frobenius_lift R hint).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ∧
      filtration_level_condition ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap homogeneous_frobenius_lift R hint).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ((k : ℝ) * R) ∧
      ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap homogeneous_frobenius_lift R hint).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (homogeneous_frobenius_lift v).mul_volume_ball_le_lintegral_of_circle_average ∧
      d.D ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap homogeneous_frobenius_lift R hint).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ≤ ∑ v, d.D (homogeneous_frobenius_lift v) + ((k : ℝ) * R) ^ 2 * ht p +
        2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) ∧
      ω.hol_101 δ fun P => ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
        (∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ s : OnePoint (prime_field_alg_closure P), s ∉ Set.range nd →
        (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (p.2 : prime_field_alg_closure P) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (p.1 : prime_field_alg_closure P) → ∀ z : OnePoint (prime_field_alg_closure P) → (A.res P).M.F,
          dist (A.map_105 P ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap homogeneous_frobenius_lift R hint).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).exists_maximal_ideal_of_valuation)
              (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.map_105 P (homogeneous_frobenius_lift v)) (z (nd v)) + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
  classical
  obtain ⟨u₀, u₁, huv⟩ := id hp
  have h_loc_21698 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    by_contra hc
    push_neg at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k := bounded_ratio_data exists_factorial_unit_threshold_of_std dif_105 hap homogeneous_frobenius_lift R hint hfin Hn hH with hE
  have hFE : (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap homogeneous_frobenius_lift R hint).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p) = E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p) := rfl
  rw [hFE]
  have h_loc_15852 : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) := coprime_pair_unimodular_family dif_105 hap hp hoff homogeneous_frobenius_lift R hint
  set F := E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p) with hF
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := exists_weight_approximation exists_factorial_unit_threshold_of_std dif_105 hap homogeneous_frobenius_lift R hint
  have h_loc_14147 : (0 : ℝ) < Hn := by exact_mod_cast h_le_6175
  have h_loc_3138 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_6175
  have h_loc_21076 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have h_loc_3989 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ S := by rw [h_loc_4634]; exact hρ
  have h_loc_16078 : ∑ v, d.D (E.z v) ≤ S := hB
  refine ⟨DenseRationalPlaceSystem.weight_parity_transform E.toData_1 hfin (eventually_bounded_family_relation_of_mem_adjoin p), ?_, PrimeMatrixConstructions.projection_weight_eq_sum_1 E h_loc_15852, ?_, ?_⟩
  · have h := Lift.filtration_level_of_bounded_integral (PrimeMatrixConstructions.integral_filtration_at_infty E h_loc_15852)
    rw [h_loc_4634] at h
    exact h
  · refine (hA.log_bound_5 E p hp h_loc_15852).trans (le_of_eq ?_)
    have e2 : (E.H : ℝ) = Hn := rfl
    have spe_100 : (∑ v, d.D (E.z v)) = ∑ v, d.D (homogeneous_frobenius_lift v) := rfl
    rw [h_loc_4634, e2, spe_100]
    ring_nf
  obtain ⟨eventually_common_zero_condition, h_arg_2681, h_arg_5702, h_arg_8948⟩ := hA.goodReduction E
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, d.D (E.z v) + 2000 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) with hX
  have h_loc_9068 : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have h_le_1207 : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ 3 * S := by
      rcases eq_or_lt_of_le h_loc_21076 with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) = Real.log 2 + Real.log E.H + Real.log E.arithmetic_compatibility_of_three_comparisons := by
          have h_ne_zero_173 : (0 : ℝ) < E.H := h_loc_14147
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) h_ne_zero_173.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.arithmetic_compatibility_of_three_comparisons ≤ E.arithmetic_compatibility_of_three_comparisons - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := exh_100
        linarith
    have hle_124 : 0 ≤ Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) := by
      rcases eq_or_lt_of_le h_loc_21076 with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by
          have : 0 < E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := h_loc_3138
        nlinarith
    have combine_arithmetic_bounds : ∑ v, d.D (E.z v) + 2000 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_loc_21076 h_loc_3989 2
      have h2 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 h_le_1207 hle_124 (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [h_loc_16078, h2, h3]
    calc X = 2 * E.arithmetic_compatibility_of_three_comparisons * (∑ v, d.D (E.z v) + 2000 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) := rfl
      _ ≤ 2 * E.arithmetic_compatibility_of_three_comparisons * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left combine_arithmetic_bounds (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition P / δ ^ 2
  have eq_zero_of_rat_mul_integral : ∀ P, 0 ≤ f P := fun P => by have := h_arg_2681 P; positivity
  have h_loc_16559 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.arithmetic_compatibility_of_three_comparisons * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.arithmetic_compatibility_of_three_comparisons / δ ^ 2 * ∑ P ∈ ω.S, eventually_common_zero_condition P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.arithmetic_compatibility_of_three_comparisons / δ ^ 2 * X := mul_le_mul_of_nonneg_left (h_arg_5702 ω.S) (by positivity)
      _ = 16 * E.arithmetic_compatibility_of_three_comparisons * X / δ ^ 2 := by ring
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.weighted_markov_bound ω f eq_zero_of_rat_mul_integral (K := 1) one_pos h_loc_16559)
    (scale_quotient_le_delta hS hδ h_loc_21076 h_loc_3989 h_loc_9068 hΛ) ?_
  intro P _ hfP nd hinj hnd s hs exists_bounded_automorphy_factor_1 z
  have h_loc_5825 : 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * eventually_common_zero_condition P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * eventually_common_zero_condition P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have height_bihomogeneous_le : ∀ v, ((exists_factorial_unit_threshold_of_std v 0 0 : ℤ) : prime_field_alg_closure P) ≠ 0 ∨ ((exists_factorial_unit_threshold_of_std v 0 1 : ℤ) : prime_field_alg_closure P) ≠ 0 := by
    intro v
    by_contra hc
    push_neg at hc
    have h1 := congrArg (fun x : ℤ => (x : prime_field_alg_closure P)) ((Matrix.det_fin_two (exists_factorial_unit_threshold_of_std v)).symm.trans (dif_105 v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := exists_proportional_pair (h_loc_21698 (prime_field_alg_closure P)) exists_bounded_automorphy_factor_1
  have h_loc_15530 : ∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, eq_of_ratio_coordinates (height_bihomogeneous_le v) (hnd v) ?_⟩
    rw [hcs]
    simp only [homogeneous_polynomial_of_coeffs, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have h_loc_1978 : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 := by
    intro v v' hvw hdvd
    apply hvw
    apply hinj
    have hm : ((exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 : ℤ) : prime_field_alg_closure P) = 0 :=
      (CharP.intCast_eq_zero_iff (prime_field_alg_closure P) P _).2 hdvd
    push_cast at hm
    apply eq_of_ratio_coordinates (height_bihomogeneous_le v) (hnd v)
    have hw := hnd v'
    simp only [homogeneous_polynomial_of_coeffs] at hw
    rcases height_bihomogeneous_le v' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((exists_factorial_unit_threshold_of_std v 0 0 : ℤ) : prime_field_alg_closure P) * hw - (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v')).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v')).1 * hm + ((exists_factorial_unit_threshold_of_std v 0 1 : ℤ) : prime_field_alg_closure P) * hw
  obtain ⟨E', hle_121⟩ := E.exists_valuation_ring_specialization P h_loc_1978
  have h_loc_13611 : E'.uniform_polynomial_criterion ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_loc_21698 (prime_field_alg_closure P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have hg' : ∀ v, E'.g v = cast_int_matrix (prime_field_alg_closure P) (exists_factorial_unit_threshold_of_std v) := hle_121.1
      have := h_loc_15530 v
      simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg' v, cast_int_matrix, homogeneous_polynomial_of_coeffs] using this
  have h_le_776 : dist (A.map_105 P F) (E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P))) < δ / 2 := by
    have h := (h_arg_8948 P E' hle_121).2 p h_loc_13611
    have h0 := dist_nonneg (x := A.map_105 P F) (y := E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)))
    nlinarith only [h, h0, h_loc_5825, prime_bound_le]
  let z' : OnePoint (prime_field_alg_closure P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.map_105 P (homogeneous_frobenius_lift h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.map_105 P (homogeneous_frobenius_lift v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_le_7456 : finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s = E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) := by
    have hg' : ∀ v, E'.g v = cast_int_matrix (prime_field_alg_closure P) (exists_factorial_unit_threshold_of_std v) := hle_121.1
    rw [finite_point_modification_eq_data (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, fiber_invariant_smul E' _ hc0, fiber_invariant_eq E' h_loc_13611]
    · have := hnd v
      simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg' v, cast_int_matrix, homogeneous_polynomial_of_coeffs] using this
    · rw [hle_121.2.1 v, hz' v]
      rfl
  have h_loc_3572 : paired_integrals_eq_diagonal ((A.res P).M.Sub Unit) = 1 := SiegelGeneratorStep.pairing_singleton_eq_integral (A.res P)
  have hGH : dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, dist (A.map_105 P (homogeneous_frobenius_lift v)) (z (nd v)) := by
    calc dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [h_le_7456]; exact h_le_776.le
          · exact dist_finite_modification_le (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.map_105 P (homogeneous_frobenius_lift v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
  have h_le_3031 : (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [projection_finite_modification (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have h_mem_2130 : dist (A.map_105 P F).exists_maximal_ideal_of_valuation (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) +
        |(finite_point_modification (P : ℕ) (Finset.univ.image nd) z s).mul_volume_ball_le_lintegral_of_circle_average| := by
    set G := A.map_105 P F
    set H := finite_point_modification (P : ℕ) (Finset.univ.image nd) z s
    have h1 := Mri_100.dist_sq_eq_base_add_coord_sq h_loc_3572 G.exists_maximal_ideal_of_valuation H
    rw [Mri_100.valuation_projection_idem h_loc_3572, Mri_100.filtration_invariant_eq_zero h_loc_3572] at h1
    have h2 := Mri_100.dist_normalize_le_of_zero h_loc_3572 G H
    have h3 := dist_nonneg (x := G.exists_maximal_ideal_of_valuation) (y := H.exists_maximal_ideal_of_valuation)
    have h4 := dist_nonneg (x := G.exists_maximal_ideal_of_valuation) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have abv_100 := abs_nonneg H.mul_volume_ball_le_lintegral_of_circle_average
    have h7 := sq_abs H.mul_volume_ball_le_lintegral_of_circle_average
    have hb2 : dist G.exists_maximal_ideal_of_valuation H.exists_maximal_ideal_of_valuation ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have polynomial_differentiation : dist G.exists_maximal_ideal_of_valuation H ^ 2 ≤ (dist G H + |H.mul_volume_ball_le_lintegral_of_circle_average|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, abv_100]
    nlinarith only [polynomial_differentiation, h4, h5, abv_100]
  calc dist (A.map_105 P F.exists_maximal_ideal_of_valuation) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.map_105 P F).exists_maximal_ideal_of_valuation (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.map_residue_centered]
    _ ≤ dist (A.map_105 P F) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) +
        |(finite_point_modification (P : ℕ) (Finset.univ.image nd) z s).mul_volume_ball_le_lintegral_of_circle_average| := h_mem_2130
    _ ≤ δ / 2 + ∑ v, dist (A.map_105 P (homogeneous_frobenius_lift v)) (z (nd v)) + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by
        rw [h_le_3031] at *
        linarith
    _ ≤ ∑ v, dist (A.map_105 P (homogeneous_frobenius_lift v)) (z (nd v)) + δ + |∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average| := by linarith

theorem dist_filtration_le_add_one {x q : w.A.M.F} {A : ℕ} (hq : filtration_level_condition q (A : ℝ)) {e : ℝ}
    (h : dist x q ≤ e) : dist (weighted_atlas_transform.filtration_eq_self_of_bounded A x) q ≤ e + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have h1 : dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded A x) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hq' : filtration_level_condition q ((A : ℝ≥0) : ℝ) := by simpa using hq
  have hc : q.prime_weight_bound_of_uniform_estimate (A : ℝ≥0) = q := filtration_level_condition.truncate_normalized_eq hq'
  have h2 : dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) q ≤ dist x q := by
    calc dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) q = dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) (q.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x q := by simpa using (Mri_100.lipschitz_scaled_projection (A : ℝ≥0)).dist_le_mul x q
  calc dist (weighted_atlas_transform.filtration_eq_self_of_bounded A x) q ≤ dist (weighted_atlas_transform.filtration_eq_self_of_bounded A x) (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) + dist (x.prime_weight_bound_of_uniform_estimate (A : ℝ≥0)) q :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded A x)]; linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureFamily
