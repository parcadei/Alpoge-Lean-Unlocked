module

public import P.InvariantPairEstimate_M07945
import P.RationalErrorEstimate_M11239
import P.ScaleBoundSmul_M68929
import P.DetOneFamilyEstimate_M26220
import P.ExistsWeightApproximation_M67128
import P.EqOfRatioCoordinates_M20194
import P.EventuallyAvoidSmallDivisors_M72055
import P.FinitePointModificationCongr_M12300
import P.LocalizedIndicatorWeightSubEq_M07097
import P.ExistsIntermediateFieldWithIndepGenera_M67832
import P.MatrixActionMemOfMapsLe_M07785
import P.DistNormalizedEqAbsShift_M98400
import P.PairingSingletonEqIntegral_M94734
import P.ExistsMaximalIdealOfValuation_M89781
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188
import P.BoundedFiltration_M26432
import P.InfStepLeSumStep_M77897
import P.ResidueWeightEqSucc_M71103
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.MatrixSeparation

variable {w : com_125.FlatUltrafilterModel}

def projective_reduction (P : ℕ) (pt : ℤ × ℤ) : OnePoint (ZMod P) :=
  if ((pt.2 : ℤ) : ZMod P) = 0 then OnePoint.infty
  else OnePoint.some (((pt.1 : ℤ) : ZMod P) * (((pt.2 : ℤ) : ZMod P))⁻¹)

private theorem real_place_factor_modification (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    (w.core P).exi_102 (real_place_factor (P : ℕ) C Z r) = finite_point_modification (P : ℕ) (C.map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)))
      (fun s => (w.core P).exi_102 (Z (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) s))) (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) r) := by
  unfold real_place_factor Core.exi_102
  rw [measure_hom_of_singleton_bounds]

private theorem prime_field_int_cast_eq_iff_dvd (P : Nat.Primes) (x y : ℤ) : (x : prime_field_alg_closure P) = (y : prime_field_alg_closure P) ↔ ((P : ℕ) : ℤ) ∣ x - y := by
  rw [← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ)]

private theorem injective_residue_points_of_not_dvd (P : Nat.Primes) {k : ℕ} {ν : Fin k → ℤ} {pt : ℤ × ℤ}
    (hd : ∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') (ho : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2) :
    (Function.Injective fun v => ((ν v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ∧
      (∀ v, homogeneous_polynomial_of_coeffs (projective_point_matrix (ν v)) (weighted_atlas_transform.field_range_le_of_ratios_generate ((ν v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) = 0) ∧
      Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (projective_reduction (P : ℕ) pt) ∉ Set.range (fun v => ((ν v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ∧
      (weighted_atlas_transform.field_range_le_of_ratios_generate (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (projective_reduction (P : ℕ) pt))).1 * (pt.2 : prime_field_alg_closure P) =
        (weighted_atlas_transform.field_range_le_of_ratios_generate (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (projective_reduction (P : ℕ) pt))).2 * (pt.1 : prime_field_alg_closure P) ∧
      (∀ v, Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν v))) = ((ν v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ∧
      Function.Injective fun v => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν v)) := by
  have log_height_rat_cast_le_1 : ∀ a : ℤ, Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some a)) = ((a : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) :=
    fun a => by simp [Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  have hinj : Function.Injective fun v => ((ν v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
    intro v v' h
    by_contra eva_108
    exact hd v v' eva_108 ((prime_field_int_cast_eq_iff_dvd P _ _).1 (OnePoint.coe_injective h))
  refine ⟨hinj, fun v => ?_, ?_, ?_, fun v => log_height_rat_cast_le_1 (ν v), ?_⟩
  · simp [homogeneous_polynomial_of_coeffs, projective_point_matrix, weighted_atlas_transform.field_range_le_of_ratios_generate]
  · rintro ⟨v, wed_100⟩
    unfold projective_reduction at wed_100
    split_ifs at wed_100 with h0
    · simp [Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators] at wed_100
    · have h2 : (pt.2 : prime_field_alg_closure P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective
        simpa using h
      simp [Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators] at wed_100
      apply ho v
      rw [← prime_field_int_cast_eq_iff_dvd]
      push_cast
      rw [wed_100]
      field_simp
  · unfold projective_reduction
    split_ifs with h0
    · have h2 : (pt.2 : prime_field_alg_closure P) = 0 := by
        have := congrArg (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)) h0
        simpa using this
      simp [Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators, weighted_atlas_transform.field_range_le_of_ratios_generate, h2]
    · have h2 : (pt.2 : prime_field_alg_closure P) ≠ 0 := by
        intro h; apply h0
        apply (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective
        simpa using h
      simp [Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators, weighted_atlas_transform.field_range_le_of_ratios_generate]
      field_simp
  · intro v v' h
    apply hinj
    have := congrArg (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P)) h
    simp only [log_height_rat_cast_le_1] at this
    exact this

open Classical in
theorem lattice_point_scale_bound_1 {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (h_mem_1543 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) (log_height_le_of_size_bound : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_le_4013 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_loc_22470 : (R : ℝ) ≤ sc.G ^ 4)
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) (z : Fin k → Inv_100 w Γ) {o : ℝ} (ho : ∀ v, wit_102 (z v) (R / t) o)
    (hz : ∀ v, FiniteIndexData.cartier_image_condition (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    sc.ω.hol_101 (1 / sc.T) fun P =>
      (Function.Injective fun v => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν v))) ∧
      ∀ (y : Fin k → (w.core P).W'.M.F) (Z : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F),
        (∀ v, Z (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν v))) = t • y v) →
        dist (w.A.map_105 P ((has_100 hν pt t R z).Y X))
          ((w.core P).exi_102 (((k : ℝ≥0) * t)⁻¹ •
            real_place_factor (P : ℕ) (Finset.univ.image fun v => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν v))) Z (projective_reduction (P : ℕ) pt))) ≤
          2 * (∑ v, dist (w.A.map_105 P ((z v).Y X)) ((w.core P).exi_102 (y v))) / k + 10 * o + 20 / t + 10 / sc.T := by
  classical
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have h_loc_5913 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_lt_269 : (0 : ℝ) < t := lt_of_lt_of_le h_loc_18580 htT
  have exc_101 : 0 < t := by exact_mod_cast h_lt_269
  have prime_measure_eq_4 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  set H : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_arg_11003
  have hle_101 : 1 ≤ H := Real.one_le_rpow (by linarith) (by norm_num)
  have hHT : H ≤ sc.T := by
    calc H ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_1001 : 0 ≤ o := by
    obtain ⟨u, -, hud⟩ := ho ⟨0, by omega⟩ X hX
    exact dist_nonneg.trans hud
  have h_loc_19368 : ∀ v, ∃ stable_under_fiber_extension : w.A.M.F, w.A.type_a_weight_parity_condition stable_under_fiber_extension ∧ weighted_atlas_transform.is_bounded_integral_filtration stable_under_fiber_extension (2 * R + 2) ∧ w.d.D stable_under_fiber_extension ≤ t * sc.G ^ 20 ∧
      dist stable_under_fiber_extension (t • (z v).Y X) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) := by
    intro v
    obtain ⟨u, h_mem_55, hud⟩ := ho v X hX
    exact exists_weight_parity_element w ((z v).mean X hX) exc_101 h_mem_55 hud (hz v X hX)
  choose stable_under_fiber_extension h_finite_105 h_loc_14257 h_mem_1693 h_arg_65 using h_loc_19368
  have hℓ : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) (t • (z v).Y X) ≤ 2 * (t * o) + 1 := by
    intro v
    obtain ⟨u, h_mem_55, hud⟩ := ho v X hX
    exact scaled_filtration_error_le_one exc_101 h_mem_55 hud
  set exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => projective_point_matrix (ν v) with h_ne_zero_105
  have dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1 := fun v => projective_point_det_ne_zero (ν v)
  have hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0 := pairwise_projective_cross_products_ne_1 hν
  set D₂ := unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap stable_under_fiber_extension (2 * R + 2) h_loc_14257 with h_loc_679
  set F₂ := D₂.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) with hF₂
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 exists_ad_nilpotent_eigenvector_of_row_pairings.1
  have tan_101 : ((pt.1 : ℚ), (pt.2 : ℚ)) ≠ 0 := coprime_pair_cast_ne_zero 0 zero_ne_one hp
  set cc : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hcc
  have h_loc_20428 : (cc : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hcc]; push_cast; ring
  have hY : (has_100 hν pt t R z).Y X = cc • ((wei_102 hν t R z X).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation := rfl
  have hlo_133 := weighted_atlas_transform.dist_eval_le_sum_dist (wei_102 hν t R z X) D₂ rfl _ tan_101
  have bounded_integral_weighted_coeff : ∀ v, (wei_102 hν t R z X).z v = weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X) := fun v => rfl
  have h_diff_64 : ∀ v, D₂.z v = stable_under_fiber_extension v := fun v => rfl
  simp only [bounded_integral_weighted_coeff, h_diff_64] at hlo_133
  have outside_exceptional_primes : ∀ v, dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) (stable_under_fiber_extension v) ≤ 3 + 2 * (t * (1 / sc.T)) + 6 * (t * o) := by
    intro v
    have := dist_triangle (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) (t • (z v).Y X) (stable_under_fiber_extension v)
    linarith [hℓ v, h_arg_65 v, dist_comm (stable_under_fiber_extension v) (t • (z v).Y X)]
  have h_le_776 : dist ((has_100 hν pt t R z).Y X) (cc • F₂.exists_maximal_ideal_of_valuation) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := by
    rw [hY, Ari_102.MetricCone.dist_smul_smul]
    gcongr
    calc _ ≤ _ := Mri_100.dist_normalize_le_of_zero (paired_integrals_unit w.A) _ _
      _ ≤ _ := hlo_133
      _ ≤ ∑ _v : Fin k, (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o)) := Finset.sum_le_sum fun v _ => outside_exceptional_primes v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  set Hn : ℕ := ⌈H⌉₊ with h_le_6175
  have h_loc_5617 : 1 ≤ Hn := Nat.one_le_iff_ne_zero.2 (by
    rw [h_le_6175]; exact (Nat.ceil_pos.2 (by linarith)).ne')
  have h_loc_19780 : (Hn : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hsup : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn := by
    intro v
    have hν' : (ν v).natAbs ≤ Hn := by
      have h1 : ((ν v).natAbs : ℝ) ≤ H := by rw [Nat.cast_natAbs, Int.cast_abs]; exact log_height_le_of_size_bound.1 v
      exact_mod_cast h1.trans (Nat.le_ceil H)
    unfold valued_linear_size
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j <;> simp [exists_factorial_unit_threshold_of_std, projective_point_matrix, h_loc_5617, hν']
  have hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * pt.1 + exists_factorial_unit_threshold_of_std v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply exists_ad_nilpotent_eigenvector_of_row_pairings.2 v
    simp [exists_factorial_unit_threshold_of_std, projective_point_matrix] at h
    linarith
  have hB : ∑ v, w.d.D (stable_under_fiber_extension v) ≤ k * (t * sc.G ^ 20) := by
    calc _ ≤ ∑ _v : Fin k, t * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_mem_1693 v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_loc_213 : (k : ℝ) ≤ sc.G := h_mem_1543.trans (hHT.trans h_loc_5913)
  have hQ : (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 5 := by
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ continuous_matrix_eq
    have h_le_389 : ((2 * R + 2 : ℕ) : ℝ) ≤ 4 * sc.G ^ 4 := by push_cast; linarith
    calc (k : ℝ) * ((2 * R + 2 : ℕ) : ℝ) ≤ sc.G * (4 * sc.G ^ 4) := by gcongr
      _ = 4 * sc.G ^ 5 := by ring
  have h_lt_646 : (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G ^ 22 := by
    calc (k : ℝ) * (t * sc.G ^ 20) ≤ sc.G * (sc.G * sc.G ^ 20) := by gcongr
      _ = sc.G ^ 22 := by ring
  have hL : Real.log (2 * Hn * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ))) ≤ 16 * sc.G ^ 6 := by
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : (Hn : ℝ) ≤ 2 * sc.G := by linarith
    calc 2 * (Hn : ℝ) * ((k : ℝ) * ((2 * R + 2 : ℕ) : ℝ)) ≤ 2 * (2 * sc.G) * (4 * sc.G ^ 5) := by gcongr
      _ = 16 * sc.G ^ 6 := by ring
  have h_loc_13512 := rational_error_estimate_1 h_loc_22210 h_loc_5913 hΛ (by positivity) hQ h_lt_646 hL
  have hM1 := unimodular_family_estimate w.exists_bihomogeneous_coordinates sc.ω (by positivity : (0 : ℝ) < 1 / (2 * sc.T)) exists_factorial_unit_threshold_of_std dif_105 hap h_loc_5617 hsup hp hoff stable_under_fiber_extension
    h_loc_14257 h_finite_105 hB h_loc_13512
  have hM2 := lattice_point_height_bound sc.ω hν exists_ad_nilpotent_eigenvector_of_row_pairings hle_101 h_mem_1543 log_height_le_of_size_bound.1 log_height_le_of_size_bound.2.1 log_height_le_of_size_bound.2.2
  have hn := four_mul_cube_div_le_inv h_loc_22210 h_loc_5913 hΛ (by linarith) hHT
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hM2 hM1) (by
    have : 1 / (2 * sc.T) + 1 / (2 * sc.T) = 1 / sc.T := by field_simp; ring
    linarith) ?_
  intro P _ hPQ
  obtain ⟨⟨hd, h_le_4539⟩, hfP⟩ := hPQ
  obtain ⟨h_inj_110, height_bihomogeneous_le, h_arg_5609, exists_bounded_automorphy_factor_1, h_loc_22561, h_inj_115⟩ := injective_residue_points_of_not_dvd P hd h_le_4539
  refine ⟨h_inj_115, fun y Z int_109 => ?_⟩
  set nd : Fin k → OnePoint (prime_field_alg_closure P) := fun v => ((ν v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) with hnd
  set s : OnePoint (prime_field_alg_closure P) := Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (projective_reduction (P : ℕ) pt) with hs
  set h_loc_21597 : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F :=
    fun u => (w.core P).exi_102 (Z (Function.invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) u)) with h_loc_12379
  have h_loc_12059 : ∀ v, h_loc_21597 (nd v) = t • (w.core P).exi_102 (y v) := by
    intro v
    simp only [h_loc_12379, hnd]
    rw [← h_loc_22561 v, Function.leftInverse_invFun (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)).injective, int_109 v, Core.map_nnreal_smul]
  have hC : (Finset.univ.image fun v => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν v))).map (Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ)) =
      Finset.univ.image nd := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  have htarget : (w.core P).exi_102 (cc • real_place_factor (P : ℕ) (Finset.univ.image fun v => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (ν v))) Z
      (projective_reduction (P : ℕ) pt)) = cc • finite_point_modification (P : ℕ) (Finset.univ.image nd) h_loc_21597 s := by
    rw [Core.map_nnreal_smul, real_place_factor_modification, hC]
  rw [htarget]
  have h_loc_3572 : paired_integrals_eq_diagonal ((w.A.res P).M.Sub Unit) = 1 := SiegelGeneratorStep.pairing_singleton_eq_integral (w.A.res P)
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  set H₀ := finite_point_modification (P : ℕ) (Finset.univ.image nd) h_loc_21597 s with h_loc_107
  set exists_monic_division_degree_bound : Fin k → ℝ := fun v => dist (w.A.map_105 P ((z v).Y X)) ((w.core P).exi_102 (y v)) with h_loc_17015
  have h_loc_5825 := hfP nd h_inj_110 height_bihomogeneous_le s h_arg_5609 exists_bounded_automorphy_factor_1 h_loc_21597
  have h_le_4473 : ∀ v, |((w.core P).exi_102 (y v)).mul_volume_ball_le_lintegral_of_circle_average| ≤ exists_monic_division_degree_bound v := by
    intro v
    have h := Mri_100.abs_sub_le_dist_of_normalized h_loc_3572 (w.A.map_105 P ((z v).Y X)) ((w.core P).exi_102 (y v))
    rw [(residue_map_preserves_invariants P _).1, (z v).mean X hX, zero_sub, abs_neg] at h
    exact h
  have h_le_3031 : |H₀.mul_volume_ball_le_lintegral_of_circle_average| ≤ t * ∑ v, exists_monic_division_degree_bound v := by
    rw [h_loc_107, projection_finite_modification (p := (P : ℕ)) (N := Finset.univ.image nd) (z := h_loc_21597) (s := s),
      Finset.sum_image (fun a _ b _ h => h_inj_110 h)]
    simp only [h_loc_12059, Mri_100.residue_weight_eq_succ]
    rw [← Finset.mul_sum, abs_mul, abs_of_nonneg h_lt_269.le]
    gcongr
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => h_le_4473 v)
  have h_mem_2130 : dist (w.A.map_105 P F₂).exists_maximal_ideal_of_valuation H₀ ≤ dist (w.A.map_105 P F₂) H₀ + |H₀.mul_volume_ball_le_lintegral_of_circle_average| := by
    set G₀ := w.A.map_105 P F₂
    have h1 := Mri_100.dist_sq_eq_base_add_coord_sq h_loc_3572 G₀.exists_maximal_ideal_of_valuation H₀
    rw [Mri_100.valuation_projection_idem h_loc_3572, Mri_100.filtration_invariant_eq_zero h_loc_3572] at h1
    have h2 := Mri_100.dist_normalize_le_of_zero h_loc_3572 G₀ H₀
    have h3 := dist_nonneg (x := G₀.exists_maximal_ideal_of_valuation) (y := H₀.exists_maximal_ideal_of_valuation)
    have h4 := dist_nonneg (x := G₀.exists_maximal_ideal_of_valuation) (y := H₀)
    have h5 := dist_nonneg (x := G₀) (y := H₀)
    have abv_100 := abs_nonneg H₀.mul_volume_ball_le_lintegral_of_circle_average
    have h7 := sq_abs H₀.mul_volume_ball_le_lintegral_of_circle_average
    have hb2 : dist G₀.exists_maximal_ideal_of_valuation H₀.exists_maximal_ideal_of_valuation ^ 2 ≤ dist G₀ H₀ ^ 2 := by nlinarith only [h2, h3]
    have polynomial_differentiation : dist G₀.exists_maximal_ideal_of_valuation H₀ ^ 2 ≤ (dist G₀ H₀ + |H₀.mul_volume_ball_le_lintegral_of_circle_average|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, abv_100]
    nlinarith only [polynomial_differentiation, h4, h5, abv_100]
  have h_le_8112 : ∀ v, dist (w.A.map_105 P (stable_under_fiber_extension v)) (h_loc_21597 (nd v)) ≤ (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * exists_monic_division_degree_bound v := by
    intro v
    rw [h_loc_12059 v]
    have h1 : dist (w.A.map_105 P (stable_under_fiber_extension v)) (w.A.map_105 P (t • (z v).Y X)) ≤ 2 + 2 * (t * (1 / sc.T)) + 4 * (t * o) :=
      (dist_map_to_residue_field_le P _ _).trans (h_arg_65 v)
    have h2 : dist (w.A.map_105 P (t • (z v).Y X)) (t • (w.core P).exi_102 (y v)) = t * exists_monic_division_degree_bound v := by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Ari_102.MetricCone.dist_smul_smul]
    linarith [dist_triangle (w.A.map_105 P (stable_under_fiber_extension v)) (w.A.map_105 P (t • (z v).Y X)) (t • (w.core P).exi_102 (y v))]
  have hsum : ∑ v, dist (w.A.map_105 P (stable_under_fiber_extension v)) (h_loc_21597 (nd v)) ≤
      k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, exists_monic_division_degree_bound v := by
    calc _ ≤ ∑ v, ((2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * exists_monic_division_degree_bound v) := Finset.sum_le_sum fun v _ => h_le_8112 v
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
  have h_le_8522 : dist (w.A.map_105 P (cc • F₂.exists_maximal_ideal_of_valuation)) (cc • H₀) ≤
      (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * ∑ v, exists_monic_division_degree_bound v) +
        t * ∑ v, exists_monic_division_degree_bound v) := by
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Lift.map_residue_centered, Ari_102.MetricCone.dist_smul_smul]
    gcongr
    linarith
  have h_le_5882 : dist (w.A.map_105 P ((has_100 hν pt t R z).Y X)) (w.A.map_105 P (cc • F₂.exists_maximal_ideal_of_valuation)) ≤
      (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) := (dist_map_to_residue_field_le P _ _).trans h_le_776
  have h_loc_16003 := dist_triangle (w.A.map_105 P ((has_100 hν pt t R z).Y X)) (w.A.map_105 P (cc • F₂.exists_maximal_ideal_of_valuation)) (cc • H₀)
  set HeightGrowthBounds := ∑ v, exists_monic_division_degree_bound v with hSd
  have prime_condition_of_integral_matrix : (0 : ℝ) < k * t := by positivity
  have e1 : (cc : ℝ) * (k * (3 + 2 * (t * (1 / sc.T)) + 6 * (t * o))) = 3 / t + 2 / sc.T + 6 * o := by
    rw [h_loc_20428]; field_simp
  have e2 : (cc : ℝ) * (1 / (2 * sc.T) / 2 + (k * (2 + 2 * (t * (1 / sc.T)) + 4 * (t * o)) + t * HeightGrowthBounds) + t * HeightGrowthBounds) =
      1 / (4 * sc.T * (k * t)) + (2 / t + 2 / sc.T + 4 * o) + 2 * HeightGrowthBounds / k := by
    rw [h_loc_20428]; field_simp; ring
  have spe_100 : 1 / (4 * sc.T * (k * t)) ≤ 1 / t := by
    apply one_div_le_one_div_of_le h_lt_269
    have h1 : (1 : ℝ) ≤ 4 * sc.T * k := by nlinarith only [h_loc_22210, prime_measure_eq_4]
    calc (t : ℝ) = 1 * t := (one_mul _).symm
      _ ≤ (4 * sc.T * k) * t := by gcongr
      _ = 4 * sc.T * (k * t) := by ring
  have finite_prime_condition_of_max_valuation_diff : 2 * HeightGrowthBounds / k = 2 * (∑ v, dist (w.A.map_105 P ((z v).Y X)) ((w.core P).exi_102 (y v))) / k := rfl
  have exists_strip_exp_power : 0 ≤ 1 / (t : ℝ) := by positivity
  have h_mem_2404 : 0 ≤ 1 / sc.T := by positivity
  have f1 : 20 / (t : ℝ) = 20 * (1 / t) := by ring
  have f2 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  have map_ring_bifiltration_exp_mul_exp : 3 / (t : ℝ) = 3 * (1 / t) := by ring
  have lie_bracket_matrix_intertwine : 2 / (t : ℝ) = 2 * (1 / t) := by ring
  have bracket_eq_zero_of_fixed : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [h_loc_16003, h_le_5882, h_le_8522, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, exists_strip_exp_power, h_mem_2404, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed]

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeConfiguration
