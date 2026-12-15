module

public import P.InvariantPairEstimate_M07945
public import P.DetOneFamilyEstimate_M26220
public import P.ExistsWeightApproximation_M67128
public import P.EqOfRatioCoordinates_M20194
public import P.EventuallyAvoidSmallDivisors_M72055
public import P.FinitePointModificationCongr_M12300
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.MatrixActionMemOfMapsLe_M07785
public import P.DistNormalizedEqAbsShift_M98400
public import P.PairingSingletonEqIntegral_M94734
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.DistNormalizeLeOfZero_M88122
public import P.ExistsUniformWeightPowerBound_M00188
public import P.BoundedFiltration_M26432
public import P.InfStepLeSumStep_M77897
public import P.ResidueWeightEqSucc_M71103
public import P.IndependentSumMatrixEstimate_M99878
public import P.AlgebraicIndependentOfAdjoinEqTop_M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixSeparation

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

set_option maxHeartbeats 800000 in
open Classical in
theorem unimodular_family_estimate {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (hA : d.UniformBoxBounds 2000) (ω : indexed_polynomial_family_parameter_condition) {δ ε : ℝ}
    (prime_bound_le : 0 < δ) {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) {Hn : ℕ} (h_le_6175 : 1 ≤ Hn)
    (hH : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) {R : ℕ}
    (hint : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hfin : ∀ v, A.type_a_weight_parity_condition (y v)) {B : ℝ} (hB : ∑ v, d.D (y v) ≤ B)
    (h_loc_13512 : 16 * ((k : ℝ) * R) * (2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 *
      Real.log (2 * Hn * ((k : ℝ) * R)))) / δ ^ 2 / (1 * ω.Λ) ≤ ε) :
    ω.hol_101 ε fun P => ∀ nd : Fin k → OnePoint (prime_field_alg_closure P), Function.Injective nd →
      (∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) → ∀ s : OnePoint (prime_field_alg_closure P), s ∉ Set.range nd →
      (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (p.2 : prime_field_alg_closure P) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (p.1 : prime_field_alg_closure P) → ∀ z : OnePoint (prime_field_alg_closure P) → (A.res P).M.F,
        dist (A.map_105 P ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hint).exi_107.exi_113 ((p.1 : ℚ), (p.2 : ℚ))))
          (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) ≤ δ / 2 + ∑ v, dist (A.map_105 P (y v)) (z (nd v)) := by
  classical
  have h_loc_21698 : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := bounded_ratio_data exists_factorial_unit_threshold_of_std dif_105 hap y R hint hfin Hn hH with hE
  have hEF : (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hint).exi_107.exi_113 ((p.1 : ℚ), (p.2 : ℚ)) = E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p) :=
    finite_fiber_map_eq _ (coprime_pair_cast_ne_zero 0 zero_ne_one hp) (coprime_pair_unimodular_family dif_105 hap hp hoff y R hint) (by simp only [eventually_bounded_family_relation_of_mem_adjoin]; ring)
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := exists_weight_approximation exists_factorial_unit_threshold_of_std dif_105 hap y R hint
  have h_loc_2030 : ∀ v, E.z v = y v := fun _ => rfl
  have h_loc_15383 : E.exists_factorial_unit_threshold_of_std = exists_factorial_unit_threshold_of_std := rfl
  have h_loc_6884 : E.H = Hn := rfl
  obtain ⟨eventually_common_zero_condition, h_arg_2681, h_arg_5702, h_arg_8948⟩ := hA.goodReduction E
  have h_loc_21076 : (0 : ℝ) ≤ k * R := by positivity
  have hle_124 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * R)) := by
    rcases eq_or_lt_of_le h_loc_21076 with h0 | h0
    · rw [← h0]; simp
    · apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k * R := by
        have h2 : 0 < k * R := by exact_mod_cast (show (0 : ℝ) < ((k * R : ℕ) : ℝ) by push_cast; exact h0)
        exact_mod_cast h2
      have h2 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_le_6175
      nlinarith
  set X : ℝ := 2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * ((k : ℝ) * R))) with hX
  let f : Nat.Primes → ℝ := fun P => 16 * E.arithmetic_compatibility_of_three_comparisons * eventually_common_zero_condition P / δ ^ 2
  have eq_zero_of_rat_mul_integral : ∀ P, 0 ≤ f P := fun P => by have := h_arg_2681 P; positivity
  have h_loc_16559 : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * ((k : ℝ) * R) * X / δ ^ 2 := by
    have hS := h_arg_5702 ω.S
    have hXE : 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (∑ v, d.D (E.z v) + 2000 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons)) ≤ X := by
      rw [h_loc_4634, hX]
      simp only [h_loc_2030, h_loc_6884]
      have : (2 * (Hn : ℝ) * (k * R)) = 2 * Hn * ((k : ℝ) * R) := rfl
      gcongr
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.arithmetic_compatibility_of_three_comparisons / δ ^ 2 * ∑ P ∈ ω.S, eventually_common_zero_condition P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.arithmetic_compatibility_of_three_comparisons / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hS.trans hXE) (by positivity)
      _ = 16 * ((k : ℝ) * R) * X / δ ^ 2 := by rw [h_loc_4634]; ring
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.weighted_markov_bound ω f eq_zero_of_rat_mul_integral (K := 1) one_pos h_loc_16559) h_loc_13512 ?_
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
    push Not at hc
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
  have h_loc_1978 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 : ℤ) : prime_field_alg_closure P) = 0 :=
      (CharP.intCast_eq_zero_iff (prime_field_alg_closure P) P _).2 hdvd
    push_cast at hm
    apply eq_of_ratio_coordinates (height_bihomogeneous_le v) (hnd v)
    have hw := hnd w
    simp only [homogeneous_polynomial_of_coeffs] at hw
    rcases height_bihomogeneous_le w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((exists_factorial_unit_threshold_of_std v 0 0 : ℤ) : prime_field_alg_closure P) * hw - (weighted_atlas_transform.field_range_le_of_ratios_generate (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (weighted_atlas_transform.field_range_le_of_ratios_generate (nd w)).1 * hm + ((exists_factorial_unit_threshold_of_std v 0 1 : ℤ) : prime_field_alg_closure P) * hw
  obtain ⟨E', hle_121⟩ := E.exists_valuation_ring_specialization P (by rw [h_loc_15383]; exact h_loc_1978)
  have h_loc_13611 : E'.uniform_polynomial_criterion ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases h_loc_21698 (prime_field_alg_closure P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := h_loc_15530 v
      simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1 v, h_loc_15383, cast_int_matrix, homogeneous_polynomial_of_coeffs] using this
  have h_le_776 : dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P))) < δ / 2 := by
    have h := (h_arg_8948 P E' hle_121).2 p h_loc_13611
    have h0 := dist_nonneg (x := A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (y := E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)))
    nlinarith only [h, h0, h_loc_5825, prime_bound_le]
  let z' : OnePoint (prime_field_alg_closure P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.map_105 P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.map_105 P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have h_le_7456 : finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s = E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) := by
    rw [finite_point_modification_eq_data (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, fiber_invariant_smul E' _ hc0, fiber_invariant_eq E' h_loc_13611]
    · have := hnd v
      simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hle_121.1 v, h_loc_15383, cast_int_matrix, homogeneous_polynomial_of_coeffs] using this
    · rw [hle_121.2.1 v, hz' v, h_loc_2030 v]
  rw [hEF]
  calc dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s)
      ≤ dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p))) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s) +
        dist (finite_point_modification (P : ℕ) (Finset.univ.image nd) z' s) (finite_point_modification (P : ℕ) (Finset.univ.image nd) z s) :=
        dist_triangle _ _ _
    _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
        gcongr
        · rw [h_le_7456]; exact h_le_776.le
        · exact dist_finite_modification_le (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
    _ = δ / 2 + ∑ v, dist (A.map_105 P (y v)) (z (nd v)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        simp only [hz']

theorem lattice_point_height_bound (ω : indexed_polynomial_family_parameter_condition) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) {H : ℝ} (hle_101 : 1 ≤ H) (h_loc_3057 : (k : ℝ) ≤ H) (h_arg_2908 : ∀ v, (|ν v| : ℝ) ≤ H)
    (hp1 : (|pt.1| : ℝ) ≤ H) (hp2 : (|pt.2| : ℝ) ≤ H) :
    ω.hol_101 (4 * H ^ 3 / ω.Λ) fun P =>
      (∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') ∧ ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2 := by
  classical
  set N₁ : ℤ := ∏ v, (pt.1 - ν v * pt.2) with hN₁
  set N₂ : ℤ := ∏ v, ∏ v' ∈ Finset.univ.erase v, (ν v - ν v') with hN₂
  have h1 : ∀ v, pt.1 - ν v * pt.2 ≠ 0 := exists_ad_nilpotent_eigenvector_of_row_pairings.2
  have h2 : ∀ v, ∀ v' ∈ Finset.univ.erase v, ν v - ν v' ≠ 0 := by
    intro v v' hv' h0
    exact (Finset.ne_of_mem_erase hv') (hν (sub_eq_zero.1 h0)).symm
  have h_ne_zero_1081 : N₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => h1 v
  have h_ne_zero_534 : N₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 (h2 v)
  have lie_103 : N₁ * N₂ ≠ 0 := mul_ne_zero h_ne_zero_1081 h_ne_zero_534
  have h_le_6259 : ∀ a : ℤ, a ≠ 0 → Real.log |(a : ℝ)| ≤ |(a : ℝ)| := by
    intro a ha
    have hpos : 0 < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have h_loc_12726 : Real.log |(N₁ : ℝ)| ≤ ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| := by
    rw [hN₁, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      have : ((pt.1 - ν v * pt.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h1 v
      exact abs_ne_zero.2 this)]
    exact Finset.sum_le_sum fun v _ => h_le_6259 _ (h1 v)
  have h_loc_5194 : Real.log |(N₂ : ℝ)| ≤ ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| := by
    rw [hN₂, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      rw [Int.cast_prod, Finset.abs_prod]
      exact Finset.prod_ne_zero_iff.2 fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    exact Finset.sum_le_sum fun v' hv' => h_le_6259 _ (h2 v v' hv')
  have hb1 : ∀ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ 2 * H ^ 2 := by
    intro v
    push_cast
    calc |(pt.1 : ℝ) - ν v * pt.2| ≤ |(pt.1 : ℝ)| + |(ν v : ℝ)| * |(pt.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H + H * H := by gcongr; exact h_arg_2908 v
      _ ≤ 2 * H ^ 2 := by nlinarith
  have hb2 : ∀ v v', |((ν v - ν v' : ℤ) : ℝ)| ≤ 2 * H := by
    intro v v'
    push_cast
    calc |(ν v : ℝ) - ν v'| ≤ |(ν v : ℝ)| + |(ν v' : ℝ)| := abs_sub _ _
      _ ≤ H + H := add_le_add (h_arg_2908 v) (h_arg_2908 v')
      _ = 2 * H := by ring
  have h_le_5243 : Real.log |((N₁ * N₂ : ℤ) : ℝ)| ≤ 4 * H ^ 3 := by
    push_cast
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast h_ne_zero_1081)) (abs_ne_zero.2 (by exact_mod_cast h_ne_zero_534))]
    have s1 : ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ k * (2 * H ^ 2) := by
      calc _ ≤ ∑ _v : Fin k, 2 * H ^ 2 := Finset.sum_le_sum fun v _ => hb1 v
        _ = k * (2 * H ^ 2) := by simp
    have s2 : ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| ≤ k * (k * (2 * H)) := by
      calc _ ≤ ∑ _v : Fin k, ∑ h_arg_7514 : Fin k, 2 * H := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)|
                ≤ ∑ v' ∈ Finset.univ.erase v, 2 * H := Finset.sum_le_sum fun v' _ => hb2 v v'
              _ ≤ ∑ h_arg_7514 : Fin k, 2 * H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ => by linarith)
        _ = k * (k * (2 * H)) := by simp
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (k : ℝ) * (2 * H ^ 2) ≤ 2 * H ^ 3 := by nlinarith
    have e2 : (k : ℝ) * (k * (2 * H)) ≤ 2 * H ^ 3 := by
      have : (k : ℝ) * k ≤ H * H := mul_le_mul h_loc_3057 h_loc_3057 matrix_comparison_of_local_data (by linarith)
      nlinarith
    linarith
  have hM := PrimeMatrices.eventually_avoid_small_divisors ω lie_103
  have h_le_3902 : 0 < ω.Λ := ω.lambda_pos
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM (div_le_div_of_nonneg_right h_le_5243 h_le_3902.le) ?_
  intro P _ hP
  refine ⟨fun v v' hvv' hd => hP ?_, fun v hd => hP ?_⟩
  · refine dvd_mul_of_dvd_right (hd.trans ?_) _
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hvv'.symm, Finset.mem_univ _⟩)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ v' ∈ Finset.univ.erase v, (ν v - ν v')) (Finset.mem_univ v))
  · exact dvd_mul_of_dvd_left (hd.trans (Finset.dvd_prod_of_mem (fun v => pt.1 - ν v * pt.2) (Finset.mem_univ v))) _

theorem rational_error_estimate_1 {G T Λ Q B L : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (h_ne_zero_368 : 0 ≤ Q)
    (hQ : Q ≤ 4 * G ^ 5) (hB : B ≤ G ^ 22) (hL : L ≤ 16 * G ^ 6) :
    16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans hle_120
  have hne_106 : 0 < G := by linarith
  have adj_101 : 0 < T := by linarith
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have hlo_121 : ∀ n : ℕ, 0 < G ^ n := fun n => pow_pos hne_106 n
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (hlo_121 100) hΛ
  have h_le_3344 : Q ^ 2 ≤ 16 * G ^ 10 := by
    have := pow_le_pow_left₀ h_ne_zero_368 hQ 2
    calc Q ^ 2 ≤ (4 * G ^ 5) ^ 2 := this
      _ = 16 * G ^ 10 := by ring
  have h_loc_20573 : 0 ≤ Q ^ 2 := sq_nonneg Q
  have abv_100 : (512000 : ℝ) ≤ G ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 6
    norm_num at this
    linarith
  have combine_arithmetic_bounds : B + 2000 * Q ^ 2 * L ≤ 2 * G ^ 22 := by
    have h1 : 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by
      rcases le_or_gt L 0 with h_lt_325 | h_lt_325
      · have : 2000 * Q ^ 2 * L ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) h_loc_20573) h_lt_325
          linarith
        have : 0 ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by positivity
        linarith
      · calc 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * L := by gcongr
          _ ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by gcongr
    have h2 : 2000 * (16 * G ^ 10) * (16 * G ^ 6) = 512000 * G ^ 16 := by ring
    have h3 : 512000 * G ^ 16 ≤ G ^ 6 * G ^ 16 := by
      have := hlo_121 16
      nlinarith
    have h4 : G ^ 6 * G ^ 16 = G ^ 22 := by ring
    linarith
  have hN : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) ≤ 1024 * G ^ 32 := by
    have e : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) = 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) := by ring
    rw [e]
    rcases le_or_gt (B + 2000 * Q ^ 2 * L) 0 with hs | hs
    · have : 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
      have : (0 : ℝ) ≤ 1024 * G ^ 32 := by positivity
      linarith
    · calc 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 32 * (16 * G ^ 10) * (2 * G ^ 22) := by gcongr
        _ = 1024 * G ^ 32 := by ring
  have e1 : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) =
      16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) / Λ := by
    field_simp
    ring
  rw [e1, div_le_div_iff₀ h_le_3902 (by positivity)]
  have polynomial_relation_iff : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ adj_101.le hle_120 2
  have pol_110 : 2 * T ≤ 2 * G := by linarith
  have h_loc_2044 : (8192 : ℝ) ≤ G ^ 65 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 65
    have h_loc_18083 : (8192 : ℝ) ≤ 100 ^ 65 := by norm_num
    linarith
  calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
      ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by
        have h4 : 0 ≤ 4 * T ^ 2 := by positivity
        have h5 : 0 ≤ 2 * T := by positivity
        calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
            ≤ 1024 * G ^ 32 * (4 * T ^ 2) * (2 * T) := by
              apply mul_le_mul_of_nonneg_right _ h5
              exact mul_le_mul_of_nonneg_right hN h4
          _ ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by gcongr
    _ = 8192 * G ^ 35 := by ring
    _ ≤ G ^ 65 * G ^ 35 := by have := hlo_121 35; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith

theorem four_mul_cube_div_le_inv {G T Λ H : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (h_ne_zero_173 : 0 ≤ H)
    (hH : H ≤ T) : 4 * H ^ 3 / Λ ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans hle_120
  have hne_106 : 0 < G := by linarith
  have adj_101 : 0 < T := by linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (pow_pos hne_106 100) hΛ
  rw [div_le_div_iff₀ h_le_3902 (by positivity)]
  have h_le_447 : H ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ h_ne_zero_173 (hH.trans hle_120) 3
  have h_loc_20101 : (8 : ℝ) ≤ G ^ 96 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 96
    have h_loc_18083 : (8 : ℝ) ≤ 100 ^ 96 := by norm_num
    linarith
  calc 4 * H ^ 3 * (2 * T) ≤ 4 * G ^ 3 * (2 * G) := by gcongr
    _ = 8 * G ^ 4 := by ring
    _ ≤ G ^ 96 * G ^ 4 := by have := pow_pos hne_106 4; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith


end ExtendedRiemannHypothesis_1.MatrixSeparation
