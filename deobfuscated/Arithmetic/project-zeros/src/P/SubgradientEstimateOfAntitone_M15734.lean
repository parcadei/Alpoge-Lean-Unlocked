module

public import P.ConfigurationMapNormalization_M98452
public import P.PrimeSpecializationOfUniformizer_M14906
public import P.MixedRadixInjective_M39578
public import P.PrimePowerWeightFamilyEstimate_M21588
public import P.PrimePowerResidueFamilyEstimate_M90504
public import P.ExistsGaloisResidueError_M11583
public import P.BilinearFormLowerBound_M98193
public import P.NonnegativeFamilyBoundZero_M66618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticVolume_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily com_125.Field.Quantitative_1 Ari_102.MetricCone Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
  Ari_102.PrimeLocalAnalysis.ResidueSums

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem subgradient_estimate_of_antitone {m Q : ℕ} [NeZero Q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m Q) (P : Nat.Primes)
    (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / 4 ∧ (P : ℕ) ^ m ≤ Q := by
  obtain ⟨h_loc_6340, hIn, -⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_1684⟩, ⟨-, -, h_loc_22088, hlo, -⟩⟩, -, -, extension_size_le⟩, -, -⟩ := ha
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.hundred_le_thirtieth_power
  have hτ := sc.tau_pos
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_5813 : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_mem_2083 (by omega)).trans hlo
  have hle_130 : 0 < sc.lo := by linarith
  have h_mem_1528 : 0 ≤ sc.Y := hP0.trans h_loc_19448
  have h_loc_542 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_loc_19448 m
  have h_loc_3991 : ((P : ℕ) ^ m : ℕ) ≤ Q := by
    have h1 : (P : ℝ) ^ m ≤ Q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have h_le_1780 : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg h_mem_1528 m]
      linarith [hq.1]
    exact_mod_cast h1
  refine ⟨?_, h_loc_3991⟩
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_domain
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.card_domain_le_bound
  have h_loc_2831 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.extension_set_of_finset 25 with h | h
    · linarith
    · have h2 : w.extension_set_of_finset ^ 2 ≤ w.extension_set_of_finset ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have tan_101 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_le_892 : sc.Y ^ m * sc.lo ≤ Q := hq.1
  push_cast
  rw [div_le_iff₀ tan_101]
  have h_le_42 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_1684 (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have hlo_102 : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have h_le_7649 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_1528 m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left h_loc_542 (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * Q := mul_le_mul_of_nonneg_left h_le_892 (by linarith)

theorem power_basis_pairing_error {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (nor_101 : 2 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (hq : SmallRangeSequence w sc m q) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form (R.pow_100 a q X) (witt_lift_matrix_condition w.W X) - galois_weight_bound_2 m a| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨h_loc_6340, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  obtain ⟨h_loc_13532, hsupp, -⟩ := PlaceMeasure_9.exists_supported_pairing_bound nor_101 ha
  have h_loc_2831 := PlaceMeasure_9.four_mul_card_places_le ha
  have h_loc_10925 := PlaceMeasure_9.power_basis_different_norm_bound R hc nor_101 ha hq hX
  obtain ⟨-, h_arg_6923, lie_103⟩ := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  set x := R.pow_100 a q X with h_arg_1444
  have h_loc_2793 : w.WeightedFiberEstimate x sc.G sc.G sc.e := h_arg_6923
  have hN : sc.ω.hol_101 (1 / 10) fun P => ∀ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n),
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n sc.τ E (fun _ => w.conjugate_integer_family 1 X) →
        dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun i => a i.2) E) ≤ sc.e := lie_103
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact h_loc_13532 i.2
  have h_mem_2159 : ∀ P ∈ sc.ω.S, ∀ [Fact (P : ℕ).Prime],
      ∑ i : Unit × (L ≃ₐ[ℚ] L), com_125.Cone.paired_integrals_eq_diagonal (P : ℕ) (RationalUltrascale.depth sc m).n (a i.2) = galois_weight_bound_2 m a := by
    intro P hP _
    rw [PlaceMeasure_9.sum_unit_prod_galois (fun τ => com_125.Cone.paired_integrals_eq_diagonal (P : ℕ) (RationalUltrascale.depth sc m).n (a τ))]
    unfold galois_weight_bound_2
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hn]
    exact paired_integral_eq_weight_integral w.exists_int_of_linear_tests P (h_loc_13532 τ).1 (hsupp τ) (sc.exists_computable_growth_exponent P hP).1
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ adj_101] at he1
  have h_le_4378 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith)
  have h_lt_922 : sc.e ≤ 1 := by linarith
  have hτ := sc.tau_pos
  have h_le_2088 := sc.tau_eq_1
  have h_loc_6784 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ adj_101]; linarith
  have h_loc_20398 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_loc_6784 4
  have h_loc_3603 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := hq.2
  have hcard : Real.log (Fintype.card (mem_of_coordinate_extension w.D q)) ≤ sc.T := by
    rw [w.card_coordinate_extension_1]; push_cast; rw [Real.log_pow]; exact h_loc_3603
  have h_mem_2344 : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n),
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n sc.τ E (fun _ => w.conjugate_integer_family 1 X) →
        dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      ∃ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n),
        dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun i => a i.2) E) ≤ sc.e ∧
        |matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) X) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun i => a i.2) E) - galois_weight_bound_2 m a| ≤
          (isi_100 x + sc.e) * (4 * sc.e / sc.T) := by
    intro P hP hQ
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    haveI : NeZero ((P : ℕ) ^ (RationalUltrascale.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.GermExpressionBound := hIn hP
    have h_loc_20222 := subgradient_estimate_of_antitone hc ha hq P hP
    have hm' : (P : ℕ) ^ (RationalUltrascale.depth sc m).n ≤ q := by rw [hn]; exact h_loc_20222.2
    have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4 := by
      rw [hn]; exact h_loc_20222.1
    obtain ⟨Θ, _, _, E, indexed_auxiliary_polynomial_1, dec, hinj, h_le_784, h_loc_13119, h_loc_14888⟩ := ResidueRingCounting.exists_finite_encoding_of_pow_le w hSp hX hm'
    have h1 := hQ E (com_125.Field.Quantitative_1.AdelicResidues.prime_power_approximation_mono w h_loc_13119 (hε.trans (by linarith)))
    refine ⟨E, h1, ?_⟩
    classical
    have h_loc_3572 := ArithmeticResiduePositivity.prime_power_weight_family_estimate w P (sc.ω.seven_le_mem P hP) hA h_le_784
    rw [h_mem_2159 P hP, ← injective_decoder_estimate (w.A.res P) dec hinj (fun o i => E i o) indexed_auxiliary_polynomial_1] at h_loc_3572
    have h_loc_7266 : Loc (fun o => dec ((fun i => E i o), indexed_auxiliary_polynomial_1 o)) := h_le_784.1.comp dec
    have hε0 : 0 ≤ (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / q := by positivity
    have h_loc_20415 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / q ≤ (sc.e / sc.T) ^ 4 := by
      linarith
    have hε2 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (RationalUltrascale.depth sc m).n : ℕ) : ℝ) / q ≤ 1 / 2 := by
      have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
      linarith
    have h_analytic_41 := dist_le_of_rare_disagreement_1 (w.A.res P) hX.1 h_loc_7266 h_loc_14888 hε2 hcard
    have pairing_sub_left := approximation_exponent_le_2 hT he he1 hε0 h_loc_20415
    obtain ⟨cc, hcc⟩ : ∃ cc : (w.A.res P).M.F, cc = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun i => a i.2) E :=
      ⟨_, rfl⟩
    rw [← hcc]
    rw [← hcc] at h_loc_3572 h1
    have hnc : isi_100 cc ≤ isi_100 x + sc.e := by
      have h_loc_16003 := dist_triangle cc (w.dist_le_of_rare_residue_error P x) 0
      have h_loc_21736 : dist cc (w.dist_le_of_rare_residue_error P x) ≤ sc.e := (dist_comm _ _).le.trans h1
      have hr : dist (w.dist_le_of_rare_residue_error P x) 0 = isi_100 x := (w.projection_preserves_coordinate_and_size hSp x).2
      calc isi_100 cc = dist cc 0 := rfl
        _ ≤ dist cc (w.dist_le_of_rare_residue_error P x) + dist (w.dist_le_of_rare_residue_error P x) 0 := h_loc_16003
        _ ≤ sc.e + isi_100 x := add_le_add h_loc_21736 hr.le
        _ = isi_100 x + sc.e := add_comm _ _
    have habs := Ari_102.MetricCone.pairing_sub_profile_bound cc (witt_lift_matrix_condition (w.A.res P) X) (witt_lift_matrix_condition (w.A.res P) fun o => dec ((fun i => E i o), indexed_auxiliary_polynomial_1 o))
    rw [matrix_family_pairing_comm cc, matrix_family_pairing_comm cc, h_loc_3572] at habs
    have hdist : dist (witt_lift_matrix_condition (w.A.res P) X) (witt_lift_matrix_condition (w.A.res P) fun o => dec ((fun i => E i o), indexed_auxiliary_polynomial_1 o)) ≤
        4 * sc.e / sc.T := by
      calc _ ≤ _ := h_analytic_41
        _ ≤ 2 * (2 * sc.e / sc.T) := by linarith
        _ = 4 * sc.e / sc.T := by ring
    have h_loc_4851 : 0 ≤ isi_100 x + sc.e := by have := matrix_norm_nonneg x; linarith
    calc _ ≤ isi_100 cc * dist (witt_lift_matrix_condition (w.A.res P) X) (witt_lift_matrix_condition (w.A.res P) fun o => dec ((fun i => E i o), indexed_auxiliary_polynomial_1 o)) := habs
      _ ≤ (isi_100 x + sc.e) * (4 * sc.e / sc.T) := mul_le_mul hnc hdist dist_nonneg h_loc_4851
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt adj_101.le
  have h_le_5896 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_loc_23778 : 1 ≤ √sc.T := by linarith
  have h_le_6496 : √sc.T ≤ sc.T / 10 := by nlinarith only [hsq, h_le_5896]
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [siegel_uniformization_1.H hX, w.card_coordinate_extension_1, Nat.cast_pow, Real.log_pow]
  have dimension_eq_1 : isi_100 (witt_lift_matrix_condition w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [local_value_sq_eq hX.1, hH]
  have h_le_5005 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← dimension_eq_1]; positivity
  have h_ne_zero_861 : 0 ≤ isi_100 x := matrix_norm_nonneg _
  have hA : isi_100 x ≤ sc.T := by
    by_contra hlt
    push_neg at hlt
    nlinarith only [h_loc_10925, mul_le_mul_of_nonneg_right h_loc_2831 adj_101.le, mul_self_lt_mul_self adj_101.le hlt]
  have first_period_eq : 0 ≤ galois_weight_bound_2 m a := by
    unfold galois_weight_bound_2 weight_family_integral
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_le_6343 : (isi_100 x + sc.e) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
    have h1 : (isi_100 x + sc.e) * (4 * sc.e / sc.T) ≤ (sc.T + 1) * (4 * sc.e / sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (sc.T + 1) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
      rw [mul_div_assoc', div_le_iff₀ adj_101]; nlinarith only [he, hT]
    linarith
  obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists _ hN (by norm_num)
  have hSp : P ∈ w.GermExpressionBound := hIn hP
  obtain ⟨E, h1, hE⟩ := h_mem_2344 P hP hQ
  have h_loc_20742 : isi_100 (witt_lift_matrix_condition (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [local_value_sq_eq hX.1, hH]
  have h_le_3263 : isi_100 (witt_lift_matrix_condition (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [h_loc_20742]; exact h_loc_3603))
  have h_loc_10644 : matrix_family_bilinear_form x (witt_lift_matrix_condition w.W X) ≤ matrix_family_bilinear_form (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W X)) := by
    rw [w.residue_map_eq_of_prime hSp, w.residue_map_eq_of_prime hSp]; exact com_125.Field.GradedCoefficientSystem.pairing_le_residue_pairing _ _ _
  rw [w.residue_error_eq_restriction hSp hX.1, matrix_family_pairing_comm (w.dist_le_of_rare_residue_error P x)] at h_loc_10644
  have homogeneous_component_mem_move := Ari_102.MetricCone.pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition (w.A.res P) X) (w.dist_le_of_rare_residue_error P x)
    (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun i => a i.2) E)
  have height_bound_prod : isi_100 (witt_lift_matrix_condition (w.A.res P) X) * dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun i => a i.2) E) ≤
      √sc.T * sc.e := mul_le_mul h_le_3263 h1 dist_nonneg (by positivity)
  have h_loc_24930 := abs_le.mp hE
  have h_le_8493 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_le_6496 he.le
  have h_loc_10516 : 40 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
  have hfin : 40 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_loc_10516 he.le
    linarith
  have h_loc_13604 : sc.e ≤ sc.e * sc.T := by nlinarith only [he, hT]
  have h_loc_7700 : matrix_family_bilinear_form x (witt_lift_matrix_condition w.W X) ≤ galois_weight_bound_2 m a + sc.e * sc.T ^ 2 := by
    linarith only [h_loc_10644, homogeneous_component_mem_move, height_bound_prod, h_loc_24930.2, h_le_6343, h_le_8493, h_loc_13604, hfin, he]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ (RationalUltrascale.depth sc m).n),
      w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n sc.τ E (fun _ => w.conjugate_integer_family 1 X) →
        dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      dist (w.dist_le_of_rare_residue_error P x) (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W X)) ≤ sc.e +
        √((isi_100 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * galois_weight_bound_2 m a +
          2 * ((isi_100 x + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (isi_100 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * galois_weight_bound_2 m a +
          2 * ((isi_100 x + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.GermExpressionBound := hIn hP
    obtain ⟨E, h1, hE⟩ := h_mem_2344 P hP hQ
    rw [w.residue_error_eq_restriction hSp hX.1]
    set cc := w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun i => a i.2) E with hcc
    have h_loc_5286 : isi_100 (witt_lift_matrix_condition (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [local_value_sq_eq hX.1, hH]
    have hnc : isi_100 cc ≤ isi_100 x + sc.e := by
      have h_loc_16003 := dist_triangle cc (w.dist_le_of_rare_residue_error P x) 0
      have hr : isi_100 (w.dist_le_of_rare_residue_error P x) = isi_100 x := (w.projection_preserves_coordinate_and_size hSp x).2
      have h2 : dist cc (w.dist_le_of_rare_residue_error P x) + dist (w.dist_le_of_rare_residue_error P x) 0 ≤ sc.e + isi_100 x :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : isi_100 cc ≤ sc.e + isi_100 x := h_loc_16003.trans h2
      linarith
    have hc0 := matrix_norm_nonneg cc
    have h_loc_24930 := abs_le.mp hE
    have hcomm : matrix_family_bilinear_form cc (witt_lift_matrix_condition (w.A.res P) X) = matrix_family_bilinear_form (witt_lift_matrix_condition (w.A.res P) X) cc := matrix_family_pairing_comm _ _
    have hdi_100 : dist cc (witt_lift_matrix_condition (w.A.res P) X) ^ 2 = isi_100 cc ^ 2 + isi_100 (witt_lift_matrix_condition (w.A.res P) X) ^ 2 -
        2 * matrix_family_bilinear_form cc (witt_lift_matrix_condition (w.A.res P) X) := dist_sq_eq_symm_integral _ _
    have h_loc_12723 : dist cc (witt_lift_matrix_condition (w.A.res P) X) ^ 2 ≤ (isi_100 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q -
        2 * galois_weight_bound_2 m a + 2 * ((isi_100 x + sc.e) * (4 * sc.e / sc.T)) := by
      rw [hdi_100, h_loc_5286, hcomm]
      have := pow_le_pow_left₀ hc0 hnc 2
      linarith [h_loc_24930.1]
    refine ⟨?_, le_trans (sq_nonneg _) h_loc_12723⟩
    calc dist (w.dist_le_of_rare_residue_error P x) (witt_lift_matrix_condition (w.A.res P) X)
        ≤ dist (w.dist_le_of_rare_residue_error P x) cc + dist cc (witt_lift_matrix_condition (w.A.res P) X) := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le h_loc_12723)
  have hM := indexed_polynomial_family_parameter_condition.hol_101.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have hlo_118 := (hcone P hP hQ).2
  have hle_122 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact h_loc_3603
  have hFa := weighted_fiber_estimate_of_entropy w hX.1 h_loc_23778 he h_lt_922 hle_122
  rw [hsq] at hFa
  have h_ne_zero_650 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_le_7940 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith only [hT]
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_domain_le_bound h_loc_6340
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.extension_set_of_finset := le_trans has_matrix_derivative_at_ratio w.card_domain_le_bound
  have h_loc_13512 := com_125.Field.Quantitative_1.RealEmbeddings.quadratic_scale_estimate_1 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT hle_120 he he1 sc.bound_trans_eq h_ne_zero_650 h_le_7940
    (Real.sqrt_nonneg _) (by linarith only [h_le_6496, hT]) hc0 h_loc_6340 has_matrix_derivative_at_ratio h_loc_24193 rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_ne_zero_650, h_lt_922]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_lt_922, hle_120, hT]
  have h_lt_1189 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_ne_zero_650, hle_120, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.weighted_fiber_distance_bound h_loc_2793 hFa he hS1 hS2 hK0 sc.ω hIn hM h_loc_13512
  have h_loc_9582 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have valuation_extension_6 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_extension_6]]
    exact Real.sqrt_sq he.le
  rw [h_loc_9582, dimension_eq_1] at key
  set ρ := (isi_100 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * galois_weight_bound_2 m a +
    2 * ((isi_100 x + sc.e) * (4 * sc.e / sc.T)) with hρ
  have det_eq_weight_two_minor := Real.sq_sqrt hlo_118
  have hs0 := Real.sqrt_nonneg ρ
  have h_le_4387 : (isi_100 x + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h_loc_102 : ρ ≤ (2 * sc.T) ^ 2 := by
    rw [hρ]; nlinarith only [h_le_4387, h_loc_3603, first_period_eq, h_le_6343, h_lt_922, hT]
  have h_le_7763 : √ρ ≤ 2 * sc.T := by
    rw [show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_loc_102
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (sc.e + √ρ + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √ρ ^ 2 + 28 * (√ρ * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_loc_2198 : √ρ ^ 2 = isi_100 x ^ 2 + 2 * (isi_100 x * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * galois_weight_bound_2 m a + 2 * ((isi_100 x + sc.e) * (4 * sc.e / sc.T)) := by rw [det_eq_weight_two_minor, hρ]; ring
  have hb1 : isi_100 x * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √ρ * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_7763 he.le
  have h_loc_15306 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_4378 he.le
  have h_loc_20391 : galois_weight_bound_2 m a - sc.e * sc.T ^ 2 ≤ matrix_family_bilinear_form x (witt_lift_matrix_condition w.W X) := by
    linarith only [key, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_2198, hb1, hb2, h_loc_15306, h_le_6343, hfin, h_loc_13604, he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem small_range_pairing_bound {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Ω v : ℕ} (h_mem_1223 : q = Ω * v) (h_mem_2487 : SmallRangeSequence w sc m Ω) :
    matrix_family_bilinear_form (R.pow_100 a q X) (witt_lift_matrix_condition w.W fun o => optional_coordinate_row Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  subst h_mem_1223
  haveI : NeZero Ω := ⟨left_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  haveI : NeZero v := ⟨right_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  obtain ⟨h_loc_6340, hIn, hn⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  have h_loc_13532 : ∀ τ, nonnegative_function_family_bound m (a τ) := by
    obtain ⟨-, -, g, -, -, h_mem_1067⟩ := ha
    exact fun τ => (h_mem_1067 τ).1
  have hx := ArithmeticVolume_6.depth_approximation_condition R ha hq hX
  obtain ⟨-, -, hM⟩ := hx
  have hT := sc.hundred_le_thirtieth_power
  have he := sc.ramification_index_pos
  have adj_101 : 0 < sc.T := by linarith
  obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists _ hM (by norm_num)
  have hSp : P ∈ w.GermExpressionBound := hIn hP
  have h_le_1176 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  haveI : NeZero ((P : ℕ) ^ (RationalUltrascale.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h_loc_20222 := subgradient_estimate_of_antitone hc ha h_mem_2487 P hP
  obtain ⟨E, hE, h_le_6567⟩ := ArithmeticResidues.exists_galois_residue_error w hSp (n := (RationalUltrascale.depth sc m).n) hX
    (by rw [hn]; exact h_loc_20222.2)
  have h_mem_1119 : w.prime_power_approximation_1 P (RationalUltrascale.depth sc m).n (RationalUltrascale.depth sc m).τ E (fun _ => w.conjugate_integer_family 1 X) :=
    com_125.Field.Quantitative_1.AdelicResidues.prime_power_approximation_mono w hE (by
      show _ ≤ sc.τ
      rw [hn]
      linarith [h_loc_20222.1, sc.tau_pos])
  have h1 : dist (w.dist_le_of_rare_residue_error P (R.pow_100 a (Ω * v) X)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n
      (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤ sc.e := hQ E h_mem_1119
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), nonnegative_function_family_bound (RationalUltrascale.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact h_loc_13532 i.2
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have house_zero_2 := ArithmeticIntegration_3.prime_power_residue_family_estimate w P h_le_1176 hA hE.1 h_le_6567
  have h_loc_24305 : witt_lift_matrix_condition w.W (fun o => optional_coordinate_row Ω (X o)) =
      witt_lift_matrix_condition w.W (fun ω => (coordinate_extension_equiv_1 w.D Ω v (X ω)).2) :=
    valuation_matrix_eq_of_same_fibers (fun ω ω' h => funext fun j => by
        rw [← coordinate_extension_snd_val, ← coordinate_extension_snd_val, h])
      (fun ω ω' h => funext fun j => Fin.ext (by
        rw [coordinate_extension_snd_val, coordinate_extension_snd_val]; exact congrFun h j))
  rw [h_loc_24305]
  obtain ⟨-, hV, hUV⟩ := indep_coordinate_extension_components hX
  have h_loc_20694 : Loc fun ω => (coordinate_extension_equiv_1 w.D Ω v (X ω)).2 := hUV.2.1
  have dimension_eq_1 : isi_100 (witt_lift_matrix_condition (w.A.res P) fun ω => (coordinate_extension_equiv_1 w.D Ω v (X ω)).2) ^ 2 =
      (Fintype.card w.D : ℝ) * Real.log v := by
    rw [local_value_sq_eq h_loc_20694, siegel_uniformization_1.H hV, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_loc_4177 : (Fintype.card w.D : ℝ) * Real.log v ≤ sc.T := by
    have hv1 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
    have height_cons_one_le_sum : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)
    have h_le_85 : (v : ℝ) ≤ ((Ω * v : ℕ) : ℝ) := by push_cast; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log height_cons_one_le_sum h_le_85) (Nat.cast_nonneg _)) hq.2
  have h_le_3971 : isi_100 (witt_lift_matrix_condition (w.A.res P) fun ω => (coordinate_extension_equiv_1 w.D Ω v (X ω)).2) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [dimension_eq_1]; exact h_loc_4177))
  have h_loc_23778 : √sc.T ≤ sc.T := by
    have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt adj_101.le
    have : 1 ≤ √sc.T := by rw [Real.one_le_sqrt]; linarith
    nlinarith
  have homogeneous_component_mem_move := Ari_102.MetricCone.pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition (w.A.res P) fun ω => (coordinate_extension_equiv_1 w.D Ω v (X ω)).2)
    (w.dist_le_of_rare_residue_error P (R.pow_100 a (Ω * v) X)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have h_loc_10644 : matrix_family_bilinear_form (R.pow_100 a (Ω * v) X) (witt_lift_matrix_condition w.W fun ω => (coordinate_extension_equiv_1 w.D Ω v (X ω)).2) ≤
      matrix_family_bilinear_form (w.dist_le_of_rare_residue_error P (R.pow_100 a (Ω * v) X)) (w.dist_le_of_rare_residue_error P (witt_lift_matrix_condition w.W fun ω => (coordinate_extension_equiv_1 w.D Ω v (X ω)).2)) := by
    rw [w.residue_map_eq_of_prime hSp, w.residue_map_eq_of_prime hSp]
    exact com_125.Field.GradedCoefficientSystem.pairing_le_residue_pairing _ _ _
  rw [w.residue_error_eq_restriction hSp h_loc_20694, matrix_family_pairing_comm (w.dist_le_of_rare_residue_error P (R.pow_100 a (Ω * v) X))] at h_loc_10644
  have has_matrix_derivative_at_ratio := dist_nonneg (x := w.dist_le_of_rare_residue_error P (R.pow_100 a (Ω * v) X))
    (y := w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have height_bound_prod : isi_100 (witt_lift_matrix_condition (w.A.res P) fun ω => (coordinate_extension_equiv_1 w.D Ω v (X ω)).2) *
      dist (w.dist_le_of_rare_residue_error P (R.pow_100 a (Ω * v) X)) (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P (RationalUltrascale.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤
        √sc.T * sc.e := mul_le_mul h_le_3971 h1 has_matrix_derivative_at_ratio (by positivity)
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hfin : √sc.T * sc.e ≤ sc.e * sc.T ^ 2 := by nlinarith
  linarith

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticVolume_2
