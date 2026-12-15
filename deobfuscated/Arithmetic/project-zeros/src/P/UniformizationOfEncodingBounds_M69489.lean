module

public import P.ExistsResidueSpecialization_M80458
public import P.BilinearFormLowerBound_M42036
public import P.ProfileComparisonSelfLe_M45505
public import P.NormFinsetSumLe_M33164
public import P.BoundedParameterSetOfLoc_M68071
public import P.EntropyLeOfObservable_M67268

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniformization_of_encoding_bounds (E : BlowupSequenceOpenCover L) {m q : ℕ} {a : galois_weight_type L} (h : E.EncodingSizeBounds m a q) :
    SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a :=
  ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩

theorem galois_weight_self_pairing_le (E : BlowupSequenceOpenCover L) {m : ℕ} {a : galois_weight_type L} (ha : galois_weight_type.power_series_evaluation_condition E.g m a) :
    galois_weight_pairing_2 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
  unfold galois_weight_pairing_2
  calc ∑ τ, profile_comparison m (a τ) (a τ) ≤ ∑ h_arg_5252 : L ≃ₐ[ℚ] L, (m * (E.g.K * E.g.η) : ℝ) :=
        Finset.sum_le_sum fun τ _ => profile_comparison_self_le_2 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * (m * (E.g.K * E.g.η)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem eight_fifths_le_log_five : (8 / 5 : ℝ) ≤ Real.log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  by_contra hc
  push_neg at hc
  have h5 : (5 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  have h_loc_9582 : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have h_loc_102 : (5 : ℝ) ^ 5 < (2.7182818286 : ℝ) ^ 8 := lt_trans (h_loc_9582 ▸ h5) h1
  norm_num at h_loc_102

theorem degree_mul_scale_add_one_le_sq {d : ℕ} {m x Z : ℝ} (int_109 : 100 ≤ Z) (hd : (5 : ℝ) ^ d ≤ Z) (hx0 : 0 ≤ x)
    (hx : Real.exp x ≤ Z) (hm0 : 0 ≤ m) (hm : m ≤ Z) : (d : ℝ) * m * x + 1 ≤ Z ^ 2 := by
  have h_diff : 0 < Z := by linarith
  set t := Real.log Z with ht
  have h_loc_6922 : Real.exp t = Z := Real.exp_log h_diff
  have hxt : x ≤ t := (Real.le_log_iff_exp_le h_diff).mpr hx
  have hdt : (d : ℝ) * Real.log 5 ≤ t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hd
  have analytic_estimate_of_local_bounds : 4 ≤ t := by
    rw [Real.le_log_iff_exp_le h_diff]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at h1
    linarith
  have h3 : t ^ 3 / 6 ≤ Z := by
    have := Real.pow_div_factorial_le_exp t (by linarith) 3
    rw [h_loc_6922] at this
    simpa [Nat.factorial] using this
  have height_pair_one : t ^ 2 * 4 ≤ 6 * Z := by nlinarith
  have h_mem_945 := eight_fifths_le_log_five
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdx : (d : ℝ) * x * (8 / 5) ≤ t ^ 2 := by
    have h1 : (d : ℝ) * (8 / 5) ≤ t := by nlinarith
    nlinarith
  have h_mem_663 : (d : ℝ) * x * 16 ≤ 15 * Z := by nlinarith
  have h_le_8703 : 0 ≤ (d : ℝ) * x := mul_nonneg has_matrix_derivative_at_ratio hx0
  nlinarith

theorem exists_uniform_different_bound_1 : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m q : ℕ) [NeZero q] (a : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), E.EncodingSizeBounds m a q → siegel_uniformization_1 X →
      isi_100 (E.ℛ.pow_100 a q X) ^ 2 ≤ E.Z ^ 2 := by
  refine ⟨2, fun E hE m q _ a X hF hX => ?_⟩
  have global_bound_of_local_estimates := uniformization_of_encoding_bounds E hF
  have nor_101 : 2 ≤ E.nat_matrix_to_real := hE.1
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.siegel_coordinate_bound E.ℛ (by omega) nor_101 global_bound_of_local_estimates global_bound_of_local_estimates hF.2.2.2.2 hX
  rw [MetricCone.pairing_self_eq_norm_sq] at h1
  have h_loc_21736 := (abs_le.mp h1).2
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 nor_101
    have hpos : 0 < E.sc.T ^ E.nat_matrix_to_real := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := galois_weight_self_pairing_le E hF.2.2.2.1
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    have h := IsGalois.card_aut_eq_finrank ℚ L
    rw [← Module.finrank_eq_card_basis E.w.b, ← h]
    try simp [Nat.card_eq_fintype_card]
  rw [hcard] at hg
  have h_loc_11658 : (5 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.five_le_of_matrix_bound
  have hd : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    le_trans (pow_le_pow_left₀ (by norm_num) h_loc_11658 _) E.pow_le
  have h_loc_12435 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.inv_sq_pos.le
  have hfin := degree_mul_scale_add_one_le_sq E.number_field_measure_eq hd h_loc_12435 E.exp_le_pow_mul_exp (Nat.cast_nonneg m) hF.2.2.1
  nlinarith

theorem exists_uniform_index_card_bound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.EncodingSizeBounds m (a i) (q i)) →
      (∀ i, siegel_uniformization_1 (X i)) → isi_100 (E.residue_family_element a q X) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, hc⟩ := exists_uniform_different_bound_1 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν hF hX
  have h_diff : 0 ≤ E.Z := by linarith [E.number_field_measure_eq]
  have hi : ∀ i, isi_100 (E.ℛ.pow_100 (a i) (q i) (X i)) ≤ E.Z := fun i =>
    (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) h_diff two_ne_zero).mp (hc E hE m (q i) (a i) (X i) (hF i) (hX i))
  calc isi_100 (E.residue_family_element a q X) ≤ ∑ i, isi_100 (E.ℛ.pow_100 (a i) (q i) (X i)) :=
        com_125.Field.Quantitative_1.GaloisSubgroups_1.norm_finset_sum_le_1 E.w _ _
    _ ≤ ∑ _i : ν, E.Z := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * E.Z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hν h_diff
    _ = E.Z ^ (κ + 1) := (pow_succ _ _).symm

theorem size_sq_eq_log_card (E : BlowupSequenceOpenCover L) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ) (hV : siegel_uniformization_1 V) :
    isi_100 (witt_lift_matrix_condition E.w.W V) ^ 2 = Real.log (Fintype.card Γ) := by
  rw [local_value_sq_eq hV.1, siegel_uniformization_1.H hV]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
