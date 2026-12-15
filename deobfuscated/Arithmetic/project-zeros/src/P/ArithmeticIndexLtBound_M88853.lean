module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.ArithmeticIndicesPowerSeriesCondition_M80163
public import P.ExistsSmallRangeSequenceConstant_M12704
public import P.WeightBoundOfPointwiseLe_M11702
public import P.BilinearFormLowerBound_M42036
public import P.BilinearDifferenceLeNormMulDist_M33987

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArchimedeanPlace.PrimePlaceMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem arithmetic_index_lt_bound {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.one_le_initial_index
  have hq : 0 < (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.relfinrank_and_pow_lt_char; omega) hm
  show F.i < F.i + (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem matrix_family_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.ArithmeticMeasureIndices, ∀ j : Fin F.M,
      isi_100 (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) ^ 2 - (E.Z ^ k)⁻¹ ≤
        matrix_family_bilinear_form (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) (E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) := by
  intro k
  obtain ⟨c₁, hc₁⟩ := ArithmeticMeasures_1.exists_small_range_sequence_constant (L := L)
  refine ⟨c₁ + k + 6, ?_⟩
  intro E hE F j
  classical
  have hcR : c₁ + k + 6 ≤ E.nat_matrix_to_real := hE.1
  have hZc : E.Z ^ (c₁ + k + 6) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.one_le_m
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : ExtendedRiemannHypothesis_1.SmallRangeSequence E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have hXs : siegel_uniformization_1 (fun ω k' => F.sequence_index_bound k' ω) :=
    FiniteMeasureModels.uniformization_right (E := F.X) (E' := fun ω k' => F.sequence_index_bound k' ω) F.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_10274 : siegel_uniformization_1 (F.sequence_index_bound j) := ((joint_iff_marginals_and_independence (E := F.sequence_index_bound)).mp hXs).1 j
  have inertia_action_of_finite_order : ∀ a : galois_weight_type L, galois_weight_type.power_series_evaluation_condition E.g F.m a → ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h⟩
  set a' : galois_weight_type L := E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds F.V.1 F.V.2 F.r) with ha'
  have h_loc_24644 : galois_weight_type.power_series_evaluation_condition E.g F.m a' := NumberFieldMeasure_10.weight_bound_of_pointwise_le E fun τ' j' => by
    simp only [galois_polynomial_bounds]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  have hsum : F.s = F.y + a' := by
    have hV := arithmetic_index_lt_bound F
    funext τ' k' μ
    simp only [ArithmeticMeasureIndices.s, ArithmeticMeasureIndices.y, ha', BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [galois_polynomial_bounds]
    split_ifs <;> simp_all <;> omega
  have h_loc_2078 := inertia_action_of_finite_order _ (ArithmeticMeasures_1.arithmetic_indices_power_series_condition F)
  have h_le_4924 := inertia_action_of_finite_order _ h_loc_24644
  have hTs : ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (F.y + a') := hsum ▸ inertia_action_of_finite_order _ (ArithmeticMeasures_1.arithmetic_indices_evaluation F)
  set u := E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j) with hu
  set v := E.ℛ.pow_100 a' F.q₁ (F.sequence_index_bound j) with wed_100
  set s' := E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j) with hs'
  have hd : dist (u ⊞₂ v) s' ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm, hs', hsum]
    exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.coordinate_extension_uniformization_2 E.ℛ (by omega) h_loc_2078 h_le_4924 hTs hq₁ h_loc_10274
  have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form u v :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_pair_comparison E.ℛ (by omega) h_loc_2078 h_le_4924 hq₁ hq₁ h_loc_10274 h_loc_10274
  have height_bound_scaled_monomial := pairing_box_add_of_opposite u u v
  have homogeneous_component_eq_self_1 := pairing_self_eq_norm_sq u
  have hlip := pairing_sub_le_dist_mul_norm u (u ⊞₂ v) s'
  have h_loc_16538 : isi_100 u ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.power_basis_different_norm_bound E.ℛ (by omega) (by omega) h_loc_2078 hq₁ h_loc_10274
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by omega : c₁ + k + 6 ≠ 0)).trans hZc
  have h_loc_13288 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
    have h1 : (Fintype.card E.w.D : ℝ) ≤ 5 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 5)).le
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le)
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.ramification_index_pos.le
  have form_nonneg_of_mem : 0 ≤ isi_100 u := matrix_norm_nonneg u
  have h_loc_6260 : isi_100 u ≤ 1 + 2 * E.sc.T ^ 2 := by
    have h1 : isi_100 u ^ 2 ≤ 2 * E.sc.T ^ 2 := h_loc_16538.trans (by nlinarith [h_loc_13288, hZT])
    nlinarith
  have h_ne_zero_861 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0 (sq_nonneg _)
  have integral_base_eq : E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h_lt_1098 : 0 < E.Z ^ k := pow_pos (by linarith) k
    rw [inv_eq_one_div, le_div_iff₀ h_lt_1098]
    have h1 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT k
    have h2 : 2 + 2 * E.sc.T ^ 2 ≤ 4 * E.sc.T ^ 2 := by nlinarith
    have h3 : 4 * E.sc.T ^ (k + 4) ≤ E.sc.T ^ E.nat_matrix_to_real := by
      calc 4 * E.sc.T ^ (k + 4) ≤ E.sc.T * E.sc.T ^ (k + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
        _ = E.sc.T ^ (k + 5) := by ring
        _ ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
      rw [← le_div_iff₀ (pow_pos (by linarith) _), one_div]
      exact he
    calc E.sc.e * E.sc.T ^ 2 * (2 + 2 * E.sc.T ^ 2) * E.Z ^ k
        ≤ E.sc.e * E.sc.T ^ 2 * (4 * E.sc.T ^ 2) * E.sc.T ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 h_ne_zero_861) h1 h_lt_1098.le (mul_nonneg h_ne_zero_861 (by positivity))
      _ = E.sc.e * (4 * E.sc.T ^ (k + 4)) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := h4
  have height_bound_prod : isi_100 u * dist (u ⊞₂ v) s' ≤ (1 + 2 * E.sc.T ^ 2) * (E.sc.e * E.sc.T ^ 2) :=
    mul_le_mul h_loc_6260 hd dist_nonneg (by positivity)
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArchimedeanPlace.PrimePlaceMeasure_1

end
