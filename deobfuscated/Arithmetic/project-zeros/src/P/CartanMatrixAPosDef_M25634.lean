module

public import P.DisjointAverageNormDistBounds_M85473
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ExistsUniformDifferentialPointBound_M77904
public import P.QuadruplePairOfBounded_M86660
public import P.WeightBoundOfPointwiseLe_M11702
public import P.IntervalIndexUnique_M43692
public import P.UniformizedPolarFamilyBound_M00967
public import P.NonnegativeFamilyBoundZero_M48772

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticMeasureIndices
variable {E : BlowupSequenceOpenCover L} (F : E.ArithmeticMeasureIndices)

theorem index_lt_upper : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.one_le_initial_index
  have hi := F.relfinrank_and_pow_lt_char
  have hq : 1 ≤ (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ := (Nat.one_le_div_iff hm).2 (by omega)
  show F.i < F.i + (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁
  have : 0 < (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁ := Nat.mul_pos (by omega) hm
  omega

theorem cartan_matrix_a_pos_def : (0 : ℝ) < E.A := by
  have hβ := E.g.beta_condition
  have int_109 : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ int_109).le]
  exact mul_pos hβ int_109

theorem encoding_size_bounds_2 : E.EncodingSizeBounds F.m F.y F.q :=
  ⟨F.one_le_m, F.m_le_n, F.m_le_z, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => by
    unfold galois_polynomial_bounds; split_ifs <;> [exact F.valuation_eval_le_one.trans F.r_le; exact Nat.zero_le _]), F.adm⟩

theorem encoding_size_bounds_self : E.EncodingSizeBounds F.m F.s F.q :=
  ⟨F.one_le_m, F.m_le_n, F.m_le_z, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => by
    have h := F.index_lt_upper
    simp only [galois_polynomial_bounds, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.valuation_eval_le_one.trans F.r_le
    · simpa using F.r_le
    · simp), F.adm⟩

theorem encoding_size_bounds_intertwiner : E.EncodingSizeBounds F.m F.exists_rational_intertwiner_of_weight_vanishing F.q := by
  refine ⟨F.one_le_m, F.m_le_n, F.m_le_z, NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold weighted_prime_data
    split_ifs
    · have hA : (0 : ℝ) < E.A := cartan_matrix_a_pos_def
      refine Real.toNNReal_le_one.2 ?_
      exact (div_le_one hA).2 (F.sigma_le_beta_mul_z k)
    · exact zero_le_one
  · intro τ j k
    unfold weighted_prime_data
    split_ifs with h1 h2 h2
    · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.scale_witness (Nat.le_succ k)) cartan_matrix_a_pos_def.le)
    · exact absurd ⟨h1.1, by omega⟩ h2
    · exact bot_le
    · exact le_rfl
  · intro τ j k hk
    unfold weighted_prime_data
    have := F.r_le
    exact if_neg fun h => absurd h.2 (by omega)

theorem one_le_witt_parameter : 1 ≤ E.Υ := by
  have h5 := E.five_le_of_matrix_bound
  have hP : 0 < E.P := by unfold BlowupSequenceOpenCover.P; omega
  exact Nat.one_le_pow _ _ hP

theorem modulus_le_top : F.q ≤ E.top := by
  rcases F.side.2.2 with h | h
  · exact le_trans (Nat.le_mul_of_pos_right _ (one_le_witt_parameter (E := E))) h
  · exact h.le

theorem relative_differential_double : E.RelativeDifferentialPointData F.m 0 F.q₁ := by
  have hU := one_le_witt_parameter (E := E)
  have h4 := F.side.1
  have h_le_3288 := F.side.2.1
  have h_ne_zero_406 : E.Υ ^ 3 ≤ F.q₁ := by
    rw [F.q₁_eq, Nat.le_div_iff_mul_le (by omega)]
    calc E.Υ ^ 3 * E.Υ = 1 * E.Υ ^ 4 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by
          have h5 := E.five_le_of_matrix_bound; unfold BlowupSequenceOpenCover.P; omega))
      _ ≤ F.q := h_le_3288
  refine ⟨?_, ?_, Or.inl ?_⟩
  · have hlt : F.q < (F.q₁ + 1) * E.Υ := by
      rw [F.q₁_eq, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have h_loc_7568 : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast hlt
    have h_loc_17237 : ((E.Υ : ℝ)) ^ 3 ≤ (F.q₁ : ℝ) := by exact_mod_cast h_ne_zero_406
    have h_loc_10601 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hU
    set u := E.sc.Y ^ F.m
    set U : ℝ := (E.Υ : ℝ)
    rcases le_or_gt (u * U ^ 2) 1 with h1 | h1
    · nlinarith [pow_le_pow_left₀ zero_le_one h_loc_10601 3]
    · rcases Nat.eq_or_lt_of_le hU with dedekind_valuation | double_le_scaled_pow
      · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← dedekind_valuation, Nat.div_one]
        have : U = 1 := by simp [U, ← dedekind_valuation]
        rw [hq, this]; rw [this] at h4; simpa using h4
      · have h_loc_22310 : 2 ≤ E.Υ := double_le_scaled_pow
        have h_loc_4890 : (2 : ℝ) ≤ U := by show (2 : ℝ) ≤ (E.Υ : ℝ); exact_mod_cast h_loc_22310
        have hu : 0 < u * U ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_loc_4890 hu.le]
  · rw [pow_zero, one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) h_ne_zero_406
  · rw [F.q₁_eq]; exact (Nat.div_mul_le_self _ _).trans F.modulus_le_top

theorem first_modulus_le_top : F.q₁ ≤ E.top := by
  rw [F.q₁_eq]; exact (Nat.div_le_self _ _).trans F.modulus_le_top

end ArithmeticMeasureIndices

section
open ArithmeticMeasureIndices

theorem realization_height_bound_1 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.field_to_space F.p) - E.S.b F.distinguished_filtration (E.field_to_space F.p) ≤
        E.S.b F.distinguished_field_element_1 (E.field_to_space (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := joint_coordinate_measure (L := L) κ
  obtain ⟨c2, h2⟩ := NumberFieldMeasure_15.encoding_size_of_differential_data (L := L)
  refine ⟨max (max c1 c2) (k + 2), fun E hE F hM => ?_⟩
  have number_field_polynomial_4 : E.AffineRelationSystem c1 := hE.mono (by omega)
  have double_block_equiv_1 : E.AffineRelationSystem c2 := hE.mono (by omega)
  have hy₁ : E.EncodingSizeBounds F.m F.y F.q₁ := h2 E double_block_equiv_1 F.m 0 F.q F.q₁ F.y F.encoding_size_bounds_2 F.relative_differential_double F.first_modulus_le_top
  have hs₁ : E.EncodingSizeBounds F.m F.s F.q₁ := h2 E double_block_equiv_1 F.m 0 F.q F.q₁ F.s F.encoding_size_bounds_self F.relative_differential_double F.first_modulus_le_top
  obtain ⟨hX, hXs, -⟩ := (uniform_pair_iff (E := F.X) (E' := fun ω k => F.sequence_index_bound k ω)).1 F.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨h_loc_3096, -⟩ := (joint_iff_marginals_and_independence (E := F.sequence_index_bound)).1 hXs
  have inertia_action_of_finite_order : ∀ {a : galois_weight_type L} {q : ℕ}, E.EncodingSizeBounds F.m a q → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h.2.2.2.1⟩
  have h_loc_18716 : ∀ a : galois_weight_type L, E.EncodingSizeBounds F.m a F.q₁ →
      projective_point_field_condition E.w.toExt E.sc.T (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 a F.q₁ (F.sequence_index_bound j)) := by
    intro a ha
    have h_diff : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (by linarith [E.number_field_measure_eq]) _
    have := (h1 E number_field_polynomial_4 (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.sequence_index_bound (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 1) (by simpa using hM) (by simpa using h_diff) (fun _ => ha) h_loc_3096
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)).1
    simpa [Finset.univ_eq_empty, com_125.Field.Quantitative_1.AdelicIntegration.ArithmeticMeasure_11.PlaceMeasure_6.finset_sum_character_empty, one_smul] using this
  have hfix : ∀ a : galois_weight_type L, E.EncodingSizeBounds F.m a F.q₁ →
      bou_100 (fun ω j => F.sequence_index_bound j ω) (prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 a F.q₁ (F.sequence_index_bound j)) := fun a ha =>
    EquivariantArithmeticFamily.bounded_parameter_set_family hXs _ (fun j => E.ℛ.preserved_under_nonneg_shift (F.sequence_index_bound j) (inertia_action_of_finite_order ha) ha.2.2.2.2 (h_loc_3096 j))
      (fun j => E.ℛ.fix (F.sequence_index_bound j) (inertia_action_of_finite_order ha) ha.2.2.2.2 (h_loc_3096 j))
  have hmem : (F.distinguished_field_element_1, E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X) ∈ finite_ball_pairs E.ℛ E.g :=
    ⟨F.m, F.q, inferInstance, F.y, F.exists_rational_intertwiner_of_weight_vanishing, F.X, F.one_le_m, F.m_le_n, F.encoding_size_bounds_2.2.2.2.1, F.encoding_size_bounds_intertwiner.2.2.2.1, F.adm, hX,
      rfl⟩
  have hap : quadruple_pair_condition E.w.toMaskedCoefficientBounds.toExt {F.distinguished_field_element_1, E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X}
      {F.distinguished_filtration, prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)} := by
    refine EquivariantResidueModel.quadruple_pair_of_bounded F.eventually_norm_sub_fderiv_le_second_variable ?_ ?_
    · intro y hy
      rcases hy with rfl | hy
      · exact E.ℛ.fix F.X (inertia_action_of_finite_order F.encoding_size_bounds_2) F.adm hX
      · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix F.X (inertia_action_of_finite_order F.encoding_size_bounds_intertwiner) F.adm hX
    · intro z hz
      rcases hz with rfl | hz
      · exact hfix F.y hy₁
      · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁
  have key : E.S.b F.Y (E.field_to_space F.p) ≤ E.S.b F.distinguished_field_element_1 (E.field_to_space (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q F.X)) +
      E.S.b F.distinguished_filtration (E.field_to_space F.p) + E.A * E.γ :=
    E.indep.sub _ _ hmem _ _ (h_loc_18716 F.y hy₁) (h_loc_18716 F.s hs₁) hap
  have hγ : (E.A : ℝ) * E.γ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    obtain ⟨-, hZT, h_loc_11227⟩ := hE.mono (show k + 1 ≤ max (max c1 c2) (k + 2) by omega)
    have int_109 : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
    have h_mem_666 : 0 < E.Z := by linarith
    have hβ := E.g.beta_condition
    have h_lt_1098 : 1 ≤ E.Z ^ (k + 1) := one_le_pow₀ int_109
    have pol_110 : 1 ≤ E.sc.T := h_lt_1098.trans hZT
    have h_loc_10516 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := hZT.trans (le_self_pow₀ pol_110 (by omega))
    have hγ' : E.γ ≤ (E.Z ^ (k + 1))⁻¹ := h_loc_11227.trans (inv_anti₀ (pow_pos h_mem_666 _) h_loc_10516)
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_mem_666).le
    rw [hA]
    calc E.g.β * E.Z * E.γ ≤ E.g.β * E.Z * (E.Z ^ (k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hγ' (mul_pos hβ h_mem_666).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [pow_succ]; field_simp
  linarith

end

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
