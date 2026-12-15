module
public import P.CombineCoordinateFamilies_M58192

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15

private theorem seven_le_scale_1 (E : BlowupSequenceOpenCover L) : (7 : ℝ) ≤ E.sc.Y := by
  have eva_108 : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := eva_108
  obtain ⟨-, h2⟩ := E.sc.exists_computable_growth_exponent P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.seven_le_mem P hP
  exact h7.trans h2

private theorem card_mul_log_top_le (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [BlowupSequenceOpenCover.top]
  rw [htop, Real.log_pow]
  have h_le_110 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_diff).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_lt_1105 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (h_le_110.trans h_loc_24871) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h_lt_1105) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg h_diff.le (by linarith [E.number_field_measure_eq] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

private theorem upsilon_le_one_add_sqrt (E : BlowupSequenceOpenCover L) : (E.υ : ℝ) ≤ 1 + 2 * Real.sqrt E.Z := by
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_loc_11775 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
    have := Real.exp_one_lt_d9
    linarith
  have hpos : (0 : ℝ) < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
  have hle : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.prime_pow_le
  have h_le_3419 : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hle
    linarith
  have exh_100 := Real.log_le_log hpos hle
  rw [Real.log_pow, Real.log_mul hP0.ne' h_le_3419, Real.log_pow] at exh_100
  have hs : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have h1 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) := by
    have := E.parameter_eq_2
    push_cast at exh_100
    nlinarith
  exact le_of_mul_le_mul_right h1 (by linarith)


theorem exists_uniform_differential_point_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ m r : ℕ, (m : ℝ) ≤ E.Z → (r : ℝ) ≤ E.Z ^ 3 →
    E.RelativeDifferentialPointData m r (witt_root_index E 2) ∧ E.RelativeDifferentialPointData m r (witt_root_index E 3) ∧ E.RelativeDifferentialPointData m r E.top ∧
      E.P ^ r ∣ witt_root_index E 2 ∧ E.P ^ r ∣ witt_root_index E 3 ∧ E.P ^ r ∣ E.top ∧
      witt_root_index E 3 * E.Υ ≤ witt_root_index E 2 ∧ witt_root_index E 2 * E.Υ ≤ E.top ∧ witt_root_index E 2 ≤ E.top ∧
      witt_root_index E 3 ≤ E.top ∧ r ≤ ⌈E.Z ^ 5⌉₊ := by
  refine ⟨7, fun E hE m r hm hr => ?_⟩
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_le_5451 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_mem_1963 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_loc_11775 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
    have := Real.exp_one_lt_d9
    linarith
  set N := ⌈E.Z ^ 5⌉₊ with hN
  have h_loc_11407 : E.Z ^ 5 ≤ (N : ℝ) := Nat.le_ceil _
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hss : Real.sqrt E.Z * Real.sqrt E.Z = E.Z := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt E.Z := by nlinarith
  have h_ne_zero_1119 : Real.sqrt E.Z ≤ E.Z := by nlinarith
  have h_mem_539 := upsilon_le_one_add_sqrt E
  have hZ2 : (15 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  have h_loc_23581 : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
  have h_le_6563 : E.Z ^ 5 = E.Z ^ 3 * E.Z ^ 2 := by ring
  have h_le_1574 : 15 * E.Z ≤ E.Z ^ 3 := by nlinarith
  have h_le_3042 : E.Z ^ 2 ≤ E.Z ^ 3 := by nlinarith
  have h_le_793 : E.Z ^ 3 * 15 ≤ E.Z ^ 5 := by rw [h_le_6563]; exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have h_loc_11507 : E.Z ^ 2 + 10 * E.Z + 5 ≤ E.Z ^ 5 := by nlinarith
  have h_le_3646 : 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by nlinarith
  have h_integrable_64 : (r : ℝ) + 5 * (E.υ : ℝ) + 5 ≤ (N : ℝ) := by nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : r + 5 * E.υ + 5 ≤ N := by exact_mod_cast h_integrable_64
  have h_le_468 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [BlowupSequenceOpenCover.Υ]
  have module_condition_of_valuation_and_aut : ∀ j, ((NumberFieldMeasure_15.witt_root_index E j : ℕ) : ℝ) = (E.P : ℝ) ^ (N - j * E.υ) := fun j => by
    simp [NumberFieldMeasure_15.witt_root_index, hN]
  have htop : E.top = E.P ^ N := rfl
  have h_lt_228 := seven_le_scale_1 E
  have h_loc_20269 : Real.log E.sc.Y ≤ Real.sqrt E.Z := E.parameter_eq
  have h_le_4947 : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ^ 2 ≤ (E.P : ℝ) ^ (N - 3 * E.υ) := by
    rw [h_le_468, ← Real.log_le_log_iff (mul_pos (pow_pos (by linarith) _) (pow_pos (pow_pos hP0 _) _)) (pow_pos hP0 _),
      Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (pow_pos hP0 _) _).ne']
    simp only [Real.log_pow]
    rw [Nat.cast_sub (by omega)]
    push_cast
    have h_loc_2689 : 0 ≤ Real.log E.sc.Y := Real.log_nonneg (by linarith)
    have h_loc_22842 : (m : ℝ) * Real.log E.sc.Y ≤ E.Z * Real.sqrt E.Z :=
      mul_le_mul hm h_loc_20269 h_loc_2689 (by linarith)
    have h_loc_973 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right h_mem_539 (by linarith)
    have hlo_102 : E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z ≤ (N : ℝ) := by nlinarith
    have valuation_condition_of_analytic_hypotheses : (E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z) * Real.log (E.P : ℝ) ≤ N * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right hlo_102 (by linarith)
    have prime_measure_eq_4 : E.Z * Real.sqrt E.Z ≤ E.Z * Real.sqrt E.Z * Real.log (E.P : ℝ) :=
      le_mul_of_one_le_right (by positivity) h_loc_11775
    nlinarith
  have h_le_5165 : ∀ j, 2 ≤ j → j ≤ 3 → E.RelativeDifferentialPointData m r (NumberFieldMeasure_15.witt_root_index E j) := fun j hj2 h_loc_7593 => by
    have h_le_5914 : j * E.υ ≤ 3 * E.υ := Nat.mul_le_mul_right _ h_loc_7593
    have h_le_5964 : 2 * E.υ ≤ j * E.υ := Nat.mul_le_mul_right _ hj2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [module_condition_of_valuation_and_aut j]
      refine h_le_4947.trans (pow_le_pow_right₀ hP1.le (by omega))
    · change E.P ^ r * (E.P ^ E.υ) ^ 2 ≤ E.P ^ (N - j * E.υ)
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right h_mem_1963 (by omega)
    · change E.P ^ (N - j * E.υ) * E.P ^ E.υ ≤ E.P ^ N
      rw [← pow_add]
      exact Nat.pow_le_pow_right h_mem_1963 (by omega)
  have h_le_6874 : NumberFieldMeasure_15.witt_root_index E 3 ≤ E.top := Nat.pow_le_pow_right h_mem_1963 (by omega)
  have h_le_4976 : NumberFieldMeasure_15.witt_root_index E 2 ≤ E.top := Nat.pow_le_pow_right h_mem_1963 (by omega)
  have root_relations : E.RelativeDifferentialPointData m r (NumberFieldMeasure_15.witt_root_index E 3) := h_le_5165 3 (by norm_num) le_rfl
  have hS2 : E.RelativeDifferentialPointData m r (NumberFieldMeasure_15.witt_root_index E 2) := h_le_5165 2 le_rfl (by norm_num)
  have hST : E.RelativeDifferentialPointData m r E.top := by
    refine ⟨?_, ?_, Or.inr rfl⟩
    · exact root_relations.1.trans (by exact_mod_cast h_le_6874)
    · exact root_relations.2.1.trans h_le_6874
  refine ⟨hS2, root_relations, hST, pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), ?_, ?_, h_le_4976,
    h_le_6874, by omega⟩
  · change E.P ^ (N - 3 * E.υ) * E.P ^ E.υ ≤ E.P ^ (N - 2 * E.υ)
    rw [← pow_add]
    exact Nat.pow_le_pow_right h_mem_1963 (by omega)
  · change E.P ^ (N - 2 * E.υ) * E.P ^ E.υ ≤ E.P ^ N
    rw [← pow_add]
    exact Nat.pow_le_pow_right h_mem_1963 (by omega)

theorem encoding_size_of_differential_data : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ (m r q q' : ℕ) (a : galois_weight_type L), E.EncodingSizeBounds m a q →
    E.RelativeDifferentialPointData m r q' → q' ≤ E.top → E.EncodingSizeBounds m a q' := by
  refine ⟨7, fun E hE m r q q' a h_loc_9256 h_loc_23479 hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h_loc_9256
  have h_lt_228 := seven_le_scale_1 E
  have h_loc_10215 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [BlowupSequenceOpenCover.Υ]
  have h_le_6670 : (1 : ℝ) ≤ ((E.Υ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hlo : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) ^ 2 := by
    rcases le_total E.sc.lo 1 with hl | hl
    · nlinarith
    · have hsq : E.sc.lo ^ 2 ≤ (E.P : ℝ) ^ E.υ := E.lower_scale_sq_le_prime_pow
      rw [← h_loc_10215] at hsq
      nlinarith
  have h_le_2296 : (1 : ℝ) ≤ E.sc.Y ^ m := one_le_pow₀ (by linarith)
  have hq' : (0 : ℝ) < q' := by
    have := h_loc_23479.1
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hlo (by linarith)).trans h_loc_23479.1
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_log hq' (show (q' : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast hle)) (Nat.cast_nonneg _)).trans ?_
    exact card_mul_log_top_le E hE

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
