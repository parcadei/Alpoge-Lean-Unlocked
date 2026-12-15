module
public import P.ExtendedAuxiliaryPolynomialBounds_M14356
public import P.IntervalIndexUnique_M43692
public import P.WeightBoundOfPointwiseLe_M11702
public import P.ExistsUniformDifferentialPointBound_M77904

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.ArchimedeanMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section rational_scale_bound

variable {E : BlowupSequenceOpenCover L}

theorem one_le_ultrascale_height (sc : RationalUltrascale) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.seven_le_mem P hP
  linarith [(sc.exists_computable_growth_exponent P hP).2]

theorem one_le_witt_parameter (E : BlowupSequenceOpenCover L) : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)

theorem five_le_root_scale (E : BlowupSequenceOpenCover L) : (5 : ℝ) ≤ E.Z := by
  have hc : Fintype.card E.w.D = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis E.w.b]
  have hd : 1 ≤ Fintype.card E.w.D := by
    rw [hc]
    exact Nat.card_pos
  have h5 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  calc (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := h5
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ (by linarith) (by omega)
    _ ≤ E.Z := E.pow_le

theorem exp_sq_le_top (E : BlowupSequenceOpenCover L) : Real.exp (E.Z ^ 2) ≤ (E.top : ℝ) := by
  have int_109 := five_le_root_scale E
  have hP : (3 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.five_le_of_matrix_bound
    exact_mod_cast (by omega : 3 ≤ (E.p.1.P : ℕ))
  have h_loc_10886 : E.Z ^ 2 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) (Nat.le_ceil _)
  calc Real.exp (E.Z ^ 2) ≤ Real.exp (⌈E.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 h_loc_10886
    _ = Real.exp 1 ^ ⌈E.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = (E.top : ℝ) := by
        simp only [BlowupSequenceOpenCover.top, Nat.cast_pow]

theorem modulus_mul_scale_le_top (F : E.ArithmeticMeasureIndices) : F.q * E.Υ ≤ E.top := by
  have h : ((F.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
    push_cast
    exact F.conjugate_diagonal_quadratic_le.trans (exp_sq_le_top E)
  exact_mod_cast h

theorem differential_point_data_top (E : BlowupSequenceOpenCover L) {m r q : ℕ} (h : E.RelativeDifferentialPointData m r q) : E.RelativeDifferentialPointData m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_468 : 1 ≤ E.Υ := one_le_witt_parameter E
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q h_le_468) h3
    · exact h3.le
  exact ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

theorem differential_point_data_double_rank (F : E.ArithmeticMeasureIndices) : E.RelativeDifferentialPointData F.m (2 * F.r) F.q := by
  obtain ⟨h1, h2, h3⟩ := F.side
  have h_le_468 : 1 ≤ E.Υ := one_le_witt_parameter E
  have h_loc_19922 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_468
  have hY : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (zero_le_one.trans (one_le_ultrascale_height E.sc)) _
  refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_19922 (by norm_num)) hY
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_468 (by norm_num))

theorem relative_differential_double (F : E.ArithmeticMeasureIndices) : E.RelativeDifferentialPointData F.m (2 * F.r) F.q₁ := by
  obtain ⟨h1, h2, -⟩ := F.side
  have h_le_468 : 1 ≤ E.Υ := one_le_witt_parameter E
  have h_loc_7122 : 0 < E.Υ := h_le_468
  have h_loc_4636 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hqt := modulus_mul_scale_le_top F
  refine ⟨?_, ?_, Or.inl (h_loc_4636.trans ((Nat.le_mul_of_pos_right _ h_le_468).trans hqt))⟩
  · have hy : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (one_le_ultrascale_height E.sc)
    rcases Nat.eq_or_lt_of_le h_le_468 with h | h
    · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← h, Nat.div_one]
      have h_loc_21736 : (E.Υ : ℝ) = 1 := by exact_mod_cast h.symm
      rw [hq, h_loc_21736]
      rw [h_loc_21736] at h1
      simpa using h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h
      have hdm := Nat.div_add_mod F.q E.Υ
      have hml := Nat.mod_lt F.q h_loc_7122
      have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        rw [F.q₁_eq]
        have : F.q < (F.q / E.Υ + 1) * E.Υ := by
          rw [add_mul, one_mul, mul_comm]
          omega
        exact_mod_cast this
      set y := E.sc.Y ^ F.m
      set u := (E.Υ : ℝ)
      have h3 : y * u ^ 3 < F.q₁ + 1 := by
        have hmul : y * u ^ 3 * u < ((F.q₁ : ℝ) + 1) * u := by
          calc y * u ^ 3 * u = y * u ^ 4 := by ring
            _ ≤ (F.q : ℝ) := h1
            _ < _ := hlt
        exact lt_of_mul_lt_mul_right hmul (by linarith)
      have hu2 : 4 ≤ u ^ 2 := by nlinarith
      have h_loc_99 : 1 ≤ y * u ^ 2 := by nlinarith
      have exists_square_parameter_configuration : y * u ^ 2 + 1 ≤ y * u ^ 3 := by
        have : y * u ^ 3 = y * u ^ 2 * u := by ring
        rw [this]
        nlinarith
      linarith
  · rw [F.q₁_eq, Nat.le_div_iff_mul_le h_loc_7122]
    calc E.P ^ (2 * F.r) * E.Υ ^ 2 * E.Υ = E.P ^ (2 * F.r) * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_468 (by norm_num))
      _ ≤ F.q := h2

end rational_scale_bound

section FiniteSetWithZeroAndFinset

variable {E : BlowupSequenceOpenCover L}

theorem arithmetic_index_lt_bound (F : E.ArithmeticMeasureIndices) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.one_le_initial_index
  have hq : 0 < (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.relfinrank_and_pow_lt_char; omega) hm
  show F.i < F.i + (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.preserves_product_and_polynomial - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem weight_sequence_evaluation_condition (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.exists_rational_intertwiner_of_weight_vanishing := by
  unfold ArithmeticMeasureIndices.exists_rational_intertwiner_of_weight_vanishing
  refine NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [BlowupSequenceOpenCover.weighted_prime_data]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.sigma_le_beta_mul_z k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [BlowupSequenceOpenCover.weighted_prime_data]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.scale_witness (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [BlowupSequenceOpenCover.weighted_prime_data]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem galois_power_series_condition (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.c := by
  unfold ArithmeticMeasureIndices.c
  refine NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact NumberFieldDistributions.NumberFieldMeasures_1.galois_weight_le_one E F.r (fun _ _ k => F.sigma_le_beta_mul_z k) τ j k
  · split_ifs
    · exact le_rfl
    · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_succ_le E F.r (fun _ _ => F.scale_witness) τ j k
  · split_ifs
    · rfl
    · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_eq_zero_of_le E _ (F.r_le.trans hk) τ j

theorem residue_power_series_evaluation (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.residue_factors_through_zmod := by
  unfold ArithmeticMeasureIndices.residue_factors_through_zmod
  refine NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · exact NumberFieldDistributions.NumberFieldMeasures_1.galois_weight_le_one E F.r (fun _ _ k => F.sigma_le_beta_mul_z k) τ j k
  · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_succ_le E F.r (fun _ _ => F.scale_witness) τ j k
  · exact NumberFieldDistributions.NumberFieldMeasures_1.prime_data_eq_zero_of_le E _ (F.r_le.trans hk) τ j

theorem arithmetic_indices_power_series_condition (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.y := by
  refine NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => ?_)
  simp only [galois_polynomial_bounds]
  split_ifs
  · exact F.valuation_eval_le_one.trans F.r_le
  · exact Nat.zero_le _

theorem arithmetic_indices_evaluation (F : E.ArithmeticMeasureIndices) : galois_weight_type.power_series_evaluation_condition E.g F.m F.s := by
  refine NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => ?_)
  have hV := arithmetic_index_lt_bound F
  have hf := F.valuation_eval_le_one
  have hr := F.r_le
  simp only [Pi.add_apply, galois_polynomial_bounds]
  split_ifs with h1 h2 <;> omega

end FiniteSetWithZeroAndFinset

theorem exists_arithmetic_measure_indices : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices,
    (∀ a ∈ [F.y, F.s, F.exists_rational_intertwiner_of_weight_vanishing, F.residue_factors_through_zmod, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.EncodingSizeBounds F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.RelativeDifferentialPointData F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top := by
  obtain ⟨c₁, h₁⟩ := NumberFieldMeasure_15.encoding_size_of_differential_data (L := L)
  refine ⟨c₁, fun E hE F => ?_⟩
  have h_le_468 := one_le_witt_parameter E
  have hqt : F.q * E.Υ ≤ E.top := modulus_mul_scale_le_top F
  have h_loc_4636 : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have h_le_5054 : F.q₁ * E.Υ ≤ E.top := h_loc_4636.trans ((Nat.le_mul_of_pos_right _ h_le_468).trans hqt)
  have h_le_1341 : F.q₁ ≤ E.top := (Nat.le_mul_of_pos_right _ h_le_468).trans h_le_5054
  have sq := differential_point_data_double_rank F
  have sq₁ := relative_differential_double F
  have st := differential_point_data_top E sq
  have h_loc_15316 : ∀ a, galois_weight_type.power_series_evaluation_condition E.g F.m a → E.EncodingSizeBounds F.m a F.q := fun a ha =>
    ⟨F.one_le_m, F.m_le_n, F.m_le_z, ha, F.adm⟩
  have hon : ∀ a ∈ [F.y, F.s, F.exists_rational_intertwiner_of_weight_vanishing, F.residue_factors_through_zmod, F.c], galois_weight_type.power_series_evaluation_condition E.g F.m a := by
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact arithmetic_indices_power_series_condition F
    · exact arithmetic_indices_evaluation F
    · exact weight_sequence_evaluation_condition F
    · exact residue_power_series_evaluation F
    · exact galois_power_series_condition F
  refine ⟨fun a ha q hq => ?_, fun q hq => ?_, hqt, h_le_5054⟩
  · have h0 := h_loc_15316 a (hon a ha)
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h0
    · exact h₁ E hE F.m (2 * F.r) F.q F.q₁ a h0 sq₁ h_le_1341
    · exact h₁ E hE F.m (2 * F.r) F.q E.top a h0 st le_rfl
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact sq
    · exact sq₁
    · exact st

theorem evaluation_condition_smul_1 {E : BlowupSequenceOpenCover L} {m : ℕ} {a : galois_weight_type L} (h : galois_weight_type.power_series_evaluation_condition E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    galois_weight_type.power_series_evaluation_condition E.g m (t • a) := by
  intro τ
  obtain ⟨h1, h2, h3⟩ := h τ
  refine ⟨?_, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩, fun k μ => ?_⟩
  · unfold nonnegative_function_family_bound at h1 ⊢
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := h1
    refine ⟨fun k => ?_, ⟨B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · simp only [Pi.smul_apply]
      exact (hm k).const_smul t
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left bot_le ht).trans (hB k μ)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd k μ) bot_le
    · simp only [Pi.smul_apply, hz k hk, _root_.smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, h2.1 k i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul, h2.2 k μ hμ, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_one' ht (h3 k μ)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.ArchimedeanMeasure_2

end
