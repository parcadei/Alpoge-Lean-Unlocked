module

public import P.WeightedSequenceElement_M13559
public import P.ExistsWittWeightBound_M89834
public import P.FinsetSumMemCone_M52545
public import P.CoordinateMeasureEquivariant_M18102
public import P.EqZeroOfDerivationRelation_M87397

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticMetric

theorem residue_coordinates_ext {D : Type} [Fintype D] [DecidableEq D] {P M N : ℕ} [NeZero N] (hN : N = P * M)
    {x y : mem_of_coordinate_extension D N} (h1 : Local_1.ResidueConfigurations_1.change_residue_modulus P x = Local_1.ResidueConfigurations_1.change_residue_modulus P y)
    (h2 : Local_1.ResidueConfigurations_1.coe_div_1 P M x = Local_1.ResidueConfigurations_1.coe_div_1 P M y) : x = y := by
  funext c
  have e1 := congrFun h1 c
  have e2 := congrFun h2 c
  simp only [Local_1.ResidueConfigurations_1.change_residue_modulus, Local_1.ResidueConfigurations_1.coe_div_1] at e1 e2
  rw [ZMod.natCast_eq_natCast_iff'] at e1 e2
  have lie_103 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h, zero_mul] at hN; omega
    · exact h
  have hx : (x c).val < M * P := by rw [mul_comm, ← hN]; exact (x c).val_lt
  have hy : (y c).val < M * P := by rw [mul_comm, ← hN]; exact (y c).val_lt
  have qx : (x c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hx
  have h_loc_2896 : (y c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hy
  rw [Nat.mod_eq_of_lt qx, Nat.mod_eq_of_lt h_loc_2896] at e2
  apply ZMod.val_injective
  rw [← Nat.div_add_mod (x c).val P, ← Nat.div_add_mod (y c).val P, e1, e2]

theorem valuation_matrix_congr_1 (E : BlowupSequenceOpenCover L) {Γ Δ : Type} (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : witt_lift_matrix_condition E.w.W Z = witt_lift_matrix_condition E.w.W Z' := by
  unfold witt_lift_matrix_condition
  congr 2
  exact Setoid.ext fun ω ω' => h ω ω'

theorem dist_finset_sum_character_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem witt_transition_error_bound (E : BlowupSequenceOpenCover L) {S : Local_1.ResidueConfigurations_1.rational_scale_bound}
    (X : Local_1.ResidueConfigurations_1.invariant_pair_family S E.w.D) {j : ℕ} (hj : j < S.r) {τ T : ℝ}
    (hτ : 2 * (Fintype.card E.w.D : ℝ) * S.Ω / S.N (j + 1) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D S.P × mem_of_coordinate_extension E.w.D (S.residue_specialization_index j))) ≤ T) :
    dist (witt_lift_matrix_condition E.w.W (X.X' j)) (witt_lift_matrix_condition E.w.W fun ω => (X.δ j ω, X.H j ω)) ≤ 2 * com_125.exists_uniform_approximation_exponent τ T := by
  have hsplit : witt_lift_matrix_condition E.w.W (X.X' j) =
      witt_lift_matrix_condition E.w.W fun ω => (X.δ j ω, Local_1.ResidueConfigurations_1.coe_div_1 S.P (S.residue_specialization_index j) (X.X' j ω)) := by
    apply valuation_matrix_congr_1 E
    intro ω ω'
    beta_reduce
    rw [← X.change_modulus_eq_delta j ω, ← X.change_modulus_eq_delta j ω']
    constructor
    · intro e
      rw [e]
    · intro e
      exact residue_coordinates_ext (S.modulus_eq_prime_mul j) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have h_loc_10456 : Loc (X.X' j) := by
    refine (X.uniformization_of_basis_images (j + 1) (by omega)).1.smooth_curve_pair_function ?_
    intro ω ω' e
    have h := congrArg (fun t => t.1 ⟨j, by omega⟩) e
    simpa using h
  have h_mem_505 : Loc fun ω => (X.δ j ω, Local_1.ResidueConfigurations_1.coe_div_1 S.P (S.residue_specialization_index j) (X.X' j ω)) := by
    refine h_loc_10456.smooth_curve_pair_function ?_
    intro ω ω' e
    beta_reduce
    rw [← X.change_modulus_eq_delta j ω, ← X.change_modulus_eq_delta j ω', e]
  have h_loc_14380 : Loc fun ω => (X.V ω, X.A ω) := by
    refine X.eventually_norm_sub_fderiv_le_second_variable.1.smooth_curve_pair_function ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.2.1, e.2.2.1⟩
  have h_le_1965 : Loc (X.H j) := by
    refine (h_loc_14380.smooth_curve_pair_function X.observable_coordinates_of_pair).smooth_curve_pair_function ?_
    intro ω ω' e
    exact congrFun e ⟨j, hj⟩
  have h_le_4622 : Loc (X.δ j) := by
    refine h_loc_10456.smooth_curve_pair_function ?_
    intro ω ω' e
    rw [← X.change_modulus_eq_delta j ω, ← X.change_modulus_eq_delta j ω', e]
  have h_loc_17337 : Loc fun ω => (X.δ j ω, X.H j ω) := h_le_4622.exi_114 h_le_1965
  have hpr : thi_100 (fun ω => (X.δ j ω, Local_1.ResidueConfigurations_1.coe_div_1 S.P (S.residue_specialization_index j) (X.X' j ω)) ≠
      (X.δ j ω, X.H j ω)) ≤ τ := by
    have he : (fun ω => (X.δ j ω, Local_1.ResidueConfigurations_1.coe_div_1 S.P (S.residue_specialization_index j) (X.X' j ω)) ≠
        (X.δ j ω, X.H j ω)) = fun ω => Local_1.ResidueConfigurations_1.coe_div_1 S.P (S.residue_specialization_index j) (X.X' j ω) ≠ X.H j ω := by
      funext ω
      simp only [ne_eq, Prod.mk.injEq, true_and]
    rw [he]
    exact (X.mismatch_measure_le j hj).trans hτ
  rw [hsplit]
  exact dist_le_of_rare_disagreement_1 E.w.W h_mem_505 h_loc_17337 hpr hτ2 hT

end ArithmeticMetric

open ArithmeticMetric in
theorem exists_uniform_approximation_exponent (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.weight_sequence_field_element) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weighted_sequence_element F)) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := NumberFieldIntegration_6.NumberFieldDistribution_5.exists_witt_weight_bound (L := L)
  refine ⟨0, c₀ + 10 * k + 51, ?_⟩
  intro E hE F _
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.beta_condition
  have hB : isi_100 F.B ≤ E.Z := (hc₀ E (hE.mono (by omega)) F).2.1
  have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hcR : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h_mem_2083 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_le_851 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.log_terms_le_fractional_powers.1.2.2.2.2.1
  have h_le_1699 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) h_mem_2083
  have h_loc_22088 : E.sc.T ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.lo :=
    calc E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.T := hE.2.1
      _ ≤ E.g.β * E.sc.T := h_loc_22088
      _ ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := le_self_pow₀ (by nlinarith) (by omega)
      _ ≤ E.sc.lo := h_le_851
  have h_le_468 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    unfold BlowupSequenceOpenCover.Υ BlowupSequenceOpenCover.P
    push_cast
    exact E.lower_scale_sq_le_prime_pow
  have h_le_8080 : 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ (E.Υ : ℝ) ^ 2 :=
    calc 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ E.Z * E.Z * (E.Z ^ (k + 5)) ^ 40 := by
          gcongr; linarith
      _ = E.Z ^ (40 * k + 202) := by ring
      _ ≤ E.Z ^ (4 * (c₀ + 10 * k + 51)) := pow_le_pow_right₀ map_zeta_ratio (by omega)
      _ = ((E.Z ^ (c₀ + 10 * k + 51)) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := by gcongr
      _ ≤ (E.Υ : ℝ) ^ 2 := by gcongr
  have h_loc_11658 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact le_trans (h2.le.trans h3) E.pow_le
  have h_loc_19178 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_loc_24871 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_diff).trans (by linarith)
  have h_le_5078 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have hle_123 : (100 : ℝ) ≤ E.Z ^ (k + 5) := int_109.trans (le_self_pow₀ map_zeta_ratio (by omega))
  have hτ2 : ((E.Z ^ (k + 5)) ^ 40)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (hle_123.trans (le_self_pow₀ (by linarith) (by norm_num))))
  have h_loc_11946 : com_125.exists_uniform_approximation_exponent ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) ≤ 2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ :=
    com_125.Field.Quantitative_1.GaloisExtensions_1.approximation_error_le_inv_pow_1 hle_123 (by positivity) le_rfl
  have hd : ∀ j : Fin F.S.r, dist (witt_lift_matrix_condition E.w.W (F.X.X' j)) (witt_lift_matrix_condition E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)) ≤
      2 * com_125.exists_uniform_approximation_exponent ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) := by
    intro j
    have h_loc_17545 : (j : ℕ) < F.r := F.r_eq ▸ j.2
    refine witt_transition_error_bound E F.X j.2 ?_ hτ2 ?_
    · have hN : F.S.Ω * E.Υ ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by
        have a3 : F.S.N F.r ≤ F.S.N ((j : ℕ) + 1) := by
          rw [← F.r_eq]
          unfold Local_1.ResidueConfigurations_1.rational_scale_bound.N
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _))
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
        calc F.S.Ω * E.Υ ^ 2 = E.Υ * (E.Υ * F.S.Ω) := by ring
          _ ≤ E.Υ * F.S.nilpotent_period_map_det_norm_criterion := Nat.mul_le_mul_left _ F.upsilon_mul_omega_le
          _ ≤ F.S.N F.r := F.root_submonoid_le
          _ ≤ F.S.N ((j : ℕ) + 1) := a3
      have hN' : (F.S.Ω : ℝ) * (E.Υ : ℝ) ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by exact_mod_cast hN
      have h_le_1119 : (0 : ℝ) < F.S.N ((j : ℕ) + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have adj_101 : ((E.Z ^ (k + 5)) ^ 40) ≠ 0 := by positivity
      rw [div_le_iff₀ h_le_1119]
      calc 2 * (Fintype.card E.w.D : ℝ) * F.S.Ω ≤ 2 * E.Z * F.S.Ω := by gcongr
        _ = ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (2 * E.Z * (E.Z ^ (k + 5)) ^ 40)) := by
          field_simp
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (E.Υ : ℝ) ^ 2) := by gcongr
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * F.S.N ((j : ℕ) + 1) := by gcongr
    · have hcard : Fintype.card (mem_of_coordinate_extension E.w.D F.S.P × mem_of_coordinate_extension E.w.D (F.S.residue_specialization_index j)) =
          F.S.N j ^ Fintype.card E.w.D := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card,
          F.S.modulus_eq_prime_mul j, mul_pow]
      have h_loc_9300 : F.S.N j ≤ E.top := by
        rcases (F.side j h_loc_17545.le).2.2 with h | h
        · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
        · exact h.le
      have h_le_1119 : (0 : ℝ) < F.S.N j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have h_ne_zero_180 : Real.log (F.S.N j : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
        calc Real.log (F.S.N j : ℝ) ≤ Real.log (E.top : ℝ) :=
              Real.log_le_log h_le_1119 (by exact_mod_cast h_loc_9300)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
              unfold BlowupSequenceOpenCover.top
              push_cast
              rw [Real.log_pow]
      have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      rw [hcard]
      push_cast
      rw [Real.log_pow]
      calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j : ℝ)
          ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ)) :=
            mul_le_mul_of_nonneg_left h_ne_zero_180 (Nat.cast_nonneg _)
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
        _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
            mul_le_mul hceil h_loc_19178 (mul_nonneg (Nat.cast_nonneg _) h_le_5078) (by positivity)
        _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul_of_nonneg_left h_loc_24871 (by positivity)
        _ ≤ (E.Z ^ 5 + E.Z ^ 5) * E.Z := by gcongr; exact one_le_pow₀ map_zeta_ratio
        _ = 2 * E.Z ^ 6 := by ring
        _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
        _ = E.Z ^ 7 := by ring
        _ ≤ E.Z ^ ((k + 5) * 20) := pow_le_pow_right₀ map_zeta_ratio (by omega)
        _ = (E.Z ^ (k + 5)) ^ 20 := pow_mul _ _ _
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (F.sigma_le_beta_mul_z j) (mul_pos hβ h_diff).le
  have eq_zero_of_rat_mul_integral : 0 ≤ 2 * com_125.exists_uniform_approximation_exponent ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hD1 : dist F.weight_sequence_field_element (weighted_sequence_element F) ≤ ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * com_125.exists_uniform_approximation_exponent ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) := by
    unfold WeightSequenceData.weight_sequence_field_element weighted_sequence_element
    refine (dist_finset_sum_character_le _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (hd j) (NNReal.coe_nonneg _)
  have analytic_norm_bound_eq : ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * com_125.exists_uniform_approximation_exponent ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) ≤
      ∑ _j : Fin F.S.r, E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul (hσ j) (by linarith) eq_zero_of_rat_mul_integral (mul_pos hβ h_diff).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at analytic_norm_bound_eq
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.index_le_scale
  have hx0 : 0 ≤ E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) := by
    have : 0 ≤ ((E.Z ^ (k + 5)) ^ 10)⁻¹ := by positivity
    have := (mul_pos hβ h_diff).le
    positivity
  have hD : dist F.weight_sequence_field_element (weighted_sequence_element F) ≤ E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹))) :=
    hD1.trans (analytic_norm_bound_eq.trans (mul_le_mul_of_nonneg_right hr hx0))
  have h_le_6088 : E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.weight_sequence_field_element) - E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weighted_sequence_element F)) ≤
      dist F.B F.B * isi_100 F.weight_sequence_field_element + isi_100 F.B * dist F.weight_sequence_field_element (weighted_sequence_element F) :=
    E.S.exists_alg_closed_valuation_extension.valuation_le_fixed_point_bound F.B F.B F.weight_sequence_field_element (weighted_sequence_element F)
  rw [dist_self, zero_mul, zero_add] at h_le_6088
  have hlo_102 : 4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hpos : (0 : ℝ) < (E.Z ^ (k + 5)) ^ 10 := by positivity
    have h_lt_1098 : (0 : ℝ) < E.Z ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ h_lt_1098]
    calc 4 * E.Z ^ 3 * E.Z ^ k ≤ E.Z * E.Z ^ 3 * E.Z ^ k := by gcongr; linarith
      _ = E.Z ^ (k + 4) := by ring
      _ ≤ E.Z ^ ((k + 5) * 10) := pow_le_pow_right₀ map_zeta_ratio (by omega)
      _ = (E.Z ^ (k + 5)) ^ 10 := pow_mul _ _ _
  have homogeneous_component_mem_move : isi_100 F.B * dist F.weight_sequence_field_element (weighted_sequence_element F) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    calc isi_100 F.B * dist F.weight_sequence_field_element (weighted_sequence_element F)
        ≤ E.Z * (E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)))) :=
          mul_le_mul hB hD dist_nonneg h_diff.le
      _ = E.g.β * (4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hlo_102 hβ.le
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1

end
