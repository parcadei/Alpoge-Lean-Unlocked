module
public import P.SquareCornerBounds_M37104
public import P.DivLeExpDecay_M81199
public import P.GrowthFiltrationInsertUpdate_M97111
public import P.MapTopEqResidue_M41392

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_4

theorem pow_thirty_zpow (t : ℝ) (k : ℤ) : (t ^ 30) ^ k = t ^ (30 * k) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

theorem int_cast_matrix_mul {t : ℝ} (ht : 0 < t) (a b : ℤ) : t ^ a * t ^ b = t ^ (a + b) :=
  (zpow_add₀ ht.ne' a b).symm

theorem padic_matrix_norm_le_one {t : ℝ} (ht : 1 ≤ t) {a b : ℤ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  zpow_le_zpow_right₀ ht h

theorem exists_quartic_duplication_matrix {t : ℝ} (ht : 100 ≤ t) : 20 * t ^ (-600 : ℤ) + t ^ (-142 : ℤ) ≤ t ^ (-140 : ℤ) := by
  have exc_101 : 0 < t := by linarith
  have h1 : t ^ (-600 : ℤ) ≤ t ^ (-142 : ℤ) := padic_matrix_norm_le_one (by linarith) (by norm_num)
  have h2 : t ^ (2 : ℤ) * t ^ (-142 : ℤ) = t ^ (-140 : ℤ) := by rw [int_cast_matrix_mul exc_101]; norm_num
  have h3 : (21 : ℝ) ≤ t ^ (2 : ℤ) := by
    have : t ^ (2 : ℤ) = t ^ 2 := by exact_mod_cast zpow_natCast t 2
    rw [this]; nlinarith
  have h4 : 0 ≤ t ^ (-142 : ℤ) := by positivity
  nlinarith

theorem pow_decay_le {t x : ℝ} (ht : 100 ≤ t) (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ t ^ 6) :
    (x + 1) * (t ^ 30) ^ (-8 : ℤ) ≤ t ^ (-200 : ℤ) := by
  have exc_101 : 0 < t := by linarith
  rw [pow_thirty_zpow]
  have spe_100 : t ^ (3 : ℤ) = t ^ 3 := by exact_mod_cast zpow_natCast t 3
  have hx3 : x ≤ t ^ 3 := by
    have hp : 0 < x + t ^ 3 := by positivity
    nlinarith
  have h1 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have h3 : x + 1 ≤ 2 * t ^ (3 : ℤ) := by rw [spe_100]; linarith
  have h4 : (2 : ℝ) ≤ t ^ (37 : ℤ) := by
    have : t ^ (37 : ℤ) = t ^ 37 := by exact_mod_cast zpow_natCast t 37
    rw [this]; nlinarith [le_self_pow₀ (show (1 : ℝ) ≤ t by linarith) (show (37 : ℕ) ≠ 0 by norm_num)]
  have ha : 0 ≤ t ^ ((30 : ℤ) * (-8 : ℤ)) := by positivity
  calc (x + 1) * t ^ ((30 : ℤ) * (-8 : ℤ)) ≤ (2 * t ^ (3 : ℤ)) * t ^ ((30 : ℤ) * (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_right h3 ha
    _ = 2 * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) := by ring
    _ ≤ t ^ (37 : ℤ) * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = t ^ (-200 : ℤ) := by rw [int_cast_matrix_mul exc_101, int_cast_matrix_mul exc_101]; norm_num

end com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_4

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairedArithmeticData

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (S : PairedArithmeticData w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

set_option maxHeartbeats 800000 in
theorem jump_1 (ζ : TranscendentalParameter (residue_backward_orbit p.1.P) (w.A.res p.1.P).M) (galois_integral_coordinate HI : ℝ≥0) (mem_span_variables_of_constant_coeff_zero measure_normalization_constant : ℝ)
    (blo_104 : S.coordinate_measure_bounds ζ galois_integral_coordinate HI mem_span_variables_of_constant_coeff_zero measure_normalization_constant) (h_le_4073 : g.β ≤ galois_integral_coordinate) (h_loc_16257 : (galois_integral_coordinate : ℝ) ≤ g.β * S.measure_eq_2 ^ 2)
    (h_le_1753 : (galois_integral_coordinate : ℝ) = S.E.integer_index_set.fin_100) (h_arg_13868 : (galois_integral_coordinate : ℝ) ≤ S.E.lo) (h_le_2781 : 1 ≤ HI) (h_le_1317 : S.E.hi ≤ HI)
    (h_arg_77 : (HI : ℝ) ≤ g.β * sc.T ^ 2) (h_le_5232 : (HI : ℝ) ≤ g.β * S.measure_eq_2 ^ 3) (h_loc_16101 : (HI : ℝ) ≤ Fintype.card C * galois_integral_coordinate / 2) :
    matrix_family_bilinear_form (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ matrix_family_bilinear_form ζ S.E.coordinate_derivation + S.measure_eq_2 ^ (-31 : ℤ) := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨S.D.c₀⟩
  obtain ⟨h_loc_16021, h_exists_25, hJ1, hJ2, complex_real_data, differential_compatibility_5⟩ := blo_104
  have h_loc_22210 : (100 : ℝ) ≤ S.measure_eq_2 := S.hundred_le_parameter
  have adj_101 : 0 < S.measure_eq_2 := by linarith
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have h_le_3969 : (1 : ℝ) ≤ sc.T := by rw [S.T_eq]; exact one_le_pow₀ (by linarith)
  have h_le_1699 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := S.E.log_terms_le_fractional_powers
    exact (one_le_pow₀ h_le_3969).trans h3
  have h_lt_1089 : (0 : ℝ) ≤ galois_integral_coordinate := galois_integral_coordinate.2
  have h_lt_1054 : (0 : ℝ) ≤ HI := HI.2
  have h_lt_134 : 0 < galois_integral_coordinate := by
    have : (0 : ℝ) < galois_integral_coordinate := lt_of_lt_of_le h_ne_zero_1056 h_le_4073
    exact_mod_cast this
  have h_lt_446 : 0 < HI := lt_of_lt_of_le one_pos h_le_2781
  have h_le_8008 : ((S.δ : ℝ≥0) : ℝ) = S.measure_eq_2 ^ (-40 : ℤ) := Real.coe_toNNReal _ (by positivity)
  have hδ : 0 < S.δ := Real.toNNReal_pos.2 (by positivity)
  have hδ1 : S.δ ≤ 1 := by
    have : S.measure_eq_2 ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    exact Real.toNNReal_le_one.2 this
  have h_loc_7523 : 0 ≤ S.number_field_measure_constant := by unfold number_field_measure_constant; positivity
  have ho₁ : (0 : ℝ) ≤ S.measure_eq_2 ^ (-200 : ℤ) := by positivity
  have h_loc_22671 : S.E.o = 20 * g.β * S.measure_eq_2 ^ (-600 : ℤ) := by
    unfold ResidueMeasureParameters.o; rw [S.T_eq, NumberFieldDistribution_4.pow_thirty_zpow]; norm_num
  have h_loc_9143 := NumberFieldDistribution_4.exists_quartic_duplication_matrix h_loc_22210
  have h_loc_4705 : S.measure_eq_2 ^ (-143 : ℤ) ≤ S.measure_eq_2 ^ (-142 : ℤ) := NumberFieldDistribution_4.padic_matrix_norm_le_one (by linarith) (by norm_num)
  have h_loc_23920 : S.measure_eq_2 ^ (-198 : ℤ) ≤ S.measure_eq_2 ^ (-142 : ℤ) := NumberFieldDistribution_4.padic_matrix_norm_le_one (by linarith) (by norm_num)
  have e2 : S.measure_eq_2 ^ 2 * S.measure_eq_2 ^ (-145 : ℤ) = S.measure_eq_2 ^ (-143 : ℤ) := by
    rw [← zpow_natCast, NumberFieldDistribution_4.int_cast_matrix_mul adj_101]; norm_num
  have spe_100 : S.measure_eq_2 ^ 3 * S.measure_eq_2 ^ (-145 : ℤ) = S.measure_eq_2 ^ (-142 : ℤ) := by
    rw [← zpow_natCast, NumberFieldDistribution_4.int_cast_matrix_mul adj_101]; norm_num
  have h_loc_9570 : S.measure_eq_2 ^ 2 * S.measure_eq_2 ^ (-200 : ℤ) = S.measure_eq_2 ^ (-198 : ℤ) := by
    rw [← zpow_natCast, NumberFieldDistribution_4.int_cast_matrix_mul adj_101]; norm_num
  have h_loc_12368 : S.number_field_measure_constant = g.β * S.measure_eq_2 ^ (-140 : ℤ) := rfl
  have hinj : Function.Injective S.E.field_range_le_of_ratios_generate := fun a b h => S.E.inj (OnePoint.coe_injective h)
  obtain ⟨symmetric_shear_conjugation, hleft⟩ : ∃ symmetric_shear_conjugation : OnePoint (prime_field_alg_closure p.1.P) → C, ∀ v, symmetric_shear_conjugation (S.E.field_range_le_of_ratios_generate v) = v :=
    ⟨Function.invFun S.E.field_range_le_of_ratios_generate, Function.leftInverse_invFun hinj⟩
  set V : Finset (OnePoint (prime_field_alg_closure p.1.P)) := Finset.univ.image S.E.field_range_le_of_ratios_generate with h_arg_13208
  have h_loc_15925 : (OnePoint.infty : OnePoint (prime_field_alg_closure p.1.P)) ∉ V := by
    simp [h_arg_13208, ResidueMeasureParameters.field_range_le_of_ratios_generate]
  have hcard : V.card = Fintype.card C := by
    rw [h_arg_13208, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have h_loc_24411 : (HI : ℝ) ≤ V.card * galois_integral_coordinate / 2 := by rw [hcard]; exact h_loc_16101
  have hoff : ∀ v v', S.E.integer_index_set.τ • S.D.ul v ≠ (S.E.cur.cN v' : 𝓞 L) := by
    intro v v'; have := S.E.off v v'; rwa [S.measure_identity_1] at this
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := by
    intro v
    have hH := S.E.norm_embedding_le_mul_height_of_ne_zero v
    rw [S.measure_identity_1] at hH
    have h_ne_zero_173 : 0 ≤ NumberField.house (S.D.ul v : L) := NumberField.house_nonneg _
    have h_loc_17246 : (100 : ℝ) ≤ sc.T := by
      rw [S.T_eq]; exact h_loc_22210.trans (le_self_pow₀ (by linarith) (by norm_num))
    have h_le_5537 : 1 ≤ sc.T ^ 62 := one_le_pow₀ h_le_3969
    have h1 : 1 + NumberField.house (S.D.ul v : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 63 = sc.T * sc.T ^ 62 := by ring
      rw [this]; nlinarith
    have h2 : Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ 63 * Real.log sc.T := by
      have e : Real.log (sc.T ^ 63) = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by linarith) h1
    have h3 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos (show 0 < sc.T by linarith); linarith
    nlinarith
  have h_loc_9059 : 20 * (g.β * S.measure_eq_2 ^ (-600 : ℤ)) + g.β * S.measure_eq_2 ^ (-142 : ℤ) ≤ g.β * S.measure_eq_2 ^ (-140 : ℤ) := by
    have := mul_le_mul_of_nonneg_left h_loc_9143 h_ne_zero_1056.le
    linarith
  have h_loc_9007 : g.β * S.measure_eq_2 ^ (-143 : ℤ) ≤ g.β * S.measure_eq_2 ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left h_loc_4705 h_ne_zero_1056.le
  have h_loc_12171 : g.β * S.measure_eq_2 ^ (-198 : ℤ) ≤ g.β * S.measure_eq_2 ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left h_loc_23920 h_ne_zero_1056.le
  have h_loc_17159 : 0 ≤ g.β * S.measure_eq_2 ^ (-600 : ℤ) := by positivity
  have h_le_4531 : 0 ≤ g.β * S.measure_eq_2 ^ (-142 : ℤ) := by positivity
  have hx0 : 0 ≤ isi_100 (w.map_105 p (S.us S.D.c₀)) := dist_nonneg
  have hs := NumberFieldDistribution_4.pow_decay_le h_loc_22210 hx0 S.residue_sq_le_sixth_pow
  have h_loc_10874 : isi_100 S.E.coordinate_derivation ^ 2 ≤ S.number_field_pair_height + S.measure_eq_2 ^ (-200 : ℤ) := by
    obtain ⟨V₀, h_ne_zero_1096, hpr, trace_bound_of_entry_bounds⟩ := S.square_corner_bounds_1 S.D.c₀
    have h := S.E.integer_shift_estimate (S.D.ul S.D.c₀) (hoff S.D.c₀) (hh S.D.c₀) V₀ h_ne_zero_1096 hpr _ trace_bound_of_entry_bounds
    rw [S.T_eq] at h
    unfold PairedArithmeticData.number_field_pair_height PairedArithmeticData.u
    linarith
  have h_loc_22842 : 0 ≤ S.E.measure_normalization_constant := by
    unfold ResidueMeasureParameters.measure_normalization_constant weight_family_integral
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hFs : ∀ z ∈ V, S.E.ControlledFiberMap S.E.Y ⊞₂ (fun z => S.E.ControlledFiberMap fun o => (S.E.complex_vector_action (symmetric_shear_conjugation z) o, S.E.integer_index_set.T₀ o)) z =
      w.map_105 p (S.B.top w.W) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact FieldMeasureProducts.map_top_eq_residue S v
  have hΦ : ∀ z ∈ V, isi_100 ((fun z => S.Φ (symmetric_shear_conjugation z)) z) ^ 2 = S.global_measure_bound := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, PairedArithmeticData.Φ, PairedArithmeticData.global_measure_bound, S.residue_test_eq_base v]
  have hu : ∀ z ∈ V, isi_100 ((fun z => S.u (symmetric_shear_conjugation z)) z) ^ 2 = S.number_field_pair_height := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, PairedArithmeticData.u, PairedArithmeticData.number_field_pair_height, S.residue_test_eq_base_1 v]
  have he : ∀ z ∈ V, matrix_family_bilinear_form (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ matrix_family_bilinear_form ((fun z => S.Φ (symmetric_shear_conjugation z)) z) ((fun z => S.u (symmetric_shear_conjugation z)) z) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, PairedArithmeticData.Φ, PairedArithmeticData.u]
    exact le_of_eq (S.independent_sum_matrix_estimate v).symm
  have h_loc_6724 : -S.number_field_measure_constant ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (HI • S.E.ControlledFiberMap S.E.Y) S.E.coordinate_derivation - S.E.coordinate_derivation.coefficient_bound_of_algebraic_independence := by
    have h := S.E.coordinate_derivation_bound_2 HI h_le_2781 h_le_1317 h_arg_77
    have : (0 : ℝ) ≤ HI * S.E.measure_normalization_constant := mul_nonneg h_lt_1054 h_loc_22842
    rw [h_loc_12368]
    linarith
  have h_mem_2495 : ∀ z ∈ V, (galois_integral_coordinate : ℝ) * mem_span_variables_of_constant_coeff_zero - S.number_field_measure_constant ≤
      TranscendentalParameter.estimate_of_single_depth_weight z (galois_integral_coordinate • (fun z => S.E.ControlledFiberMap fun o => (S.E.complex_vector_action (symmetric_shear_conjugation z) o, S.E.integer_index_set.T₀ o)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact hJ2 v
  have h_mem_2557 : ∀ z ∈ V, (galois_integral_coordinate : ℝ) * S.number_field_pair_height - S.number_field_measure_constant ≤
      TranscendentalParameter.estimate_of_single_depth_weight z (galois_integral_coordinate • (fun z => S.E.ControlledFiberMap fun o => (S.E.complex_vector_action (symmetric_shear_conjugation z) o, S.E.integer_index_set.T₀ o)) z) S.E.coordinate_derivation := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    have h := S.E.controlled_fiber_estimate v galois_integral_coordinate h_arg_13868
    have h1 : (galois_integral_coordinate : ℝ) * S.number_field_pair_height ≤ galois_integral_coordinate * (S.E.mem_span_variables_of_constant_coeff_zero + S.uniform_polynomial_criterion_bind) := mul_le_mul_of_nonneg_left S.logarithmic_expression_le h_lt_1089
    have h2 : (galois_integral_coordinate : ℝ) * S.uniform_polynomial_criterion_bind ≤ g.β * S.measure_eq_2 ^ 2 * S.measure_eq_2 ^ (-145 : ℤ) :=
      mul_le_mul h_loc_16257 S.self_le S.scale_pos_3 (by positivity)
    rw [mul_assoc, e2] at h2
    rw [h_loc_12368]
    linarith
  have h_mem_2194 : ∀ z ∈ V, ((S.δ * galois_integral_coordinate : ℝ≥0) : ℝ) * S.global_measure_bound - S.number_field_measure_constant ≤
      TranscendentalParameter.estimate_of_single_depth_weight z ((S.δ * galois_integral_coordinate) • (fun z => S.Φ (symmetric_shear_conjugation z)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact complex_real_data v
  have h_mem_519 : ∀ z ∈ V, (galois_integral_coordinate : ℝ) * S.number_field_pair_height - S.number_field_measure_constant ≤ TranscendentalParameter.estimate_of_single_depth_weight z (galois_integral_coordinate • (fun z => S.u (symmetric_shear_conjugation z)) z) S.E.coordinate_derivation := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    obtain ⟨V₁, hV₁, h_arg_9968, h_arg_13162⟩ := S.square_corner_bounds_1 v
    have h := S.E.integral_coordinate_estimate_2 (S.D.ul v) (hoff v) (hh v) v (by rw [S.measure_identity_1]) V₁ hV₁ h_arg_9968 (S.us v) h_arg_13162 galois_integral_coordinate h_le_1753.le
    rw [S.residue_test_eq_base_1 v, S.T_eq] at h
    have h3 : (galois_integral_coordinate : ℝ) * ((isi_100 (w.map_105 p (S.us S.D.c₀)) + 1) * (S.measure_eq_2 ^ 30) ^ (-8 : ℤ)) ≤
        g.β * S.measure_eq_2 ^ 2 * S.measure_eq_2 ^ (-200 : ℤ) := mul_le_mul h_loc_16257 hs (by positivity) (by positivity)
    rw [mul_assoc, h_loc_9570] at h3
    unfold PairedArithmeticData.number_field_pair_height PairedArithmeticData.u
    rw [h_loc_12368]
    linarith
  have h_loc_19552 : -(HI : ℝ) * S.number_field_pair_height - S.number_field_measure_constant ≤ HI * matrix_family_bilinear_form S.E.coordinate_derivation (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) (w.map_105 p (S.B.exi_106 w.W))) := by
    have hB' : S.B.Is fun o => (S.E.integer_index_set.X o, S.E.integer_index_set.T₀ o, S.E.Y o) := by
      rw [S.X_eq, S.initial_scale_eq, S.matrix_eq_period_product]; exact S.hB
    have h := S.E.residue_bilinear_lower_bound S.B hB'
    have h1 := mul_le_mul_of_nonneg_left h h_lt_1054
    have hm := mul_le_mul_of_nonneg_left S.pow_le_of_scaled_bound h_lt_1054
    have h_le_2600 : 0 ≤ S.E.o := by rw [h_loc_22671]; positivity
    have hr : (HI : ℝ) / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ h_arg_77 (by positivity)
    have h2 : (HI : ℝ) * (S.E.o / (g.β * sc.T ^ 2)) ≤ S.E.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right h_le_2600 hr
    have h3 : (HI : ℝ) * S.uniform_polynomial_criterion_bind ≤ g.β * S.measure_eq_2 ^ 3 * S.measure_eq_2 ^ (-145 : ℤ) :=
      mul_le_mul h_le_5232 S.self_le S.scale_pos_3 (by positivity)
    rw [mul_assoc, spe_100] at h3
    unfold PairedArithmeticData.number_field_pair_height PairedArithmeticData.u
    rw [h_loc_12368]
    linarith
  have key := com_125.Field.subspace_bound_condition.integral_coordinate_bound (K := prime_field_alg_closure p.1.P) (M := (w.A.res p.1.P).M) (p.1.P : ℕ) V h_loc_15925 hq galois_integral_coordinate HI S.δ
    h_lt_134 h_lt_446 h_loc_24411 hδ hδ1 h_loc_7523 ho₁ (T := w.map_105 p (S.B.top w.W)) (T' := w.map_105 p (S.B.exi_106 w.W))
    (norm_bound_polynomial_data := S.E.ControlledFiberMap S.E.Y) S.second_parameter (fun z => S.E.ControlledFiberMap fun o => (S.E.complex_vector_action (symmetric_shear_conjugation z) o, S.E.integer_index_set.T₀ o))
    (fun z => S.Φ (symmetric_shear_conjugation z)) (fun z => S.u (symmetric_shear_conjugation z)) hFs mem_span_variables_of_constant_coeff_zero measure_normalization_constant S.global_measure_bound S.number_field_pair_height (matrix_family_bilinear_form (S.Φ S.D.c₀) (S.u S.D.c₀)) hΦ hu he
    (ξ := ζ) (η := S.E.coordinate_derivation) h_loc_16021 S.E.frobenius_scaling_of_admissible h_exists_25 h_loc_10874 hJ1 h_loc_6724 h_mem_2495 h_mem_2557 h_mem_2194 h_mem_519 differential_compatibility_5 h_loc_19552
  rw [h_le_8008, h_loc_12368] at key
  have hnum := scaled_height_error_bound (nN := S.global_measure_bound) (number_field_pair_height := S.number_field_pair_height) h_loc_22210 h_le_1699 h_le_4073 (sq_nonneg _) S.residue_value_sq_le (sq_nonneg _) S.residue_sq_le_sixth_pow
  refine key.trans ?_
  show matrix_family_bilinear_form ζ S.E.coordinate_derivation + S.measure_eq_2 ^ (-40 : ℤ) * (S.global_measure_bound + S.number_field_pair_height) / 2 + 12 * (g.β * S.measure_eq_2 ^ (-140 : ℤ)) / ((S.measure_eq_2 ^ (-40 : ℤ)) ^ 2 * galois_integral_coordinate) +
    2 * S.measure_eq_2 ^ (-200 : ℤ) / S.measure_eq_2 ^ (-40 : ℤ) ≤ matrix_family_bilinear_form ζ S.E.coordinate_derivation + S.measure_eq_2 ^ (-31 : ℤ)
  linarith

end PairedArithmeticData

end com_125.Field.Quantitative_1.subspace_bound_condition
