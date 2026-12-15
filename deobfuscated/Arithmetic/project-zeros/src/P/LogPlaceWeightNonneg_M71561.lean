module

public import P.DistLeOfRareResidueError_M97387
public import P.ExistsAuxiliaryConstant_M12476
public import P.LogProductGrowthBound_M70553
public import P.ExistsMaximalIdealOfValuation_M27479
public import P.DistSqEqSymmIntegral_M12889
public import P.PairingSingletonEqIntegral_M08187
public import P.GeneratedSublatticeMono_M24248
public import P.IntegralBoundLeOne_M09622

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisInvariantMeasure

variable {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt}

theorem log_place_weight_nonneg (p : PadicComplexValuation L) : 0 ≤ h.log_place_weight p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem threshold_nonneg (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) : 0 ≤ exists_aeval_compatible_specialization S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (log_place_weight_nonneg p) (S p).exp_succ_sub_exp_nonneg

theorem offset_sub_le_dist_mul_length {p : PadicComplexValuation L} (T : EquivariantResidueModel h c p) (y z : h.W.M.F) : T.off y - T.off z ≤ dist y z * T.len := by
  rw [T.exceptional_integer_eq_at_maximal_ideal y, T.exceptional_integer_eq_at_maximal_ideal z]
  have e := T.abs_sub_le_dist_mul y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation (Mri_100.filtration_invariant_eq_zero (ArithmeticMeasure_6.pairing_singleton_eq_integral h.toExt) y)
    (Mri_100.filtration_invariant_eq_zero (ArithmeticMeasure_6.pairing_singleton_eq_integral h.toExt) z)
  have d := Mri_100.dist_normalize_le_of_zero (ArithmeticMeasure_6.pairing_singleton_eq_integral h.toExt) y z
  have := (abs_le.1 e).2
  nlinarith [T.exp_succ_sub_exp_nonneg]

theorem offset_le_norm_mul_length {p : PadicComplexValuation L} (T : EquivariantResidueModel h c p) (y : h.W.M.F) : T.off y ≤ isi_100 y * T.len := by
  have := offset_sub_le_dist_mul_length T y 0
  rw [T.uniform_polynomial_criterion_zero] at this
  simpa [isi_100] using this

theorem finite_place_sum_upper_bound (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) (y : h.W.M.F) :
    ∑ p ∈ s, h.log_place_weight p * (S p).off y ≤ isi_100 y * exists_aeval_compatible_specialization S s := by
  rw [exists_aeval_compatible_specialization, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := offset_le_norm_mul_length (S p) y
  nlinarith [log_place_weight_nonneg (h := h) p]

theorem finite_place_sum_lower_bound (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) :
    -(isi_100 y * exists_aeval_compatible_specialization S s) ≤ finite_place_sum S s y := by
  have h0 := ArithmeticMeasure_6.lie_word_height_nonneg h.toExt hy
  have := finite_place_sum_upper_bound S s y
  rw [finite_place_sum]; linarith

theorem height_difference_dist_bound (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) (y w : h.W.M.F) :
    finite_place_sum S s w - finite_place_sum S s y ≤ h.height_1 w - h.height_1 y + dist y w * exists_aeval_compatible_specialization S s := by
  have : ∑ p ∈ s, h.log_place_weight p * (S p).off y - ∑ p ∈ s, h.log_place_weight p * (S p).off w ≤ dist y w * exists_aeval_compatible_specialization S s := by
    rw [← Finset.sum_sub_distrib, exists_aeval_compatible_specialization, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := offset_sub_le_dist_mul_length (S p) y w
    nlinarith [log_place_weight_nonneg (h := h) p]
  rw [finite_place_sum, finite_place_sum]; linarith

theorem finite_place_sum_le_height_add_error (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) {y : h.W.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    finite_place_sum S s y ≤ h.height_1 y + isi_100 (exi_148 y) * exists_aeval_compatible_specialization S s := by
  have : -(isi_100 (exi_148 y) * exists_aeval_compatible_specialization S s) ≤ ∑ p ∈ s, h.log_place_weight p * (S p).off y := by
    rw [exists_aeval_compatible_specialization, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have := (S p).regular_of_not_mem_branch_range y hy
    nlinarith [log_place_weight_nonneg (h := h) p]
  rw [finite_place_sum]; linarith

end GaloisInvariantMeasure

namespace GaloisInvariantMeasure

variable {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt}

theorem cone_norm_nonneg (x : h.W.M.F) : 0 ≤ isi_100 x := dist_nonneg

theorem iterate {extension_set_of_finset : ℝ} (hB : h.measure_bound_condition extension_set_of_finset) (extension_size_le : 0 ≤ extension_set_of_finset) (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L))
    {w : h.W.M.F} {I : Finset prime_measure_index} {δ r Λ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (h_le_3902 : 0 ≤ Λ)
    (hw : h.type_a_weight_parity_condition w) (hI : supported_on_variables I w) (hM : scale_radius_condition_1 w δ r) (k : ℕ)
    (hk : ∀ j < k, Real.log (2 * (2 ^ j * r) / δ) ≤ Λ) :
    ∃ (m : h.W.M.F) (I' : Finset prime_measure_index), h.type_a_weight_parity_condition m ∧ supported_on_variables I' m ∧ scale_radius_condition_1 m δ (2 ^ k * r) ∧
      finite_place_sum S s m ≤ 2 ^ k * finite_place_sum S s w + k * 2 ^ k * (extension_set_of_finset * r * Λ) ∧
      isi_100 (exi_148 m) ≤ 2 ^ k * isi_100 (exi_148 w) ∧ isi_100 m ^ 2 ≤ 2 ^ k * isi_100 w ^ 2 + 4 ^ k * isi_100 (exi_148 w) ^ 2 := by
  induction k with
  | zero => exact ⟨w, I, hw, hI, by simpa using hM, by simp, by simp, by simp; positivity⟩
  | succ k ih =>
    obtain ⟨m, I', hm, hI', h_monic_27, hs, hp, hn⟩ := ih fun j hj => hk j (by omega)
    have hr : 0 < r := lt_of_lt_of_le hδ hδr
    have h_loc_4741 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h_le_3772 : δ ≤ 2 ^ k * r := le_trans hδr (le_mul_of_one_le_left hr.le h_loc_4741)
    obtain ⟨m', I'', hm', h_ne_zero_1233, h_loc_3990, hs', hp', hn'⟩ := ArchimedeanPlace.exists_auxiliary_constant hB S s hδ h_le_3772 hm hI' h_monic_27
    have e2 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have finite_prime_condition_of_max_valuation_diff : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
    have h_le_4156 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨m', I'', hm', h_ne_zero_1233, ?_, ?_, ?_, ?_⟩
    · rw [e2]; convert h_loc_3990 using 1; ring
    · have hl := hk k (lt_add_one k)
      have h0 : 0 ≤ extension_set_of_finset * (2 ^ k * r) := by positivity
      have hX : extension_set_of_finset * (2 ^ k * r) * Real.log (2 * (2 ^ k * r) / δ) ≤ 2 ^ k * (extension_set_of_finset * r * Λ) := by
        have := mul_le_mul_of_nonneg_left hl h0
        linarith
      have h_loc_24386 : 0 ≤ 2 ^ k * (extension_set_of_finset * r * Λ) := by positivity
      rw [e2]; push_cast
      nlinarith
    · rw [e2]; nlinarith
    · have hq : isi_100 (exi_148 m) ^ 2 ≤ 4 ^ k * isi_100 (exi_148 w) ^ 2 := by
        have := pow_le_pow_left₀ (cone_norm_nonneg (exi_148 m)) hp 2
        rw [mul_pow, h_le_4156] at this
        exact this
      rw [e2, finite_prime_condition_of_max_valuation_diff]; nlinarith

end GaloisInvariantMeasure

theorem exists_uniform_rational_height_bound : ∃ C : ℝ, 0 < C ∧ ∀ (h : MaskedCoefficientBounds L) (extension_set_of_finset : ℝ) (m0 : ℕ), EquivariantRadialContraction h extension_set_of_finset m0 →
    ∀ (c : LocallyPermutationInducedMap h.toExt) (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) (y : h.W.M.F) (R B : ℝ),
      h.IsRat y R B → 1 ≤ R → isi_100 (exi_148 y) * (1 + exists_aeval_compatible_specialization S s) ≤ 1 →
        -(C * extension_set_of_finset * R * Real.log (2 * R * (1 + exists_aeval_compatible_specialization S s)) ^ 2) ≤ finite_place_sum S s y ∧ finite_place_sum S s y ≤ h.height_1 y + 1 := by
  obtain ⟨C, hC, hnum⟩ := ArchimedeanPlace.log_product_growth_bound
  refine ⟨C, hC, ?_⟩
  intro h extension_set_of_finset m0 hL c S s y R B hy hR hpr
  have h_le_3767 : 0 ≤ exists_aeval_compatible_specialization S s := GaloisInvariantMeasure.threshold_nonneg S s
  have h_loc_16689 := GaloisInvariantMeasure.cone_norm_nonneg (h := h) (exi_148 y)
  have h_loc_14612 : isi_100 (exi_148 y) * exists_aeval_compatible_specialization S s ≤ 1 := by nlinarith
  refine ⟨?_, by have := GaloisInvariantMeasure.finite_place_sum_le_height_add_error S s hy.mean; linarith⟩
  set Θ := exists_aeval_compatible_specialization S s with hΘ
  have extension_size_le : 100 ≤ extension_set_of_finset := hL.hundred
  obtain ⟨ν, hN, hbound⟩ := hnum R Θ extension_set_of_finset hR h_le_3767 extension_size_le
  set δ : ℝ := 1 / (1 + Θ) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [h_arg_13908, div_le_one (by linarith)]; linarith
  have h_le_6681 : δ * Θ ≤ 1 := by
    rw [h_arg_13908, one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hy' : h.IsRat y R (h.height_1 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, hw, h_mem_1975, h_loc_7383, h_loc_18223, -⟩ := ArithmeticMeasure_6.modular_transition hy' hδ (show R + 2 * δ ≤ 3 * R by linarith)
  obtain ⟨I, hI⟩ := com_125.Field.Quantitative_1.GaloisOrbit_2.exists_finite_variable_support h.toExt hw
  have h_loc_18209 : scale_radius_condition_1 w δ (3 * R) := PlaceMeasure_4.scale_radius_mono_2 h h_mem_1975 le_rfl
  set Λ := Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) with h_arg_9361
  have h_le_3902 : 0 ≤ Λ := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 2 ^ (ν + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this (by linarith))
      (by linarith)
  have h_le_8170 : ∀ j < ν, Real.log (2 * (2 ^ j * (3 * R)) / δ) ≤ Λ := by
    intro j hj
    apply Real.log_le_log (by positivity)
    have e : 2 * (2 ^ j * (3 * R)) / δ = 2 ^ (j + 1) * (3 * R) * (1 + Θ) := by
      rw [h_arg_13908]; field_simp; ring
    rw [e]
    have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (ν + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 0 ≤ 3 * R * (1 + Θ) := by positivity
    nlinarith
  obtain ⟨m, -, hm, -, -, hs, -, hn⟩ :=
    GaloisInvariantMeasure.iterate hL.box (by linarith) S s hδ (by linarith) h_le_3902 hw hI h_loc_18209 ν h_le_8170
  have h_loc_18941 := ArithmeticMeasure_6.pairing_singleton_eq_integral h.toExt
  have h_loc_16518 : isi_100 w ≤ 3 * R := PrimeLocalAnalysis.AverageEstimates.height_le_of_filtration h_loc_18941 (by linarith) h_mem_1975.2
  have h_loc_2547 := GaloisInvariantMeasure.cone_norm_nonneg (h := h) w
  have hlo_148 : isi_100 (exi_148 w) ≤ isi_100 (exi_148 y) + 2 * δ := by
    have := com_125.Field.GaloisConjugates.projector_norm_le_add_dist h.toExt w y
    linarith
  have h_loc_4779 := GaloisInvariantMeasure.cone_norm_nonneg (h := h) (exi_148 w)
  have h_le_2189 : isi_100 (exi_148 w) * Θ ≤ 3 := by nlinarith
  set N : ℝ := 2 ^ ν with h_loc_22791
  have lie_103 : 0 < N := by positivity
  have finite_prime_condition_of_max_valuation_diff : (4 : ℝ) ^ ν = N ^ 2 := by rw [h_loc_22791, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [finite_prime_condition_of_max_valuation_diff] at hn
  set finite_sequence_average := Real.sqrt N with h_arg_1460
  have hsN : finite_sequence_average ^ 2 = N := Real.sq_sqrt lie_103.le
  have h_le_7155 : 0 ≤ finite_sequence_average := Real.sqrt_nonneg N
  have hY : 3 * R * (1 + Θ) ≤ finite_sequence_average := by
    have := Real.abs_le_sqrt hN
    rwa [abs_of_nonneg (by positivity)] at this
  have hnm : isi_100 m ≤ finite_sequence_average * (3 * R) + N * isi_100 (exi_148 w) := by
    have hm0 := GaloisInvariantMeasure.cone_norm_nonneg (h := h) m
    have hsq : isi_100 m ^ 2 ≤ (finite_sequence_average * (3 * R) + N * isi_100 (exi_148 w)) ^ 2 := by
      have : N * isi_100 w ^ 2 ≤ N * (3 * R) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ lie_103.le
        exact pow_le_pow_left₀ h_loc_2547 h_loc_16518 2
      nlinarith [mul_nonneg (mul_nonneg h_le_7155 (by linarith : (0 : ℝ) ≤ 3 * R)) (mul_nonneg lie_103.le h_loc_4779)]
    exact (pow_le_pow_iff_left₀ hm0 (by positivity) two_ne_zero).1 hsq
  have h_loc_10017 : isi_100 m * Θ ≤ 4 * N := by
    have h1 : finite_sequence_average * (3 * R) * Θ ≤ N := by
      have : 3 * R * Θ ≤ finite_sequence_average := by nlinarith
      calc finite_sequence_average * (3 * R) * Θ = finite_sequence_average * (3 * R * Θ) := by ring
        _ ≤ finite_sequence_average * finite_sequence_average := mul_le_mul_of_nonneg_left this h_le_7155
        _ = N := by rw [← hsN]; ring
    have h2 : N * isi_100 (exi_148 w) * Θ ≤ 3 * N := by
      have := mul_le_mul_of_nonneg_left h_le_2189 lie_103.le
      linarith
    have := mul_le_mul_of_nonneg_right hnm h_le_3767
    linarith
  have hei_109 := GaloisInvariantMeasure.finite_place_sum_lower_bound S s hm
  have h_ne_zero_401 : 0 ≤ N * (finite_place_sum S s w + 4 + ν * (extension_set_of_finset * (3 * R) * Λ)) := by linarith
  have h_le_293 : -(4 + ν * (extension_set_of_finset * (3 * R) * Λ)) ≤ finite_place_sum S s w := by
    have := (mul_nonneg_iff_of_pos_left lie_103).1 h_ne_zero_401
    linarith
  have hyw : finite_place_sum S s w - finite_place_sum S s y ≤ 2 := by
    have := GaloisInvariantMeasure.height_difference_dist_bound S s y w
    have hd : dist y w * Θ ≤ 2 * δ * Θ := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_right h_loc_18223 h_le_3767
    linarith
  linarith

end ExtendedRiemannHypothesis_1.EquivariantResidueModel
