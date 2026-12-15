module

public import P.WeightParitySmul_M40236
import P.ExistsMaximalIdealOfValuation_M27479
import P.PolarConeSmulAdd_M19620
import P.NormalizeEqSelfOfZero_M27767
import P.DistNormalizeLeOfZero_M88122
import P.MatrixBoundsOfEntrywiseApprox_M14974
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem EquivariantResidueModel.exists_nearby_height_bound {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) {y : h.W.M.F} {R B δ : ℝ}
    (hy : h.IsRat y R B) (hδ : 0 < δ) :
    ∃ y' : h.W.M.F, h.type_a_weight_parity_condition y' ∧ scale_radius_condition_1 y' δ (R + 2 * δ) ∧ h.height_1 y' ≤ h.height_1 y ∧ dist y' y ≤ 2 * δ ∧
      |y'.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ ∧ isi_100 (exi_148 y') ≤ isi_100 (exi_148 y) + 2 * δ ∧
      ∀ ν : ResidueModelSection S, ν.LieDirectSumDecomposition y' ≤ ν.LieDirectSumDecomposition y +
        4 * δ * (exists_aeval_compatible_specialization S ν.supp + ∑ p ∈ ν.supp, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o) := by
  have hy' : h.IsRat y R (h.height_1 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, h_loc_15996, h_mem_1975, h_loc_7383, h_loc_18223, h_lt_729⟩ := com_125.Field.ArithmeticMeasure_6.modular_transition hy' hδ le_rfl
  have hm := com_125.Field.ArithmeticMeasure_6.pairing_singleton_eq_integral h.toExt
  have hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0 := hy.mean
  have hyc : y.exists_maximal_ideal_of_valuation = y := com_125.normalize_eq_self_of_zero hy0
  have hdc : dist w.exists_maximal_ideal_of_valuation y ≤ 2 * δ := by
    have e := Mri_100.dist_normalize_le_of_zero hm w y
    rw [hyc] at e
    linarith
  refine ⟨w, h_loc_15996, ⟨h_mem_1975.1, h_mem_1975.2.1, h_mem_1975.2.2⟩, h_loc_7383, h_loc_18223, h_lt_729, ?_, ?_⟩
  · have e := ModularMeasures.projector_value_le_add_dist w y
    linarith
  · intro ν
    have key : ∀ p ∈ ν.supp, (S p).off y + (S p).b y (ν.n p) ≤
        (S p).off w + (S p).b w (ν.n p) + 4 * δ * ((S p).len + dist (ν.n p) ProjectiveKobayashiChain.o) := by
      intro p _
      have ho := (S p).abs_sub_le_dist_mul w.exists_maximal_ideal_of_valuation y (Mri_100.filtration_invariant_eq_zero hm w) hy0
      rw [← (S p).exceptional_integer_eq_at_maximal_ideal w] at ho
      have hb := com_125.coordinate_dist_bound (S p).exists_alg_closed_valuation_extension (Mri_100.filtration_invariant_eq_zero hm w) hy0 (ν.compact_chart_density_gluing p)
      have hbc : (S p).b w.exists_maximal_ideal_of_valuation (ν.n p) = (S p).b w (ν.n p) := by
        have e := (S p).exists_alg_closed_valuation_extension.bound_smul 1 (-w.mul_volume_ball_le_lintegral_of_circle_average) w (ν.n p)
        rw [one_smul, NNReal.coe_one, one_mul] at e
        exact e
      change |(S p).b w.exists_maximal_ideal_of_valuation (ν.n p) - (S p).b y (ν.n p)| ≤ dist w.exists_maximal_ideal_of_valuation y * dist (ν.n p) ProjectiveKobayashiChain.o at hb
      rw [hbc] at hb
      have hlen := (S p).exp_succ_sub_exp_nonneg
      have has_matrix_derivative_at_ratio : 0 ≤ dist (ν.n p) ProjectiveKobayashiChain.o := dist_nonneg
      have e1 : dist w.exists_maximal_ideal_of_valuation y * (S p).len ≤ 2 * δ * (S p).len := mul_le_mul_of_nonneg_right hdc hlen
      have e2 : dist w.exists_maximal_ideal_of_valuation y * dist (ν.n p) ProjectiveKobayashiChain.o ≤ 2 * δ * dist (ν.n p) ProjectiveKobayashiChain.o :=
        mul_le_mul_of_nonneg_right hdc has_matrix_derivative_at_ratio
      have a1 := (abs_le.1 ho).1
      have a2 := (abs_le.1 hb).1
      have a3 : 0 ≤ δ * (S p).len := mul_nonneg hδ.le hlen
      have le_one_sub_inv_mul : 0 ≤ δ * dist (ν.n p) ProjectiveKobayashiChain.o := mul_nonneg hδ.le has_matrix_derivative_at_ratio
      nlinarith
    have hwt : ∀ p : PadicComplexValuation L, 0 ≤ h.log_place_weight p := fun p =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
    have hs : ∑ p ∈ ν.supp, h.log_place_weight p * ((S p).off y + (S p).b y (ν.n p)) ≤
        ∑ p ∈ ν.supp, h.log_place_weight p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) ProjectiveKobayashiChain.o)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (key p hp) (hwt p)
    have hsplit : ∑ p ∈ ν.supp, h.log_place_weight p * ((S p).off w + (S p).b w (ν.n p) +
          4 * δ * ((S p).len + dist (ν.n p) ProjectiveKobayashiChain.o)) =
        ∑ p ∈ ν.supp, h.log_place_weight p * ((S p).off w + (S p).b w (ν.n p)) +
          (4 * δ * ∑ p ∈ ν.supp, h.log_place_weight p * (S p).len +
            4 * δ * ∑ p ∈ ν.supp, h.log_place_weight p * dist (ν.n p) ProjectiveKobayashiChain.o) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [ResidueModelSection.LieDirectSumDecomposition, exists_aeval_compatible_specialization]
    nlinarith [hs, hsplit, h_loc_7383]

theorem MaskedCoefficientBounds.projector_norm_subadditive (h : MaskedCoefficientBounds L) (y z : h.W.M.F) : isi_100 (exi_148 (y ⊞₂ z)) ≤ isi_100 (exi_148 y) + isi_100 (exi_148 z) := by
  obtain ⟨h_loc_11452, -, hdy⟩ := h.polar_projection_spec y
  obtain ⟨h_loc_25007, -, h_lt_573⟩ := h.polar_projection_spec z
  have hN : mem_polar_cone_1 (h.exists_nonzero_twisted_power_sum y ⊞₂ h.exists_nonzero_twisted_power_sum z) := h.polar_cone_smul_add.2.1 _ _ h_loc_11452 h_loc_25007
  have hp0 : exi_148 (h.exists_nonzero_twisted_power_sum y ⊞₂ h.exists_nonzero_twisted_power_sum z) = 0 := (PrimeLocalAnalysis.mem_polar_cone_iff_pairing_eq_zero _).1 hN
  calc isi_100 (exi_148 (y ⊞₂ z)) ≤ isi_100 (exi_148 (h.exists_nonzero_twisted_power_sum y ⊞₂ h.exists_nonzero_twisted_power_sum z)) + dist (y ⊞₂ z) (h.exists_nonzero_twisted_power_sum y ⊞₂ h.exists_nonzero_twisted_power_sum z) :=
        ModularMeasures.projector_value_le_add_dist _ _
    _ = dist (y ⊞₂ z) (h.exists_nonzero_twisted_power_sum y ⊞₂ h.exists_nonzero_twisted_power_sum z) := by rw [hp0]; simp [isi_100]
    _ ≤ dist y (h.exists_nonzero_twisted_power_sum y) + dist z (h.exists_nonzero_twisted_power_sum z) := dist_translate_scaled_sum _ _ _ _
    _ = isi_100 (exi_148 y) + isi_100 (exi_148 z) := by rw [dist_comm y, hdy, dist_comm z, h_lt_573]

end ExtendedRiemannHypothesis_1
