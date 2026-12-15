module

public import P.ModelPairSubobject_M62985
public import P.ValuationSubInfLe_M82052
public import P.DistLeOfApproxMinimizers_M69011
public import P.AnalyticBoundOfCoeffVanishing_M71468
public import P.ScalarActionLocalTestBound_M72065
public import P.TendstoNormalizedDepthWeight_M17947

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}

def satisfying_model_sequence (c : FixedPairDecomposition M) (κ : ℝ) (local_pair_relation : ℕ) (θ : ℝ) : ℕ → SaturatedSiegelFamilyData M :=
  fun i => c.step (κ * ((i : ℝ) - local_pair_relation - θ))

def pair_matrix_weight (c : FixedPairDecomposition M) (g : Matrix (Fin 2) (Fin 2) K) (κ : ℝ) (b : ℕ) (z a' : M.F) : ℝ :=
  dist z a' + √(isi_100 a' ^ 2 + c.polynomial_measure_constant c / κ ^ 2 - 2 * c.estimate_of_single_depth_weight g a' / κ) + b

theorem fixed_pair_phase_estimate (hM : M.paired_integrals_eq_diagonal = 1) (c : FixedPairDecomposition M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b local_pair_relation : ℕ} (hb : 1 ≤ b) (h_mem_1178 : b ∣ 2 * local_pair_relation) {θ : ℝ} (hθ : 0 ≤ θ) (h_loc_12994 : θ < b)
    (htop : ∀ x ≤ -κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊤)
    (hbot : ∀ x > κ * ((local_pair_relation : ℝ) - b), c.step x = SaturatedSiegelFamilyData.const ⊥) {z : M.F} (hz : is_bounded_integral_filtration z local_pair_relation) (a' : M.F) :
    model_sequence_weight_1 g local_pair_relation b (satisfying_model_sequence c κ local_pair_relation θ) z ≤ pair_matrix_weight c g κ b z a' ∧
      isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) ^ 2 - model_sequence_weight local_pair_relation b (satisfying_model_sequence c κ local_pair_relation θ) ≤
        2 * (2 * local_pair_relation : ℕ) * pair_matrix_weight c g κ b z a' := by
  set D := pair_matrix_weight c g κ b z a' with h_arg_1973
  set δ := model_sequence_weight_1 g local_pair_relation b (satisfying_model_sequence c κ local_pair_relation θ) z with hδ
  set N := model_sequence_weight local_pair_relation b (satisfying_model_sequence c κ local_pair_relation θ) with hN
  set valuation_filtration_piece : ℝ := ((2 * local_pair_relation : ℕ) : ℝ) with h_loc_15205
  obtain ⟨h_loc_22067, congruent_one_pow, hD⟩ := ten_input_auxiliary_polynomial.dist_le_of_approx_minimizers hM c hg hκ hb h_mem_1178 hθ h_loc_12994 htop hbot hz a'
  obtain ⟨h_loc_16105, hε2, h_loc_21562⟩ := ten_input_auxiliary_polynomial.analytic_bound_of_coeff_vanishing hM c hg hκ hb h_mem_1178 hθ h_loc_12994 htop hbot
  have hD0 : 0 ≤ D := by
    rw [h_arg_1973]; unfold pair_matrix_weight; positivity
  have h_ne_zero_248 : ∀ q : ℕ, 1 ≤ q →
      dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (ten_input_auxiliary_polynomial.power_series_map_of_derivations c g hg hκ b local_pair_relation θ q) ≤ √(q : ℝ) * (D + h_loc_22067 q) := by
    intro q hq
    have := hD q hq
    rw [h_arg_1973]; unfold pair_matrix_weight
    exact this
  constructor
  ·
    have hlim : Filter.Tendsto (fun q : ℕ => D + h_loc_22067 q + valuation_filtration_piece * δ / q) Filter.atTop (nhds (D + 0 + 0)) :=
      (tendsto_const_nhds.add congruent_one_pow).add (tendsto_const_div_atTop_nhds_zero_nat (valuation_filtration_piece * δ))
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨2 * local_pair_relation + 1, fun q hq => ?_⟩)
    have tangent_size_one_of_height_axioms : 1 ≤ q := by omega
    have hq' : (0 : ℝ) < q := by exact_mod_cast tangent_size_one_of_height_axioms
    have hS : ((q : ℝ) - valuation_filtration_piece) * δ ≤ √(q : ℝ) * dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (ten_input_auxiliary_polynomial.power_series_map_of_derivations c g hg hκ b local_pair_relation θ q) :=
      ten_input_auxiliary_polynomial.fixed_pair_estimate hM c hg hκ hb h_mem_1178 hθ h_loc_12994 htop hbot hz (by omega)
    have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq'.le
    have h1 : ((q : ℝ) - valuation_filtration_piece) * δ ≤ q * (D + h_loc_22067 q) := by
      calc ((q : ℝ) - valuation_filtration_piece) * δ ≤ √(q : ℝ) * (√(q : ℝ) * (D + h_loc_22067 q)) :=
            hS.trans (mul_le_mul_of_nonneg_left (h_ne_zero_248 q tangent_size_one_of_height_axioms) (Real.sqrt_nonneg _))
        _ = q * (D + h_loc_22067 q) := by rw [← mul_assoc, hsq]
    rw [show D + h_loc_22067 q + valuation_filtration_piece * δ / q = ((D + h_loc_22067 q) * q + valuation_filtration_piece * δ) / q by field_simp, le_div_iff₀ hq']
    nlinarith
  ·
    have form_nonneg_of_mem : 0 ≤ isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) := dist_nonneg
    have hnR : isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) ≤ valuation_filtration_piece := ten_input_auxiliary_polynomial.scalar_action_local_test_bound hM hz
    have lie_103 : 0 ≤ N := ten_input_auxiliary_polynomial.model_sequence_weight_nonneg _
    have hlim : Filter.Tendsto (fun q : ℕ => D + √N + (h_loc_22067 q + h_loc_16105 q)) Filter.atTop (nhds (D + √N + (0 + 0))) :=
      tendsto_const_nhds.add (congruent_one_pow.add hε2)
    rw [add_zero, add_zero] at hlim
    have hn : isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) ≤ D + √N := by
      refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
      have hq' : (0 : ℝ) < √(q : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
      have h_loc_14730 : dist (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (subspace_complexity_filtration (0 : M.F) q) = √(q : ℝ) * isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) :=
        dist_filtration_eq_sqrt_mul_1 _ _ q
      have h_loc_16003 := dist_triangle (subspace_complexity_filtration (z.represents_ultralimit_scalar_action local_pair_relation) q) (ten_input_auxiliary_polynomial.power_series_map_of_derivations c g hg hκ b local_pair_relation θ q) (subspace_complexity_filtration (0 : M.F) q)
      have h2 : √(q : ℝ) * isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) ≤ √(q : ℝ) * (D + √N + (h_loc_22067 q + h_loc_16105 q)) := by
        have := h_loc_21562 q hq
        rw [← h_loc_14730]
        calc _ ≤ _ := h_loc_16003
          _ ≤ √(q : ℝ) * (D + h_loc_22067 q) + √(q : ℝ) * (√N + h_loc_16105 q) := add_le_add (h_ne_zero_248 q hq) this
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hq'
    have hsN : √N ^ 2 = N := Real.sq_sqrt lie_103
    have hs0 : 0 ≤ √N := Real.sqrt_nonneg N
    rcases le_or_gt (isi_100 (z.represents_ultralimit_scalar_action local_pair_relation)) (√N) with hle | hlt
    · have : isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) ^ 2 ≤ N := by rw [← hsN]; exact pow_le_pow_left₀ form_nonneg_of_mem hle 2
      have : 0 ≤ 2 * valuation_filtration_piece * D := by positivity
      push_cast at this ⊢
      nlinarith
    · have hsum : isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) + √N ≤ 2 * valuation_filtration_piece := by linarith
      have hdiff : isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) - √N ≤ D := by linarith
      have hfac : isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) ^ 2 - N = (isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) - √N) * (isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) + √N) := by
        linear_combination hsN
      have : (isi_100 (z.represents_ultralimit_scalar_action local_pair_relation) - √N) * (isi_100 (z.represents_ultralimit_scalar_action   local_pair_relation) + √N) ≤ D * (2 * valuation_filtration_piece) :=
        mul_le_mul hdiff hsum (by linarith) hD0
      have hR : (2 : ℝ) * ((2 * local_pair_relation : ℕ) : ℝ) * D = D * (2 *        valuation_filtration_piece) := by rw [h_loc_15205]; ring
      rw [hR, hfac]
      exact this

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
