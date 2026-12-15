module

public import P.ResiduePairingEstimate_M06094
public import P.NormalizeEqSelfOfZero_M27767
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisCorrespondence_2

variable {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}

theorem abs_sub_le_mul_dist (S : EquivariantResidueModel h c p) (y y' : h.W.M.F) {n : S.X} (hn : S.compact_chart_density_gluing n = 0) :
    |S.b y n - S.b y' n| ≤ dist y y' * dist n ProjectiveKobayashiChain.o := by
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass
  have key := (S.exists_alg_closed_valuation_extension.filtration_projection_properties y y').2.2.2.2 n ProjectiveKobayashiChain.o hn S.exists_alg_closed_valuation_extension.map_origin_eq_zero
  rw [S.exists_alg_closed_valuation_extension.base_value_eq_zero, S.exists_alg_closed_valuation_extension.base_value_eq_zero, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (Ari_102.Mri_100.dist_normalize_le_of_zero h_loc_18941 y y') dist_nonneg)

theorem valuation_pairing_eq (S : EquivariantResidueModel h c p) (y : h.W.M.F) {n : S.X} (hn : S.compact_chart_density_gluing n = 0) : S.b y.exists_maximal_ideal_of_valuation n = S.b y n := by
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass
  have key := (S.exists_alg_closed_valuation_extension.filtration_projection_properties y.exists_maximal_ideal_of_valuation y).2.2.2.2 n ProjectiveKobayashiChain.o hn S.exists_alg_closed_valuation_extension.map_origin_eq_zero
  rw [S.exists_alg_closed_valuation_extension.base_value_eq_zero, S.exists_alg_closed_valuation_extension.base_value_eq_zero, sub_zero, sub_zero, Ari_102.Mri_100.valuation_projection_idem h_loc_18941, dist_self, zero_mul] at key
  have := abs_nonpos_iff.mp key
  change S.exists_alg_closed_valuation_extension.b y.exists_maximal_ideal_of_valuation n = S.exists_alg_closed_valuation_extension.b y n
  linarith

theorem pairing_dist_le (S : EquivariantResidueModel h c p) {yp yh shi_101 fa p₁ : h.W.M.F} {n : S.X} (hn : S.compact_chart_density_gluing n = 0) :
    S.b yh n + S.b fa n - S.b (yh ⊞₂ fa) n -
        (2 * dist yp yh + 2 * dist shi_101 fa + dist p₁ (yp ⊞₂ shi_101)) * dist n ProjectiveKobayashiChain.o ≤
      S.b yp n + S.b shi_101 n - S.b p₁ n := by
  have e1 := abs_sub_le_mul_dist S yp yh hn
  have e2 := abs_sub_le_mul_dist S shi_101 fa hn
  have spe_100 := abs_sub_le_mul_dist S p₁ (yh ⊞₂ fa) hn
  have hd : dist p₁ (yh ⊞₂ fa) ≤ dist p₁ (yp ⊞₂ shi_101) + (dist yp yh + dist shi_101 fa) := by
    have := dist_triangle p₁ (yp ⊞₂ shi_101) (yh ⊞₂ fa)
    have := dist_translate_scaled_sum yp shi_101 yh fa
    linarith
  have form_nonneg_of_mem : 0 ≤ dist n ProjectiveKobayashiChain.o := dist_nonneg
  have hm := mul_le_mul_of_nonneg_right hd form_nonneg_of_mem
  rw [abs_le] at e1 e2 spe_100
  nlinarith [e1.1, e1.2, e2.1, e2.2, spe_100.1, spe_100.2, hm]

theorem scaled_pairing_sum_bound (S : EquivariantResidueModel h c p) {yp yh shi_101 fa F p₁ p₂ y₂ : h.W.M.F} (t ρ : ℝ≥0) (hρ : 0 < ρ)
    (h2 : yh.mul_volume_ball_le_lintegral_of_circle_average = 0) (h4 : fa.mul_volume_ball_le_lintegral_of_circle_average = 0) (hF : F.mul_volume_ball_le_lintegral_of_circle_average = 0) (abv_100 : p₂.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    S.b yh (S.exists_fixed_tripotent_of_idempotent (t • F)) + S.b fa (S.exists_fixed_tripotent_of_idempotent (t • F)) -
        t * (matrix_family_bilinear_form (yh ⊞₂ fa) F + isi_100 (yh ⊞₂ fa) ^ 2 / (2 * ρ)) -
        (2 * dist yp yh + 2 * dist shi_101 fa + dist p₁ (yp ⊞₂ shi_101) + dist p₂ (p₁ ⊞₂ y₂) + 2 * dist y₂ (ρ • F)) *
          (t * isi_100 F) ≤
      S.b yp (S.exists_fixed_tripotent_of_idempotent (t • F)) + S.b shi_101 (S.exists_fixed_tripotent_of_idempotent (t • F)) - (S.b p₂ (S.exists_fixed_tripotent_of_idempotent (t • F)) - S.b y₂ (S.exists_fixed_tripotent_of_idempotent (t • F))) := by
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass
  have hz : (yh ⊞₂ fa).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Ari_102.Mri_100.filtration_sum_projection, h2, h4, add_zero]
  have hn : S.compact_chart_density_gluing (S.exists_fixed_tripotent_of_idempotent (t • F)) = 0 := (S.exists_alg_closed_valuation_extension.filtration_projection_properties (t • F) (t • F)).2.1
  have htF : (t • F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Ari_102.Mri_100.residue_weight_eq_succ, hF, mul_zero]
  have h_ne_zero_583 : (ρ • F).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Ari_102.Mri_100.residue_weight_eq_succ, hF, mul_zero]
  have hdn : dist (S.exists_fixed_tripotent_of_idempotent (t • F)) ProjectiveKobayashiChain.o = t * isi_100 F := by
    have h0 := S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value (t • F)
    rw [com_125.normalize_eq_self_of_zero htF, gauss_valuation_smul] at h0
    exact h0
  have e1 : |S.b yp (S.exists_fixed_tripotent_of_idempotent (t • F)) - S.b yh (S.exists_fixed_tripotent_of_idempotent (t • F))| ≤ dist yp yh * (t * isi_100 F) := by
    rw [← hdn]; exact abs_sub_le_mul_dist S yp yh hn
  have e2 : |S.b shi_101 (S.exists_fixed_tripotent_of_idempotent (t • F)) - S.b fa (S.exists_fixed_tripotent_of_idempotent (t • F))| ≤ dist shi_101 fa * (t * isi_100 F) := by
    rw [← hdn]; exact abs_sub_le_mul_dist S shi_101 fa hn
  have cusp_norm_bounds := EquivariantResidueModel.residue_pairing_estimate S t ρ hρ hF hz abv_100 (Ari_102.Mri_100.filtration_invariant_eq_zero h_loc_18941 y₂)
  rw [valuation_pairing_eq S y₂ hn] at cusp_norm_bounds
  have hy₂ : dist y₂.exists_maximal_ideal_of_valuation (ρ • F) ≤ dist y₂ (ρ • F) := by
    have := Ari_102.Mri_100.dist_normalize_le_of_zero h_loc_18941 y₂ (ρ • F)
    rwa [com_125.normalize_eq_self_of_zero h_ne_zero_583] at this
  have hd : dist p₂ ((yh ⊞₂ fa) ⊞₂ ρ • F) ≤
      dist p₂ (p₁ ⊞₂ y₂) + (dist p₁ (yp ⊞₂ shi_101) + (dist yp yh + dist shi_101 fa) + dist y₂ (ρ • F)) := by
    have := dist_triangle p₂ (p₁ ⊞₂ y₂) ((yh ⊞₂ fa) ⊞₂ ρ • F)
    have := dist_translate_scaled_sum p₁ y₂ (yh ⊞₂ fa) (ρ • F)
    have := dist_triangle p₁ (yp ⊞₂ shi_101) (yh ⊞₂ fa)
    have := dist_translate_scaled_sum yp shi_101 yh fa
    linarith
  have form_nonneg_of_mem : 0 ≤ (t : ℝ) * isi_100 F := mul_nonneg t.2 (matrix_norm_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hd form_nonneg_of_mem
  have par_101 := mul_le_mul_of_nonneg_left hy₂ form_nonneg_of_mem
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, cusp_norm_bounds, hm, par_101]

end GaloisCorrespondence_2

end ExtendedRiemannHypothesis_1
