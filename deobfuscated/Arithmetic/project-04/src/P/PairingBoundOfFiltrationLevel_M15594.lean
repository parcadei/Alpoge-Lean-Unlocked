module

public import P.PrimeWeightBoundOfUniformEstimate_M26905

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Mri_100 Con_101

variable {L : Type*} [CompleteValuedLattice L]

structure IsValuationLipschitz (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem filtration_level_condition.pairing_bound_of_filtration_level {z : Mri_100 L} {R : ℝ} (hz : filtration_level_condition z R) (hR : 0 ≤ R) : IsValuationLipschitz R fun V => matrix_family_bilinear_form z (algebraic_independent_of_adjoin_eq_top V) where
  bot := by simp [hz.bilinear_form_add_eq_sum hR, CompleteValuedLattice.val_bot]
  abs_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (interval_integrable_step_inf_value z W (-R) R).sub (interval_integrable_step_inf_value z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (Con_101.val_mono (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => inf_val_sub_le (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (interval_integrable_step_inf_value z W _ _)
      (interval_integrable_step_inf_value z V _ _)] at h₁ h₂
    rw [hz.bilinear_form_add_eq_sum hR, hz.bilinear_form_add_eq_sum hR, abs_le]
    constructor <;> linarith

namespace IsValuationLipschitz
variable {R : ℝ} {g : L → ℝ}

theorem abs_sub_le_of_valuation_lipschitz (hg : IsValuationLipschitz R g) (V W : L) : |g V - g W| ≤ R * is_term_conditional_prod V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [distance_eq_val_sub_meet, _root_.abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def local_derivation_defect (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem local_derivation_defect_smul_mono (hg : IsValuationLipschitz R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    local_derivation_defect R g V S ≤ local_derivation_defect R g V T := by
  rw [local_derivation_defect, local_derivation_defect, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).2]

private theorem local_defect_antitone (hg : IsValuationLipschitz R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    local_derivation_defect R g V T ≤ local_derivation_defect R g V S := by
  rw [local_derivation_defect, local_derivation_defect, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).1]

private theorem local_derivation_defect_bot (hg : IsValuationLipschitz R g) (V : L) : local_derivation_defect R g V ⊥ = 0 := by
  simp [local_derivation_defect, hg.bot, CompleteValuedLattice.val_bot]

private theorem local_defect_le_weighted_sum (hg : IsValuationLipschitz R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * local_derivation_defect R g V ⊤ ≤ ∑ i, w i * local_derivation_defect R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, stable_subspace_of_commuting_span⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => stable_subspace_of_commuting_span m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ local_derivation_defect R g (S k) (S i) := fun i hi =>
      (hg.local_derivation_defect_bot (S k)).ge.trans (hg.local_derivation_defect_smul_mono bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → local_derivation_defect R g (S k) ⊤ ≤ local_derivation_defect R g (S k) (S i) := fun i hi =>
      hg.local_defect_antitone le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * local_derivation_defect R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * local_derivation_defect R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : local_derivation_defect R g ⊥ ⊤ ≤ 0 := (hg.local_defect_antitone le_top le_rfl).trans (hg.local_derivation_defect_bot ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.local_defect_antitone le_top bot_le) (w i).coe_nonneg

theorem bound (hg : IsValuationLipschitz R g) (hR : 0 ≤ R) (hm : paired_integrals_eq_diagonal L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Mri_100 L) (hx : ∀ z, matrix_family_bilinear_form z x = ∑ i, w i * matrix_family_bilinear_form z (algebraic_independent_of_adjoin_eq_top (S i)) - c * z.mul_volume_ball_le_lintegral_of_circle_average) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * isi_100 x := by
  obtain ⟨V, hV⟩ := hg.local_defect_le_weighted_sum hS w c
  have norm_sq_mul_pow_le_sum_of_squares : ∀ U : L, |matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top U) x| ≤ isi_100 x := fun U => by
    refine (abs_bilinear_form_le_1 _ _).trans (mul_le_of_le_one_left (matrix_norm_nonneg x) ?_)
    rw [← sq_le_one_iff₀ (matrix_norm_nonneg _), sq_eq_val, ← hm]
    exact val_le_total U
  have h₁ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (norm_sq_mul_pow_le_sum_of_squares V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (norm_sq_mul_pow_le_sum_of_squares ⊤)).1 hR
  simp only [hx, bilinear_residual_eq_val_inf, residual_total_eq_val, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [local_derivation_defect, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem filtration_level_of_step_bound (hg : IsValuationLipschitz R g) {h : Mri_100 L} (htop : g ⊤ ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) h)
    (exists_square_parameter_configuration : ∀ a, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (h.step a)) h ≤ g (h.step a)) : filtration_level_condition h R := by
  refine ⟨?_, fun a ha => CompleteValuedLattice.eq_bot_of_val_nonpos ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (CompleteValuedLattice.eq_top_of_maximal_value ?_).ge
    have h₁ := pairing_complement_step_le h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (paired_integrals_eq_diagonal L - val (h.step a)) := by
      rw [paired_integrals_eq_diagonal] at *
      linarith [exists_square_parameter_configuration a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := mul_val_step_le_pairing h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CompleteValuedLattice.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [exists_square_parameter_configuration a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end IsValuationLipschitz

end Ari_102.PrimeLocalAnalysis
