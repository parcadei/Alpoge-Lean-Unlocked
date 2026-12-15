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

theorem filtration_level_condition.pairing_bound_of_filtration_level {z : Mri_100 L} {R : ℝ} (hz : filtration_level_condition z R) (hR : 0 ≤ R) :
    IsValuationLipschitz R fun V => matrix_family_bilinear_form z (algebraic_independent_of_adjoin_eq_top V) where
  bot := by rw [residual_bot, bilinear_form_zero_right]
  abs_le := fun {V W} hVW => by
    have hi := interval_integrable_step_inf_value z
    have key : ∀ a, 0 ≤ val (z.step a ⊓ W) - val (z.step a ⊓ V) ∧
        val (z.step a ⊓ W) - val (z.step a ⊓ V) ≤ val W - val V := fun a => by
      have e := Con_101.sym_101 (z.step a ⊓ W) V
      rw [inf_assoc, inf_eq_right.2 hVW] at e
      have := Con_101.val_mono (sup_le inf_le_right hVW : z.step a ⊓ W ⊔ V ≤ W)
      exact ⟨sub_nonneg.2 (Con_101.val_mono (inf_le_inf_left _ hVW)), by linarith⟩
    have h_loc_4634 : -R ≤ R := by linarith
    have h₁ := intervalIntegral.integral_nonneg (μ := volume) h_loc_4634 fun a _ => (key a).1
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) h_loc_4634 ((hi W _ _).sub (hi V _ _))
      intervalIntegrable_const fun a _ => (key a).2
    rw [intervalIntegral.integral_sub (hi W _ _) (hi V _ _)] at h₁ h₂
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [hz.bilinear_form_add_eq_sum hR, hz.bilinear_form_add_eq_sum hR, abs_le]
    constructor <;> nlinarith

namespace IsValuationLipschitz
variable {R : ℝ} {g : L → ℝ}

theorem abs_sub_le_of_valuation_lipschitz (hg : IsValuationLipschitz R g) (V W : L) : |g V - g W| ≤ R * is_term_conditional_prod V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [Con_101.is_term_conditional_prod, _root_.abs_le, show val (V ⊔ W) = val V + val W - val (V ⊓ W) by
    linarith [Con_101.sym_101 V W]]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def local_derivation_defect (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem local_derivation_defect_smul_mono (hg : IsValuationLipschitz R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    local_derivation_defect R g V S ≤ local_derivation_defect R g V T := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).2
  simp only [local_derivation_defect, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith

private theorem local_defect_antitone (hg : IsValuationLipschitz R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    local_derivation_defect R g V T ≤ local_derivation_defect R g V S := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).1
  simp only [local_derivation_defect, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith

private theorem local_derivation_defect_bot (hg : IsValuationLipschitz R g) (V : L) : local_derivation_defect R g V ⊥ = 0 := by
  simp [local_derivation_defect, hg.bot, CompleteValuedLattice.val_bot]

private theorem local_defect_le_weighted_sum (hg : IsValuationLipschitz R g) (n : ℕ) : ∀ (S : Fin n → L), Antitone S →
    ∀ (w : Fin n → ℝ≥0) (c : ℝ≥0),
    ∃ V, V ≤ ⨆ i, S i ∧ c * local_derivation_defect R g V ⊤ ≤ ∑ i, w i * local_derivation_defect R g V (S i) := by
  induction n with
  | zero =>
    refine fun S _ w c => ⟨⊥, bot_le, ?_⟩
    simpa using mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
      ((local_defect_antitone hg (le_top : (⊥ : L) ≤ ⊤) le_rfl).trans (local_derivation_defect_bot hg ⊥).le)
  | succ n ih =>
    intro S hS w c
    have pos : ∀ {V} i, S i ≤ V → 0 ≤ local_derivation_defect R g V (S i) := fun i h =>
      (local_derivation_defect_bot hg _).ge.trans (local_derivation_defect_smul_mono hg bot_le h)
    by_cases hc : c ≤ w 0
    · refine ⟨S 0, le_iSup S 0, ?_⟩
      rw [Fin.sum_univ_succ]
      have h₁ := mul_le_mul_of_nonneg_left (local_defect_antitone hg (le_top : S 0 ≤ ⊤) le_rfl) c.coe_nonneg
      have h₂ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) (pos 0 le_rfl)
      have h₃ := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) =>
        mul_nonneg (w i.succ).coe_nonneg (pos i.succ (hS (Fin.zero_le _)))
      linarith
    · obtain ⟨V, hV, h⟩ := ih (fun i => S i.succ) (hS.comp_monotone Fin.strictMono_succ.monotone)
        (fun i => w i.succ) (c - w 0)
      have hV0 : V ≤ S 0 := hV.trans (iSup_le fun i => hS (Fin.zero_le _))
      refine ⟨V, hV0.trans (le_iSup S 0), ?_⟩
      rw [Fin.sum_univ_succ]
      rw [NNReal.coe_sub (not_le.1 hc).le] at h
      nlinarith [mul_le_mul_of_nonneg_left (local_defect_antitone hg (le_top : S 0 ≤ ⊤) hV0) (w 0).coe_nonneg]

theorem bound (hg : IsValuationLipschitz R g) (hR : 0 ≤ R) (hm : paired_integrals_eq_diagonal L = 1) {n : ℕ} {S : Fin n → L}
    (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Mri_100 L)
    (hx : ∀ z, matrix_family_bilinear_form z x = ∑ i, w i * matrix_family_bilinear_form z (algebraic_independent_of_adjoin_eq_top (S i)) - c * z.mul_volume_ball_le_lintegral_of_circle_average) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * isi_100 x := by
  obtain ⟨V, -, hV⟩ := local_defect_le_weighted_sum hg n S hS w c
  have e : ∑ i, (w i : ℝ) * local_derivation_defect R g V (S i) = 2 * R * ∑ i, (w i : ℝ) * val (V ⊓ S i) -
      R * ∑ i, (w i : ℝ) * val (S i) - ∑ i, (w i : ℝ) * g (S i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [local_derivation_defect]; ring
  have cs : ∀ T : L, |matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x| ≤ isi_100 x := fun T => by
    have := sq_eq_val T ▸ (CompleteValuedLattice.val_le_total T).trans hm.le
    exact (abs_bilinear_form_le_1 _ _).trans
      (mul_le_of_le_one_left (matrix_norm_nonneg x) (by nlinarith [matrix_norm_nonneg (algebraic_independent_of_adjoin_eq_top T)]))
  have hV' := hx (algebraic_independent_of_adjoin_eq_top V)
  have hT := hx (algebraic_independent_of_adjoin_eq_top ⊤)
  simp only [bilinear_residual_eq_val_inf, residual_total_eq_val, top_inf_eq] at hV' hT
  rw [e] at hV
  simp only [local_derivation_defect, inf_top_eq] at hV
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top V) x) |>.trans (cs V)) hR,
    mul_le_mul_of_nonneg_left (neg_le_abs (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) x) |>.trans (cs ⊤)) hR]

theorem filtration_level_of_step_bound (hg : IsValuationLipschitz R g) {h : Mri_100 L} (htop : g ⊤ ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) h)
    (exists_square_parameter_configuration : ∀ a, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (h.step a)) h ≤ g (h.step a)) : filtration_level_condition h R := by
  refine ⟨?_, fun a ha => CompleteValuedLattice.eq_bot_of_val_nonpos_1 ?_⟩
  · rw [h.left (-R), eq_top_iff]
    refine le_iInf₂ fun b (hb : b < -R) => (CompleteValuedLattice.eq_top_of_le_val ?_).ge
    have h₁ := pairing_complement_step_le h b
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step b ≤ ⊤))).1
    rw [show val (⊤ : L) = paired_integrals_eq_diagonal L from rfl] at h₂
    nlinarith [exists_square_parameter_configuration b]
  · have h₁ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CompleteValuedLattice.val_bot] at h₁
    nlinarith [mul_val_step_le_pairing h a, exists_square_parameter_configuration a, CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (h.step a)]

end IsValuationLipschitz

end Ari_102.PrimeLocalAnalysis
