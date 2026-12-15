import P.AdmissiblePairOfWeightNonpos_M74285
import P.TransferPairSumEqCardSmul_M69044
import P.PrimeIdealExtensionStep_M48617
import P.LiftedFiltrationMono_M80197

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion MetricCone

theorem prime_modular_estimate_2 : prime_residue_bound_5 := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have h_loc_10048 : ((L.G j).up (j + 1)).up n = (L.G j).up n := local_section_transport j.le_succ hj' _
  have shift : reduction_relation (ReductionCompatible.mul (scale_tolerance η l) ((L.G (j + 1)).up n)) (ReductionCompatible.mul (scale_tolerance η l) ((L.G j).up n)) := by
    refine reduction_relation.smul (fun L₁ L₂ hL => ?_) _
    rw [← h_loc_10048]
    exact lift_add_prime_mul hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, scaled_pair_sum (ReductionCompatible.mul (scale_tolerance η l) ((L.G (j + 1)).up n)) (ReductionCompatible.mul (scale_tolerance η l) ((L.G j).up n)) E₁ E₂
      (prime_ideal_extension_step p t) = x t := fun t => (shift.scaled_pair_sum_step hE t).trans (hx t).symm
  have norm_kronecker_eq_mul : scaled_pair_sum (ReductionCompatible.mul (scale_tolerance η l) ((L.G (j + 1)).up n)) (ReductionCompatible.mul (scale_tolerance η l) ((L.G j).up n)) E₁ E₂ =
      scaled_pair_sum (ReductionCompatible.mul (scale_tolerance η l) (L.G (j + 1))) (ReductionCompatible.mul (scale_tolerance η l) ((L.G j).up (j + 1)))
        (dist_le_of_rare_residue_error p (j + 1) ∘ E₁) (dist_le_of_rare_residue_error p (j + 1) ∘ E₂) := by
    rw [← residue_distance_comparison_1 hj', ← h_loc_10048]
  have u := uniformization_truncate_pair hj' hj' hE
  have low : observable_relation (exi_114 (dist_le_of_rare_residue_error p (j + 1) ∘ E₁) (dist_le_of_rare_residue_error p (j + 1) ∘ E₂)) (exi_114 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (dist_le_of_rare_residue_error p (j + 1) a.1, dist_le_of_rare_residue_error p (j + 1) a.2)) e
  have ext := (fin_three_cast_injective_1 hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (scale_tolerance η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [periodic_family_of_injective_residues (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      periodic_family_of_injective_residues fun v => label (c v), periodic_family_of_injective_residues ext, norm_kronecker_eq_mul]
    refine hq.scaled_pair_sum_of_lift h hG u _ (hi.mono low fun _ _ e => e) _ (fun v wed_100 => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, prime_ideal_extension_step p (c i) = v := by simpa [filtration_data_of_injective_cast] using wed_100
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (det_scaled_evaluations_eq_smul η) ≤ ((filtration_data_of_injective_cast p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.abs_entry_list_prod_le.2.2
      have finite_prime_condition_of_max_valuation_diff := h.eta_lt_quarter
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [card_one_point_triple hc, NNReal.coe_one, mul_one]
      linarith
    have exists_iterate_close_to_constant := (hG'.scaled_reduction_bound h hG u (filtration_data_of_injective_cast p c) le_rfl hk' (prime_ideal_extension_step p s)).2.1
    have sta_101 : (fun v => (lo η l).toNNReal • scaled_pair_sum (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (dist_le_of_rare_residue_error p (j + 1) ∘ E₁) (dist_le_of_rare_residue_error p (j + 1) ∘ E₂) v) =
        scaled_pair_sum (ReductionCompatible.mul (scale_tolerance η l) (L.G (j + 1))) (ReductionCompatible.mul (scale_tolerance η l) ((L.G j).up (j + 1)))
          (dist_le_of_rare_residue_error p (j + 1) ∘ E₁) (dist_le_of_rare_residue_error p (j + 1) ∘ E₂) := funext fun v => by
      simp only [scaled_pair_sum, tsub_self, MetricCone.nnreal_zero_smul, zero_box_add_1, one_smul, smul_metric_cone_box, scale_tolerance]
    rw [periodic_family_of_injective_residues fun v => label (c v), ← label s, norm_kronecker_eq_mul, ← sta_101]
    rw [card_one_point_triple hc] at exists_iterate_close_to_constant
    exact exists_iterate_close_to_constant

end w_arith.E.PrimePowerResidues
