import P.PrimeNormCondition_M85545

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace scaled_residue_weight_identity

theorem degree_smul_residual (A : MaskedCoefficientBounds) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • Mri_100.algebraic_independent_of_adjoin_eq_top T) = -(x * A.finrank_adjoin_le_card_of_galois_labels T) := by
  have h := A.density_shift_smul x 0 (Mri_100.algebraic_independent_of_adjoin_eq_top T)
  rw [Mri_100.scalar_action_zero, A.residual_rank_eq_neg] at h
  rw [h, mul_neg]

theorem local_subspace_mass_eq (A : MaskedCoefficientBounds) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.exi_101 q).compact_chart_density_gluing n = 0) :
    (A.exi_101 q).b (Mri_100.algebraic_independent_of_adjoin_eq_top T) n = A.B.local_subspace_mass q T n := by
  rw [(A.exi_101 q).coefficient_eq_step_integral _ (MeasureDifferentiation.finite_range_residual_steps T) n h0]
  have htop : (A.exi_101 q).T.relative_subobject_weight ((A.exi_101 q).disjoint_average_norm_dist_bounds ⊤) n.pt.1 = 0 := by
    have h := (A.exi_101 q).T.measure_pow_eq_card_mul (ι := Unit) n.pt.2
    rw [int_102.Sub.pow_unit_1] at h
    rw [(A.exi_101 q).image_top_eq_power, h, show (A.exi_101 q).T.toCommensurableSublatticeFamily.compact_chart_density_gluing n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.exi_101 q).T.relative_subobject_weight ((A.exi_101 q).disjoint_average_norm_dist_bounds ⊥) n.pt.1 = 0 := by
    rw [(A.exi_101 q).local_image_bot]
    exact (A.exi_101 q).T.measure_bot_eq_zero n.pt.2
  have e : (fun β => (A.exi_101 q).T.relative_subobject_weight ((A.exi_101 q).disjoint_average_norm_dist_bounds ((Mri_100.algebraic_independent_of_adjoin_eq_top T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.exi_101 q).T.relative_subobject_weight ((A.exi_101 q).disjoint_average_norm_dist_bounds T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Mri_100.step_eq_top_of_nonpos T h₀, htop, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Mri_100.step_indicator T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Mri_100.step_eq_bot_of_one_lt T h₁, hbot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [PrimeLocalModels.local_subspace_mass, A.B.pointwise_eq]

end scaled_residue_weight_identity

theorem prime_local_weight_smul_eq_neg_mul : scaled_residue_weight_identity := by
  intro A q n T x h0
  have hb := (A.exi_101 q).bound_smul x 0 (Mri_100.algebraic_independent_of_adjoin_eq_top T) n
  rw [Mri_100.scalar_action_zero] at hb
  rw [MaskedCoefficientBounds.prime_local_weight_1, MaskedCoefficientBounds.projective_residue_value, scaled_residue_weight_identity.degree_smul_residual, hb, scaled_residue_weight_identity.local_subspace_mass_eq A q n T h0]
  ring

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
