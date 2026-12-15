import P.DisjointIndexBlocks_M18618
import P.ExistsLipschitzRemainder_M12605
import P.PrimePowerLiftConditionReindex_M74183
import P.MatrixFamilyPairingComm_M10674
import P.ExistsSeqLiftWithAlgebraicExtension_M03765

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open Ari_102.PrimeLocalAnalysis (exi_114 residue_families_compatible)

namespace prime_midpoint_lower_bound
variable {Γ : Type}
theorem independence_of_paired_differences {E₁ E₂ E₃ E₄ : characteristic_locus → Γ} (h : Indep (exi_114 E₄ E₃) (exi_114 E₂ E₁)) (h_loc_4449 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : residue_families_compatible E₃ E₁) : residue_families_compatible (exi_114 (exi_114 E₄ E₃) (exi_114 E₂ E₁)) (exi_114 (exi_114 E₄ E₁) (exi_114 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, thi_100 (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      thi_100 (fun ω => E₄ ω = a) * thi_100 (fun ω => E₁ ω = b) * (thi_100 (fun ω => E₂ ω = c) * thi_100 fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, h_loc_4449.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_ ((all a d c b).symm.trans (PrimeLocalAnalysis.FiniteMeasureModels.frame_matrix_congr fun ω => by tauto)))
  ring

theorem reindex_inv_reindex_1 (g : configuration_permutation_subgroup) (E : characteristic_locus → Γ) : prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end prime_midpoint_lower_bound
open prime_midpoint_lower_bound

theorem finite_nonnegative_bound_1 : core_condition_3 := by
  intro K _ W Γ E x δ loc fix eventually_transfer_to_alg_closed_fields
  have sta_101 : ∀ a b : configuration_permutation_subgroup, prime_power_lift_condition_reindex a E = prime_power_lift_condition_reindex b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (prime_power_lift_condition_reindex b⁻¹) e).trans (reindex_inv_reindex_1 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have exists_uniform_weight_relation : ∀ a b : configuration_permutation_subgroup, Indep (prime_power_lift_condition_reindex a E) (prime_power_lift_condition_reindex b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.prime_power_lift_condition_reindex b⁻¹
    rw [reindex_inv_reindex_1] at h'
    have := eventually_transfer_to_alg_closed_fields (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := PrimeLocalAnalysis.FiniteMeasureModels.exists_common_finite_support_1 loc (loc.prime_power_lift_condition_reindex h)
    obtain ⟨g, I', disjoint_span_image_1, exists_coordinate_basis_extension⟩ := PrimeLocalAnalysis.exists_disjoint_translate I ∅
    rw [Finset.union_empty] at disjoint_span_image_1
    have hg := exists_coordinate_basis_extension.depends_on_residue_reindex (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := eventually_transfer_to_alg_closed_fields g (PrimeLocalAnalysis.indep_of_disjoint_supports hg hE disjoint_span_image_1)
    have d₂ := exists_uniform_weight_relation g h (PrimeLocalAnalysis.indep_of_disjoint_supports hg hh disjoint_span_image_1)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (exi_114 (prime_power_lift_condition_reindex (g' * g) E) (prime_power_lift_condition_reindex g' E)) (exi_114 (prime_power_lift_condition_reindex g E) E) := h
    have h_le_251 : dist x (g' • x) ≤ δ :=
      eventually_transfer_to_alg_closed_fields g' (h'.mono (PrimeLocalAnalysis.FiniteMeasureModels.coordinate_pair_relation _ _) (PrimeLocalAnalysis.FiniteMeasureModels.coordinate_pair_relation _ _))
    have h_le_6434 : dist (g • x) ((g' * g) • x) ≤ δ :=
      exists_uniform_weight_relation _ g (h'.mono (PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one _ _) (PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one _ _))
    obtain ⟨γ, hγ⟩ := PrimeLocalAnalysis.conj' (h'.1.exi_114 h'.2.1) (((loc.prime_power_lift_condition_reindex (g' * g)).exi_114 loc).exi_114 ((loc.prime_power_lift_condition_reindex g).exi_114 (loc.prime_power_lift_condition_reindex g')))
      (independence_of_paired_differences h' (h₂₁.prime_power_lift_condition_reindex g') h₂₁ (PrimeLocalAnalysis.FiniteMeasureModels.residue_compatible_of_local loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (sta_101 _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans (sta_101 _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := sta_101 _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : configuration_permutation_subgroup) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.action_map_add
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (dist_translate_scaled_sum _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((dist_translate_scaled_sum _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans h_le_251
    have q := exists_hermitian_quadratic_potential (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
