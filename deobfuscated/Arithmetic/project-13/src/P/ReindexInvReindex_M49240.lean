import P.LogResidueNormNonneg_M89280
import P.FieldRangeLeOfRatiosGenerate_M19092
import P.TransferCompFiltration_M11860
import P.ReindexMul_M20422
import P.ResidueMeasureTheorem_M77512
import P.ExistsLipschitzRemainder_M12605
import P.PrimePowerLiftConditionReindex_M74183
import P.MatrixFamilyPairingComm_M10674
import P.ExistsSeqLiftWithAlgebraicExtension_M03765
import P.ExistsLevelCompatibleMap_M99027
import P.ExistsRingModelOfGaloisRatFunc_M34584

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

private theorem norm_action_invariant {K : Type} [Field K] (W : NormalizedMeasureAction K) (g : configuration_permutation_subgroup) (z : W.M.F) :
    isi_100 (W.aeval_preserves_congruence g z).exists_maximal_ideal_of_valuation = isi_100 z.exists_maximal_ideal_of_valuation := by
  have e : (W.aeval_preserves_congruence g z).exists_maximal_ideal_of_valuation = W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation := by rw [Mri_100.exists_maximal_ideal_of_valuation, W.projection_coloring_invariant]; rfl
  rw [e, MetricCone.isi_100, MetricCone.isi_100, ← (W.isometry_configuration_permutation g).dist_eq z.exists_maximal_ideal_of_valuation 0, W.eventually_bounded_scaled_displacement]

private theorem congruence_norm_le {K : Type} [Field K] (W : NormalizedMeasureAction K) (g : configuration_permutation_subgroup) (z : W.M.F) :
    dist z (W.aeval_preserves_congruence g z) ≤ 2 * isi_100 z.exists_maximal_ideal_of_valuation := by
  have e : dist z (W.aeval_preserves_congruence g z) = dist z.exists_maximal_ideal_of_valuation (W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation) := by
    rw [← Mri_100.dist_scalar_action_1 z (W.aeval_preserves_congruence g z) (-z.mul_volume_ball_le_lintegral_of_circle_average)]
    rfl
  have e0 : dist 0 (W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation) = isi_100 z.exists_maximal_ideal_of_valuation := by
    rw [← W.eventually_bounded_scaled_displacement g, (W.isometry_configuration_permutation g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.exists_maximal_ideal_of_valuation (W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation) ≤ dist z.exists_maximal_ideal_of_valuation 0 + dist 0 (W.aeval_preserves_congruence g z.exists_maximal_ideal_of_valuation) := dist_triangle _ _ _
    _ = 2 * isi_100 z.exists_maximal_ideal_of_valuation := by rw [e0, two_mul]; rfl

private theorem ideal_norm_eq_1 {A : MaskedCoefficientBounds} (P : A.IntegralFieldRealization) (y : A.M.F) :
    isi_100 (A.map_105 P y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := by
  change isi_100 ((A.map_105 P y).represents_ultralimit_scalar_action (-(A.map_105 P y).mul_volume_ball_le_lintegral_of_circle_average)) = isi_100 (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average))
  rw [MaskedCoefficientBounds.residue_map_preserves_invariants, ← MaskedCoefficientBounds.residue_map_commutes_with_scaling, MaskedCoefficientBounds.integrality_test_map_residue]

private def prime_power_coordinate_hom {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem coordinate_hom_int_cast {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    prime_power_coordinate_hom q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have wed_100 : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [wed_100]
  simp [prime_power_coordinate_hom, Finset.sum_apply]

private theorem surjective_of_det_one {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : matrix_row_condition ψ) : Function.Surjective (prime_power_coordinate_hom q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, wed_100⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [coordinate_hom_int_cast q hψ.1, wed_100]
  exact funext hk

theorem number_field_modular_bound : regularity_hypothesis_2 := by
  intro hM hT h_loc_11712 A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_arg_5194, h_arg_9680, h_arg_876, -⟩ :=
    w_arith.E.residue_measure_theorem
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP h_loc_24806
    exact ⟨S.field_range_le_of_ratios_generate w a P E, fun g hg => (h_loc_11712 S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · change (A.exists_residue_specialization P).aeval_preserves_congruence g (u ⊞₂ u') = u ⊞₂ u'
      rw [NormalizedMeasureAction.action_map_add]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have uniform_arithmetic_bounds := MetricCone.dist_translate_scaled_sum (A.map_105 P y) (A.map_105 P y') u u'
      have exi_200 := dist_triangle (A.map_105 P (y ⊞₂ y')) (A.map_105 P y ⊞₂ A.map_105 P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨Mri_100.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.TranslatedFrame.transfer_comp_filtration
        (⟨((A.exists_residue_specialization P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.exists_residue_specialization P).M.Sub Unit →o (A.exists_residue_specialization P).M.Sub Unit) ((A.exists_residue_specialization P).ratio_multiplier_eq g Unit)
        (((A.exists_residue_specialization P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (Mri_100.comp φ hφ) (hu g hg))
    · have e1 : A.map_105 P (Mri_100.comp φ hφ y) = Mri_100.comp φ hφ (A.map_105 P y) :=
        w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.TranslatedFrame.transfer_comp_filtration (A.dist_le_of_rare_residue_error P) (A.eventually_exists_bounded_ratio_multiplier_1 P) (A.reduction_top P) hφ
          hL.continuous y
      rw [e1]
      refine ((Mri_100.lipschitz_with_comp hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have h_loc_2252 := h_arg_5194 _ (permute_configuration g F) (cont_diff_at_complex_linear_apply φ F) _ p p' (h_arg_9680 _ F E p hE hloc g) hoff
    have hle_121 := h_arg_876 _ (cont_diff_at_complex_linear_apply φ F) (fun α => prime_power_lift_condition_reindex g (E α)) (p + p') F (prime_power_coordinate_hom _ ψ) h_loc_2252
      (surjective_of_det_one _ hψ) fun ω => by
        rw [coordinate_hom_int_cast _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => cont_diff_at_complex_linear_apply φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ hle_121
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change prime_power_coordinate_hom _ ψ (fun α => prime_power_lift_condition_reindex g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          prime_power_coordinate_hom _ ψ (fun α => prime_power_lift_condition_reindex g (E α) ω) β
        refine congrArg (fun v => prime_power_coordinate_hom _ ψ v β) (funext fun α => ?_)
        exact congrFun ((w_arith.E.RationalUltrascale.reindex_mul_1 g h (E α)).trans (congrArg (prime_power_lift_condition_reindex g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.map_105 P (g⁻¹ • y) = g⁻¹ • A.map_105 P y from MaskedCoefficientBounds.residue_map_permute P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.map_105 P (g • y) = g • A.map_105 P y := MaskedCoefficientBounds.residue_map_permute P g y
    have hd' : dist (g • A.map_105 P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => prime_power_lift_condition_reindex g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, prime_power_lift_condition_reindex (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [prime_power_lift_condition_reindex] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := congruence_norm_le (A.exists_residue_specialization P) g' (g • A.map_105 P y)
      rw [show (A.exists_residue_specialization P).aeval_preserves_congruence g' (g • A.map_105 P y) = g' • g • A.map_105 P y from rfl] at hz
      have hc : isi_100 (g • A.map_105 P y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation :=
        (norm_action_invariant (A.exists_residue_specialization P) g (A.map_105 P y)).trans (ideal_norm_eq_1 P y)
      have h1 := dist_triangle4 (g • u) (g • A.map_105 P y) (g' • g • A.map_105 P y) (g' • g • u)
      have h2 : dist (g' • g • A.map_105 P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100
open Ari_102.PrimeLocalAnalysis (exi_114 residue_families_compatible)

namespace prime_midpoint_lower_bound
variable {Γ : Type}
theorem independence_of_paired_differences {E₁ E₂ E₃ E₄ : characteristic_locus → Γ} (h : Indep (exi_114 E₄ E₃) (exi_114 E₂ E₁))
    (h_loc_4449 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : residue_families_compatible E₃ E₁) : residue_families_compatible (exi_114 (exi_114 E₄ E₃) (exi_114 E₂ E₁))
        (exi_114 (exi_114 E₄ E₁) (exi_114 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, thi_100 (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      thi_100 (fun ω => E₄ ω = a) * thi_100 (fun ω => E₁ ω = b) *
               (thi_100 (fun ω => E₂ ω = c) * thi_100 fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, h_loc_4449.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (PrimeLocalAnalysis.FiniteMeasureModels.frame_matrix_congr fun ω => by tauto)))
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
      eventually_transfer_to_alg_closed_fields g' (h'.mono (PrimeLocalAnalysis.FiniteMeasureModels.coordinate_pair_relation _ _)
          (PrimeLocalAnalysis.FiniteMeasureModels.coordinate_pair_relation _ _))
    have h_le_6434 : dist (g • x) ((g' * g) • x) ≤ δ :=
      exists_uniform_weight_relation _ g (h'.mono (PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)
          (PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one _ _))
    obtain ⟨γ, hγ⟩ := PrimeLocalAnalysis.conj' (h'.1.exi_114 h'.2.1)
        (((loc.prime_power_lift_condition_reindex (g' * g)).exi_114 loc).exi_114 ((loc.prime_power_lift_condition_reindex g).exi_114 (loc.prime_power_lift_condition_reindex g')))
      (independence_of_paired_differences h' (h₂₁.prime_power_lift_condition_reindex g') h₂₁ (PrimeLocalAnalysis.FiniteMeasureModels.residue_compatible_of_local loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (sta_101 _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (sta_101 _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := sta_101 _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : configuration_permutation_subgroup) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.action_map_add
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) =
        dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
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

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace ResidueSets_2

theorem polynomial_subspace_smul {A : MaskedCoefficientBounds} {n : ℕ} (S : SubobjectIntervalQuotient A n) {y : A.M.F} (hy : S.wit_100 y) (g : configuration_permutation_subgroup) :
    S.wit_100 (g • y) :=
  ⟨hy.1.aeval_preserves_congruence g, RealScaleEstimates.bounded_filtration_permute hy.2.1 g, (A.degree_invariant_of_weight_parity g hy.1).trans_le hy.2.2⟩

end ResidueSets_2

open ResidueSets_2 in
theorem finite_core_property : core_comparison_condition_5 := by
  classical
  intro hM hT h_loc_22387 A n S I y δ e m h_le_2504 h_loc_8905
  have hK := hM S
  have h_cont_63 : ∀ (P : A.IntegralFieldRealization) (k : configuration_permutation_subgroup), A.map_105 P (k • y) = k • A.map_105 P y := fun P k => A.residue_map_permute P k y
  refine ⟨?_, fun h_loc_2028 h => ?_⟩
  · obtain ⟨vector_submodule_of_matrix, hB1, h1⟩ := h_loc_8905
    obtain ⟨N₀, hN₀⟩ := w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.polynomial_point_condition.exists_ring_model_of_galois_rat_func S.W (fun P J => P ∉ vector_submodule_of_matrix →
        ∃ (Γ : Type) (V : characteristic_locus → Γ) (w : (A.exists_residue_specialization P).M.F), DependsOn V (J : Set prime_measure_index) ∧
        Indep V (PrimeLocalAnalysis.fin_110 I) ∧
        (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h V = V → h • w = w) ∧ (∀ g : configuration_permutation_subgroup, Indep (prime_power_lift_condition_reindex g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.map_105 P y) w ≤ e)
      (fun P J J' blo_104 hq hP => by
        obtain ⟨Γ, V, w, hE, h_mem_588⟩ := hq hP
        exact ⟨Γ, V, w, w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.polynomial_point_condition.depends_on_mono hE blo_104, h_mem_588⟩)
      (fun P hP => by
        by_cases h_loc_24806 : P ∈ vector_submodule_of_matrix
        · exact ⟨∅, fun h => absurd h_loc_24806 h⟩
        · obtain ⟨Γ, V, w, h_loc_10636, h_mem_588⟩ := h1 P hP h_loc_24806
          obtain ⟨J, blo_104⟩ := h_loc_10636.1
          exact ⟨J, fun _ => ⟨Γ, V, w, blo_104, h_loc_10636, h_mem_588⟩⟩)
    obtain ⟨g, K', hK', h_loc_4299⟩ := PrimeLocalAnalysis.exists_disjoint_translate ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have exists_normalized_moment_derivative : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have has_deriv_at_linear_mul_difference : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have residue_pair_value_1 : w_arith.E.IntegralZeroSetBounds.permutation_support_condition I g := ⟨(I ∪ N₀) \ I ∪ K', exists_normalized_moment_derivative, (PrimeLocalAnalysis.residue_index_sets_compatible.renaming h_loc_4299).1⟩
    refine ⟨g, residue_pair_value_1, ?_⟩
    obtain ⟨-, -, h_loc_8922⟩ := hT S y (g • y) h_le_2504 (polynomial_subspace_smul S h_le_2504 g)
    have h_loc_13518 : S.hol_101 m fun P => ∃ (Γ : Type) (V : characteristic_locus → Γ) (w : (A.exists_residue_specialization P).M.F),
        DependsOn V (N₀ : Set prime_measure_index) ∧ Indep V (PrimeLocalAnalysis.fin_110 I) ∧
        (∀ h : configuration_permutation_subgroup, prime_power_lift_condition_reindex h V = V → h • w = w) ∧
        (∀ g : configuration_permutation_subgroup, Indep (prime_power_lift_condition_reindex g V) V → dist w (g • w) ≤ δ) ∧ dist (A.map_105 P y) w ≤ e :=
      ⟨vector_submodule_of_matrix, hB1, fun P hP h_loc_24806 => hN₀ P hP h_loc_24806⟩
    refine hK.mono (hK.and h_loc_13518 h_loc_8922) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, h_loc_13491, h_loc_10636, hfix, homogeneous_component_mem_move, hdist⟩, -, h2b, -⟩ := hQ
    rw [h_cont_63 Q g] at h2b
    have h_loc_24898 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset prime_measure_index) : Set prime_measure_index) :=
      w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.polynomial_point_condition.depends_on_mono h_loc_13491 (Finset.subset_union_right.trans hsub)
    have h_loc_9987 := w_arith.E.IntegralZeroSetBounds.InseparableResidueComparison.Indep.finset_bound_holds V I ((I ∪ N₀) \ I) K' g exists_normalized_moment_derivative has_deriv_at_linear_mul_difference h_loc_24898 h_loc_4299 h_loc_10636
    refine ⟨Γ × Γ, PrimeLocalAnalysis.exi_114 (prime_power_lift_condition_reindex g V) V, w ⊞₂ g • w, h_loc_9987.2, fun h hh => ?_,
      fun g' => (h_loc_22387 (A.exists_residue_specialization Q) V w δ h_loc_10636.1 hfix homogeneous_component_mem_move).2 g g' h_loc_9987.1, ?_⟩
    · have hA : prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g V) = prime_power_lift_condition_reindex g V := congrArg (fun F : characteristic_locus → Γ × Γ => fun ω => (F ω).1) hh
      have hB : prime_power_lift_condition_reindex h V = V := congrArg (fun F : characteristic_locus → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_loc_18451 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex h (prime_power_lift_condition_reindex g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := NormalizedMeasureAction.action_map_add (A.exists_residue_specialization Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_loc_18451]
    · have height_bound_scaled_monomial := MetricCone.dist_translate_scaled_sum (A.map_105 Q y) (g • A.map_105 Q y) w (g • w)
      have evr_100 := _root_.dist_smul g (A.map_105 Q y) w
      have exi_200 := dist_triangle (A.map_105 Q (y ⊞₂ g • y)) (A.map_105 Q y ⊞₂ g • A.map_105 Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, h_loc_8922⟩ := hT S y (h • y) h_le_2504 (polynomial_subspace_smul S h_le_2504 h)
    obtain ⟨P, h_loc_19122, ⟨Γ, V, x, h_loc_10636, hfix, homogeneous_component_mem_move, hdist⟩, -, -, h_loc_14963, -⟩ :=
      hK.exists_of_small_exception (hK.and h_loc_8905 h_loc_8922) h_loc_2028
    rw [h_cont_63 P h] at h_loc_14963
    have hx := (h_loc_22387 (A.exists_residue_specialization P) V x δ h_loc_10636.1 hfix homogeneous_component_mem_move).1 h
    have a1 := dist_triangle4 (A.map_105 P y) x (h • x) (h • A.map_105 P y)
    have evr_100 := _root_.dist_smul h x (A.map_105 P y)
    have blm_100 := dist_comm x (A.map_105 P y)
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace place_above_prime_condition

private theorem maximal_ideal_add {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) :
    u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

private theorem cone_norm_le_twice_projection_norm {A : MaskedCoefficientBounds} (g : configuration_permutation_subgroup) (y : A.M.F) :
    MetricCone.isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ≤ 2 * MetricCone.isi_100 y.exists_maximal_ideal_of_valuation := by
  have hg : dist (g • y).exists_maximal_ideal_of_valuation 0 = dist y.exists_maximal_ideal_of_valuation 0 := by
    change dist (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation 0 = _
    rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, A.toNormalizedMeasureAction.projection_coloring_invariant]
    change dist (A.toNormalizedMeasureAction.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average))) 0 = _
    calc _ = dist (A.toNormalizedMeasureAction.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average))) (A.toNormalizedMeasureAction.aeval_preserves_congruence g 0) := by
          rw [A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement]
      _ = _ := (A.toNormalizedMeasureAction.isometry_configuration_permutation g).dist_eq _ _
  have hb := MetricCone.dist_translate_scaled_sum y.exists_maximal_ideal_of_valuation (g • y).exists_maximal_ideal_of_valuation 0 0
  rw [MetricCone.box_zero_eq_top] at hb
  unfold MetricCone.isi_100
  rw [← maximal_ideal_add]
  linarith

private theorem sqrt_two_scale_succ (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end place_above_prime_condition

open place_above_prime_condition in
theorem real_parameter_estimate_2 : core_extension_condition_3 := by
  intro hT h_loc_22387 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.exists_bihomogeneous_coordinates.nonneg
  have weighted_residue_tensor_bound : 0 ≤ S.scaled_observable_preserves_invariant_tensors := by unfold SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors; positivity
  have separable_extension_valuation_aux : 0 ≤ S.trdeg_of_independent_coordinate_polynomials := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨exists_map_of_commuting_action, ly, derivation_y_eq⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.wit_100 y := ⟨exists_map_of_commuting_action, ly.mono hρ, by linarith⟩
    have homogeneous_component_mem_move := (h_loc_22387 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.trdeg_of_independent_coordinate_polynomials := by linarith
    have hle := hΦ.le y _ low hε fun l => homogeneous_component_mem_move (h l)
    have shifted_commutator_sandwich_eq_zero : a₁ * (2 * δ + 2 * e + S.trdeg_of_independent_coordinate_polynomials) ≤ a₁ * (2 * δ + 2 * (e + S.trdeg_of_independent_coordinate_polynomials)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨exists_map_of_commuting_action, ly, derivation_y_eq⟩ := hy
    have padic_field_derivation : 0 ≤ A.D y := A.degree_nonneg_of_rank_zero exists_map_of_commuting_action
    have h_le_7878 : ρ ≤ S.ThetaAdditionLaw := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_le_2977 : 2 ^ j * (2 * ρ) ≤ S.ThetaAdditionLaw := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have analytic_norm_bound_eq : 2 ^ j * ((2 * D + S.scaled_observable_preserves_invariant_tensors) + S.scaled_observable_preserves_invariant_tensors) ≤ S.auxiliary_matrix_minor := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.scaled_observable_preserves_invariant_tensors) + S.scaled_observable_preserves_invariant_tensors) = 2 ^ (j + 1) * (D + S.scaled_observable_preserves_invariant_tensors) := by ring
      rw [e2]; exact hD
    have h_loc_21879 : D + S.scaled_observable_preserves_invariant_tensors ≤ S.auxiliary_matrix_minor := by nlinarith
    have low : S.wit_100 y := ⟨exists_map_of_commuting_action, ly.mono h_le_7878, by linarith⟩
    obtain ⟨⟨g, hoff, h_loc_15015⟩, -⟩ := h_loc_22387 S I y δ e m low hsym
    have fg : A.type_a_weight_parity_condition (g • y) := exists_map_of_commuting_action.aeval_preserves_congruence g
    have eta_100 : weighted_atlas_transform.is_bounded_integral_filtration (g • y) ρ := number_field_zeta_condition.RealScaleEstimates.bounded_filtration_permute ly g
    have Dg : A.D (g • y) = A.D y := A.degree_invariant_of_weight_parity g exists_map_of_commuting_action
    have h_loc_3840 : S.wit_100 (g • y) := ⟨fg, eta_100.mono h_le_7878, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low h_loc_3840
    have hb := hΦ.box y (g • y) low h_loc_3840
    have hi := hΦ.inv g y hoff low
    have mem_span_bounded_kernel_vectors : weighted_atlas_transform.is_bounded_integral_filtration (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box eta_100
    have ReductionBounds : A.D (y ⊞₂ g • y) ≤ 2 * D + S.scaled_observable_preserves_invariant_tensors := by linarith
    have lie_bracket_eq_zero_of_ne : 0 ≤ 2 * e + S.trdeg_of_independent_coordinate_polynomials := by linarith
    have prime_measure_eq_3 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.prime_density_constant + ((j : ℝ) + 1) * S.prime_density_constant < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.scaled_observable_preserves_invariant_tensors) (√2 * δ) (2 * e + S.trdeg_of_independent_coordinate_polynomials) (m + S.prime_density_constant)
      ⟨exists_map_of_commuting_action.box fg, mem_span_bounded_kernel_vectors, ReductionBounds⟩ h_le_2977 analytic_norm_bound_eq h_loc_15015 prime_measure_eq_3 lie_bracket_eq_zero_of_ne hm'
    rw [sqrt_two_scale_succ] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := MetricCone.isi_100 y.exists_maximal_ideal_of_valuation
    have hY : 0 ≤ Y := MetricCone.matrix_norm_nonneg _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have shifted_commutator_sandwich_eq_zero : (a₀ + j * a') * MetricCone.isi_100 (y ⊞₂ g • y).exists_maximal_ideal_of_valuation ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (cone_norm_le_twice_projection_norm g y) hc
    have mul_106 : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets

end

end
