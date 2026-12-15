import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837
import P.TransferCompFiltration_M11860
import P.ReindexMul_M20422
import P.ResidueMeasureTheorem_M77512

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
