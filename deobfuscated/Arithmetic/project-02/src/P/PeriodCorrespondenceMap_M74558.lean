import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

namespace w_arith.IntermediateFieldIndependence_2

open Module
open scoped NNReal

namespace ValuedSubmodule_2

theorem basis_density_of_rank_zero {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν : V → ℝ≥0) {r : ℕ}
    (e : Fin r → V) (hr : r = 0) : compact_chart_density_gluing Ω ν e = 1 := by
  subst hr
  simp [compact_chart_density_gluing]

theorem drop_bot_eq_zero {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) :
    drop ν ν' (⊥ : Submodule Ω V) = 0 := by
  unfold drop
  rw [basis_density_of_rank_zero ν _ (finrank_bot Ω V), basis_density_of_rank_zero ν' _ (finrank_bot Ω V), sub_self]

theorem period_correspondence_map (hN : valuation_extension_criterion) {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [AddCommGroup V'] [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
    (f : V →ₗ[Ω] V') (W : Submodule Ω V) (φ : ℝ≥0) (hW : PeriodPairCorrespondence b ν W) (hW' : PeriodPairCorrespondence b ν' (W.map f))
    (hφ : 0 < φ) (hle : ∀ v ∈ W, ν' (f v) ≤ φ * ν v) :
    eta_100 (compact_chart_density_gluing Ω (exists_factor_cyclic_quotient ν f W) (exists_valuation_adapted_coordinates (W.map f))) + finrank Ω (W.map f) * eta_100 φ ≤
      eta_100 (compact_chart_density_gluing Ω ν' (exists_valuation_adapted_coordinates (W.map f))) := by
  obtain ⟨hq, hex⟩ := (hN Ω V V' b).period_pair_map ν f W hW
  have key : ∀ y ∈ W.map f, φ⁻¹ * ν' y ≤ exists_factor_cyclic_quotient ν f W y := by
    intro y hy
    obtain ⟨v, wed_100, rfl, h_le_85⟩ := hex y hy
    rw [← h_le_85, inv_mul_le_iff₀ hφ]
    exact hle v wed_100
  have h := (hN Ω V' V' b).period_pair_comparison (exists_factor_cyclic_quotient ν f W) ν' (W.map f) ⊥ φ⁻¹ hq hW' bot_le (inv_pos.mpr hφ) key
  rw [drop_bot_eq_zero, finrank_bot, val_102] at h
  simp only [drop] at h
  push_cast at h
  linarith

end ValuedSubmodule_2

open ValuedSubmodule_2 in
theorem valued_submodule_comparison : valuation_spanning_condition := by
  intro hN hM _ hB hQ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' f W φ hν hν' hφ h_surj_15 hle
  have hML := hM L Ω t hb
  obtain ⟨hμ, h_loc_13972⟩ := hQ L Ω t hb V V' V'' ν f W hν
  have hfin : FiniteDimensional Ω (W.map f) := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, commuting_matrix_polynomial_relation⟩ := adapted_coordinates_span (W.map f)
  have h_loc_15469 : is_bounded_subspace (fun b => exists_factor_cyclic_quotient (ν b) f W) (Submodule.span Ω (Set.range (exists_valuation_adapted_coordinates (W.map f)))) := by
    rw [commuting_matrix_polynomial_relation]; exact hμ
  have h_loc_800 : is_bounded_subspace ν' (Submodule.span Ω (Set.range (exists_valuation_adapted_coordinates (W.map f)))) := by
    rw [commuting_matrix_polynomial_relation]; exact hν'
  have h1 := (hB L Ω t hb V' V' V'' (fun b => exists_factor_cyclic_quotient (ν b) f W) _ _ h_loc_15469 hi).1
  have h2 := (hB L Ω t hb V' V' V'' ν' _ _ h_loc_800 hi).1
  have h_le_6114 : Isn_100 fun b : AbsoluteValueExtensionPoint L t => (finrank Ω (W.map f) : ℝ) * eta_100 (φ b) :=
    Isn_100.map₂ hML.both (fun x _ => (finrank Ω (W.map f) : ℝ) * x) (by simp) h_surj_15 h_surj_15
  have hsum : Isn_100 fun b : AbsoluteValueExtensionPoint L t =>
      eta_100 (compact_chart_density_gluing Ω (exists_factor_cyclic_quotient (ν b) f W) (exists_valuation_adapted_coordinates (W.map f))) + (finrank Ω (W.map f) : ℝ) * eta_100 (φ b) :=
    Isn_100.map₂ hML.both (fun x y => x + y) (by simp) h1 h_le_6114
  have hmono := hML.valuation_extension_condition_77.mono hML.both hsum h2 fun b =>
    period_correspondence_map hN b.1 (ν b) (ν' b) f W (φ b) (hν.1 b) (hν'.1 b) (hφ b) (hle b)
  have log_height_add_le_of_finrank_le := hML.valuation_extension_condition_77.add _ _ h1 h_le_6114
  have eval2_smul_of_is_homogeneous := hML.valuation_extension_condition_77.smul (finrank Ω (W.map f) : ℝ) _ h_surj_15
  rw [← h_loc_13972]
  unfold weighted_subspace_height
  have e1 : (mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t =>
      eta_100 (compact_chart_density_gluing Ω (exists_factor_cyclic_quotient (ν b) f W) (exists_valuation_adapted_coordinates (W.map f))) + (finrank Ω (W.map f) : ℝ) * eta_100 (φ b)) =
      mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (exists_factor_cyclic_quotient (ν b) f W) (exists_valuation_adapted_coordinates (W.map f)))) +
        (finrank Ω (W.map f) : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => eta_100 (φ b)) := by
    rw [← eval2_smul_of_is_homogeneous]
    exact log_height_add_le_of_finrank_le
  linarith

end w_arith.IntermediateFieldIndependence_2
