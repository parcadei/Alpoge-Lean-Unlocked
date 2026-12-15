import P.SmallRangeSequence_M91970
import P.GradedFractionGenerators_M34360
import P.ExistsFractionOfAdjoinEq_M13405

open MvPolynomial w_arith w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1
namespace AnalyticEvaluation

theorem complex_of_rooted_direction_system {p : ℕ} (S : Polynomial (MvPolynomial (Fin p) ℂ)) : complexify_polynomial S = S := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _)

theorem exists_uniform_section_bound {p m : ℕ} (Z : SeparatingFormFamily p) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ)) :
    ∃ (B : ℝ) (c : ℕ), ∀ q ∈ Z.homogeneous_system_of_integral_extension, ∀ i, ‖(S i).eval₂ (eval q.1) q.2‖ ≤ B * (1 + exists_bounded_radical_certificate q.1) ^ c := by
  have r : ∀ q : Z.homogeneous_system_of_integral_extension, 1 ≤ (fun q : Z.homogeneous_system_of_integral_extension => 1 + exists_bounded_radical_certificate q.1.1) q := fun q => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have g : ∀ i, AnalyticFieldExtension.GradedFractionGenerators (fun q : Z.homogeneous_system_of_integral_extension => 1 + exists_bounded_radical_certificate q.1.1) fun q => ‖(S i).eval₂ (eval q.1.1) q.1.2‖ := fun i =>
    AnalyticFieldExtension.graded_generators_of_vanishing (ξ := fun q : Z.homogeneous_system_of_integral_extension => q.1.1) (t := fun q : Z.homogeneous_system_of_integral_extension => q.1.2) r (fun q => norm_sq_coordinate_le q.1.1) Z.monic (fun q => q.2.1) (S i)
  obtain ⟨B, c, -, transfer_invariant_valuation_predicate⟩ := AnalyticFieldExtension.GradedFractionGenerators.pol_100 (f := fun i (q : Z.homogeneous_system_of_integral_extension) => ‖(S i).eval₂ (eval q.1.1) q.1.2‖) r Finset.univ g
  refine ⟨B, c, fun q hq i => le_trans ?_ (transfer_invariant_valuation_predicate ⟨q, hq⟩)⟩
  exact Finset.single_le_sum (f := fun i => ‖(S i).eval₂ (eval q.1) q.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem valuation_estimate_of_local_coordinates (z : SmoothHypersurfaceEstimates) : subalgebra_derivation_family_condition fun E _ _ p _ A τ _ _ y => ∀ g₀ : E, ∃ (t : E) (Z : SeparatingFormFamily p) (R : Subalgebra ℂ E) (_ : A ≤ R) (ev : Space_1 p × ℂ → R →ₐ[ℂ] ℂ),
    eval_section_at_point (fun i => (τ i : E)) t Z.eqn = 0 ∧ g₀ ∈ R ∧ (∀ i, ∃ S, eval_section_at_point (k := ℂ) (fun i => (τ i : E)) t S = aeval (fun i => (τ i : E)) Z.scaled_ball_mean_le_integral * y i) ∧
      (∀ S, ∃ hS : eval_section_at_point (fun i => (τ i : E)) t S ∈ R, ∀ q ∈ Z.homogeneous_system_of_integral_extension, ev q ⟨_, hS⟩ = eval_nested_mv_polynomial S q) ∧
      ∀ U σ, Z.evaluation_chart_condition U σ → ∀ a, AnalyticOnNhd ℂ (fun w => ev (w, σ w) a) U := by
  intro E _ _ p m A τ δ₀ δ y evr_100 blm_100 def_100 g₀
  have := blm_100.exists_valuation_extension_adjoin
  obtain ⟨x, x0, x1, deformed_anticommutator⟩ := AnalyticFieldExtension.lifted_constraint_subspace (π := aeval fun i => (y i : E)) (exists_fraction_of_adjoin_eq blm_100.gen)
  have du : ∀ i j, δ i (τ j) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [def_100, evr_100.dual]
    split_ifs <;> simp)
  obtain ⟨t, Δ, Z, R, h, ev, ⟨hd, ⟨Q, hQ, -, exists_monic_division_degree_bound⟩, -⟩, hu, exi_115, sh⟩ := z.matrix_submodule_structure ℂ E (Option (Fin m)) p A τ δ (fun i => (τ i : E))
    (fun o => o.elim g₀ fun i => (y i : E)) ⟨⟨m, x, x0, x1, deformed_anticommutator⟩⟩ (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, blm_100.gen.symm⟩) evr_100.basis du (fun i => ⟨δ₀ i, def_100 i⟩) evr_100.basis
  have hd' : Δ = Z.scaled_ball_mean_le_integral := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (complex_of_rooted_direction_system Q)).symm
  subst hd' hQ'
  simp only [complex_of_rooted_direction_system] at exi_115
  exact ⟨t, Z, R, h, ev, (exists_monic_division_degree_bound Z.eqn).2 dvd_rfl, (hu none).1, fun i => (hu (some i)).2, exi_115, fun U σ s => (sh U σ s).1⟩
end AnalyticEvaluation
open AnalyticEvaluation

theorem smooth_hypersurface_implies_continuity_criterion : SmoothHypersurfaceEstimates → continuous_model_condition := by
  intro z E _ _ p m A τ δ₀ δ y evr_100 blm_100 def_100 g₀ symmetric_shear_conjugation
  have := blm_100.exists_valuation_extension_adjoin
  obtain ⟨t, Z, R, h, ev, d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc⟩ := valuation_estimate_of_local_coordinates z E p m A τ δ₀ δ y evr_100 blm_100 def_100 (g₀ : E)⁻¹
  choose S hS using d3
  have h_ne_zero_33 : aeval (fun i => (τ i : E)) Z.scaled_ball_mean_le_integral ≠ 0 := (map_ne_zero_iff _ evr_100.basis.1).2 Z.period_discriminant_ne_zero
  obtain ⟨e, he, shifted_commutator_sandwich_eq_zero, ⟨g₁, g1, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_quartic_duplication_matrix (τ := τ) (y := y) (t := t) (Δ := Z.scaled_ball_mean_le_integral) (P := Z.eqn) (W := Z.homogeneous_system_of_integral_extension) blm_100.gen (fun _ => Iff.rfl) h_ne_zero_33 d1 h ev analytic_complexity_bound S hS symmetric_shear_conjugation d2
  obtain ⟨B, c, transfer_invariant_valuation_predicate⟩ := exists_uniform_section_bound Z S
  refine ⟨Z, e, g₁, B, c, g1, fun q hq => ⟨(shifted_commutator_sandwich_eq_zero q hq).1, fun i => ?_⟩, fun U σ s => ⟨s.1, fun a => ?_, fun w hw => (shifted_commutator_sandwich_eq_zero (w, σ w) (s.2.2 w hw)).2.1⟩, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩
  · rw [← norm_mul, (shifted_commutator_sandwich_eq_zero q hq).2.2 i]
    exact transfer_invariant_valuation_predicate q hq i
  · simp only [he]
    exact valuation_bound_of_zero_free_polydisc U σ s (Subalgebra.inclusion h a)

end ProjectiveVarieties_1
