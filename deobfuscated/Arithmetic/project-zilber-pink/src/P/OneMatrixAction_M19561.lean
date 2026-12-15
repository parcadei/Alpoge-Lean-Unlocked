import Mathlib
import P.AnalyticLocalSection_M21610
import P.ExistsCommonPolynomialDenominator_M63649
import P.PolynomialContinuityConditionHolds_M11101
import P.ArithmeticActionMulAndMem_M85095
import P.OneMatrixAction_M96409
import P.WittConditionEliminant_M11106

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.is_regular_within_at
open Matrix Complex SiegelGeometry
variable {g : ℕ}

theorem matrix_mul_action_eq_comp_apply (a b : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 (a * b).1 τ = arithmeticAction_1 a.1 (arithmeticAction_1 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  rw [h1, h1, h1, Submonoid.coe_mul, show exists_derivation_over_algebraic_extension (a.1 * b.1) = exists_derivation_over_algebraic_extension a.1 * exists_derivation_over_algebraic_extension b.1 from
    Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1
theorem matrix_action_mem_of_maps_le (a : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 a.1 τ ∈ exi_130 g := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1
theorem one_matrix_action {τ : WittCoordinateLift g} : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := nondegenerate_matrix_conditions_hold g
  rw [h1, OneMemClass.coe_one, show exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 by simp [exists_derivation_over_algebraic_extension]]
  exact (h3 τ).1
theorem inverse_arithmetic_action (a : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 a⁻¹.1 (arithmeticAction_1 a.1 τ) = τ := by
  rw [← matrix_mul_action_eq_comp_apply _ _ hτ, inv_mul_cancel, one_matrix_action]
theorem arithmetic_action_inv_cancel (a : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 a.1 (arithmeticAction_1 a⁻¹.1 τ) = τ := by
  rw [← matrix_mul_action_eq_comp_apply _ _ hτ, mul_inv_cancel, one_matrix_action]
theorem arithmetic_action_continuous_on (a : GermExpressionBound g) : ContinuousOn (arithmeticAction_1 a.1) (exi_130 g) := by
  obtain ⟨h1, h2, -, h4⟩ := nondegenerate_matrix_conditions_hold g
  rw [show arithmeticAction_1 a.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

def local_function_measure_condition (W : Set (WittCoordinateLift g)) (u : WittCoordinateLift g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ W}
def completion_limit_of_lie_relations (W : Set (WittCoordinateLift g)) : Subgroup (GermExpressionBound g) where
  carrier := {γ | ∀ τ ∈ exi_130 g, arithmeticAction_1 γ.1 τ ∈ W ↔ τ ∈ W}
  mul_mem' := fun {a b} ha hb τ hτ => by rw [matrix_mul_action_eq_comp_apply _ _ hτ, ha _ (matrix_action_mem_of_maps_le b hτ), hb τ hτ]
  one_mem' := fun τ _ => by rw [one_matrix_action]
  inv_mem' := fun {a} ha τ hτ => by rw [← ha _ (matrix_action_mem_of_maps_le a⁻¹ hτ), arithmetic_action_inv_cancel _ hτ]
structure FiniteIndexStabilizerSubgroup (M : ℕ) (W : Set (WittCoordinateLift g)) (Δ : Subgroup (GermExpressionBound g)) : Prop where
  le : Δ ≤ trace_span_of_paired_scalars g M
  valuation_specialization_of_integral_generator : Δ ≤ completion_limit_of_lie_relations W
  fin : (Δ.subgroupOf (completion_limit_of_lie_relations W)).FiniteIndex
structure LocalInvariantPeriodFunction (W : Set (WittCoordinateLift g)) (Δ : Subgroup (GermExpressionBound g)) (M b : ℕ) (u : WittCoordinateLift g → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : local_function_measure_condition W u
  inv : ∀ τ ∈ W, ∀ τ' ∈ W, ∀ s : ℂ, (∃ δ ∈ Δ, τ' = arithmeticAction_1 δ.1 τ) ∧ number_field_evaluation_estimate M τ' = s • number_field_evaluation_estimate M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ W, ‖u τ‖ ≤ C * ‖number_field_evaluation_estimate M τ‖ ^ b

variable {W : Set (WittCoordinateLift g)} {Δ : Subgroup (GermExpressionBound g)} {M : ℕ} {u : WittCoordinateLift g → ℂ}
theorem local_invariant_of_invariant_period_function {b : ℕ} (hW : W ⊆ exi_130 g) (h : InvariantPeriodFunction M b u) : LocalInvariantPeriodFunction W Δ M b u :=
  ⟨h.integral_of_derivation_valuation_bounds.mono fun _ hx => hW hx, fun τ hτ τ' hτ' s e => h.inv τ (hW hτ) τ' (hW hτ') s e.2,
    h.bdd.imp fun _ hC τ hτ => hC τ (hW hτ)⟩
theorem trace_span_inf_condition {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hL : Sig_100 g M 𝒯) (W : Set (WittCoordinateLift g)) : FiniteIndexStabilizerSubgroup M W (trace_span_of_paired_scalars g M ⊓ completion_limit_of_lie_relations W) := by
  have := (binary_map_spec g M 𝒯 hL).2.2.1
  exact ⟨inf_le_left, inf_le_right, by rw [Subgroup.inf_subgroupOf_right]; infer_instance⟩
theorem differentiable_on_chart_comp {τ₀ : WittCoordinateLift g} {m : ℕ} {D : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → WittCoordinateLift g} (hΦ : AnalyticLocalSection W τ₀ m D Φ)
    (hu : local_function_measure_condition W u) : DifferentiableOn ℂ (fun w => u (Φ w)) D :=
  DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) hu hΦ.integral_of_derivation_valuation_bounds fun w hw => hΦ.prime_degree_bounds_map_cast_int_matrix.le ⟨w, hw, rfl⟩
theorem differentiable_at_action_line (γ : GermExpressionBound g) (σ S : WittCoordinateLift g) (hu : local_function_measure_condition W u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ exi_130 g)
    (hz' : ∀ᶠ w in nhds z, arithmeticAction_1 γ.1 (σ + w • S) ∈ W) : DifferentiableAt ℂ (fun w : ℂ => u (arithmeticAction_1 γ.1 (σ + w • S))) z := by
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => arithmeticAction_1 γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      MatrixDerivative.differentiable_at_action_affine_line nondegenerate_matrix_conditions_hold γ σ S (u := fun τ => τ i j)
        (show Differentiable ℂ fun τ : Fin g → Fin g → ℂ => τ i j by fun_prop).differentiableOn hz
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => arithmeticAction_1 γ.1 (σ + w • S) i j)
      {w | arithmeticAction_1 γ.1 (σ + w • S) ∈ W} {τ | Matrix.of τ ∈ W} := fun w hw => hw
  exact ((hu _ (hmaps hz'.self_of_nhds)).comp z hh.differentiableWithinAt hmaps).differentiableAt hz'

theorem adjoin_generator_comparison {𝔩 : Lie g} {τ₀ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ₀) (hΔ : FiniteIndexStabilizerSubgroup M (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) Δ) {C : Set (WittCoordinateLift g)} (hC : C ⊆ exi_130 g)
    (hc : IsCompact C) : ∃ K ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, IsCompact K ∧ ∀ (γ : GermExpressionBound g), ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, arithmeticAction_1 γ.1 τ ∈ C → τ ∈ mem_of_iterate_smul_relation Δ K := by
  have h1 := (polynomial_elimination_of_matrix_data g 𝔩 τ₀ hN).1 C hC hc
  choose y hy using fun Z : perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) C => Z.2.1
  have := h1.to_subtype
  have := hΔ.fin
  have h2 : IsCompact (⋃ p : perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) C × (completion_limit_of_lie_relations (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) ⧸ Δ.subgroupOf (completion_limit_of_lie_relations (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀))),
      arithmeticAction_1 (y p.1 * p.2.out.1)⁻¹.1 '' C) :=
    isCompact_iUnion fun p => hc.image_of_continuousOn ((arithmetic_action_continuous_on _).mono hC)
  refine ⟨_, Set.inter_subset_left, h2.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    Set.inter_subset_right, fun γ τ hτ hγ => ?_⟩
  · have h3 := h2.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    obtain ⟨p, x', h4, rfl⟩ := Set.mem_iUnion.1 h3
    exact ⟨(polynomial_continuity_condition_holds_3 g _ _ hN).2.2.1 _ (matrix_action_mem_of_maps_le _ (hC h4)) (closure_mono Set.inter_subset_left hx), h3⟩
  · let Z : perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) C := ⟨arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, ⟨γ, rfl⟩, _, ⟨τ, hτ, rfl⟩, hγ⟩
    have e : arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = arithmeticAction_1 (y Z).1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := hy Z
    have k : (y Z)⁻¹ * γ ∈ completion_limit_of_lie_relations (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) := fun σ hσ => by
      rw [matrix_mul_action_eq_comp_apply _ _ hσ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨w, hw, e1⟩ := e.ge ⟨_, h, rfl⟩
        have e2 := congrArg (arithmeticAction_1 γ⁻¹.1) e1
        rw [arithmetic_action_inv_cancel _ (matrix_action_mem_of_maps_le _ hσ), inverse_arithmetic_action _ hw.1, inverse_arithmetic_action _ hσ] at e2
        exact e2 ▸ hw
      · obtain ⟨w, hw, e1⟩ := e.le ⟨_, h, rfl⟩
        rwa [← e1, inverse_arithmetic_action _ hw.1]
    let q : completion_limit_of_lie_relations (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) ⧸ Δ.subgroupOf (completion_limit_of_lie_relations (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) := QuotientGroup.mk ⟨_, k⟩
    have d : (y Z * q.out.1)⁻¹ * γ ∈ Δ := by
      rw [_root_.mul_inv_rev, mul_assoc]
      exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (b := ⟨_, k⟩)).1 (QuotientGroup.out_eq' q))
    exact ⟨_, inv_mem d, _, ⟨(hΔ.valuation_specialization_of_integral_generator d τ hτ.1).2 hτ, Set.mem_iUnion.2 ⟨(Z, q), _, hγ, (matrix_mul_action_eq_comp_apply _ _ hτ.1).symm⟩⟩,
      (inverse_arithmetic_action _ hτ.1).symm⟩

end differential_continuity_condition.is_regular_within_at
