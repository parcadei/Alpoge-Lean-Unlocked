import P.SpanInsertOnePowMono_M14249

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V
open scoped Classical

theorem finite_span_bounds_of_field_index (h : FiniteFieldIndexHypotheses) : FiniteSpanBounds.System := by
  intro K L _ _ _ _ _ _ W hW f hf x u hu hD s hs
  obtain ⟨norm_bound_operator_action, hb⟩ := (h.basic K L W hW).2.2.2.2 x
  obtain ⟨l1, -, exi_119, exists_affine_fourth_power_repr, -⟩ := h.integral_valuation_test K L W hW f hf _ norm_bound_operator_action
  obtain ⟨φ, m, mU, tr⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ exists_etale_factorization_1 W x ∧ Transcendental K φ :=
    ((exists_etale_factorization_1 W x).mem_or_inv_mem f).elim (fun a => ⟨f, .inl rfl, a, hf⟩) fun a =>
      ⟨f⁻¹, .inr rfl, a, fun b => hf (IsAlgebraic.inv_iff.1 b)⟩
  obtain ⟨G, g1, g2⟩ := h.finite K L W hW φ tr
  have l := l1 φ m mU
  have cl : preserves_product_and_polynomial_of_approx W.toSubring φ ≤ exists_column_choice_for_det_product W f (exists_etale_factorization_1 W x) := fun z hz =>
    (l z).2 ⟨1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩
  have gc : gen W.toSubring {φ} ≤ preserves_product_and_polynomial_of_approx W.toSubring φ := fun z hz =>
    mem_integral_closure_adjoin_iff.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  have cg : preserves_product_and_polynomial_of_approx W.toSubring φ ≤ gen W.toSubring ((insert φ G : Finset L) : Set L) := fun z hz => by
    have := g2 z hz
    clear hz
    induction this using Submodule.span_induction with
    | mem y hy => exact coordinate_mem_generated_field (by simp [Finset.mem_coe.1 hy])
    | zero => exact Subring.zero_mem _
    | add y z _ _ a b => exact Subring.add_mem _ a b
    | smul a y _ b => exact Subring.mul_mem _ (coordinate_condition_of_subfield_le le_rfl (by simp) a.2) b
  refine RelativeLieSpan.presentation_relation (R := W.toSubring) hu (fun z hz => (hb z).2.1.1 (exi_119 hz)) hD (insert φ G)
    (le_trans (gen_mono_of_span_le.2 ⟨fun a ha => gc (algebra_map_mem_gen_1 ha), fun z hz => ?_⟩) cl) (fun z hz => ?_) s hs
  · rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [gc (coordinate_mem_generated_field rfl), g1 hz]
  · obtain ⟨σ, a, b, c⟩ := (l z).1 hz
    exact ⟨σ, cg a, fun e => by simp [e] at b, exists_affine_fourth_power_repr σ (cl a) b, cg c⟩

end w_arith.UniformTestBounds.FiniteSpanBounds
