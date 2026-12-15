import P.BoundaryChartProjection_M47792
import P.MeromorphicAtOfPolynomialGrowth_M94561

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeromorphicDifferentials
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem differentiable_on_meromorphic_domain (sh : extend_family_off_zero_locus) (hC : C.radial_contraction_condition) (h : C.boundary_chart_condition β e σ r) {f : X → ℂ}
    (hf : C.DifferentiablePointGerm f) (i : Fin k) : DifferentiableOn ℂ (f ∘ σ i) (meromorphic_domain (e i) r) := by
  intro s₀ hs₀
  obtain ⟨-, -, hσ, hmem⟩ := h.2.2.1 i
  have hD := (directional_order_condition.is_open_meromorphic_domain_1 (e i) r).mem_nhds hs₀
  obtain ⟨ρ, hρ, τ, hτ, h_le_367⟩ := exists_local_evaluation_chart sh hC (hmem s₀ hs₀).1
  have exi_115 := (sh 1 X C hC).2.2.2.1 _ τ hτ _ (mem_ball_self hρ)
  rw [h_le_367] at exi_115
  have ht : Tendsto (σ i) (𝓝 s₀) (𝓝[C.Ω] (σ i s₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ.continuousAt hD, mem_of_superset hD fun s hs => (hmem s hs).1⟩
  have heq : f ∘ σ i =ᶠ[𝓝 s₀] (f ∘ τ) ∘ fun s (_ : Fin 1) => meromorphic_factor (β i) (e i) s := by
    filter_upwards [ht.eventually exi_115, hD] with s hs h_loc_15195
    simp only [Function.comp_apply]
    rw [← directional_order_condition.boundary_chart_projection h i h_loc_15195, hs]
  have h_diff_5 : DifferentiableAt ℂ (f ∘ τ) fun _ => meromorphic_factor (β i) (e i) s₀ := by
    rw [← directional_order_condition.boundary_chart_projection h i hs₀]
    exact (hf _ τ hτ).differentiableAt (ball_mem_nhds _ hρ)
  have hp : DifferentiableAt ℂ (fun s (_ : Fin 1) => meromorphic_factor (β i) (e i) s) s₀ :=
    differentiableAt_pi.2 fun _ => directional_order_condition.differentiable_at_meromorphic_factor _ _ hs₀.1
  exact ((h_diff_5.comp s₀ hp).congr_of_eventuallyEq heq).differentiableWithinAt

theorem eventually_bounded_meromorphic_factor (b : Option ℂ) (e : ℕ) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ (2 * e) * (1 + ‖meromorphic_factor b e s‖ ^ 2) ≤ c := by
  have h₁ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (closedBall_mem_nhds 0 one_pos) fun s hs => by simpa using hs)
  cases b with
  | none =>
    refine ⟨2, ?_⟩
    filter_upwards [h₁, self_mem_nhdsWithin] with s hs hs₀
    have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs₀
    have hp : ‖s‖ ^ (2 * e) ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    have : ‖s‖ ^ (2 * e) * ‖meromorphic_factor none e s‖ ^ 2 = 1 := by
      simp only [meromorphic_factor, Option.elim, norm_inv, norm_pow]
      rw [mul_comm 2 e, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hn), one_pow]
    linarith
  | some b =>
    refine ⟨1 * (1 + (‖b‖ + 1) ^ 2), ?_⟩
    filter_upwards [h₁] with s hs
    have : ‖meromorphic_factor (some b) e s‖ ≤ ‖b‖ + 1 := by
      refine (norm_add_le b (s ^ e)).trans ?_
      rw [norm_pow]
      gcongr
      exact pow_le_one₀ (norm_nonneg _) hs
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hs

theorem meromorphic_at_chart_origin (sh : extend_family_off_zero_locus) (hC : C.radial_contraction_condition) (h : C.boundary_chart_condition β e σ r) {f : X → ℂ}
    (hf : C.is_differentiable_function f) (i : Fin k) : MeromorphicAt (f ∘ σ i) 0 := by
  obtain ⟨he, -, -, hmem⟩ := h.2.2.1 i
  have hD := directional_order_condition.meromorphic_domain_mem_punctured he h.1
  obtain ⟨a, K, hK, hb⟩ := (radical_growth_bound hf).exists
  obtain ⟨c, hc⟩ := eventually_bounded_meromorphic_factor (β i) (e i)
  set D : ℂ → ℂ := fun s => MvPolynomial.eval (fun _ => meromorphic_factor (β i) (e i) s) C.Δ with h_arg_1973
  have h_loc_21879 : MeromorphicAt D 0 := directional_order_condition.meromorphic_at_eval_factor _ _ _
  have hg : MeromorphicAt (fun s => D s ^ a * f (σ i s)) 0 := by
    refine meromorphic_at_of_polynomial_growth (N := 2 * e i * (a * (C.Δ.totalDegree + 1)))
      (c := K * c ^ (a * (C.Δ.totalDegree + 1))) ?_ ?_
    · filter_upwards [hD] with s hs
      refine DifferentiableAt.mul (DifferentiableAt.pow ?_ a)
        ((differentiable_on_meromorphic_domain sh hC h hf.1 i).differentiableAt ((directional_order_condition.is_open_meromorphic_domain_1 _ _).mem_nhds hs))
      exact ((differentiable_mv_polynomial_eval C.Δ) _).comp s
        (differentiableAt_pi.2 fun _ => directional_order_condition.differentiable_at_meromorphic_factor _ _ hs.1)
    · filter_upwards [hD, hc] with s hs hcs
      have hx := hb _ (hmem s hs).1
      rw [directional_order_condition.radical_certificate_eq_norm_sq, directional_order_condition.boundary_chart_projection h i hs] at hx
      calc _ ≤ ‖s‖ ^ (2 * e i * (a * (C.Δ.totalDegree + 1))) *
            (K * (1 + ‖meromorphic_factor (β i) (e i) s‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by
            rw [norm_mul, norm_pow]; gcongr
        _ = K * (‖s‖ ^ (2 * e i) * (1 + ‖meromorphic_factor (β i) (e i) s‖ ^ 2)) ^ (a * (C.Δ.totalDegree + 1)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ _ := by gcongr
  refine (hg.div (h_loc_21879.pow a)).congr ?_
  filter_upwards [hD] with s hs
  have eva_108 : D s ≠ 0 := by
    have := hC.2.1 _ (hmem s hs).1
    rwa [directional_order_condition.boundary_chart_projection h i hs] at this
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ eva_108)

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeromorphicDifferentials
