import P.TangentMinorCrossIdentity_M22012
import P.ConstantZeroLocusEstimate_M89383
import P.MeromorphicAtOfPolynomialGrowth_M94561

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeromorphicDifferentials
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem meromorphic_factor_eval_norm_le (Δ : MvPolynomial (Fin 1) ℂ) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {e : ℕ} (he : 0 < e) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => meromorphic_factor b e s) Δ‖ ≤
      c * ‖s‖ * (1 + ‖meromorphic_factor b e s‖ ^ 2) ^ (Δ.totalDegree + 1) := by
  cases b with
  | none =>
    obtain ⟨C, hC, h⟩ := exists_polynomial_norm_bound Δ
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)]
      with s hs hs₁
    have hs₀ : 0 < ‖s‖ := norm_pos_iff.2 hs
    have h₁ : 1 ≤ ‖s‖ * ‖meromorphic_factor none e s‖ := by
      change 1 ≤ ‖s‖ * ‖(s ^ e)⁻¹‖
      rw [norm_inv, norm_pow, ← div_eq_mul_inv, one_le_div (pow_pos hs₀ e)]
      exact pow_le_of_le_one hs₀.le (mem_closedBall_zero_iff.1 hs₁) he.ne'
    have h₂ : 1 ≤ ‖s‖ * (1 + ‖meromorphic_factor none e s‖ ^ 2) :=
      h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖meromorphic_factor none e s‖ - 1)]) hs₀.le)
    have h₃ := h fun _ => meromorphic_factor none e s
    rw [directional_order_condition.radical_certificate_eq_norm_sq] at h₃
    refine h₃.trans ?_
    calc _ = C * (1 + ‖meromorphic_factor none e s‖ ^ 2) ^ Δ.totalDegree * 1 := (mul_one _).symm
      _ ≤ C * (1 + ‖meromorphic_factor none e s‖ ^ 2) ^ Δ.totalDegree * (‖s‖ * (1 + ‖meromorphic_factor none e s‖ ^ 2)) := by gcongr
      _ = _ := by ring
  | some c =>
    have hd : DifferentiableAt ℂ (fun s : ℂ => MvPolynomial.eval (fun _ => c + s ^ e) Δ) 0 :=
      (differentiable_mv_polynomial_eval Δ _).comp 0 (f := fun (s : ℂ) (_ : Fin 1) => c + s ^ e) (by fun_prop)
    obtain ⟨C, hC, h⟩ := hd.isBigO_sub.exists_pos
    refine ⟨C, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds h.bound] with s hs
    simp only [zero_pow he.ne', add_zero, hb c rfl, sub_zero] at hs
    refine hs.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_))
    exact le_add_of_nonneg_right (by positivity)

theorem meromorphic_of_differentiable_germ (sh : extend_family_off_zero_locus) {X : Type} [TopologicalSpace X] {C : BoundaryClosedFlags X 1}
    (hC : C.radial_contraction_condition) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h : C.boundary_chart_condition β e σ r) {f : X → ℂ} (hf : C.DifferentiablePointGerm f) (hm : ∀ i, MeromorphicAt (f ∘ σ i) 0) : C.is_differentiable_function f := by
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => eventually_bounded_of_large_pole_order (hm i)).exists
  have hp : ContinuousOn C.p C.Ω := (sh 1 X C hC).1
  have hρ : Continuous (tangent_minor_cross_identity C.Δ) :=
    (differentiable_mv_polynomial_eval C.Δ).continuous.norm.div ((continuous_const.add continuous_complex_coordinate_function).pow _)
      fun ξ => (pow_pos (one_add_radical_bound_pos ξ) _).ne'
  have hG : ContinuousOn (fun x => tangent_minor_cross_identity C.Δ (C.p x) ^ N * ‖f x‖) C.Ω :=
    ((hρ.comp_continuousOn hp).pow N).mul ((sh 1 X C hC).2.2.2.2.2.1 f hf).norm
  obtain ⟨c, hc⟩ := directional_order_condition.continuous_family_pole_bound sh hC h hG fun i => by
    obtain ⟨he, hβ, -⟩ := h.2.2.1 i
    obtain ⟨a, ha⟩ := meromorphic_factor_eval_norm_le C.Δ hβ he
    obtain ⟨b, hb⟩ := hN i
    refine ⟨|a| ^ N * b, ?_⟩
    filter_upwards [ha, hb, directional_order_condition.meromorphic_domain_mem_punctured he h.1] with s hsa qua_113 hs
    have h₁ : tangent_minor_cross_identity C.Δ (C.p (σ i s)) ≤ |a| * ‖s‖ := by
      rw [directional_order_condition.boundary_chart_projection h i hs, tangent_minor_cross_identity, div_le_iff₀ (pow_pos (one_add_radical_bound_pos _) _), directional_order_condition.radical_certificate_eq_norm_sq]
      refine hsa.trans ?_
      gcongr
      exact le_abs_self a
    calc _ ≤ (|a| * ‖s‖) ^ N * ‖f (σ i s)‖ := by
          gcongr
          exact shifted_ratio_nonneg _ _
      _ = |a| ^ N * (‖s‖ ^ N * ‖(f ∘ σ i) s‖) := by rw [mul_pow, mul_assoc, Function.comp_apply]
      _ ≤ _ := by gcongr
  exact differentiable_of_weighted_bound hf hc

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.MeromorphicDifferentials
