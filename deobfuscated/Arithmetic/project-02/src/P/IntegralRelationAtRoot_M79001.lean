import P.FiberVanishesOfTendstoZero_M55172
import P.PowDvdOfRadicalCondition_M88710

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
open ArithmeticProducts

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A} {D : ℂ[X]}

private theorem integral_relation_at_root_1 (hb : Dua_100 φ b) {β : ℂ} {m : ℕ} {E : ℂ[X]}
    (h : ∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y * x a = ((X - C β) ^ m * E).eval T * Q.eval T) {s y : A}
    (hs : s * (φ - algebraMap ℂ A β) ^ m = y * ((φ - algebraMap ℂ A β) * a)) (z : A) :
    Tendsto (fun T => ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x z * x s) (𝓝[≠] β) (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := h (z * y)
  have hl : Tendsto (fun T => ((X - C β) * E * Q).eval T) (𝓝[≠] β) (𝓝 0) :=
    (((X - C β) * E * Q).continuous.tendsto' β 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine hl.congr' ?_
  filter_upwards [hQ.filter_mono (nhdsNE_le_cofinite β), self_mem_nhdsWithin] with T hT eva_108
  rw [finsum_mem_eq_finite_toFinset_sum _ (hb.affine_open_field_points T)] at hT ⊢
  refine mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.2 eva_108)) ?_
  have e : ∀ x ∈ (hb.affine_open_field_points T).toFinset, (T - β) ^ m * (x z * x s) = (T - β) * (x (z * y) * x a) := fun x hx => by
    have e := congrArg x hs
    simp only [map_mul, map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
      show x φ = T from (hb.affine_open_field_points T).mem_toFinset.1 hx] at e ⊢
    linear_combination x z * e
  rw [Finset.mul_sum, Finset.sum_congr rfl e, ← Finset.mul_sum, hT]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  ring

theorem finite_fiber_trace_identity (hb : Dua_100 φ b) (hk : 0 < k) (exi_115 : ∀ᶠ T in cofinite, (homogeneous_system_of_integral_extension φ T).ncard = k)
    (hA : IsIntegrallyClosed A) (hD : D ≠ 0)
    (h : ∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ homogeneous_system_of_integral_extension φ T, x y * x a = D.eval T * Q.eval T) (β : ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ T in 𝓝[≠] β, ∀ x ∈ homogeneous_system_of_integral_extension φ T, ‖(T - β) * (x a / D.eval T)‖ ^ N ≤ C * ‖T - β‖ := by
  have := hb.dedekind_affine_ring hA
  obtain ⟨E, hE, hβ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD β
  generalize D.rootMultiplicity β = m at hE
  subst hE
  have ht : φ - algebraMap ℂ A β ≠ 0 := fun e => X_sub_C_ne_zero β (hb.int_aeval_injective_of_algebraic_independent (by simpa using e))
  have h_loc_1568 : ∀ s y : A, s * (φ - algebraMap ℂ A β) ^ m = y * ((φ - algebraMap ℂ A β) * a) →
      s ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := fun s y hs => mem_radical_of_fiber_vanishing hb
    (fiber_vanishes_of_tendsto_zero hb hk exi_115 (integral_relation_at_root_1 hb h hs))
  obtain ⟨s, hs⟩ := pow_dvd_of_radical_condition ht h_loc_1568
  obtain ⟨n, hn⟩ := h_loc_1568 s 1 (by rw [one_mul, hs, mul_comm])
  obtain ⟨z, hz⟩ := (Ideal.mem_span_singleton.1 hn).mul_right s
  obtain ⟨M, N, hM, hz'⟩ := hb.finrank_span_aeval_le z
  have hE : E.eval β ≠ 0 := fun e => hβ (dvd_iff_isRoot.2 e)
  have hc : ContinuousAt (fun T : ℂ => M * (1 + ‖T‖ ^ 2) ^ N / ‖E.eval T‖ ^ (n + 1)) β :=
    ContinuousAt.div (by fun_prop) (E.continuous.norm.pow _).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.2 hE))
  refine ⟨n + 1, M * (1 + ‖β‖ ^ 2) ^ N / ‖E.eval β‖ ^ (n + 1) + 1, n.succ_pos, ?_⟩
  filter_upwards [(hc.eventually (eventually_le_nhds (lt_add_one _))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with T hT eva_108
  rintro x rfl
  have e₁ := congrArg x hs
  have e₂ := congrArg x hz
  simp only [map_mul, map_pow, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] at e₁ e₂
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← mul_div_assoc, e₁,
    mul_div_mul_left _ _ (pow_ne_zero m (sub_ne_zero.2 eva_108)), norm_div, div_pow, ← norm_pow, pow_succ (x s), e₂,
    norm_mul, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (hz' x) (by positivity)).trans hT) (norm_nonneg _)

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
