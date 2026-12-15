import P.MemValuationSubringIffOrderNonneg_M81567
import P.BoundedDegreeIffValuationBound_M00832

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
open Genus_1 Genus_1.OppositeUnipotentFactorization
open DifferentialExactness (laurent_subalgebra_condition)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem ideal_power_fraction_bound (c : CoreHypotheses) (h : laurent_subalgebra_condition g A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ f : K} {a b z : A} (ha : a ≠ 0) (hb : b ≠ 0) (hφ : φ * ι b = ι a)
    {m : ℕ} (hz : z ∈ Ideal.span {a, b} ^ m) (ho : m * min a.1.order b.1.order ≤ z.1.order)
    (hf : ι z = f * ι b ^ m) : IsIntegral (Algebra.adjoin k {φ}) f := by
  have n0 {x : A} (hx : x ≠ 0) : ι x ≠ 0 := fun e => hx (Subtype.ext (by rw [← hι, e, map_zero]; rfl))
  refine (is_integral_adjoin_iff_mem_all_valuation_subrings φ f).2 fun P hk hP => ?_
  by_cases hA : ∀ x, ι x ∈ P
  · let τ : A →+* P := (ι : A →+* K).codRestrict P hA
    have hI : (Ideal.span {a, b}).map τ ≤ Ideal.span {τ b} := by
      rw [Ideal.map_span, Set.image_pair, Ideal.span_le, Set.pair_subset_iff]
      exact ⟨Ideal.mem_span_singleton'.2 ⟨⟨φ, hP⟩, Subtype.ext hφ⟩, Ideal.mem_span_singleton_self _⟩
    have h1 := Ideal.pow_right_mono hI m (Ideal.map_pow τ _ m ▸ Ideal.mem_map_of_mem τ hz)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
    obtain ⟨y, hy⟩ := h1
    have hy : (y : K) * ι b ^ m = ι z := congrArg Subtype.val hy
    exact mul_right_cancel₀ (pow_ne_zero m (n0 hb)) (hy.trans hf) ▸ y.2
  · obtain ⟨x, hx⟩ := not_forall.1 hA
    have H := mem_valuation_subring_iff_order_nonneg_1 c h hι hK P hk hx
    rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
    · exact zero_mem P
    have h1 := order_map_mul_2 j (left_ne_zero_of_mul (hφ ▸ n0 ha)) (n0 hb)
    have h2 := order_map_mul_2 j pair_eq_code_of_equality (pow_ne_zero m (n0 hb))
    rw [hφ, hι, hι] at h1
    rw [← hf, order_map_pow, hι, hι] at h2
    rw [min_eq_right (by have := (H φ).1 hP; omega)] at ho
    exact (H f).2 (by omega)

theorem bounded_degree_of_mem_ideal_power (c : CoreHypotheses) (h : laurent_subalgebra_condition g A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ f : K} {a b z : A} (ha : a ≠ 0) (hb : b ≠ 0) (hφ : φ * ι b = ι a)
    {m : ℕ} (hz : z ∈ Ideal.span {a, b} ^ m) (ho : m * min a.1.order b.1.order ≤ z.1.order)
    (hf : ι z = f * ι b ^ m) : f ∈ bounded_degree_values k φ m := by
  have base_change_morphism : φ ≠ 0 := fun e => ha (Subtype.ext (by rw [← hι, ← hφ, e, zero_mul, map_zero]; rfl))
  refine (bounded_degree_iff_valuation_bound φ m f).2 ⟨ideal_power_fraction_bound c h hι hK ha hb hφ hz ho hf,
    ideal_power_fraction_bound c h hι hK hb ha ?_ (Set.pair_comm a b ▸ hz) (min_comm a.1.order _ ▸ ho) ?_⟩
  · rw [← hφ, inv_mul_cancel_left₀ base_change_morphism]
  · rw [hf, ← hφ, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero m base_change_morphism)]

end w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
