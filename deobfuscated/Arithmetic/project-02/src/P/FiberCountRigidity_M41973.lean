import P.HomCongruenceOfTraceNondegenerate_M42220

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
open Genus_1 Genus_1.OppositeUnipotentFactorization
open DifferentialExactness (laurent_subalgebra_condition)

variable {k : Type} [Field k] {g : ℕ} {A : Subalgebra k k⸨X⸩}

theorem exists_smul_order_lt_sub {a b : A} (hb : b ≠ 0) (h : a.1.order = b.1.order) :
    ∃ c : k, a = c • b ∨ a.1.order < (a - c • b).1.order := by
  have hb' : b.1.coeff b.1.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 (by simpa using hb)
  refine ⟨a.1.coeff b.1.order / b.1.coeff b.1.order, or_iff_not_imp_left.2 fun n => ?_⟩
  refine (HahnSeries.le_order_iff_forall (i := a.1.order + 1) fun z => n (sub_eq_zero.1 (Subtype.ext z))).2
    fun i hi => ?_
  rw [Algebra.smul_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← laurent_series_smul_eq_mul,
    HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
  obtain e | rfl : i < a.1.order ∨ i = b.1.order := by omega
  · rw [HahnSeries.coeff_eq_zero_of_lt_order e, HahnSeries.coeff_eq_zero_of_lt_order (e.trans_eq h), mul_zero, sub_zero]
  · rw [div_mul_cancel₀ _ hb', sub_self]

theorem sup_eq_top_of_degree_bound (c : CoreHypotheses) (h : laurent_subalgebra_condition g A) {I : Ideal A} {f : A} (hf : f ∈ I) (h0 : f ≠ 0) {d : ℕ}
    (hd : 2 * g - f.1.order ≤ d) : I.restrictScalars k ⊔ hom_congruence_of_trace_nondegenerate A d = ⊤ := by
  refine eq_top_iff.2 fun a ha => ?_
  clear ha
  induction hn : (-a.1.order).toNat using Nat.strong_induction_on generalizing a with | _ n ih => ?_
  by_cases ha : -(d : ℤ) ≤ a.1.order
  · exact Submodule.mem_sup_right ha
  obtain ⟨u, hu, e⟩ := taylor_valuation_estimate c h (e := (f.1.order - a.1.order).toNat) (by omega)
  have o : (u * f).1.order = u.1.order + f.1.order := HahnSeries.order_mul (by simpa using hu) (by simpa using h0)
  obtain ⟨t, ht⟩ := exists_smul_order_lt_sub (a := a) (mul_ne_zero hu h0) (by omega)
  have m : t • (u * f) ∈ I.restrictScalars k ⊔ hom_congruence_of_trace_nondegenerate A d :=
    Submodule.mem_sup_left (Submodule.smul_mem _ t (I.mul_mem_left u hf))
  obtain ht | ht := ht
  · exact ht ▸ m
  · simpa using add_mem (ih _ (by omega) (a - t • (u * f)) rfl) m

private def fiber_count_rigidity (I : Ideal A) (d : ℕ) : hom_congruence_of_trace_nondegenerate A d →ₗ[k] A ⧸ I :=
  (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict (hom_congruence_of_trace_nondegenerate A d)

private theorem range_eq_top_of_sup_eq_top {I : Ideal A} {d : ℕ} (h : I.restrictScalars k ⊔ hom_congruence_of_trace_nondegenerate A d = ⊤) :
    LinearMap.range (fiber_count_rigidity I d) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h.ge (Submodule.mem_top (x := a)))
  exact ⟨⟨z, hz⟩, by simp [fiber_count_rigidity, Ideal.Quotient.eq_zero_iff_mem.2 hy]⟩

theorem finite_dimensional_quotient_of_ne_bot (c : CoreHypotheses) (h : laurent_subalgebra_condition g A) {I : Ideal A} (hI : I ≠ ⊥) :
    FiniteDimensional k (A ⧸ I) := by
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff I).1 hI
  have := (riemann_roch_dimension_bounds c h (2 * g - f.1.order).toNat).1
  exact Module.Finite.of_surjective _ (LinearMap.range_eq_top.1
    (range_eq_top_of_sup_eq_top (sup_eq_top_of_degree_bound c h hf h0 (Int.self_le_toNat _))))

theorem number_field_intermediate_ideal_criterion : number_field_descent_condition_18 := by
  intro c k _ g d A I W h hI hW hd
  have := finite_dimensional_quotient_of_ne_bot c h hI
  have := fun d => (riemann_roch_dimension_bounds c h d).1
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := fiber_count_rigidity I (finrank k (A ⧸ I) + g)) (by have := (riemann_roch_dimension_bounds c h (finrank k (A ⧸ I) + g)).2.2.1; omega))
  have key := (fiber_count_rigidity I d).finrank_range_add_finrank_ker
  have e : W = (LinearMap.ker (fiber_count_rigidity I d)).map (hom_congruence_of_trace_nondegenerate A d).subtype := by
    ext x
    rw [hW]
    exact ⟨fun hx => ⟨⟨x, hx.2⟩, Ideal.Quotient.eq_zero_iff_mem.2 hx.1, rfl⟩,
      fun ⟨y, hy, e⟩ => e ▸ ⟨Ideal.Quotient.eq_zero_iff_mem.1 hy, y.2⟩⟩
  rw [range_eq_top_of_sup_eq_top (sup_eq_top_of_degree_bound c h (f := f.1) (Ideal.Quotient.eq_zero_iff_mem.1 hf) (by simpa using h0)
    (by have := mem_pole_filtration_iff.1 f.2; omega)), finrank_top, ← Submodule.finrank_map_subtype_eq, ← e] at key
  have := (riemann_roch_dimension_bounds c h d).2.2.2 (by omega)
  omega

end w_arith.PolynomialLinearAlgebra_1.Field.IntegralFieldExtensions_1
