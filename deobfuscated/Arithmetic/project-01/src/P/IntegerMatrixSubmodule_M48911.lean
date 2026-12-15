import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.EtaleChartVanishing_M09816
import P.MemPeriodLatticeIff_M47105
import P.PeriodFunctionsOfCompatibleProjection_M18799

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix ComplexTorusAction

theorem integer_matrix_submodule : explicit_inequalities_dedekind_condition := by
  intro g k Γ X U ν top finset_spec hU
  obtain ⟨e, he, hW⟩ := exists_compatible_projection X.exi_130 _ hU
  obtain ⟨⟨δ, δ₀, hδ⟩, u, hu, h_loc_5603⟩ := explicit_inequalities_dedekind_condition.exists_outside_lattice_span he top hW
  obtain ⟨F₁, F₂, h₁, h₂, z₁, n₁, n₂⟩ := explicit_inequalities_dedekind_condition.exists_common_homogeneous_denominator X.exi_130 (y := chain_of_injective_reindexing u) fun l hl =>
    hu (mem_lattice_range_iff.2 ⟨l, geometric_differential_injective_1 (by rw [hl, reindex_lattice_embedding])⟩)
  have int : ∀ m, ∃ m₁ m₂, (δ : ℝ) • (exists_kernel_vector_or_bounded_multiplier m - e (exists_kernel_vector_or_bounded_multiplier m)) = exists_kernel_vector_or_bounded_multiplier m₁ ∧ (δ : ℝ) • e (exists_kernel_vector_or_bounded_multiplier m) = exists_kernel_vector_or_bounded_multiplier m₂ := fun m => by
    obtain ⟨m', hm'⟩ := hδ m
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hm'
    refine ⟨(δ : ℤ) • m + (-1 : ℤ) • m', m', ?_, hm'⟩
    rw [AdjointGeneratingTriple.weierstrass_p_add, AdjointGeneratingTriple.period_pair_smul_1, AdjointGeneratingTriple.period_pair_smul_1, ← hm', smul_sub]
    push_cast
    module
  have c₀ : ν * δ ≠ 0 := mul_ne_zero finset_spec δ₀
  have parts : ∀ l ∈ X.lattice, (∃ m, ((ν * δ : ℕ) : ℝ) • (chain_of_injective_reindexing l - e (chain_of_injective_reindexing l)) = exists_kernel_vector_or_bounded_multiplier m) ∧
      ∃ m, ((ν * δ : ℕ) : ℝ) • e (chain_of_injective_reindexing l) = exists_kernel_vector_or_bounded_multiplier m := by
    intro l hl
    obtain ⟨m, rfl⟩ := mem_lattice_range_iff.1 (X.le hl)
    obtain ⟨m₁, m₂, hm₁, hm₂⟩ := int m
    rw [reindex_lattice_embedding]
    refine ⟨⟨(ν : ℤ) • m₁, ?_⟩, (ν : ℤ) • m₂, ?_⟩
    · rw [AdjointGeneratingTriple.period_pair_smul_1, ← hm₁, Nat.cast_mul, mul_smul, Int.cast_natCast]
    · rw [AdjointGeneratingTriple.period_pair_smul_1, ← hm₂, Nat.cast_mul, mul_smul, Int.cast_natCast]
  refine ⟨2 * (ν * δ), mul_ne_zero two_ne_zero c₀, even_two_mul _,
    fun x => F₁ (((ν * δ : ℕ) : ℝ) • (x - e x)) * F₂ (((ν * δ : ℕ) : ℝ) • e x), fun h0 => ?_,
    explicit_inequalities_dedekind_condition.period_functions_of_compatible_projection X.exi_130 he _ h₁ h₂ parts, fun x v wed_100 hx => ?_⟩
  · have nat_matrix_to_real : ((ν * δ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c₀
    have := congrFun h0 (((ν * δ : ℕ) : ℝ)⁻¹ • chain_of_injective_reindexing u)
    simp only [map_smul, h_loc_5603, smul_zero, sub_zero, smul_inv_smul₀ nat_matrix_to_real, Pi.zero_apply] at this
    exact mul_ne_zero n₁ n₂ this
  · obtain ⟨l, hl, hl'⟩ := NumberFieldEmbeddings_1.ComplexTorusAction.mem_period_lattice_iff.1 hx
    obtain ⟨m₀, rfl⟩ := mem_lattice_range_iff.1 (X.le hl)
    obtain ⟨m₁, -, hm₁, -⟩ := int m₀
    have ev : e v = v := (hW v).2 wed_100
    have key : ((ν * δ : ℕ) : ℝ) • (x - e x) = exists_kernel_vector_or_bounded_multiplier m₁ := by
      rw [← hm₁, ← reindex_lattice_embedding, hl', map_sub, map_nsmul, ev, ← Nat.cast_smul_eq_nsmul ℝ ν x,
        ← Nat.cast_smul_eq_nsmul ℝ ν (e x), Nat.cast_mul]
      module
    have z := congrFun (h₁.2 _ (lattice_pair_index_mem m₁)) 0
    simp only [trdeg_of_independent_coordinate_polynomials, reindex_lattice_embedding, zero_add, z₁] at z
    show F₁ _ * F₂ _ = 0
    rw [key, (mul_eq_zero.1 z).resolve_left (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), zero_mul]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
