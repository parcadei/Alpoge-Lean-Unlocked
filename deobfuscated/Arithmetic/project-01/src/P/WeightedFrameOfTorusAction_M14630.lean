import P.IntegralFrameRootEstimate_M84887
import P.MemPeriodLatticeIff_M92043
import P.TranslatedFrame_M84806

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.operator_matrix_transport_and_adjoint

open ComplexArithmetic.K Matrix

open private exists_compact_set_of_weighted_frames from P.IntegralFrameRootEstimate_M84887
open private differentiable_weierstrass_parameters from P.MemPeriodLatticeIff_M92043

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem weighted_frame_of_torus_action (X : ComplexTorusAction g k Γ) {q : ℕ} {F : V (Fin g) → ℂ}
    (h : period_function_condition_1 X.Ω X.lattice q F) : NumberFieldEmbeddings_1.Wei_100 k X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  have mem : ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g) := by
    simp only [is_dependent_over_set.NondegenerateAdjointRepresentation, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun i => ⟨l.1 i, by simp⟩, fun i => ⟨l.2 i, by simp⟩⟩
  convert h.2 _ (X.exponent _ mem) using 2
  ext i <;> simp [is_dependent_over_set.chain_of_injective_reindexing, exists_kernel_vector_or_bounded_multiplier]

private theorem bounded_local_reduction {Ω : Matrix (Fin g) (Fin g) ℂ} {N M : ℕ} (h_mem_2487 : Adj_101 Ω) (hN : Even N)
    (b : FiniteRelationWitnesses (Fin g) N) : NumberFieldEmbeddings_1.Wei_100 M Ω (N ^ 2) fun a => exi_110 N Ω a b := by
  refine ⟨⟨fun z => weierstrass_root_parameters N Ω z b, differentiable_pi.1 (differentiable_weierstrass_parameters h_mem_2487 N) b, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · beta_reduce
    rw [congrFun (h_mem_2487.four_tuple_congr N a) b, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  · have e1 : (M : ℝ) • exists_kernel_vector_or_bounded_multiplier l = exists_kernel_vector_or_bounded_multiplier ((M : ℤ) • l) := by
      ext i <;> simp [exists_kernel_vector_or_bounded_multiplier]
    rw [trdeg_of_independent_coordinate_polynomials, e1, congrFun (h_mem_2487.even_theta_lattice_translate hN a _) b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← AdjointGeneratingTriple.determinant_product_equations_add,
      sym_swap]
    push_cast
    rw [show ((N : ℂ) ^ 2 * -(sym a (exists_kernel_vector_or_bounded_multiplier ((M : ℤ) • l)) : ℂ) + (N : ℂ) ^ 2 * (sym a (exists_kernel_vector_or_bounded_multiplier ((M : ℤ) • l)) : ℂ)) = 0 by
      ring, AdjointGeneratingTriple.ex_zero_2, one_mul]

theorem exists_map_of_weighted_frames {Ω : Matrix (Fin g) (Fin g) ℂ} {ι : Type} [Fintype ι] {N M : ℕ} (h_mem_2487 : Adj_101 Ω) (hN : Even N)
    (N₀ : N ≠ 0) (M₀ : M ≠ 0) {P : ι → V (Fin g) → ℂ} (hP : ∀ l, NumberFieldEmbeddings_1.Wei_100 M Ω (N ^ 2) (P l)) :
    ∃ φ : (Fin g → ℂ) → ι ⊕ FiniteRelationWitnesses (Fin g) N → ℂ, Cone Set.univ φ ∧
      ∀ a, ∃ e : ℂ, e ≠ 0 ∧ ∀ l, P l a = e * φ (eve_101 Ω a) (.inl l) := by
  obtain ⟨R, hR⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  have E := exists_projective_torus_embedding h_mem_2487 hN N₀
  choose f hf e using fun l => (hP l).integral_of_derivation_valuation_bounds
  let φ : (Fin g → ℂ) → ι ⊕ FiniteRelationWitnesses (Fin g) N → ℂ := fun z => Sum.elim (f · z) (weierstrass_root_parameters N Ω z)
  have fac (l a) : P l a = ex ((N : ℂ) ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) * φ (eve_101 Ω a) (.inl l) := by
    rw [e]
    push_cast
    rfl
  let ψ : ι ⊕ FiniteRelationWitnesses (Fin g) N → V (Fin g) → ℂ := fun j a => Sum.elim (P · a) (exi_110 N Ω a) j
  have value (a) : (ψ · a) = ex ((N : ℂ) ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a)) • φ (R a) := funext fun j => by
    rw [hR]
    cases j with
    | inl l => exact fac l a
    | inr b => exact congrFun (h_mem_2487.four_tuple_congr N a) b
  have h_diff_13 : Differentiable ℂ φ := differentiable_pi.2 fun j => by
    cases j with
    | inl l => exact hf l
    | inr b => exact differentiable_pi.1 E.differentiable b
  let W : (ι ⊕ FiniteRelationWitnesses (Fin g) N → ℂ) →L[ℂ] (FiniteRelationWitnesses (Fin g) N → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : weierstrass_root_parameters N Ω = W ∘ φ := rfl
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, φ z = c • φ w := by
    have hψ (j) : NumberFieldEmbeddings_1.Wei_100 M Ω (N ^ 2) (ψ j) := by
      cases j with
      | inl l => exact hP l
      | inr b => exact bounded_local_reduction h_mem_2487 hN b
    obtain ⟨C, hC, cover⟩ := exists_compact_set_of_weighted_frames h_mem_2487 E M₀ hψ
    refine ⟨_, hC.image R.continuous, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective z
    obtain ⟨a, ha, c, hc⟩ := cover x
    rw [value, value, ← eq_inv_smul_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), smul_smul, smul_smul] at hc
    exact ⟨_, ⟨a, ha, rfl⟩, _, hc⟩
  refine ⟨φ, ⟨isOpen_univ, isPreconnected_univ, analytic_on_nhd_of_differentiable_on_1 isOpen_univ h_diff_13.differentiableOn,
    fun z _ o => E.ne_zero z (by rw [comp, Function.comp_apply, o, map_zero]), compact,
    fun z _ t c ht => E.projective_derivative_injective z t c (by
      rw [comp, (W.hasFDerivAt.comp z (h_diff_13 z).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ht, map_smul,
        Function.comp_apply])⟩, fun a => ⟨_, AdjointGeneratingTriple.ex_pow_succ_ne_zero _, fun l => fac l a⟩⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.operator_matrix_transport_and_adjoint
