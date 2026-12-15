import P.MemPeriodLatticeIff_M92043
import P.BaseEstimateOfNormTransform_M12919

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.explicit_inequalities_dedekind_condition

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem mem_period_lattice_iff {z : Fin g → ℂ} : z ∈ period_subgroup_locus Ω ↔ ∃ l, eve_101 Ω (exists_kernel_vector_or_bounded_multiplier l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      eve_101 Ω (exists_kernel_vector_or_bounded_multiplier (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [eve_101, exists_kernel_vector_or_bounded_multiplier, complex_of_rooted_direction_system, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, wed_100⟩ => ⟨_, (e v).symm.trans wed_100⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem rational_pairing_integrality (b : FiniteRelationWitnesses (Fin g) 2) {l : auxiliary_index_type (Fin g)} (hl : l ∈ NondegenerateAdjointRepresentation (Fin g)) :
    ∃ z : ℤ, ((2 : ℕ) : ℚ) * auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) l = z := by
  obtain ⟨m, rfl⟩ := mem_lattice_range_iff.1 hl
  refine ⟨∑ i, ((b.1 i : ℕ) : ℤ) * m.2 i - ∑ i, ((b.2 i : ℕ) : ℤ) * m.1 i, ?_⟩
  simp only [auxiliary_polynomial_substitution_1, exists_coordinate_slice_degree_lt_three, lattice_pair_index_1, dotProduct]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

theorem torsion_translate_pairing (h_mem_2487 : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) 2) :
    period_function_condition_1 Ω (NondegenerateAdjointRepresentation (Fin g)) (2 ^ 2) (exists_torsion_scalar_translate Ω 2 (exists_coordinate_slice_degree_lt_three b)) := by
  have := differentiable_germ_smul (h_mem_2487.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h_mem_2487 (chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b))) ((2 : ℕ) : ℝ)
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := rational_pairing_integrality b hl
  rw [torsion_translate_period h_mem_2487 even_two hl, hz, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) z (by simp)]
  simp [ex]

theorem exists_common_homogeneous_denominator (h_mem_2487 : Adj_101 Ω) {y : V (Fin g)} (hy : ∀ l, y ≠ exists_kernel_vector_or_bounded_multiplier l) : ∃ F₁ F₂ : V (Fin g) → ℂ,
    period_function_condition_1 Ω (NondegenerateAdjointRepresentation (Fin g)) (2 ^ 2) F₁ ∧ period_function_condition_1 Ω (NondegenerateAdjointRepresentation (Fin g)) (2 ^ 2) F₂ ∧ F₁ 0 = 0 ∧ F₁ y ≠ 0 ∧
      F₂ 0 ≠ 0 := by
  classical
  have commuting_span_involution_bound : ∀ a b, exists_torsion_scalar_translate Ω 2 (exists_coordinate_slice_degree_lt_three b) a = exi_110 2 Ω a b := fun a b => by rw [exists_torsion_scalar_translate, coordinate_slice_range_eq]; rfl
  have E := exists_projective_torus_embedding h_mem_2487 even_two two_ne_zero
  obtain ⟨P, hP⟩ := h_mem_2487.exists_continuous_linear_equiv_uniformization
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, exi_110 2 Ω 0 b₀ ≠ 0 := Function.ne_iff.1 (by
    rw [h_mem_2487.four_tuple_congr]
    exact smul_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero _) (E.ne_zero _))
  obtain ⟨b, hb⟩ : ∃ b, exi_110 2 Ω 0 b₀ * exi_110 2 Ω y b - exi_110 2 Ω 0 b * exi_110 2 Ω y b₀ ≠ 0 := by
    by_contra! h
    have lin : exi_110 2 Ω y = (exi_110 2 Ω y b₀ / exi_110 2 Ω 0 b₀) • exi_110 2 Ω 0 := funext fun b' => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hb₀]
      linear_combination h b'
    rw [h_mem_2487.four_tuple_congr, h_mem_2487.four_tuple_congr, smul_smul, ← eq_inv_smul_iff₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _), smul_smul] at lin
    have mem := (E.fibre _ _).1 ⟨_, lin⟩
    rw [show eve_101 Ω 0 = 0 by rw [← hP, map_zero], sub_zero] at mem
    obtain ⟨l, hl⟩ := mem_period_lattice_iff.1 mem
    rw [← hP] at hl
    exact hy l (P.injective hl).symm
  have m : ∀ b, exists_torsion_scalar_translate Ω 2 (exists_coordinate_slice_degree_lt_three b) ∈ theta_function_space Ω (NondegenerateAdjointRepresentation (Fin g)) (2 ^ 2) := torsion_translate_pairing h_mem_2487
  refine ⟨exi_110 2 Ω 0 b₀ • exists_torsion_scalar_translate Ω 2 (exists_coordinate_slice_degree_lt_three b) - exi_110 2 Ω 0 b • exists_torsion_scalar_translate Ω 2 (exists_coordinate_slice_degree_lt_three b₀), exists_torsion_scalar_translate Ω 2 (exists_coordinate_slice_degree_lt_three b₀),
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (m b)) (Submodule.smul_mem _ _ (m b₀)), m b₀, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, commuting_span_involution_bound]
    ring
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, commuting_span_involution_bound] using hb
  · rwa [commuting_span_involution_bound]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.explicit_inequalities_dedekind_condition
