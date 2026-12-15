import P.EventuallyScaleEstimateOfLiftAndShadow_M91146
import P.Fin_M25754
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723

namespace is_dependent_over_set.LieDirectSumDecomposition

open Complex ComplexConjugate NumberField int_106 PairedCoreHypotheses ComplexArithmetic ComplexArithmetic.K
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : Alg_100 →+* ℂ}

open AdjointGeneratingTriple FiniteMatrixSums_3 Matrix in
theorem exists_quartic_duplication_matrix {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : V n → ℂ} (h : Adj_101 Ω) (h' : Adj_101 Ω') (hm : Even m) (hF : DifferentiablePointGerm Ω 1 F) (hF' : DifferentiablePointGerm Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, trdeg_of_independent_coordinate_polynomials 1 ((m : ℝ) • exists_kernel_vector_or_bounded_multiplier l) F = F) (hl' : ∀ l, trdeg_of_independent_coordinate_polynomials 1 ((m : ℝ) • exists_kernel_vector_or_bounded_multiplier l) F' = F')
    (T : V n →ₗ[ℝ] V n) (Λ : AddSubgroup (V n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (exists_kernel_vector_or_bounded_multiplier l) = (m : ℝ) • exists_kernel_vector_or_bounded_multiplier l' → ∃ l'', exists_kernel_vector_or_bounded_multiplier l = (m : ℝ) • exists_kernel_vector_or_bounded_multiplier l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (T a) (T b)))
    (h₅ : ∀ l, exists_kernel_vector_or_bounded_multiplier l ∈ Λ) (h₆ : ∀ b : FiniteRelationWitnesses n m, field_range_le_of_ratios_generate b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (EvenAutomorphicFunctionConditions Ω a) = d * EvenAutomorphicFunctionConditions Ω' (T a) := by
  have k : (Fintype.card (FiniteRelationWitnesses n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_relation_operators (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := exists_smul_translate_of_periodic h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := invariant_siegel_family_comparison_2 b
  have hu' : (m : ℝ) • T (field_range_le_of_ratios_generate b) = exists_kernel_vector_or_bounded_multiplier (u + (2 : ℤ) • U u) := by rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := exists_scalar_multiple_of_normalized_form h' hm hF' hl' hu'
  choose r hr using fun c : FiniteRelationWitnesses n m => dist_le_of_rare_residue_error (m := m) (up c + (2 : ℤ) • U (up c))
  choose w hw using fun c => hr c 0
  simp only [show up (0 : FiniteRelationWitnesses n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (up c + (-1 : ℤ) • up c') (w c + (-1 : ℤ) • w c') (by
      rw [weierstrass_p_add, period_pair_smul_1, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [weierstrass_p_add, period_pair_smul_1]
      push_cast
      module)
    rw [← Int.cast_natCast, ← period_pair_smul_1] at hl
    exact eq_of_lift_congruent (l := l) (by rw [← lattice_embedding_injective hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (EvenAutomorphicFunctionConditions Ω a) = c * c₁ * EvenAutomorphicFunctionConditions Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - field_range_le_of_ratios_generate b))
    have e' := congrFun hc' (T (a - field_range_le_of_ratios_generate b))
    rw [FiniteMatrixSums_3.Q, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => ex (-2 * sym (T (field_range_le_of_ratios_generate b)) (exists_kernel_vector_or_bounded_multiplier (up c))) • S (up c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ => (FiniteMatrixSums_3.eve_101 hm hl' hu' (up (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [P, S, trdeg_of_independent_coordinate_polynomials, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (ex_pow_succ_ne_zero (sym (T (field_range_le_of_ratios_generate b)) (T (a - field_range_le_of_ratios_generate b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (up l))
    rw [map_neg, map_add, sym_neg_left, sym_neg_left, sym_add_left_2, sym_add_left_2, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), quadratic_exp_invariant_int_shift, map_zpow₀, map_neg,
      map_one, ← quadratic_exp_invariant_int_shift, ex_eq_of_sub_even (s := ((up l + (2 : ℤ) • U (up l)).1 ⬝ᵥ
        (up l + (2 : ℤ) • U (up l)).2 : ℤ)) (t := ((up l).1 ⬝ᵥ (up l).2 : ℤ))
        ((up l).1 ⬝ᵥ (U (up l)).2 + (U (up l)).1 ⬝ᵥ (up l).2 + 2 * ((U (up l)).1 ⬝ᵥ (U (up l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end is_dependent_over_set.LieDirectSumDecomposition
