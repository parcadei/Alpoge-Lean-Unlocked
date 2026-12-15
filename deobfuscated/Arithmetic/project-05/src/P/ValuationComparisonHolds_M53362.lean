module
public import P.ValuationBoundMono_M15453
public import P.ExponentConditionOfCoefficients_M83082

@[expose] public section
namespace w_arith.MonotoneChainCompleteness

private theorem exists_exponent_of_integral {k K ι : Type} [Field k] [Field K] [Algebra k K] {b : ι → K}
    {f : K} (hf : IsIntegral (Algebra.adjoin k (Set.range b)) f) : ∃ e, bounded_degree_over k b e f := by
  classical
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hf
  have hc : ∀ j, ∃ e, bounded_degree_over k b e ((p.map (algebraMap (Algebra.adjoin k (Set.range b)) K)).coeff j) :=
    fun j => by
      rw [Polynomial.coeff_map]
      exact common_multiplier_for_bounded_degree.exists_valuation_bound_of_mem_adjoin (p.coeff j).2
  choose e he using hc
  refine ⟨(Finset.range (p.natDegree + 1)).sup e,
    common_multiplier_for_bounded_degree.exponent_condition_of_coefficients (projection_intertwines_matrix.map (algebraMap _ K)) ?_ fun j => ?_⟩
  · rw [Polynomial.eval_map]
    exact hp
  · by_cases hj : j ≤ p.natDegree
    · exact common_multiplier_for_bounded_degree.valuation_bound_mono_2
        (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) (he j)
    · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero]
      intro O _ B _ _
      simp

theorem valuation_comparison_holds_1 : common_multiplier_for_bounded_degree := by
  intro k K ι _ _ _ _ n τ b hτ
  classical
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range τ)) K := hτ.isAlgebraic
  obtain ⟨y, hy0, hy⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin k (Set.range τ)) (Finset.univ.image b)
  have hint : ∀ i, ∃ e, bounded_degree_over k τ e ((y : K) * b i) := fun i => by
    have h := hy (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
    rw [Algebra.smul_def] at h
    exact exists_exponent_of_integral h
  choose e he using hint
  have hmem : (y : K) ∈ (MvPolynomial.aeval (R := k) τ).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval k τ]
    exact y.2
  obtain ⟨q, hq⟩ := hmem
  replace hq : MvPolynomial.aeval τ q = (y : K) := hq
  refine ⟨q, Finset.univ.sup e, ?_, fun i => ?_⟩
  · rintro rfl
    apply hy0
    ext
    simp [← hq]
  · rw [hq]
    exact common_multiplier_for_bounded_degree.valuation_bound_mono_2 (Finset.le_sup (Finset.mem_univ i)) (he i)

end w_arith.MonotoneChainCompleteness
