import P.NormKroneckerEqMul_M86950
import P.ExistsQuarticDuplicationMatrix_M37424
import P.IntermediateFieldLinearBound_M07179
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.IntegralPolynomialExtensions_1
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
noncomputable section
variable {M κ δ k G : ℕ} {D : OrthogonalMatrixSplitting M κ δ} {L : Type} [Field L] [Algebra base_field L] {x : Fin (M + 1) → L}

theorem top (ok : D.AffineRelationSystem k G) (hx : eval_eq_zero_of_mapped_theta_vanishing base_field x = D.I) : AlgebraicCoordinates_1.K.Top {P ∈ D.I | P.totalDegree ≤ k} x :=
  AlgebraicCoordinates_1.K.top_iff_mem_minimal_primes.2 ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 fun _ a => hx.ge a.1⟩, fun Q q _ => hx.le.trans (le_trans (by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := base_field)]
    exact fun P a y hy => ok.cut y (fun P a b => hy P (Ideal.subset_span ⟨a, b⟩)) a) (q.1.radical_le_iff.2 q.2))⟩
theorem eventually_map_ne_zero (ok : D.AffineRelationSystem k G) (hx : eval_eq_zero_of_mapped_theta_vanishing base_field x = D.I) : ∃ l, x l ≠ 0 := by
  obtain ⟨p, ⟨p0, differential_lie_comparison_reindex, -⟩, -⟩ := ok.dense 1 ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, G.zero_le, isHomogeneous_one _ _⟩
  exact (Function.ne_iff.1 p0).imp fun l analytic_at_of_local_condition z => analytic_at_of_local_condition ((aeval_X (R := base_field) p l).symm.trans
    (differential_lie_comparison_reindex (hx.le ((aeval_X (R := base_field) x l).trans z))))
theorem exists_valuation_controlled_denominator (ok : D.AffineRelationSystem k G) (hx : eval_eq_zero_of_mapped_theta_vanishing base_field x = D.I) (sum_vanishes_iff_on_uniqueness_sets : DeterminantSemiInvariant.Top base_field x) : ∃ Δ : OrthogonalTripotentDecomposition M base_field, Δ.totalDegree ≤ T 20 k ∧ aeval x Δ ≠ 0 ∧
    ∀ a, (∀ O : ValuationSubring L, Over base_field O → ∃ j, O.valuation a ≤ O.valuation (x j)) → ∃ A : OrthogonalTripotentDecomposition M base_field, aeval x Δ * a = aeval x A := by
  have l := ok.le
  have t2 := D.two
  obtain ⟨J, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := AlgebraicCoordinates_1.K.exists_filtered_section_pair (k := base_field) x (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, c1, it⟩ := AlgebraicCoordinates_1.K.uniform_lie_comparison.linear_polynomial_bound_1 (Fin (M + 1)) J
  obtain ⟨c', c2, g2⟩ := AlgebraicCoordinates_1.K.uniform_lie_comparison.polynomial_bound_doubling (Fin (M + 1)) (Option J)
  obtain ⟨r, r1, r2, add_le_mul_add_div, -⟩ := it k _ L x Subtype.val 1 (by omega) (fun _ a => a.2) (top ok hx) deriv_eq_sub_base_value
    (totalDegree_one.trans_le k.zero_le) (by simp)
  simp only [Fintype.card_fin] at c1 c2
  refine (exists_quartic_duplication_matrix sum_vanishes_iff_on_uniqueness_sets Subtype.val derivation_coordinate_eq_sum deriv_eq_sub_base_value r2 (fun O o d j => (O.valuation_le_one_iff _).1 ((add_le_mul_add_div j O o).trans (pow_le_one' (max_le le_rfl
    (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (d i))) _))) (d := k ^ c + k) (N := (k ^ c + k) ^ c') (by omega)
    fun q period_lattice_transform => g2 _ _ L x q (le_add_left (by omega)) (fun P a => a.2.trans (Nat.le_add_left _ _)) (top ok hx) period_lattice_transform).imp
      fun Δ h => ⟨h.1.trans ?_, h.2⟩
  have hk : ∀ j, Le j (T 0 k) k := fun j => Le.measure_singleton_eq_zero (le_iterate 0 k)
  have hc : ∀ a ≤ 8 * k, Le 1 (T 0 k) a := fun a u => (Le.mul Le.exists_exponential_counting_parameters (hk 0)).hei_100 u
  have hd : Le 4 (T 0 k) (k ^ c + k) := ((hk 1).pow (hc c (by omega))).add (hk 3)
  exact flat_local_transfer_1 8 0 (((hd.pow ((hc c' (by omega)).mono (k := 4))).mul (hd.mono (k := 6))).add (hd.mono (k := 7)))

theorem exists_places_discriminant_bound : kronecker_local_valuation_condition := fun M κ δ D k G ok => by
  obtain ⟨L₁, _, _, _, x₁, h₁⟩ := ValuedFieldExtensions_6.D.exi_109 D.prime
  have hx := DeterminantSemiInvariant.annihilator_up.trans h₁
  have sum_vanishes_iff_on_uniqueness_sets := DeterminantSemiInvariant.adjoin_eq_top_of_tower (k := base_field) (x := x₁)
  generalize DeterminantSemiInvariant.up base_field x₁ = x at hx sum_vanishes_iff_on_uniqueness_sets
  obtain ⟨l, xl⟩ := eventually_map_ne_zero ok hx
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, xl⟩
  have hh : Hom (eval_eq_zero_of_mapped_theta_vanishing base_field x) := hx.symm ▸ D.hom
  obtain ⟨Δ, d1, d0, h⟩ := exists_valuation_controlled_denominator ok hx sum_vanishes_iff_on_uniqueness_sets
  obtain ⟨e, e1, e0⟩ : ∃ e ∈ Finset.range (Δ.totalDegree + 1), aeval x (homogeneousComponent e Δ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine ⟨e, (Finset.mem_range_succ_iff.1 e1).trans d1, homogeneousComponent e Δ, fun m => e0 (hx.ge m),
    homogeneousComponent_isHomogeneous _ _, fun L _ _ y a hy m v => ?_⟩
  obtain ⟨ψ, hψ⟩ := sum_vanishes_iff_on_uniqueness_sets.exists_alg_hom_of_equal_relations (hy.trans hx.symm)
  obtain rfl : (fun i => ψ (x i)) = y := funext hψ
  obtain ⟨b, rfl⟩ : ∃ b, ψ b = a := let ⟨P, Q, u⟩ := (mem_adjoin_range_iff base_field _ a).1 m
    ⟨aeval x P / aeval x Q, by rw [map_div₀, comp_aeval_apply x ψ, comp_aeval_apply x ψ, u]⟩
  have hb := DeterminantSemiInvariant.mem_of_alg_hom_mem (j := 1) ψ x0 fun O o => (v O o).trans_eq (pow_one _).symm
  obtain ⟨A, s⟩ := h b fun O o => (DeterminantSemiInvariant.sum_smul_div_pow_mem x0 hb O o).imp fun j t => t.trans_eq (congrArg _ (pow_one _))
  have := DeterminantSemiInvariant.pairing_polynomial_eq_const_mul (x := x) (G := A) (H := Δ * X l) (β := b / x l)
    ((Set.finite_singleton (0 : base_field)).infinite_compl.image (algebraMap base_field _).injective.injOn) (by
      rintro _ ⟨c, c0, rfl⟩
      obtain ⟨f, hf⟩ := sum_vanishes_iff_on_uniqueness_sets.eval_weighted_homogeneous_scale hh c0
      have := congrArg f s
      rw [map_mul, comp_aeval_apply x f, comp_aeval_apply x f, funext hf, sum_vanishes_iff_on_uniqueness_sets.map_homogeneous_eq_pow_mul hh xl f ((map_ne_zero _).2 c0) hf hb] at this
      rw [← this, map_mul, aeval_X, pow_one, mul_left_comm (b / x l), mul_left_comm (b / x l), div_mul_cancel₀ _ xl])
  have ce : homogeneousComponent (e + 1) (Δ * X l) = homogeneousComponent e Δ * X l := by
    rw [← coeff_eq_homogeneous_component, ← coeff_eq_homogeneous_component, map_mul, homogeneous_expansion_eq (isHomogeneous_X _ l), ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]
  refine ⟨homogeneousComponent (e + 1) A, homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← comp_aeval_apply x ψ, ← comp_aeval_apply x ψ, ← map_mul, ← DeterminantSemiInvariant.coeff_eq_aeval_homogeneous_component A, this, Polynomial.coeff_C_mul, DeterminantSemiInvariant.coeff_eq_aeval_homogeneous_component, ce,
    map_mul (aeval x), aeval_X, mul_left_comm, div_mul_cancel₀ _ xl]

end
end ValuedPolynomialAlgebra.IntegralPolynomialExtensions_1
