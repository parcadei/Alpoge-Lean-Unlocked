import P.ValuationOperatorBounds_M03121

noncomputable section

namespace w_arith.LevelSeven_1.Field

open Classical MvPolynomial w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1.ExplicitInequalities_1 IntermediateField NumberField Height Module
open IsDedekindDomain ValueGroupArithmetic

namespace finite_prefix_permutation

variable {E M : Type} [Field E] [Field M] (i : E →+* M)

theorem total_degree_map_le_2 (P : MvPolynomial (Fin 2) E) : (map i P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset i P)

theorem map_matrix_up (f : Polynomial ℤ) : map i (up f E) = up f M := by
  unfold up
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

theorem aeval_map_equiv (r : Polynomial E) :
    map i (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) E) r) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) M) (r.map i) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial k a => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

theorem map_linear_fraction_generators_1 (c : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    map i (polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) j : MvPolynomial (Fin 2) E) = polynomial_expression_bound_map_of_monomials c 1 (X 0) (X 1) j := by
  simp [polynomial_expression_bound_map_of_monomials]

theorem affine_relations_map_1 (n : ℕ) (Q : E → Prop) (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q))
    {P : MvPolynomial (Fin 2) E} (h : AffineRelationSystem n E Q P) : AffineRelationSystem n M Q' (map i P) :=
  ⟨(total_degree_map_le_2 i P).trans h.1, fun m => by rw [coeff_map]; exact hQ _ (h.2 m)⟩

theorem tensor_valuation_set_map (n : ℕ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) E) (Q : E → Prop)
    (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q)) (P : MvPolynomial (Fin 2) E)
    (h : w_arith.LevelSeven_1.Field.tensor_valuation_set n f Φ Q P) :
    w_arith.LevelSeven_1.Field.tensor_valuation_set n f (map i Φ) Q' (map i P) := by
  obtain ⟨h0, r, hr, hd⟩ := h
  refine ⟨affine_relations_map_1 i n Q Q' hQ h0, fun j => (r j).map i, fun j => ?_, ?_⟩
  · rw [← aeval_map_equiv]; exact affine_relations_map_1 i n Q Q' hQ (hr j)
  · have := map_dvd (MvPolynomial.map i) hd
    simpa only [map_add, map_sum, map_mul, map_pow, aeval_map_equiv, map_matrix_up] using this

end finite_prefix_permutation

theorem finite_prefix_permutation : FinitePrefixPermutation := by
  intro n c f E M _ _ i Φ Q Q' hQ hc
  obtain ⟨π, g, h, A, U, r, integral_function_subring, hW, hE, hA, hU, exists_weighted_homogeneous_monic_relation, h_monic_17, hr, h1, h2, h3, h4⟩ := hc
  refine ⟨map i π, map i g, map i h, map i A, map i U, r.map i,
    fun a b d => map i (integral_function_subring a b d), ?_⟩
  have monodromy_sup := finite_prefix_permutation.tensor_valuation_set_map i n f Φ Q Q' hQ
  refine ⟨?_, fun a b d => monodromy_sup _ (hE a b d), finite_prefix_permutation.affine_relations_map_1 i n Q Q' hQ hA,
    finite_prefix_permutation.affine_relations_map_1 i n Q Q' hQ hU,
    lt_of_le_of_lt (Nat.add_le_add_right (finite_prefix_permutation.total_degree_map_le_2 i A) _) exists_weighted_homogeneous_monic_relation, h_monic_17.map i, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> exact monodromy_sup _ (hW _ (by simp))
  · rw [← finite_prefix_permutation.aeval_map_equiv]; exact finite_prefix_permutation.affine_relations_map_1 i n Q Q' hQ hr
  · simpa only [map_sub, map_mul, finite_prefix_permutation.aeval_map_equiv] using map_dvd (map i) h1
  · simpa only [map_sub, map_mul, map_pow, finite_prefix_permutation.map_matrix_up] using map_dvd (map i) h2
  · simpa only [map_sub, map_mul, map_pow, map_sum, finite_prefix_permutation.map_matrix_up] using map_dvd (map i) h3
  · intro j a
    obtain ⟨h_loc_20182, h_loc_1004⟩ := h4 j a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · simpa only [map_sub, map_mul, map_pow, finite_prefix_permutation.map_matrix_up, finite_prefix_permutation.map_linear_fraction_generators_1]
        using map_dvd (map i) (h_loc_20182 ha).1
    · simpa only [map_sub, map_mul, map_pow, map_add, finite_prefix_permutation.map_matrix_up, finite_prefix_permutation.map_linear_fraction_generators_1]
        using map_dvd (map i) (h_loc_20182 ha).2
    · simpa only [map_sub, map_mul, map_pow, finite_prefix_permutation.map_matrix_up] using map_dvd (map i) h_loc_1004

end w_arith.LevelSeven_1.Field
