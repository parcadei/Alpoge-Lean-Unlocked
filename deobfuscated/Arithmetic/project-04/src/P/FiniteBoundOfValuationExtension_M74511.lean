import P.EtaleSolutionProductRatio_M43977
import P.MapPowAndAevalOfMapMulRight_M81997
import P.GenericPointDegreeComparison_M31236
set_option autoImplicit false

open Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

namespace UniformBounds_1.FieldArithmetic_3

theorem finite_bound_of_valuation_extension (algebraic_descent_of_valuation_tests : UniformBounds_1.valuation_extension_hypothesis_7) (ch : UniformBounds_1.valuation_subring_cover_condition) : UniformBounds_1.even_theta_relations_compatibility_1 := by
  intro F K _ _ _ _ fg κ _ _ y D exists_valuation_comparison_family m m0 a a0 n g hg
  obtain ⟨Z₀, int_109⟩ := id fg
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := ValuationSubmoduleCriteria.valuation_cover_of_finite_family (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × (Fin l → ℤ))
    (fun O _ _ _ s => DifferentialGenerators.valuation_prod_le_filtered_prod O s) (fun u => ScaledLaurentMonomialData (Option.elim · 1 u.2.1) a 1 u.2.1 u.2.2.1 u.2.2.2 ∧ eval_complexity_bound D u.2.2.1 ≠ 0)
    (fun u => range u.2.1 ∪ range fun j => g j / eta_100 D u.2.1 u.2.2.1 ^ m) (fun _ => (finite_range _).union (finite_range _)) (fun O o => by
      obtain ⟨v, wed_100, k⟩ := ValuationSubmoduleCriteria.exists_integral_tuple_of_valuation_bounds O (eval_complexity_bound D) g fun j => algebraic_descent_of_valuation_tests F K fg κ y D exists_valuation_comparison_family m m0 _ (mem_valuation_submodule_iff.1 (hg j)) O o
      obtain ⟨l, e, h, δ, c, eva_101, eventually_eq_of_equal_invariants, q⟩ := ch F K fg κ y D exists_valuation_comparison_family O o a a0 v wed_100
      exact ⟨⟨l, e, h, δ⟩, ⟨c, eventually_eq_of_equal_invariants⟩, union_subset (range_subset_iff.2 eva_101) (range_subset_iff.2 (k _ q))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 spe_100 using fun i => ValuationSubmoduleCriteria.generic_point_degree_comparison (hL i) (u i).2.1
  choose δ hδ using fun i => spe_100 i (u i).2.2.2
  refine ⟨M, x, (insert_subset_insert subset_union_left).trans h1, top_le_iff.1 (int_109.ge.trans (IntermediateField.adjoin.mono _ _ _
    ((subset_union_right.trans (subset_insert _ _)).trans h1))), b, L, X, e, fun i => (u i).2.2.1, δ, fun i => ?_, h3⟩
  obtain ⟨⟨c, eventually_eq_of_equal_invariants⟩, x0, t⟩ := h2 i
  refine ⟨⟨⟨x0, fun j => ?_⟩, ⟨mul_one (X i) ▸ t 1 (.inl rfl), fun j => t _ (insert_subset_insert subset_union_left (e1 i j))⟩,
    c.mon.1.trans (hδ i), fun r => ?_⟩, eventually_eq_of_equal_invariants, fun j => ?_⟩
  · rcases e1 i j with z | ⟨r, z⟩
    · exact z ▸ one_ne_zero
    · exact z ▸ c.ne.2 r
  · obtain ⟨A, hA⟩ := c.mon.2 r
    exact (spe_100 i A).imp fun _ z => hA.trans z
  · rw [mul_div_assoc, eta_100, e2]
    exact t _ (.inr (.inr ⟨j, rfl⟩))

end UniformBounds_1.FieldArithmetic_3
