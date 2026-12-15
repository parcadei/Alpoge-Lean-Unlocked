module
public import P.CompactChartDensityGluing_M69642
public import P.SubspaceDegree_M33392
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import P.PadicMultisetWeight_M72080

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.weighted_atlas_transform

theorem exists_nonnegative_rank_decomposition {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = Fin_101.eta_100 (E.map_product_le_add_degree_1 e e) - Fin_101.eta_100 (E.map_111 e) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.local_matrix_error ℓ (binary_monomial_row p e) (E.map_111 e) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have key : ∀ m : Multiset (Fin k), ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = Fin_101.eta_100 (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1)) - Fin_101.eta_100 (E.map_111 (d + 1)) ∧
      E.map_111 (d + 1) ≤ multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))).map (binary_monomial_row p (d + 1)))
          ((A.disjoint_average_norm_dist_bounds ℓ (E.map_111 (d + 1))).map (binary_monomial_row p (d + 1))) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      refine ⟨0, fun _ => le_rfl, ?_, ?_, fun ℓ => ?_⟩
      · simp [multiset_indexed_subspace_zero]
      · rw [multiset_indexed_subspace_zero]
      · simp
    | cons v m ih =>
      obtain ⟨c, hc0, hcs, hle, hrel⟩ := ih
      have hei_103 : multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1) ≤ multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1) :=
        multiset_indexed_subspace_le_cons E.toData_1 (by omega) v
      have hlg := Fin_101.ratio_multiplier_mono hei_103
      set Δ : ℝ := Fin_101.eta_100 (multiset_indexed_subspace E.toData_1 (d + 1) (v ::ₘ m) (d + 1)) -
        Fin_101.eta_100 (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1)) with hΔ
      have h_ne_zero_829 : 0 ≤ Δ := by rw [hΔ]; linarith
      refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, hle.trans hei_103, fun ℓ => ?_⟩
      · show 0 ≤ c w + (if w = v then Δ else 0)
        split_ifs <;> linarith [hc0 w]
      · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ v)), hΔ]
        ring
      · have exists_square_parameter_configuration := padic_multiset_weight E hp hoff ℓ d v m
        have hb01 := ((A.disjoint_average_norm_dist_bounds ℓ).monotone hei_103)
        have h_loc_8978 := ((A.disjoint_average_norm_dist_bounds ℓ).monotone hle)
        have hsplit := RelativeSubmoduleMeasure.rel_eq_sup_add_inf (A.pl ℓ).T.toRelativeSubmoduleMeasure
          (int_102.Sub.map_monomial_1 (binary_monomial_row p (d + 1)) (h_loc_8978.trans hb01))
          ((A.disjoint_average_norm_dist_bounds ℓ (multiset_indexed_subspace E.toData_1 (d + 1) m (d + 1))).map (binary_monomial_row p (d + 1)))
        rw [sup_eq_left.2 (int_102.Sub.map_monomial_1 _ hb01), sup_eq_right.2 (int_102.Sub.map_monomial_1 _ h_loc_8978),
          inf_eq_right.2 (int_102.Sub.map_monomial_1 _ hb01), inf_eq_left.2 (int_102.Sub.map_monomial_1 _ h_loc_8978)] at hsplit
        rw [hsplit]
        have hsum : ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * (c w + if w = v then Δ else 0) =
            (padicValInt ℓ (E.u v p) : ℝ) * Δ + ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * c w := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
            Finset.mem_univ, ite_true]
          ring
        rw [hsum]
        exact ENNReal.ofReal_add_le.trans (add_le_add exists_square_parameter_configuration (hrel ℓ))
  obtain ⟨c, hc0, hcs, -, hrel⟩ := key (index_multiset E.toData_1)
  rw [index_multiset_subspace_eq E.toData_1 (by omega)] at hcs hrel
  refine ⟨c, hc0, hcs, fun ℓ => (hrel ℓ).trans ?_⟩
  unfold DenseRationalPlaceSystem.local_matrix_error
  apply RelativeSubmoduleMeasure.rel_monotone_left (A.pl ℓ).T.toRelativeSubmoduleMeasure
  calc (A.disjoint_average_norm_dist_bounds ℓ (E.map_product_le_add_degree_1 (d + 1) (d + 1))).map (binary_monomial_row p (d + 1))
      ≤ A.disjoint_average_norm_dist_bounds ℓ ((E.map_product_le_add_degree_1 (d + 1) (d + 1)).map (cast_int_matrix ℚ (binary_monomial_row p (d + 1)))) := A.local_subspace_map ℓ _ _
    _ = A.disjoint_average_norm_dist_bounds ℓ ((E.map_111 (d + 1)).map (cast_int_matrix ℚ (binary_monomial_row p (d + 1)))) := by
      rw [PrimeMatrixConstructions.cast_binary_monomial_row, ← E.fiber_eq_map_binary_monomial_1 (d + 1) hoff.1, E.fiber_eq_map_binary_monomial (d + 1) hoff]

end com_125
