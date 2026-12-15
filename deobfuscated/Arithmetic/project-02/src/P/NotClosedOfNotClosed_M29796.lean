import P.Curves_M28213

open Set w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition

variable {k d n : ℕ}

private lemma not_closed_of_not_closed (hW : finite_norm_bound_2) (hF : card_eq_iff_closed) (Q : NormalLevelSubgroup k (d + 2)) (u : Num_100 k (d + 2))
    (v : Fin k) : ¬Closed_1 (Q.ε u) .univ v := by
  intro wed_100
  have h_loc_4060 : edge_family_condition (Q.ε u) := (Q.edges u).1
  have szp_100 : ∀ w, Closed_1 (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := h_loc_4060.2 v w
    obtain ⟨n, hn, hn1⟩ := wed_100
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have h_loc_13220 : paired_branch_step (Q.ε u) v (card_le_of_derivative_lower_bound .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (card_le_of_derivative_lower_bound .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (card_le_of_derivative_lower_bound .univ ^ n)).1 (card_le_of_derivative_lower_bound .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (card_le_of_derivative_lower_bound .univ ^ m)).1 (card_le_of_derivative_lower_bound .univ ^ n)).2
    rw [h_loc_13220, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ h_loc_4060.1).2 szp_100
  have hc : 0 < selected_edge_count (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold selected_edge_count
    have : Nonempty (Quot fun v w => paired_branch_step (Q.ε u) v (card_le_of_derivative_lower_bound (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.prime_matrix_condition_of_siegel_geometry
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma exists_projection_preserving_paired_branch (hE : finite_filter_condition) (Q : ExtendedRootCoordinates k d n) (u : InvariantPairApproximation k (d + 2) n) :
    ∃ π : Order.DirectionalValuationData (d + n + 2) →* Order.DirectionalValuationData (d + 2),
      (∀ S, π (card_le_of_derivative_lower_bound S) = card_le_of_derivative_lower_bound {i | Q.j u i ∈ S}) ∧
      ∀ v g, paired_branch_step (Q.ε u.has_100) v (π g) = paired_branch_step (Q.ε' u) v g ∧
        exists_real_invertible_intertwiner (Q.ε u.has_100) v (π g) = π (exists_real_invertible_intertwiner (Q.ε' u) v g) := by
  obtain ⟨π, _σ, h_arg_14835, h_arg_1694, nonvanishing_on_closed_ball_of_frequently, wed_100⟩ := hE d (d + n) (Fin k) (Q.j u) (Q.ε u.has_100) (Q.ε' u) (Q.extend u)
  exact ⟨π, nonvanishing_on_closed_ball_of_frequently, fun v g => (wed_100 v).1 g⟩

open Classical in
theorem finite_index_condition_21 : core_criterion := by
  intro exists_bounded_integral_vectors finite_filter_laws analytic_result_eq k d n Q
  refine ⟨?_, fun u => ?_⟩
  · have hQ := (analytic_result_eq k (d + 2) n (d + n + 2) Q.pos (by omega)).1
    refine continuous_induced_rng.2 ?_
    have heq : (Subtype.val ∘ Q.all) = (mem_and_valuation_lt_one_of_specialization (d + n + 2)) ∘ Subtype.val := by
      funext u
      exact Q.all_eq u
    rw [heq]
    exact (continuousOn_univ.mp hQ.continuousOn).comp continuous_subtype_val
  obtain ⟨π, nonvanishing_on_closed_ball_of_frequently, hπ⟩ := exists_projection_preserving_paired_branch finite_filter_laws.erase Q u
  have h_loc_4060 : edge_family_condition (Q.ε u.has_100) := (Q.edges u.has_100).1
  have huniv : π (card_le_of_derivative_lower_bound .univ) = card_le_of_derivative_lower_bound .univ := by
    rw [nonvanishing_on_closed_ball_of_frequently]
    congr 1
    ext i
    simp
  have eva_108 : ∀ v, ¬Closed_1 (Q.ε u.has_100) .univ v :=
    not_closed_of_not_closed exists_bounded_integral_vectors.group_bound_data.translation_bound_of_steps exists_bounded_integral_vectors.group_bound_data.system_condition Q.toNormalLevelSubgroup u.has_100
  refine ⟨fun v w => ?_, fun v => ⟨eva_108 v, ?_⟩, fun a b h v hadm => ?_⟩
  · obtain ⟨m, hm⟩ := h_loc_4060.2 v w
    exact ⟨m, by rw [← (hπ v _).1, map_pow, huniv, hm]⟩
  · rintro ⟨m, hm0, hm⟩
    exact eva_108 v ⟨m, hm0, by rw [← huniv, ← map_pow, (hπ v _).2, hm, map_one]⟩
  · have hM := (Q.edges u.has_100).2.2 a b h v hadm
    refine hM.trans ?_
    rw [← (hπ v _).1, nonvanishing_on_closed_ball_of_frequently]
    congr 2
    ext i
    simp [OrderedRootData.at, Q.branch u i]

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
