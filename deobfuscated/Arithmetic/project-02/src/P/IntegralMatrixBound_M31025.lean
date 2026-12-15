import P.GaloisDimensionEq_M04669

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem h_arg_3240.split (la : matrix_integrality_condition_2) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (X : Frame k F) (n : ℤ) (f q : F) : exists_simple_lie_retract X n (exists_finite_valuation_test X f) q + exists_simple_lie_retract X n (exists_finite_valuation_test X f) q =
      exists_simple_lie_retract X n (exists_finite_valuation_test X 1) (exists_simple_lie_retract X n (exists_finite_valuation_test X (X.x * f)) q) - exists_simple_lie_retract X n (exists_finite_valuation_test X (X.x * f)) (exists_simple_lie_retract X n (exists_finite_valuation_test X 1) q) +
        (exists_simple_lie_retract X n (exists_finite_valuation_test X f) (exists_simple_lie_retract X n (exists_finite_valuation_test X X.x) q) - exists_simple_lie_retract X n (exists_finite_valuation_test X X.x) (exists_simple_lie_retract X n (exists_finite_valuation_test X f) q)) := by
  rw [(la k F X).2.2.1, (la k F X).2.2.1]
  simp [exists_simple_lie_retract, X.hD]
  ring

theorem integral_matrix_bound_1 : matrix_integrality_condition_3 := by
  intro cl co la definable_eq cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.field_identity_eq
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : Place_1 k F → F, (∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.exists_bounded_homogeneous_reduction := by
    refine ⟨fun P => if P ∈ D then z P else P.exists_bounded_homogeneous_reduction, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.rec_101 cl.algebraic_extension_condition_3
  let α : F → Place_1 k F → ℤ → k := fun g P i => P.exists_nonzero_coeff_expansion (z' P) i (g * X.D (z' P))
  refine ⟨(automorphy_factor_action (α 1) (α (X.x * f)) + automorphy_factor_action (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT auxiliary_polynomial_substitution_1 using hT
  have := definable_eq k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [hq.2, mem_place_ring_iff cl, hG], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, fun v => ?_⟩
    (auxiliary_polynomial_substitution_1 f) (auxiliary_polynomial_substitution_1 1) (auxiliary_polynomial_substitution_1 X.x) (auxiliary_polynomial_substitution_1 (X.x * f)) (LinearMap.ext fun g => by simpa [hT] using h_arg_3240.split la X n f g)
    (fun P i hi => ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi) ⟨m, fun i => ?_, ?_⟩
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (mem_place_ring_iff cl).1 (he x hx j).1 P) _
        (by rw [polynomial_family_relation_of_det_bound]; omega)
  · obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by simp [h, hQ])⟩
  · by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  · rw [hT]
    refine (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx]
  · refine hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx, hT]

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
