import P.ModelLiftingPrinciples_M55303

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry Module Height witt_homogeneous_certificate

theorem scheme_geometry_principle : effective_bound_condition := by
  intro Γ exists_chart_for_parameter_fiber Φ n N f exists_valuation_comparison_family
  obtain ⟨ν, P, cover⟩ := Γ.polynomial_reconstruction_1 Φ.toSchemeFamilyOverRationals
  choose c hc using fun j l => exists_chart_for_parameter_fiber Φ (P j).toAnalyticLocalSection ((P j).u l) n N f exists_valuation_comparison_family
  refine ⟨∑ j, ∑ l, c j l, fun E L _ _ _ _ q W p z G a α modular_condition_of_integrality pl _ val => ?_⟩
  obtain ⟨j, m⟩ := TopologicalSpace.Opens.mem_iSup.1 (cover.ge (Set.mem_univ (combine_projector_height_bounds q)))
  have e : Φ.π (combine_projector_height_bounds q) = combine_projector_height_bounds (p 0 ≫ Φ.π) :=
    (congrArg combine_projector_height_bounds modular_condition_of_integrality.tangent_finrank_eq_trdeg_of_adjoin_eq_top.1).trans (congrArg (p 0 ≫ Φ.π) (Subsingleton.elim (α := Spec (.of E)) _ _))
  obtain ⟨g, scaled_observable_preserves_invariant_tensors, b⟩ := ((P j).smooth _ ((P j).le m)).1 (e.symm ▸ modular_condition_of_integrality.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2.2.2)
  obtain ⟨φ, hφ⟩ := ((Γ.homogeneous_scheme_condition _ (P j).U L).1 q).1 m
  let ψ : (P j).B →+* L := φ
  have k : ψ (algebraMap (P j).A (P j).B g) ≠ 0 :=
    (hφ _).2.2 ((Scheme.basicOpen_appLE Φ.π _ _ (P j).le g).ge ⟨m, b⟩)
  rw [(P j).eq' g scaled_observable_preserves_invariant_tensors, map_sum] at k
  obtain ⟨l, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  rw [map_mul] at k
  exact (hc j l E L q W p z G a α modular_condition_of_integrality pl ((hφ _).2.1 (right_ne_zero_of_mul k)) val).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Finset.single_le_sum
      (f := fun j => ∑ l, c j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) (add_nonneg (add_nonneg (Finset.sum_nonneg
        fun _ _ => zero_le_logHeight₁ _) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)) (Nat.cast_nonneg _)))

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
