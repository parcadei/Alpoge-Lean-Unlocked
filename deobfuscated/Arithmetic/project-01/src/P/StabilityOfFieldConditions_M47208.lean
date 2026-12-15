import P.RadicalModuleHypotheses_M20782
import P.JacobianKernelCriterion_M19223

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces_1

namespace ProjectiveVarieties_1

theorem stability_of_field_conditions : RadicalModuleHypotheses → bounded_sum_intermediate_field_condition → bounded_sum_dedekind_extension_condition → nilpotent_eq_zero_of_transform_eq_zero → dedekind_domain_field_condition_2 → matrix_annihilator_diagonal_nilpotent_split → Stab := by
  intro exists_map_of_projective_relations fl sf hu ht hj s N d
  obtain ⟨q₁, p₁, hu⟩ := hu s N d
  obtain ⟨q₂, p₂, ht⟩ := ht s N d
  refine ⟨q₁ * q₂, Nat.mul_pos p₁ p₂, ?_⟩
  intro n a b k _ F hq ha hd hF h0 hM
  let E := AlgebraicClosure k
  have h_loc_22238 : ((q₁ * q₂ : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap k E)]
    exact (map_ne_zero _).2 hq
  rw [Nat.cast_mul] at h_loc_22238
  have mm := (exists_map_of_projective_relations.matrix_action_on_polynomial s N k F).2.2.2.2.2.1 E (algebraMap k E)
  have hF' : matrix_polynomial_degree_bound d (map (algebraMap k E) F) := mm.2.2.2.2 d hF
  have f1 : valuation_polynomial_bounds n d a b ⊤ F := ((fl s N n d a b k ⊤ F hF).1 h0).2 hM
  have f2 : valuation_polynomial_bounds n d a b ⊤ (map (algebraMap k E) F) :=
    ((fl s N n d a b k ⊤ F hF).2.2 f1).2.2 E ⊤ (by
      ext x
      simp [ValuationSubring.mem_comap])
  have hY : ∀ Y : Matrix (Fin N) (Fin N) E, transform_matrix_polynomial Y (map (algebraMap k E) F) = 0 → Y = 0 := by
    intro Y hY
    obtain ⟨g, y, Z, int_109, rfl, h1, h2⟩ := hj s N d E _ Y hF' hY
    have hG : matrix_polynomial_degree_bound d (matrix_action_on_polynomial g.val (map (algebraMap k E) F)) := ((exists_map_of_projective_relations.matrix_action_on_polynomial s N E _).2.2.2.1 d hF').1 g.val
    have map_ring_bifiltration_exp_mul_exp := ((fl s N n d a b E ⊤ _ hF').2.2 f2).2.1 1 g (map_one _) fun i j =>
      ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
    rw [C_1, one_mul] at map_ring_bifiltration_exp_mul_exp
    have hT : ultrafilter_bounded (matrix_action_on_polynomial g.val (map (algebraMap k E) F)) := by
      intro K _ _ O _ h hO hh i j
      have hK := ((exists_map_of_projective_relations.matrix_action_on_polynomial s N E _).2.2.2.2.2.1 K (algebraMap E K)).2.2.2.2 d hG
      have lie_bracket_matrix_intertwine := ((fl s N n d a b E ⊤ _ hG).2.2 map_ring_bifiltration_exp_mul_exp).2.2 K O (by
        ext x
        exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => hO x⟩)
      have bracket_eq_zero_of_fixed := ((fl s N n d a b K O _ hK).2.2 lie_bracket_matrix_intertwine).1
      refine ((sf s N n d a b K O _ 1 h ha hd hK lie_bracket_matrix_intertwine ?_).2 rfl i j).1
      rw [Units.val_one, C_1, one_mul, hh]
      exact bracket_eq_zero_of_fixed
    rw [hu E _ Z (left_ne_zero_of_mul h_loc_22238) hG hT int_109 h2, ht E _ y (right_ne_zero_of_mul h_loc_22238) hG hT h1]
    simp
  refine PolynomialIndependence_6.jacobian_kernel_criterion (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff α) fun y hy => ?_
  funext q
  have h1 : transform_matrix_polynomial (Matrix.of fun i j => y (i, j)) F = 0 := eq_zero_iff.2 fun α =>
    ((exists_map_of_projective_relations.matrix_action_on_polynomial s N k F).2.2.2.2.2.2.1 (Matrix.of fun i j => y (i, j)) (fun _ => α) q).trans (hy α)
  have h2 := hY _ (by rw [← mm.2.1, h1, map_zero])
  exact (map_eq_zero (algebraMap k E)).1 (congrFun (congrFun h2 q.1) q.2)

end ProjectiveVarieties_1
