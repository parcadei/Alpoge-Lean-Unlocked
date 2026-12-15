import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace number_field_height_bound_holds

theorem map_four_term_expression_1 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    four_term_expression (fun i => f (u i)) = f (four_term_expression u) := by
  simp only [four_term_expression, theta_quartic_addition_formula, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem pair_coordinates_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : R × R) :
    exists_bounded_integral_realization (f P.1, f P.2) = fun i => f (exists_bounded_integral_realization P i) := by
  funext i
  fin_cases i <;> simp [exists_bounded_integral_realization, map_ofNat]

end number_field_height_bound_holds

theorem number_field_height_bound_holds : number_field_height_bound_condition := by
  intro h_loc_2915 h_arg_9613 F _ _
  obtain ⟨d, has_matrix_derivative_at_ratio, hd⟩ := h_arg_9613
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  set R : Set (AlgebraicClosure F) := {x | (d.map (algebraMap ℚ (AlgebraicClosure F))).IsRoot x}
    with hR
  have h_loc_22674 : R.Finite := Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero has_matrix_derivative_at_ratio)
  set T : Set (AlgebraicClosure F) :=
    ⋃ x ∈ R, {y | (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + x + 2)).IsRoot y} with hT
  have h_finite_34 : T.Finite := h_loc_22674.biUnion fun x _ =>
    Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero two_pos _)
  apply Set.Finite.of_finite_image (f := fun u : Fin 4 → F => fun i => f (u i))
  · apply ((h_loc_22674.prod h_finite_34).image exists_bounded_integral_realization).subset
    rintro _ ⟨u, ⟨h3, hsum, h_ne_88, hnot⟩, rfl⟩
    have hs : ∑ i, f (u i) = 0 := by rw [← map_sum, hsum, map_zero]
    have ho : four_term_expression (fun i => f (u i)) = 0 := by
      rw [number_field_height_bound_holds.map_four_term_expression_1, h_ne_88, map_zero]
    obtain ⟨c, hc | ⟨P, hP, h_loc_21733⟩⟩ := (h_loc_2915 (AlgebraicClosure F) _).1 ⟨hs, ho⟩
    · exfalso
      have h := congrFun hc 3
      simp [h3] at h
    · have hc1 : c = 1 := by
        have h := congrFun h_loc_21733 3
        simp [h3, exists_bounded_integral_realization, map_ofNat] at h
        exact h
      subst hc1
      rw [one_smul] at h_loc_21733
      have hPc : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
      have scaled_root_bound : P.1 ∈ R := by
        by_contra hnr
        have eva_108 : Polynomial.aeval P.1 d ≠ 0 := by
          rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        obtain ⟨hx, hy⟩ := hd (AlgebraicClosure F) f.fieldRange P hP eva_108
          (fun i => by rw [← congrFun h_loc_21733 i]; exact RingHom.mem_fieldRange_self f (u i))
        obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 hx
        obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 hy
        apply hnot
        refine ⟨(x, y), ?_, ?_⟩
        · apply f.injective
          show f (y ^ 2) = f (x ^ 3 + x + 2)
          simp only [map_pow, map_add, map_ofNat, hx, hy]
          exact hPc
        · funext i
          apply f.injective
          have h := congrFun (number_field_height_bound_holds.pair_coordinates_map f (x, y)) i
          simp only at h
          rw [← h, hx, hy]
          exact (congrFun h_loc_21733 i).symm
      refine ⟨P, ⟨scaled_root_bound, ?_⟩, h_loc_21733.symm⟩
      rw [hT, Set.mem_iUnion₂]
      exact ⟨P.1, scaled_root_bound, by simp [Polynomial.IsRoot, hPc]⟩
  · intro u _ v _ h
    funext i
    exact f.injective (congrFun h i)

end w_arith.PlaneOctic_1
