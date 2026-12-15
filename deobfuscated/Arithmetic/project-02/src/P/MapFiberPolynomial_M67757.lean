module
public import P.ExistsPeriodEndomorphism_M25620
public import P.CompatibleSectionValueComp_M87185
public import P.DisjointConjugateSupports_M50570

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace WeightedTranslationFamily

variable {s : WeightedBasisData} {d : ℕ} {Ω : Type} (V : WeightedTranslationFamily s d Ω)

abbrev fiber_projection (o : Ω) : V.dedekind_fiber →+* (V.X o).exists_seq_lift_with_algebraic_extension :=
  (algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension).comp (V.value_1 o)

theorem map_fiber_polynomial (o : Ω) (p : V.dedekind_fiber[X][Y]) :
    p.map (mapRingHom (V.fiber_projection o)) =
      (p.map (mapRingHom (V.value_1 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

end WeightedTranslationFamily

namespace LocalHeightFamily

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type}

theorem exists_local_height_coordinates (hs : s.SeparatedBasisData) (V : LocalHeightFamily hT s d Ω) :
    ∃ (x : s.σ.ChartCoefficientIndex → V.dedekind_fiber) (y : s.β.RootVariable → V.dedekind_fiber)
      (AffineLieMorphism : ∀ k : ValuationUnitChart s.σ.g, Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → degree_polynomial_data (k.1 * s.σ.eight_times_genus_sub_one ^ 2) → V.dedekind_fiber)
      (t : ∀ o, (V.X o).F) (W : s.σ.FilteredRationalSection → ∀ o, (V.X o).K),
      ValuativeRankOneBounds.Core x ∧ PolynomialDegreeParameters.PolynomialIdentityWitness y x ∧ (∀ k, ValuativeRankOneBounds.independent_embedding_ranges x (fun a => s.basis ⟨k, a⟩) (AffineLieMorphism k)) ∧
      (∀ c o, (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c).map (mapRingHom (V.value_1 o)) = (V.C o).G c) ∧
      (∀ o, (PolynomialDegreeParameters.finite_family_polynomial y).map (V.value_1 o) = (V.C o).π) ∧
      (∀ o i, V.value_1 o (PolynomialDegreeParameters.fin_indexed_coefficient y i) = (V.C o).a i) ∧ (∀ o, t o ≠ 0) ∧
      (∀ o i, W (s.basis i) o = V.f o i) ∧ (∀ o c j, W (s.σ.s c j) o = t o • monomial_triple (V.e o) (V.eq_zero_of_grid_vanishing c) j) ∧
      ∀ o c u, u ∉ Set.range s.β.exceptional_coordinate_triple →
        aevalAeval ((V.C o).x_coord c) ((V.C o).affine_y c) ((ValuativeRankOneBounds.auxiliary_variable_polynomial_transform x c u).map (mapRingHom (V.value_1 o))) *
          rat_func_derivation (V.X o).F (V.X o).x ((V.C o).x_coord c) ^ s.σ.wt u =
        W u o * (V.C o).regular_away_from_pole_criterion c ^ (s.σ.wt u * s.σ.eight_times_genus_sub_one) := by
  classical
  obtain ⟨G, -, h_le_351⟩ := V.exists_specialization_equations
  obtain ⟨t, exc_101, denominator_mul_height_le_prod⟩ := V.exists_period_endomorphism
  choose UnitRatioConditions h_le_2560 using fun exists_alg_equiv_of_fixed_values : s.σ.Γ × Fin 3 => V.exists_bivariate_section_lift h_le_351 (by norm_num : 0 < 4) (denominator_mul_height_le_prod exists_alg_equiv_of_fixed_values.1 exists_alg_equiv_of_fixed_values.2)
  choose ScaleDominates h_le_2509 using fun i : chart_finite_index s.σ.g =>
    V.exists_bivariate_section_lift h_le_351 (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1) (V.bounded i)
  have hinj : Function.Injective (Sum.elim (fun exists_alg_equiv_of_fixed_values : s.σ.Γ × Fin 3 => s.σ.s exists_alg_equiv_of_fixed_values.1 exists_alg_equiv_of_fixed_values.2) s.basis) := hs.injective
  obtain ⟨W, hW⟩ : ∃ W : s.σ.FilteredRationalSection → ∀ o, (V.X o).K, W = Function.extend
      (Sum.elim (fun exists_alg_equiv_of_fixed_values : s.σ.Γ × Fin 3 => s.σ.s exists_alg_equiv_of_fixed_values.1 exists_alg_equiv_of_fixed_values.2) s.basis)
      (Sum.elim (fun exists_alg_equiv_of_fixed_values o => t o • monomial_triple (V.e o) (V.eq_zero_of_grid_vanishing exists_alg_equiv_of_fixed_values.1) exists_alg_equiv_of_fixed_values.2) fun i o => V.f o i) 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : s.σ.FilteredRationalSection → V.dedekind_fiber[X][Y], N = Function.extend
      (Sum.elim (fun exists_alg_equiv_of_fixed_values : s.σ.Γ × Fin 3 => s.σ.s exists_alg_equiv_of_fixed_values.1 exists_alg_equiv_of_fixed_values.2) s.basis) (Sum.elim UnitRatioConditions ScaleDominates) 0 := ⟨_, rfl⟩
  have h_le_6269 : ∀ o i, W (s.basis i) o = V.f o i := fun o i => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inr i)) o
  have h_cont_42 : ∀ o c j, W (s.σ.s c j) o = t o • monomial_triple (V.e o) (V.eq_zero_of_grid_vanishing c) j := fun o c j => by
    rw [hW]; exact congrFun (hinj.extend_apply _ _ (Sum.inl (c, j))) o
  have h_loc_14161 : ∀ u, bivariate_total_degree_le_1 (s.σ.wt u * s.σ.eight_times_genus_sub_one ^ 2) (N u) ∧ ∀ o, W u o ∈ (V.X o).exists_etale_factorization_1 (s.σ.wt u) ∧
      (V.X o).ReducedPolynomialRepresentative ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1) ((V.C o).affine_y s.σ.subfield_degree_condition_holds_1)
        ((V.C o).G s.σ.subfield_degree_condition_holds_1) (s.σ.wt u) (W u o) ((N u).map (mapRingHom (V.value_1 o))) := by
    intro u
    by_cases hu : ∃ z, Sum.elim (fun exists_alg_equiv_of_fixed_values : s.σ.Γ × Fin 3 => s.σ.s exists_alg_equiv_of_fixed_values.1 exists_alg_equiv_of_fixed_values.2) s.basis z = u
    · obtain ⟨z, rfl⟩ := hu
      rw [hW, hN, hinj.extend_apply, hinj.extend_apply]
      rcases z with ⟨c, j⟩ | i
      · simp only [Sum.elim_inl, s.σ.weight_eq_four]
        exact ⟨(h_le_2560 (c, j)).1, fun o => ⟨(denominator_mul_height_le_prod c j).mem o, (h_le_2560 (c, j)).2 o⟩⟩
      · simp only [Sum.elim_inr, s.weight_basis]
        exact ⟨(h_le_2509 i).1, fun o => ⟨(V.bounded i).mem o, (h_le_2509 i).2 o⟩⟩
    · rw [hW, hN, Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
      refine ⟨fun i j h => absurd (by simp) h, fun o => ⟨zero_mem _, ⟨by simp, fun i j h => absurd (by simp) h,
        by simp⟩⟩⟩
  have hat := fun o => (V.C o).valuation_cover_of_finite_family (exc_101 o) (fun u => ((h_loc_14161 u).2 o).1) (fun u => ((h_loc_14161 u).2 o).2)
    (fun c j => h_cont_42 o c j)
  have h_ne_zero_1014 : s.σ.filtered_section_condition V.fiber_projection (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).affine_y s.σ.subfield_degree_condition_holds_1)) G N := by
    intro o
    simp only [V.map_fiber_polynomial, h_le_351]
    exact (hat o).1
  have hB : FiberwiseLinearLifting V.fiber_projection := compatible_section_value_comp (fun o => (V.X o).F) V.J (fun o => (V.X o).exists_seq_lift_with_algebraic_extension)
  obtain ⟨π, -, hπ⟩ := compatible_sections_subring.exists_bounded_nonzero_polynomial (fun o => (V.C o).π) s.β.d (fun o => (V.C o).monic.2)
    V.pow_mul_aeval_mem_graded
  have h_loc_11971 : coeff_eq_one_and_nat_degree_le s.β.d π := compatible_sections_subring.section_evaluation_family.projective_coordinate_polynomial_bound fun o => by
    rw [hπ o]; exact (V.C o).monic
  have h_le_6850 := V.fiber_embedding_comp_value hπ (a := fun i => ⟨fun o => (V.C o).a i, V.weighted_phase_mem i⟩) fun o i => rfl
  obtain ⟨x, y, h_loc_9143, h_loc_1534, h_mem_1469, hnum, exists_mvpolynomial_of_bivariate, com_102, h_le_2744⟩ :=
    PolynomialDegreeParameters.exists_local_uniform_crt s.β hs.fil_101 hs.scaled_box_comparison h_ne_zero_1014 hB (fun u => (h_loc_14161 u).1) h_loc_11971.1 h_loc_11971.2 h_le_6850
  have hbasis : ∀ i, s.basis i ∉ Set.range s.β.exceptional_coordinate_triple := fun i ⟨l, hl⟩ => hs.ne l i hl
  have h_loc_2874 : ∀ c j, s.σ.s c j ∉ Set.range s.β.exceptional_coordinate_triple := fun c j ⟨l, hl⟩ => hs.scaled_box_comparison.ne c j l hl
  have hind : ∀ k : ValuationUnitChart s.σ.g, ∃ L : Fin (two_mul_sub_one_mul_pred s.σ.g k.1) → degree_polynomial_data (k.1 * s.σ.eight_times_genus_sub_one ^ 2) → V.dedekind_fiber,
      ValuativeRankOneBounds.independent_embedding_ranges x (fun a => s.basis ⟨k, a⟩) L := by
    intro k
    refine h_le_2744.weighted_section_degree_bound hB (fun a => s.weight_basis ⟨k, a⟩) le_rfl fun o => ?_
    have hδ := left_ne_zero_of_mul_eq_one ((V.C o).mul_coordinate_derivation_eq_one s.σ.subfield_degree_condition_holds_1)
    have hli := linear_independent_algebra_map (V.X o).exists_seq_lift_with_algebraic_extension (V.X o).L
      (V.reduced o k).linearIndependent
    have e : ∀ a, s.σ.local_binary_evaluation V.fiber_projection
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1))
        (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).affine_y s.σ.subfield_degree_condition_holds_1)) (ValuativeRankOneBounds.exists_local_hypersurface_presentation x) o k.1
        (ValuativeRankOneBounds.section_polynomial x (s.basis ⟨k, a⟩)) = algebraMap (V.X o).K (V.X o).L (V.f o ⟨k, a⟩) *
          rat_func_derivation (V.X o).exists_seq_lift_with_algebraic_extension (algebraMap (V.X o).K (V.X o).L ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1))
            (algebraMap (V.X o).K (V.X o).L (V.X o).x) ^ k.1 := by
      intro a
      have hN' := ((h_loc_14161 (s.basis ⟨k, a⟩)).2 o).2
      rw [s.weight_basis, h_le_6269] at hN'
      simp only [ValuativeRankOneBounds.local_binary_evaluation, ValuativeRankOneBounds.bivariate_polynomial_value]
      rw [hnum _ (hbasis _), h_mem_1469, V.map_fiber_polynomial, V.map_fiber_polynomial, h_le_351]
      exact (V.C o).bivariate_eval_map _ hN'
    simp only [e]
    exact hli.map' (LinearMap.mulRight (V.X o).exists_seq_lift_with_algebraic_extension _)
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (pow_ne_zero _ hδ)))
  choose AffineLieMorphism h_finite_79 using hind
  have h_loc_22740 : ∀ o c u, u ∉ Set.range s.β.exceptional_coordinate_triple →
      aevalAeval ((V.C o).x_coord c) ((V.C o).affine_y c) ((ValuativeRankOneBounds.auxiliary_variable_polynomial_transform x c u).map (mapRingHom (V.value_1 o))) *
        rat_func_derivation (V.X o).F (V.X o).x ((V.C o).x_coord c) ^ s.σ.wt u =
      W u o * (V.C o).regular_away_from_pole_criterion c ^ (s.σ.wt u * s.σ.eight_times_genus_sub_one) := by
    intro o c u hu
    have e1 : ∀ c, ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => V.fiber_projection o (x l)) c =
        ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension)) := fun c => by
      rw [ValuativeRankOneBounds.hypersurface_map_eq, h_mem_1469, V.map_fiber_polynomial, h_le_351]
    have e2 : ∀ u, u ∉ Set.range s.β.exceptional_coordinate_triple → ValuativeRankOneBounds.section_polynomial (fun l => V.fiber_projection o (x l)) u =
        ((N u).map (mapRingHom (V.value_1 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension)) :=
      fun u hu => by rw [ValuativeRankOneBounds.section_polynomial, ValuativeRankOneBounds.map_auxiliary_transform, ← ValuativeRankOneBounds.section_polynomial, hnum u hu, V.map_fiber_polynomial]
    have h_loc_19995 : ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => V.fiber_projection o (x l)) =
        fun c => (ValuativeRankOneBounds.exists_local_hypersurface_presentation x c).map (mapRingHom (V.fiber_projection o)) :=
      funext fun c => ValuativeRankOneBounds.hypersurface_map_eq _ _ _
    have h_loc_9570 : ValuativeRankOneBounds.section_polynomial (fun l => V.fiber_projection o (x l)) =
        fun u => (ValuativeRankOneBounds.section_polynomial x u).map (mapRingHom (V.fiber_projection o)) :=
      funext fun u => ValuativeRankOneBounds.map_auxiliary_transform _ _ _ _
    have hA := h_le_2744 o
    rw [← h_loc_19995, ← h_loc_9570] at hA
    have h_loc_1981 := (h_loc_9143.map (V.fiber_projection o)).reconstruct_polynomial_values hA
    have hcs : ∀ c, s.σ.chart_coordinate (algebraMap (V.X o).K (V.X o).L ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).affine_y s.σ.subfield_degree_condition_holds_1))
        (ValuativeRankOneBounds.exists_local_hypersurface_presentation (fun l => V.fiber_projection o (x l))) (ValuativeRankOneBounds.section_polynomial (fun l => V.fiber_projection o (x l))) c =
        s.σ.chart_coordinate (algebraMap (V.X o).K (V.X o).L ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1))
        (algebraMap (V.X o).K (V.X o).L ((V.C o).affine_y s.σ.subfield_degree_condition_holds_1))
        (fun c => ((V.C o).G c).map (mapRingHom (algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension)))
        (fun u => ((N u).map (mapRingHom (V.value_1 o))).map (mapRingHom (algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension))) c :=
      fun c => funext fun j => by
        simp only [ValuativeRankOneBounds.chart_coordinate, ValuativeRankOneBounds.bivariate_polynomial_value]
        rw [e1, e2 _ (h_loc_2874 c j)]
    refine (V.C o).hypersurface_presentation_map_1 h_loc_1981 e1 (fun c => ?_) (fun c => ?_) (e2 u hu) ((h_loc_14161 u).2 o).2 c
      (by rw [ValuativeRankOneBounds.map_auxiliary_transform, V.map_fiber_polynomial])
    · simp only [ValuativeRankOneBounds.x_coord]
      rw [hcs]
      exact (hat o).2.1 c
    · simp only [ValuativeRankOneBounds.affine_y]
      rw [hcs]
      exact (hat o).2.2 c
  exact ⟨x, y, AffineLieMorphism, t, W, h_loc_9143, h_loc_1534, h_finite_79, fun c o => by rw [h_mem_1469, h_le_351], fun o => by rw [exists_mvpolynomial_of_bivariate, hπ],
    fun o i => by rw [com_102]; rfl, exc_101, h_le_6269, h_cont_42, h_loc_22740⟩

end LocalHeightFamily

end w_arith.scalar_extension_condition_1
