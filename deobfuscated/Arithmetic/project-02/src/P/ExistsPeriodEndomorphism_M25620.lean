module
public import P.ValuationCoverOfFiniteFamily_M16176
public import P.SectionEvaluationFamily_M31654
public import P.MonicRelationFromPointwiseBounds_M28838

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace WeightedTranslationFamily

variable {s : WeightedBasisData} {d : ℕ} {Ω : Type} (V : WeightedTranslationFamily s d Ω)

theorem bounded_section_generators_1 (o : Ω) : (V.X o).BoundedSectionGenerators (V.J o) (V.e o) := (V.admissible o).toBoundedSectionGenerators

theorem exists_specialization_equations : ∃ G : s.σ.Γ → V.dedekind_fiber[X][Y], (∀ c, (G c).Monic ∧ bivariate_total_degree_le_1 s.σ.eight_times_genus_sub_one (G c)) ∧
    ∀ c o, (G c).map (mapRingHom (V.value_1 o)) = (V.C o).G c := by
  choose G hG using fun c => exists_labelled_polynomial_1 (X := V.X) (J := V.J) (e := V.e) (la := V.eq_zero_of_grid_vanishing c)
    s.σ.two_le V.bounded_section_generators_1 (fun o => ⟨_, (V.C o).smooth_coordinates_of_affine_open c⟩)
  exact ⟨G, fun c => ⟨(hG c).1, (hG c).2.1⟩,
    fun c o => ((hG c).2.2 o).coordinate_data_of_field_condition.plane_interpolation_bound ((V.C o).smooth_coordinates_of_affine_open c).coordinate_data_of_field_condition⟩

theorem exists_period_endomorphism : ∃ t : ∀ o, (V.X o).F, (∀ o, t o ≠ 0) ∧ ∀ c j,
    BoundedNormalizedSections V.X V.J V.e (V.eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1) 4 fun o => t o • monomial_triple (V.e o) (V.eq_zero_of_grid_vanishing c) j := by
  obtain ⟨t, ht, hb⟩ := exists_bounded_normalized_sections (la := V.eq_zero_of_grid_vanishing (s.σ.base 0)) (la' := V.eq_zero_of_grid_vanishing (s.σ.base 1))
    s.σ.two_le V.bounded_section_generators_1
    (fun o => ⟨_, _, (V.C o).smooth_coordinates_of_affine_open _, (V.C o).smooth_coordinates_of_affine_open _, (V.C o).covers⟩)
  refine ⟨t, ht, fun c j => ⟨fun o => ?_, ?_⟩⟩
  · refine Submodule.smul_mem _ _ ?_
    simp only [monomial_triple, labelled_family_value]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ ((V.bounded_section_generators_1 o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
  · have e : (fun o => t o • monomial_triple (V.e o) (V.eq_zero_of_grid_vanishing c) j /
        rat_func_derivation (V.X o).F (V.X o).x (triple_invariant (monomial_triple (V.e o) (V.eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1))) ^ 4) =
        ∑ a, ((V.eq_zero_of_grid_vanishing c j a : ℕ) : ∀ o, (V.X o).K) * fun o => t o • V.e o a /
          rat_func_derivation (V.X o).F (V.X o).x (triple_invariant (monomial_triple (V.e o) (V.eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1))) ^ 4 := by
      funext o
      simp only [monomial_triple, labelled_family_value, Finset.smul_sum, Finset.sum_div, Finset.sum_apply, Pi.mul_apply,
        Pi.natCast_apply]
      exact Finset.sum_congr rfl fun a _ => by rw [← mul_smul_comm, mul_div_assoc]
    rw [e]
    exact Subring.sum_mem _ fun a _ => Subring.mul_mem _ (natCast_mem _ _) (hb a).bounded

theorem exists_bivariate_section_lift {G : s.σ.Γ → V.dedekind_fiber[X][Y]} (hG : ∀ c o, (G c).map (mapRingHom (V.value_1 o)) = (V.C o).G c)
    {k : ℕ} (hk : 0 < k) {w : ∀ o, (V.X o).K} (hw : BoundedNormalizedSections V.X V.J V.e (V.eq_zero_of_grid_vanishing s.σ.subfield_degree_condition_holds_1) k w) :
    ∃ N : V.dedekind_fiber[X][Y], bivariate_total_degree_le_1 (k * s.σ.eight_times_genus_sub_one ^ 2) N ∧ ∀ o,
      (V.X o).ReducedPolynomialRepresentative ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1) ((V.C o).affine_y s.σ.subfield_degree_condition_holds_1) ((V.C o).G s.σ.subfield_degree_condition_holds_1)
        k (w o) (N.map (mapRingHom (V.value_1 o))) := by
  obtain ⟨N, -, hN, hN'⟩ := hw.coordinate_transition_compatible s.σ.two_le V.bounded_section_generators_1 (fun o => ⟨_, (V.C o).smooth_coordinates_of_affine_open _⟩)
    (G' := G s.σ.subfield_degree_condition_holds_1) (fun o => by rw [hG]; exact (V.C o).smooth_coordinates_of_affine_open _) hk
  refine ⟨N, hN, fun o => ?_⟩
  have := hN' o
  rwa [hG] at this

theorem fiber_embedding_comp_value {π : V.dedekind_fiber[X]} (hπ : ∀ o, π.map (V.value_1 o) = (V.C o).π) {a : Fin s.β.r → V.dedekind_fiber}
    (ha : ∀ o i, V.value_1 o (a i) = (V.C o).a i) :
    PolynomialDegreeParameters.fiber_polynomial_condition_1 (fun o => (algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension).comp (V.value_1 o))
      (fun o => algebraMap (V.X o).K (V.X o).L ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1)) π a := by
  intro o
  have exi_115 : aeval (algebraMap (V.X o).K (V.X o).L ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1))
      (π.map ((algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension).comp (V.value_1 o))) =
      algebraMap (V.X o).K (V.X o).L (aeval ((V.C o).x_coord s.σ.subfield_degree_condition_holds_1) (V.C o).π) := by
    rw [← Polynomial.map_map, hπ, aeval_map_algebraMap, aeval_algebraMap_apply]
  have hai : ∀ i, ((algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension).comp (V.value_1 o)) (a i) =
      algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension ((V.C o).a i) := fun i => by rw [RingHom.comp_apply, ha]
  refine ⟨fun i j hij => (V.C o).injective ((algebraMap (V.X o).F (V.X o).exists_seq_lift_with_algebraic_extension).injective (by
    simpa only [hai] using hij)), fun P hP eva_108 => ?_⟩
  rw [exi_115] at eva_108 ⊢
  exact (V.C o).branch _ rfl P hP fun i => by rw [← hai]; exact eva_108 i

theorem branch_polynomial_identity_condition (b : BranchCoordinateData s V.dedekind_fiber)
    (hG : ∀ c o, (b.exists_local_hypersurface_presentation c).map (mapRingHom (V.value_1 o)) = (V.C o).G c)
    (hπ : ∀ o, (PolynomialDegreeParameters.finite_family_polynomial b.branch).map (V.value_1 o) = (V.C o).π)
    (h_loc_19016 : PolynomialDegreeParameters.PolynomialIdentityWitness b.branch b.core) (η : s.polynomial_family_index_1) :
    ∃ (U : V.dedekind_fiber[X][Y]) (D : V.dedekind_fiber[X]), (∀ o, D.map (V.value_1 o) ≠ 0) ∧ b.exists_local_hypersurface_presentation (s.standard_chart η) ∣
      U * (derivative (b.exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one * Polynomial.C (derivative (b.restrict_to_line η))) -
        Polynomial.C (D.comp (b.one_or_variable_of_coordinate η)) := by
  have hρ : b.exists_nonneg_error_bound η * b.polynomial_index_coefficient η = 1 := by
    rcases η with c | v
    · simp [BranchCoordinateData.exists_nonneg_error_bound, BranchCoordinateData.polynomial_index_coefficient]
    · exact h_loc_19016.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.eight_times_genus_sub_one := lt_of_lt_of_le (by norm_num) s.σ.eight_le_genus_bound
  refine compatible_sections_subring.compatible_plane_presentation (x := fun o => (V.C o).x_coord (s.standard_chart η))
    (y := fun o => (V.C o).affine_y (s.standard_chart η)) hn (s.polynomial_index_degree_pos η) (b.local_presentation_degree _)
    (fun o => by rw [hG]; exact ((V.C o).smooth_coordinates_of_affine_open _).coordinate_data_of_field_condition) (b.restrict_to_line_degree η) hρ _ fun o => ?_
  have hP := ((V.C o).smooth_coordinates_of_affine_open (s.standard_chart η)).local_factor_congruence.2.1
  rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hG, map_mul, map_pow, Polynomial.map_C,
    aevalAeval_C]
  refine mul_ne_zero (pow_ne_zero _ hP) ?_
  rcases η with c | v
  · simp [BranchCoordinateData.restrict_to_line]
  · have h_loc_4102 : (b.restrict_to_line (.inr v)).map (V.value_1 o) = (V.C o).π := hπ o
    rw [coe_mapRingHom, ← derivative_map, h_loc_4102]
    intro h0
    have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
      (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
    have hD : derivative (V.C o).π = 0 :=
      transcendental_iff.1 ((V.C o).transcendental_x_coord s.σ.subfield_degree_condition_holds_1) _ h0
    have := derivative_eq_zero.1 hD
    have := s.β.d_pos
    omega

end WeightedTranslationFamily

end w_arith.scalar_extension_condition_1
