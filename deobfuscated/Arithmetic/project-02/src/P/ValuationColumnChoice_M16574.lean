import P.ExistsGeometricBoundOfGenerators_M78132
import P.FieldRangeLeOfRatiosGenerate_M48107

namespace w_arith.UniformTestBounds
open CategoryTheory AlgebraicGeometry SmoothCurve_1 ValuationSchemes

namespace ValuationCenters

theorem map_rat_mem_of_inv_nat_mem {F : Type} [Field F] [CharZero F] (M : ProperIntegralVariety F) (y : M.X) (q : ℚ) : (q : F) ∈ M.Pol_101 y := by
  obtain ⟨h1, h2, -⟩ := exists_germ_representative ℚ M.X M.b ⊤ trivial
  exact ⟨_, (h2 _).1 (h1 q) y trivial, eq_ratCast (M.ι.comp (constants_1 M.b)) q⟩

theorem valuation_column_choice {F F' : Type} [Field F] [Field F'] (i : F →+* F') {M : ProperIntegralVariety F} {M' : ProperIntegralVariety F'}
    (π : M'.X ⟶ M.X) {y : M'.X}
    (h : ∀ a, ValuationSchemes.exists_column_choice_for_det_product M' y (π.stalkMap y a) = i (ValuationSchemes.exists_column_choice_for_det_product M (π y) a)) {W : ValuationSubring F'}
    (hW : BoundedArithmeticTheta M' W y) : BoundedArithmeticTheta M (W.comap i) (π y) := by
  refine ⟨fun x hx => ?_, fun x hx h1 => ?_⟩ <;> obtain ⟨a, rfl⟩ := (local_section_valuation_estimate M).1 hx
  · exact hW.1 ((local_section_valuation_estimate M').2 ⟨_, h a⟩)
  · have h2 := valuation_comap_eq_one W i h1
    obtain ⟨a', ha'⟩ := (local_section_valuation_estimate M').1 (hW.2 _ ((local_section_valuation_estimate M').2 ⟨_, h a⟩) h2)
    have h0 : i (ValuationSchemes.exists_column_choice_for_det_product M (π y) a) ≠ 0 := fun e => by simp [e] at h2
    have hu : IsUnit (π.stalkMap y a) := .of_mul_eq_one a' (stalk_map_injective M' y (by
      rw [map_mul, ha', h, mul_inv_cancel₀ h0, map_one]))
    obtain ⟨u, hu⟩ := (isUnit_of_map_unit (π.stalkMap y).hom a hu).exists_right_inv
    refine (local_section_valuation_estimate M).2 ⟨u, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← map_mul, hu, map_one]

end ValuationCenters
open ValuationCenters

theorem finite_index_bound_of_set_tests (h : FiniteSetTestBounds) : reconstruction_space_nonempty := by
  intro K L _ _ _ _ _ _ m Q d k A
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨j₀, degree_budget, -⟩ := A.cover ⊤ fun _ => trivial
  obtain ⟨T, V, hV, -⟩ := (h.projective K).1 _ A.ρ (Function.ne_iff.2 ⟨j₀, (A.ne j₀ degree_budget).1⟩)
  obtain ⟨X, U, hU, -⟩ := (h.projective L).1 _ (exists_geometric_bound_of_generators A) (Function.ne_iff.2 ⟨_, diagonal_generator_ne_zero_1 A degree_budget false⟩)
  replace hV := fun j hj => hV j (A.ne j hj).1
  replace hU : ∀ j ∈ A.J, ∀ b, X.AnalyticGroupCoordinatesAtOne (U (j, ⟨j, .inr b⟩)) ((A.Δ j).ring (hypersurface_of_finite_trdeg A.ρ j) b) := fun j hj b =>
    generator_inr_apply A hj b ▸ hU _ (diagonal_generator_ne_zero_1 A hj b)
  choose W hW using degree_supermodular_on_lattice X
  have local_orbit_comparison (y : X.X) : ∃ j ∈ A.J, ∃ b, (A.Δ j).ring (hypersurface_of_finite_trdeg A.ρ j) b ≤ (W y).toSubring := by
    obtain ⟨j, hj, le⟩ := A.cover ((W y).comap (algebraMap K L)) fun q => by
      rw [ValuationSubring.mem_comap, map_ratCast]
      exact (hW y).1 (map_rat_mem_of_inv_nat_mem X y q)
    exact ⟨j, hj, ring_le_of_generators_mem (A.good j hj) _ le⟩
  obtain ⟨π, hπ, compat⟩ := ((h.projective K).2 T).2 L (algebraMap K L) X fun y => by
    obtain ⟨j, hj, b, le⟩ := local_orbit_comparison y
    refine ⟨_, _, hV j hj, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ((hU j hj b).2.2.2 y).1 ((hW y).pow_mul_mem_of_span_mul_le (hU j hj b) le) (algebra_map_mem_gen_1 ha)
  have dom (y : X.X) := valuation_column_choice (algebraMap K L) π (compat y) (hW y)
  refine ⟨⟨X, T, π, V, fun j b => U (j, ⟨j, .inr b⟩), fun j hj => ⟨hV j hj, hU j hj, ?_⟩, fun t => ?_, compat,
    fun y => ?_⟩⟩
  · have back (b) : U (j, ⟨j, .inr b⟩) ≤ π ⁻¹ᵁ V j := fun y hy =>
      (dom y).pow_mul_mem_of_span_mul_le (hV j hj) fun a ha => (hW y).1 (((hU j hj b).2.2.2 y).1 hy (algebra_map_mem_gen_1 ha))
    refine le_antisymm (fun y hy => ?_) (sup_le (back _) (back _))
    obtain ⟨b, le⟩ := ring_le_of_generators_mem (A.good j hj) (W y) fun a ha => (dom y).1 (((hV j hj).2.2.2 _).1 hy ha)
    have := (hW y).pow_mul_mem_of_span_mul_le (hU j hj b) le
    cases b
    · exact .inl this
    · exact .inr this
  · obtain ⟨W', hW'⟩ := degree_supermodular_on_lattice T t
    obtain ⟨j, hj, le⟩ := A.cover W' fun q => hW'.1 (map_rat_mem_of_inv_nat_mem T t q)
    exact ⟨j, hj, hW'.pow_mul_mem_of_span_mul_le (hV j hj) le⟩
  · obtain ⟨j, hj, b, le⟩ := local_orbit_comparison y
    obtain ⟨c, hc, le'⟩ := indicator_transform_mono (A.good j hj) _ le
    obtain ⟨O, hO, h_loc_12522⟩ := ((h.projective L).2 X).1 _ _ (hU j hj b) _ (section_value_mem_ring (A.good j hj) hc)
      ((A.good j hj).exists_chart_for_parameter_fiber b c hc).2.1.ne
    rw [closure_insert_inverse_eq_ring (A.good j hj) hc] at h_loc_12522
    exact ⟨j, hj, b, c, hc, O, (hW y).pow_mul_mem_of_span_mul_le h_loc_12522 le', hO, h_loc_12522⟩

end w_arith.UniformTestBounds
