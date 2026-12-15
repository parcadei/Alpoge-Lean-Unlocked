import P.Bounded_M94421
import P.TendstoOfFlatValuationTransfer_M27544

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

open GeometricExtension in
theorem subspace_degree_of_extended_valuations (h : ExtendedValuationHypotheses) : separates_subsets.SubspaceDegree := by
  classical
  intro Φ y hy
  obtain ⟨χ, hχ⟩ := Φ.exists_siegel_combination_matrix y
  obtain ⟨u, hu⟩ := ((bound_index.finite_field_condition_3 _).2.2 χ y hχ).1 hy
  obtain ⟨N, hN⟩ := bound_index.witt_absolute_value_bound _ _ χ.δ χ.delta_condition u
  refine ⟨_, χ.ι u, N, hu, fun K L _ _ _ _ d S hq => ?_⟩
  have mU := Φ.X.basicOpen_le _ hq
  obtain ⟨t, ρ, -, r1, r2, add_le_mul_add_div⟩ := intermediate_field_geometry_tests bound_index _ χ.toFinitePadicDifferentialData _ _ _ _ S.base mU
  have un : is_unit_at (combine_projector_height_bounds S.q) (χ.ι (χ.δ u)) := ((bound_index.witt_integrality _).2.2 _ χ.mem _ _ mU).2.2 hq
  have ne := (lattice_condition_mul_vec_iff (r1 _)).2 un
  refine ⟨ρ u, r1 u, ?_, fun top => hN K L t ρ ⟨r2, add_le_mul_add_div.trans top⟩ ne, ?_⟩
  · obtain ⟨γ, hγ⟩ := h.general_position K L Φ d S
    obtain ⟨symmetric_shear_conjugation, -, g2, -⟩ := hγ _ specializes_rfl
    have valuation_ideal_data_of_condition := ((scheme_theoretic_result bound_index Φ.toEtaleMarkedSchemeFamily).2.2 _).2.2 S.off
    have valuation_eq_of_uniformization := valuation_eq_one_of_mul_eq_one (valuation_eq_one_of_mul_eq_one un (χ.unit _ mU)) valuation_ideal_data_of_condition
    obtain ⟨e', he⟩ := ex valuation_eq_of_uniformization.2.1
    have c0 := (bound_index.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals (combine_projector_height_bounds S.q)).1
    have := g2 _ _ _ _ ((χ.slope u).trans (congrArg (· • Φ.θ) (by
      have := valuation_ideal_data_of_condition.1
      simp only [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord]
      field_simp))) (r1 u) he
    intro z
    rw [z, zero_pow Φ.pos.ne'] at this
    exact pow_ne_zero _ (mul_ne_zero ((lattice_condition_mul_vec_iff he).2 valuation_eq_of_uniformization) symmetric_shear_conjugation) this.symm
  · obtain ⟨n, P, -⟩ := χ.delta_condition
    refine ⟨Finset.univ.image (ρ ∘ P.val), (subset_adjoin K _).trans (add_le_mul_add_div.ge.trans (adjoin_le_iff.2 ?_)), ?_⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨p, rfl⟩ := P.aeval_val_surjective b
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, show ρ (algebraMap _ _ a) = _ from RingHom.congr_fun r2 a]
        exact IntermediateField.algebraMap_mem _ _
      | add p p' a b => rw [map_add, map_add]; exact add_mem a b
      | mul_X p i a =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X]
        exact mul_mem a (subset_adjoin K _ (by simp))
    · let M := adjoin K (Set.range ρ)
      let ρ' : χ.B →+* M := ρ.codRestrict M fun b => subset_adjoin K _ ⟨b, rfl⟩
      have fin := (hN K M t ρ' ⟨RingHom.ext fun a => Subtype.ext (RingHom.congr_fun r2 a), lift_injective M (by
        rw [lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)⟩ fun z => ne (congrArg Subtype.val z)).1
      have e0 : K⟮ρ' u⟯.map M.val = K⟮ρ u⟯ := by rw [adjoin_map]; simp [ρ']
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (Algebra.IsAlgebraic.isAlgebraic (R := K⟮ρ' u⟯) (ρ' (P.val i))).ringHom_of_comp_eq
        ((K⟮ρ' u⟯.equivMap M.val).trans (equivOfEq e0)).toRingEquiv.toRingHom M.val.toRingHom (RingHom.injective _) rfl

end w_arith.UniformTestBounds.separates_subsets
