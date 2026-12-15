import P.BivariateToIterated_M20549
import P.RatFuncDerivationSelf_M08153

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module w_arith.D
open scoped IntermediateField.algebraAdjoinAdjoin

section h_arg_12799
variable {R : Type*} [CommRing R]

private def bivariate_to_mv_polynomial : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def bivariate_polynomial_equiv_1 : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]) bivariate_to_mv_polynomial
    (by
      refine ringHom_ext' (ringHom_ext (fun a => ?_) ?_) ?_ <;> simp [bivariate_to_mv_polynomial])
    (by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [bivariate_to_mv_polynomial]
      · fin_cases i <;> simp [bivariate_to_mv_polynomial])

private theorem bivariate_lift_eq_iterated (G : MvPolynomial (Fin 2) R) : bivariate_polynomial_equiv_1 G = bivariate_to_iterated_2 G := rfl

end h_arg_12799

variable {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]

private theorem eval_bivariate_to_iterated_2 (x y : Ω) (G : MvPolynomial (Fin 2) Alg_100) :
    (bivariate_to_iterated_2 G).eval₂ (aeval x).toRingHom y = MvPolynomial.aeval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [bivariate_to_iterated_2]
  | add p q hp hq => simp_all [bivariate_to_iterated_2]
  | mul_X p i hp => fin_cases i <;> simp_all [bivariate_to_iterated_2]

private theorem finrank_eq_iterated_degree (F : MvPolynomial (Fin 2) Alg_100) (x y : Ω) (hx : Transcendental Alg_100 x)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    IsIntegral Alg_100⟮x⟯ y ∧ finrank Alg_100⟮x⟯ Alg_100⟮x⟯⟮y⟯ = (bivariate_to_iterated_2 F).natDegree := by
  have : UniqueFactorizationMonoid (Algebra.adjoin Alg_100 {x}) := hx.uniqueFactorizationMonoid_adjoin
  let e := algEquivOfTranscendental Alg_100 x hx
  let φ := (bivariate_to_iterated_2 F).map (e : Alg_100[X] →+* Algebra.adjoin Alg_100 {x})
  have h_irred_23 : Irreducible φ := by
    rw [show φ = mapEquiv e.toRingEquiv (bivariate_to_iterated_2 F) from rfl, MulEquiv.irreducible_iff,
      ← bivariate_lift_eq_iterated, MulEquiv.irreducible_iff]
    exact hirr
  have h_le_8803 : φ.natDegree = (bivariate_to_iterated_2 F).natDegree := natDegree_map_eq_of_injective e.injective _
  have hF' := hF
  rw [← eval_bivariate_to_iterated_2] at hF'
  have exists_weighted_homogeneous_monic_relation : (bivariate_to_iterated_2 F).natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hF'
    have hc : (bivariate_to_iterated_2 F).coeff 0 = 0 := transcendental_iff_injective.1 hx (by simpa using hF')
    apply hirr.ne_zero
    apply bivariate_polynomial_equiv_1.injective
    rw [bivariate_lift_eq_iterated, map_zero, eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hprim : φ.IsPrimitive := h_irred_23.isPrimitive (by rwa [h_le_8803])
  let ψ := φ.map (algebraMap (Algebra.adjoin Alg_100 {x}) Alg_100⟮x⟯)
  have h_irred_25 : Irreducible ψ := (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := Alg_100⟮x⟯)).1 h_irred_23
  have h_loc_2922 : ψ.natDegree = (bivariate_to_iterated_2 F).natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ Alg_100⟮x⟯), h_le_8803]
  have hcomp : ((algebraMap Alg_100⟮x⟯ Ω).comp (algebraMap (Algebra.adjoin Alg_100 {x}) Alg_100⟮x⟯)).comp
      (e : Alg_100[X] →+* Algebra.adjoin Alg_100 {x}) = (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [e]
  have scaled_root_bound : aeval y ψ = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hF'
  have hint : IsIntegral Alg_100⟮x⟯ y := (show IsAlgebraic Alg_100⟮x⟯ y from
      ⟨ψ, h_irred_25.ne_zero, scaled_root_bound⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible h_irred_25 scaled_root_bound,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 h_irred_25.ne_zero)), h_loc_2922]

theorem exists_eventual_residue_bound (F : MvPolynomial (Fin 2) Alg_100) (x y : Ω) (e : Alg_100) (hx : Transcendental Alg_100 x)
    (hgen : Alg_100⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    ∃ C : FixedPairDecomposition Ω, C.t = (x - algebraMap Alg_100 Ω e)⁻¹ ∧ C.residue_degree_eq_finrank_of_surjective = (bivariate_to_iterated_2 F).natDegree := by
  set t := (x - algebraMap Alg_100 Ω e)⁻¹
  have hxt : x = t⁻¹ + algebraMap Alg_100 Ω e := by simp [t]
  have heq : Alg_100⟮t⟯ = Alg_100⟮x⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact inv_mem (sub_mem (mem_adjoin_simple_self Alg_100 x) (IntermediateField.algebraMap_mem _ e))
    · rw [hxt]
      exact add_mem (inv_mem (mem_adjoin_simple_self Alg_100 t)) (IntermediateField.algebraMap_mem _ e)
  have trace_bound_of_entry_bounds : Transcendental Alg_100 t := fun h => hx
      (by rw [hxt]; exact h.inv.add (isAlgebraic_algebraMap e))
  obtain ⟨hint, exists_weighted_homogeneous_monic_relation⟩ := finrank_eq_iterated_degree F x y hx hF hirr
  have htop : Alg_100⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := Alg_100), adjoin_simple_adjoin_simple, hgen]
  have h_loc_22650 : FiniteDimensional Alg_100⟮x⟯ Ω := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have h_loc_24418 : finrank Alg_100⟮x⟯ Ω = (bivariate_to_iterated_2 F).natDegree := by rw [← finrank_top', ← htop, exists_weighted_homogeneous_monic_relation]
  have hfin : FiniteDimensional Alg_100⟮t⟯ Ω := by rw [heq]; exact h_loc_22650
  have hrank : finrank Alg_100⟮t⟯ Ω = (bivariate_to_iterated_2 F).natDegree := by rw [heq]; exact h_loc_24418
  have : has_bounded_polynomial_representation.V.Mie_100 Alg_100 Ω := ⟨⟨t, trace_bound_of_entry_bounds, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Alg_100 Ω).injective
  have hsep : ExplicitBounds_1.plane_coordinate_type.valuation_tuple_condition Alg_100 t := ⟨trace_bound_of_entry_bounds, inferInstance⟩
  exact ⟨⟨t, trace_bound_of_entry_bounds, hfin, ExplicitBounds_1.plane_coordinate_type.rat_func_derivation Alg_100 t, ExplicitBounds_1.plane_coordinate_type.rat_func_derivation_self_1 hsep⟩,
      rfl, hrank⟩

theorem adjoin_inverse_shift_and_mul_eq_top (x y a : Ω) (e : Alg_100) (hgen : Alg_100⟮x, y⟯ = ⊤) (ha : a ≠ 0)
    (hax : a ∈ Alg_100⟮x⟯) :
    Alg_100⟮(x - algebraMap Alg_100 Ω e)⁻¹, a * y⟯ = ⊤ := by
  set L := Alg_100⟮(x - algebraMap Alg_100 Ω e)⁻¹, a * y⟯
  have ht : (x - algebraMap Alg_100 Ω e)⁻¹ ∈ L := subset_adjoin _ _ (by simp)
  have hay : a * y ∈ L := subset_adjoin _ _ (by simp)
  have hxL : x ∈ L := by simpa using add_mem (inv_mem ht) (IntermediateField.algebraMap_mem L e)
  have h_ne_zero_72 : a ∈ L := adjoin_simple_le_iff.2 hxL hax
  have hyL : y ∈ L := by
    have := mul_mem (inv_mem h_ne_zero_72) hay
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

theorem separable_of_adjoin_eq_top (C : FixedPairDecomposition Ω) (p : Alg_100[X][X]) (hp : p.Monic) (y₁ : Ω)
    (h : p.eval₂ (aeval C.t).toRingHom y₁ = 0) (exists_weighted_homogeneous_monic_relation : p.natDegree = C.residue_degree_eq_finrank_of_surjective)
    (hgen : Alg_100⟮C.t, y₁⟯ = ⊤) :
    (p.map (aeval C.t).toRingHom).Separable := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Alg_100 Ω).injective
  let f : Alg_100[X] →+* Alg_100⟮C.t⟯ := (aeval (AdjoinSimple.gen Alg_100 C.t)).toRingHom
  have hf : (algebraMap Alg_100⟮C.t⟯ Ω).comp f = (aeval C.t).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [f]
  have hq : (p.map f).Monic := hp.map f
  have scaled_root_bound : aeval y₁ (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hf]
    exact h
  have hint : IsIntegral Alg_100⟮C.t⟯ y₁ := ⟨p.map f, hq, scaled_root_bound⟩
  have htop : Alg_100⟮C.t⟯⟮y₁⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := Alg_100), adjoin_simple_adjoin_simple, hgen]
  have h_loc_14663 : (p.map f).natDegree = (minpoly Alg_100⟮C.t⟯ y₁).natDegree := by
    rw [hp.natDegree_map f, exists_weighted_homogeneous_monic_relation, FixedPairDecomposition.residue_degree_eq_finrank_of_surjective, ← adjoin.finrank hint, htop, finrank_top']
  have stable_subspace_of_commuting_span : p.map f = minpoly Alg_100⟮C.t⟯ y₁ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq (minpoly.dvd _ _ scaled_root_bound) h_loc_14663.le
  rw [← hf, ← Polynomial.map_map, stable_subspace_of_commuting_span]
  exact (minpoly.irreducible hint).separable.map

end ExplicitBounds_1.NumberFieldPlaces_1
