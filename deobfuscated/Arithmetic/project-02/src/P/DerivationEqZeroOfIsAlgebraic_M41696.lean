import P.CommonFormallyEtaleHypersurfaceChart_M76733

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FieldPointFunctor

open Module IntermediateField indexed_field_extension_principle
open scoped Classical

private theorem derivation_eq_zero_of_is_algebraic {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    (D : Derivation ℤ Ω Ω) (h : ∀ c, D (algebraMap K Ω c) = 0) {x : Ω} (hx : IsAlgebraic K x) :
    D x = 0 := by
  let D' : Derivation K Ω Ω :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c y => by simp [Algebra.smul_def, h]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have e := D'.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x))

theorem integral_extension_independence : intermediate_field_independence_condition_1 := by
  intro exists_map_of_projective_relations g hg Ω F _ _ _ _ hG Ω' F' _ _ _ _ _ i j hj X'
  have := hG.has_100
  have := hG.alg
  obtain ⟨h_arg_7706, h_loc_18392, -⟩ := exists_map_of_projective_relations.ext.1 Ω F Ω' F' i.toRingHom j hj
  have : IsCurveFunctionField Ω' F' := h_arg_7706
  have hgg : prime_matrix_condition_of_siegel_geometry Ω' F' = g := by rw [h_loc_18392, hG.integral_basis_comparison]
  have : FaithfulSMul ℂ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hc := hy.cardinalMk_eq_trdeg
  rw [hG.dim, Cardinal.mk_eq_nat_iff] at hc
  obtain ⟨e⟩ := hc
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card ι = 3 * g - 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
  choose d has_matrix_derivative_at_ratio hdy using fun l : ι =>
    ((exists_map_of_projective_relations.derive ℂ Ω).1 ι y hy 0 (fun m => if m = l then 1 else 0)).exists
  letI : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom (algebraMap ℂ Ω).injective
  have : FaithfulSMul Ω Ω' := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨κ, z, hz⟩ := exists_isTranscendenceBasis' Ω Ω'
  choose d' h_arg_6279 h_arg_7480 using fun l : ι =>
    ((exists_map_of_projective_relations.derive Ω Ω').1 κ z hz ((Algebra.linearMap Ω Ω').compDer (d l)) 0).exists
  have h_loc_21813 : ∀ l c, d' l (i c) = i (d l c) := fun l c => h_arg_6279 l c
  have h_loc_3778 : ∀ l, ParameterIdentities (d' l) := by
    intro l w
    have h1 : algebraMap ℂ Ω' w = i (algebraMap ℂ Ω w) := (i.commutes w).symm
    rw [h1, h_loc_21813 l, has_matrix_derivative_at_ratio l w]
    simp
  have exists_bounded_lattice_generators_1 : ∀ c : ι → Ω', Flat F' (∑ l, c l • d' l) → c = 0 := by
    intro c hc
    have h_cont_63 := exists_map_of_projective_relations.mat_109 Ω' F' (by omega) _ (by
      intro w
      simp [fun l => h_loc_3778 l w]) hc
    letI : Algebra (derivation_vanishes_on_generated_field Ω F) Ω' := (i.toRingHom.comp (algebraMap (derivation_vanishes_on_generated_field Ω F) Ω)).toAlgebra
    have : CharZero (derivation_vanishes_on_generated_field Ω F) := charZero_of_injective_ringHom (algebraMap ℂ _).injective
    let ι₀ : Ω →ₐ[derivation_vanishes_on_generated_field Ω F] Ω' := { i.toRingHom with commutes' := fun μ => rfl }
    have h_loc_5765 : ∀ x : Ω, (∑ l, c l • d' l) (i x) = 0 := by
      intro x
      exact derivation_eq_zero_of_is_algebraic (K := derivation_vanishes_on_generated_field Ω F) _
        (fun μ => h_cont_63 _ (exists_map_of_projective_relations.ring_extension Ω F Ω' F' i j hj μ.1 μ.2 1).1)
        ((Algebra.IsAlgebraic.isAlgebraic x).algHom ι₀)
    funext m
    have h1 := h_loc_5765 (y m)
    simp [h_loc_21813, hdy] at h1
    simpa using h1
  intro q hq h
  choose a ha using fun l => ((exists_map_of_projective_relations.pairing Ω' F' X').1 (d' l) 0).exists
  exact (exists_map_of_projective_relations.square Ω' F' X' ι d' a (by omega) (by rw [hcard, hgg]; omega)
    (fun l => (ha l).1)).1 exists_bounded_lattice_generators_1 q hq (fun l => h _ _ (ha l).1)

end w_arith.IntermediateFieldIndependence_2.FieldPointFunctor
