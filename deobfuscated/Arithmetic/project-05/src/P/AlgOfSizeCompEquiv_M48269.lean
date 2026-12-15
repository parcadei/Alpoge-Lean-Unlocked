module
public import P.RationalEvalOfProjectiveValuation_M19450
public import P.FormallyEtaleDerivationExtension_M25773
public import P.LinearRelationsBaseChange_M38682
public import P.FieldPointCoordinateCondition_M02327

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open MvPolynomial w_arith.V.EffectiveForm_1 growth_duality_local_valuation_bound

theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : Alg_102 g y a) : Alg_102 g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_173 ?_, h_loc_24104.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem projective_point_growth_estimate {G : ℕ → ℕ} (hT : GrowthDualityHypotheses G) (hG : Num_100 G) (S : SmoothHomogeneousPresentation) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type}
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {auxiliary_coefficient_polynomial : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.PointSubgroupData g₁ auxiliary_coefficient_polynomial o ξ T) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)} {coordinate_values : Fin (S.r + 1) → Ω}
    (C : IntermediateField S.E Ω) (Γ : S.FieldPointCoordinateData g₂ θ (R • auxiliary_coefficient_polynomial) o' coordinate_values C) {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (h_loc_5765 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => ξ t) {e : ℕ} (hcard : T.card + N * (S.r + 1) + 1 ≤ e)
    (hsy : ∀ j l, Alg_102 e (fun t : T => ξ t) (algebraMap C Ω (y j l)))
    (hη : ∀ l, Alg_102 e (fun t : T => ξ t) (Ψ.η l)) (l : Fin (S.r + 1)) :
    ∃ CanonicalAnticommutationRelations : Polynomial (MvPolynomial (Fin N × Fin (S.r + 1)) ℤ), height_polynomial_bound (G (G e)) CanonicalAnticommutationRelations ∧
      (∃ k, aeval (fun q => algebraMap C Ω (y q.1 q.2)) (CanonicalAnticommutationRelations.coeff k) ≠ 0) ∧
      CanonicalAnticommutationRelations.eval₂ (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom (Ψ.η l) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨eT⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  have hc : T.card + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ e := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard
  let u : Fin T.card → Ω := (fun t : T => ξ t) ∘ eT
  exact radial_contraction_of_independent hT.1 hG (E := S.E) u (hind.comp eT eT.injective) _ hc
    (fun q => alg_of_size_comp_equiv eT (hsy q.1 q.2)) (Ψ.η l) (alg_of_size_comp_equiv eT (hη l))
    fun D hD => field_point_coordinate_condition S Ψ hR C Γ y h_loc_5765 D (fun j l => hD (j, l)) l

theorem specialize_valuation_condition_of_units {E Ω ι ν : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [Algebra E Ω] {W : ι → Ω} {x : ι → E} {T : Finset ι} {e : ℕ} (hgen : projective_valuation_matrix_condition e W T x) (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (h_le_6360 : ∀ i, W i ∈ A)
    (h_loc_13066 : ∀ i, φ ⟨W i, h_le_6360 i⟩ = x i) (hind : AlgebraicIndependent ℚ fun t : T => W t) (η : ν → Ω)
    (hη : ∀ l, Alg_102 e (fun t : T => W t) (η l)) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'), ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  choose h_arg_12822 h_arg_98 h_arg_12203 h_le_3226 using fun l => exists_height_bounded_polynomial_relation hind (hη l)
  let h_loc_17941 : MvPolynomial T ℤ →+* A := (aeval fun t : T => (⟨W t, h_le_6360 t⟩ : A)).toRingHom
  have h_le_5125 : (algebraMap A Ω).comp h_loc_17941 = (aeval fun t : T => W t).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [h_loc_17941]) (fun t => by simp [h_loc_17941])
  have h_loc_5296 : ∀ q, φ (h_loc_17941 q) = aeval (fun t : T => x t) q := fun q => by
    have h : φ.toRingHom.comp h_loc_17941 = (aeval fun t : T => x t).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp [h_loc_17941]) (fun t => by simp [h_loc_17941, h_loc_13066])
    exact RingHom.congr_fun h q
  refine formally_etale_derivation_extension A φ hunit η (fun l => (h_arg_12822 l).map h_loc_17941)
    (fun l => by rw [Polynomial.eval₂_map, h_le_5125]; exact h_le_3226 l) fun l => ?_
  have eva_108 : h_loc_17941 (h_arg_12822 l).leadingCoeff ≠ 0 := fun h0 => h_arg_12203 l (by
    have h := RingHom.congr_fun h_le_5125 (h_arg_12822 l).leadingCoeff
    rw [RingHom.comp_apply, h0, map_zero] at h
    exact h.symm)
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero h_loc_17941 eva_108, h_loc_5296]
  intro h0
  refine hgen.2 ⟨(h_arg_12822 l).leadingCoeff, fun h1 => h_arg_12203 l ?_, (h_arg_98 l).2 _, h0⟩
  rw [h1, map_zero]

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
