import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntegralElements

open IntermediateField Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem extension_hom_ext (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) {σ : Ω → Ω} {j j' : F ≃+* F}
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (hj' : ∀ c, j' (algebraMap Ω F c) = algebraMap Ω F (σ c)) : j = j' := by
  have h := hA (AlgEquiv.ofRingEquiv (f := j.trans j'.symm) fun c => by
    rw [RingEquiv.trans_apply, hj, RingEquiv.symm_apply_eq, hj'])
  ext f
  have hf := DFunLike.congr_fun h f
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.one_apply] at hf
  exact (RingEquiv.symm_apply_eq _).mp hf

variable (F) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (N : IterateUpperBound L t)

def to_affine_spec (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, ResidueBasisLifts F γ) (γ : Ω ≃ₐ[N.1] Ω) : F ≃+* F := (hL γ).choose

theorem affine_lift_algebra_map (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, ResidueBasisLifts F γ) (γ : Ω ≃ₐ[N.1] Ω) (c : Ω) :
    to_affine_spec F N hL γ (algebraMap Ω F c) = algebraMap Ω F (γ c) :=
  (hL γ).choose_spec c

def residue_action (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, ResidueBasisLifts F γ) :
    (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F) where
  toFun := to_affine_spec F N hL
  map_one' := extension_hom_ext hA (affine_lift_algebra_map F N hL 1) fun c => rfl
  map_mul' γ δ := extension_hom_ext hA (affine_lift_algebra_map F N hL (γ * δ)) fun c => by
    show to_affine_spec F N hL γ (to_affine_spec F N hL δ _) = _
    rw [affine_lift_algebra_map, affine_lift_algebra_map]
    rfl

variable {F N}
variable (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, ResidueBasisLifts F γ)

theorem galois_action_mul (γ δ : Ω ≃ₐ[N.1] Ω) (y : F) :
    residue_action F N hA hL γ (residue_action F N hA hL δ y) = residue_action F N hA hL (γ * δ) y := by
  rw [map_mul]
  rfl

theorem inverse_action_apply_action (γ : Ω ≃ₐ[N.1] Ω) (y : F) :
    residue_action F N hA hL γ⁻¹ (residue_action F N hA hL γ y) = y := by
  rw [galois_action_mul, inv_mul_cancel, map_one]
  rfl

theorem continuous_of_continuous_comap [IsCurveFunctionField Ω F] (hB : TrivialPolynomialReduction L t) (hD : point_preserves_bounded_nonvanishing) (f : F) :
    ∃ N' : IterateUpperBound L t, ∀ γ : Ω ≃ₐ[N.1] Ω, (∀ a ∈ N'.1, γ a = a) → residue_action F N hA hL γ f = f := by
  obtain ⟨s, hs⟩ := hD Ω F f
  have := hB.alg
  refine ⟨⟨adjoin L⟮t⟯ (s : Set Ω), finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩, fun γ hγ => ?_⟩
  obtain ⟨j, hj, differentiable_matrix_germ⟩ := hs γ.toRingEquiv fun c hc => hγ c (subset_adjoin _ _ hc)
  have he : residue_action F N hA hL γ = j := extension_hom_ext hA (σ := γ) (affine_lift_algebra_map F N hL γ) fun c => hj c
  rw [he, differentiable_matrix_germ]

def indicator_linear_map (N' : IterateUpperBound L t) (γ : Ω ≃ₐ[N.1] Ω) : N'.1 →ₐ[L⟮t⟯] Ω :=
  ((γ.restrictScalars L⟮t⟯ : Ω ≃ₐ[L⟮t⟯] Ω) : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val

theorem finite_galois_orbit [IsCurveFunctionField Ω F] (hB : TrivialPolynomialReduction L t) (hD : point_preserves_bounded_nonvanishing) (x : F) :
    (Set.range fun γ : Ω ≃ₐ[N.1] Ω => residue_action F N hA hL γ x).Finite := by
  obtain ⟨N', hN'⟩ := continuous_of_continuous_comap hA hL hB hD x
  have := N'.2
  have key : ∀ γ δ, indicator_linear_map N' γ = indicator_linear_map N' δ →
      residue_action F N hA hL γ x = residue_action F N hA hL δ x := by
    intro γ δ h
    have h1 : ∀ a ∈ N'.1, (δ⁻¹ * γ) a = a := by
      intro a ha
      have h_loc_24492 : γ a = δ a := DFunLike.congr_fun h ⟨a, ha⟩
      show δ.symm (γ a) = a
      rw [h_loc_24492, AlgEquiv.symm_apply_apply]
    have e : γ = δ * (δ⁻¹ * γ) := (mul_inv_cancel_left δ γ).symm
    rw [e, ← galois_action_mul, hN' _ h1]
  let φ : (N'.1 →ₐ[L⟮t⟯] Ω) → F := fun ψ =>
    residue_action F N hA hL (Classical.epsilon fun γ => indicator_linear_map N' γ = ψ) x
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨indicator_linear_map N' γ, key _ _ (Classical.epsilon_spec (p := fun δ => indicator_linear_map N' δ = indicator_linear_map N' γ) ⟨γ, rfl⟩)⟩

theorem exists_invariant_nonconstant [IsCurveFunctionField Ω F] (hB : TrivialPolynomialReduction L t) (hD : point_preserves_bounded_nonvanishing) :
    ∃ y : F, (∀ c : Ω, y ≠ algebraMap Ω F c) ∧ ∀ γ, residue_action F N hA hL γ y = y := by
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := Ω) (F := F)
  set O := (finite_galois_orbit hA hL hB hD x).toFinset with hO
  have hmem : ∀ y, y ∈ O ↔ ∃ γ, residue_action F N hA hL γ x = y := fun y => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  set P : F[X] := ∏ y ∈ O, (X - C y) with hP
  have h_monic_17 : P.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have scaled_root_bound : P.eval x = 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_eq_zero ((hmem x).2 ⟨1, by rw [map_one]; rfl⟩) ?_
    rw [eval_sub, eval_X, eval_C, sub_self]
  have hfix : ∀ γ n, residue_action F N hA hL γ (P.coeff n) = P.coeff n := by
    intro γ n
    have is_unit_of_matrix_base_change : P.map (residue_action F N hA hL γ).toRingHom = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.prod_nbij' (residue_action F N hA hL γ) (residue_action F N hA hL γ⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ * δ, (galois_action_mul hA hL γ δ x).symm⟩
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ⁻¹ * δ, (galois_action_mul hA hL γ⁻¹ δ x).symm⟩
      · intro y _
        exact inverse_action_apply_action hA hL γ y
      · intro y _
        have hi := inverse_action_apply_action hA hL γ⁻¹ y
        rwa [inv_inv] at hi
      · intro y _
        rfl
    have hc := congrArg (fun p : F[X] => p.coeff n) is_unit_of_matrix_base_change
    rw [coeff_map] at hc
    exact hc
  by_cases hc : ∀ n, P.coeff n ∈ Set.range (algebraMap Ω F)
  · exfalso
    obtain ⟨Q, hQ, -, h_monic_31⟩ :=
      lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap Ω F) P).2 hc) h_monic_17
    apply hx
    refine ⟨Q, h_monic_31.ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hQ, scaled_root_bound]
  · simp only [not_forall] at hc
    obtain ⟨n, hn⟩ := hc
    exact ⟨P.coeff n, fun c h => hn ⟨c, h.symm⟩, fun γ => hfix γ n⟩

end IntegralElements

open IntegralElements in
theorem adjoin_polynomial_criterion : polynomial_field_hypothesis := by
  intro intermediate_field_matrix_2 hD L Ω F _ _ _ _ _ _ t hB N hA hL
  obtain ⟨y, hy, hfix⟩ := exists_invariant_nonconstant hA hL hB hD
  obtain ⟨D, hD1⟩ := intermediate_field_matrix_2.continuous_polynomial_eq Ω F y hy
  exact ⟨⟨N, ⟨y, D, hD1⟩, residue_action F N hA hL, affine_lift_algebra_map F N hL, hfix, continuous_of_continuous_comap hA hL hB hD⟩, rfl⟩

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
