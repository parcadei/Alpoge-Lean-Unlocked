import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open Module IntermediateField

theorem derivation_eq_zero_of_algebraic_5 {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (D : Derivation ℤ Ω Ω)
    (h : ∀ c, D (algebraMap K Ω c) = 0) {x : Ω} (hx : IsAlgebraic K x) : D x = 0 := by
  let D' : Derivation K Ω Ω :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c y => by simp [Algebra.smul_def, h]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have e := D'.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x))

theorem intermediate_polynomial_condition_holds_3 : intermediate_field_polynomial_condition_21 := by
  intro cl pa core ex el map_partial_sum mm mv ac sq nonarchimedean_sum_le_one_mul de act g Ω F _ _ _ _ hG L Ω' _ _ _ _ _ _ t hb N φ hφ ⟨x, hx⟩
  have := N.2
  rcases lt_or_ge g (10 ^ 20) with hg | hg
  · have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
    nlinarith
  have := hG.has_100
  have := hG.has_100.is_alg_closed
  have := hG.alg
  have := hb.closed
  let _ : Algebra (derivation_vanishes_on_generated_field Ω F) Ω' := φ.toRingHom.toAlgebra
  let ι₀ : Ω →ₐ[derivation_vanishes_on_generated_field Ω F] Ω' := IsAlgClosed.lift
  have h_inj_177 : ∀ μ : derivation_vanishes_on_generated_field Ω F, ι₀ μ.1 = φ μ := ι₀.commutes
  let ι : Ω →ₐ[ℂ] Ω' := { ι₀.toRingHom with
    commutes' := fun c => (h_inj_177 (algebraMap ℂ _ c)).trans (φ.commutes c) }
  obtain ⟨F', _, _, j, hj⟩ := ex Ω F Ω' ι.toRingHom
  obtain ⟨_, hg', -⟩ := el.1 Ω F Ω' F' _ j hj
  rw [hG.integral_basis_comparison] at hg'
  have hle : adjoin L⟮t⟯ (Set.range φ) ≤ N.1 := adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact hφ y)
  let N₀ : IterateUpperBound L t := ⟨adjoin L⟮t⟯ (Set.range φ), .of_injective (inclusion hle).toLinearMap (inclusion hle).injective⟩
  obtain ⟨d₀, d, h₀, hd, hind⟩ := ac L Ω' t hb ι.fieldRange (3 * g - 4)
    ((AlgEquiv.ofInjectiveField ι).trdeg_eq.symm.trans (by rw [hG.dim]; congr 1; omega)) ⟨φ x, ⟨x.1, h_inj_177 x⟩, hx⟩
  have h_loc_3672 : ∀ X : Frame Ω' F', ∃ (a₀ : Derivation ℤ F' F') (a : Fin (3 * g - 4) → Derivation ℤ F' F'),
      (CompatibleReductionLift d₀ a₀ ∧ ∀ i, CompatibleReductionLift (d i) (a i)) ∧
        ∀ q ∈ X.R 2 0, translated_coordinate_estimate X a₀ q = 0 → (∀ i, translated_coordinate_estimate X (a i) q = 0) → q = 0 := by
    intro X
    choose l hl using fun δ => ((pa Ω' F' X).1 δ 0).exists
    refine ⟨l d₀, fun i => l (d i), ⟨(hl _).1, fun i => (hl _).1⟩, fun q hq e₀ e => ?_⟩
    refine (sq Ω' F' X (Option (Fin (3 * g - 4))) (fun o => o.elim d₀ d) (fun o => l (o.elim d₀ d)) (by omega)
      (by simp; omega) fun o => (hl _).1).1 (fun c hc => ?_) q hq (by rintro (_ | i); exacts [e₀, e i])
    have hL : ParameterIdentities (∑ o, c o • o.elim d₀ d) := fun z => by
      have : d₀ (algebraMap ℂ Ω' z) = 0 := by rw [IsScalarTower.algebraMap_apply ℂ L Ω', h₀.2]
      simp [Fintype.sum_option, this, fun i => (hd i).1 z]
    have : CharZero (derivation_vanishes_on_generated_field Ω F) := charZero_of_injective_ringHom (algebraMap ℂ _).injective
    obtain ⟨c₀, c₁⟩ := hind (c none) (fun i => c (some i)) (by
      rintro _ ⟨y, rfl⟩
      have := derivation_eq_zero_of_algebraic_5 (K := derivation_vanishes_on_generated_field Ω F) _
        (fun μ => mv Ω' F' (by omega) _ hL hc _ (h_inj_177 μ ▸ (mm Ω F Ω' F' ι j hj μ.1 μ.2 1).1))
        ((Algebra.IsAlgebraic.isAlgebraic y).algHom ι₀)
      simp [Fintype.sum_option] at this
      exact this)
    funext o
    rcases o with _ | i
    exacts [c₀, congrFun c₁ i]
  have hna : ∀ ψ : F' ≃ₐ[Ω'] F', ψ = 1 := by
    obtain ⟨y, hy, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := Ω') (F := F')
    obtain ⟨D, hD⟩ := cl.continuous_polynomial_eq Ω' F' y fun c hc => hy (hc ▸ isAlgebraic_algebraMap c)
    obtain ⟨a₀, a, hl, hi⟩ := h_loc_3672 ⟨y, D, hD⟩
    exact nonarchimedean_sum_le_one_mul Ω' F' ⟨y, D, hD⟩ (by omega) fun q hq h => hi q hq (h _ _ hl.1) fun i => h _ _ (hl.2 i)
  obtain ⟨C, hC⟩ := act L Ω' F' t hb N₀ hna fun γ => by
    let _ : Algebra Ω Ω' := ι₀.toRingHom.toAlgebra
    have := IsScalarTower.of_algebraMap_eq (R := derivation_vanishes_on_generated_field Ω F) (S := Ω) (A := Ω') fun μ => (h_inj_177 μ).symm
    have : IsAlgClosure (derivation_vanishes_on_generated_field Ω F) Ω := ⟨inferInstance, inferInstance⟩
    let γ' : Ω' ≃ₐ[derivation_vanishes_on_generated_field Ω F] Ω' := { γ.toRingEquiv with
      commutes' := fun μ => γ.commutes ⟨φ μ, subset_adjoin _ _ ⟨μ, rfl⟩⟩ }
    exact map_partial_sum Ω F Ω' F' _ j hj (γ'.restrictNormal Ω).toRingEquiv γ.toRingEquiv
      (fun c => (γ'.restrictNormal_commutes Ω c).symm)
      (de g Ω F hG (by omega) _ fun μ hμ => (γ'.restrictNormal Ω).commutes ⟨μ, hμ⟩)
  obtain ⟨a₀, a, hl, hi⟩ := h_loc_3672 C.X
  have key := core L Ω' F' t hb (by omega) C (by omega) _ d₀ d a₀ a ⟨by omega, h₀, fun i => (hd i).2, hl, hi⟩
    fun σ j' hj' c hc => by
      rw [hC] at hc
      let σ' : Ω' ≃ₐ[ℂ] Ω' := { σ.toRingEquiv with
        commutes' := fun z => by
          rw [IsScalarTower.algebraMap_apply ℂ L Ω']
          exact σ.commutes (algebraMap L L⟮t⟯ _) }
      induction hc using adjoin_induction with
      | mem z hz =>
        obtain ⟨μ, rfl⟩ := hz
        exact h_inj_177 μ ▸ (mm Ω F Ω' F' ι j hj μ.1 μ.2 σ').2 ⟨j', hj'⟩
      | algebraMap c => exact σ.commutes c
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | mul a b _ _ ha hb => rw [map_mul, ha, hb]
      | inv a _ ha => rw [map_inv₀, ha]
  rw [hg', hC] at key
  exact key.trans (Nat.mul_le_mul_left _ (LinearMap.finrank_le_finrank_of_injective (f := (inclusion hle).toLinearMap)
    (inclusion hle).injective))

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
