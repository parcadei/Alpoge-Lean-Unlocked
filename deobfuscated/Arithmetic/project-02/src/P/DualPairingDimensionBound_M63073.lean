import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

namespace IntegralAscent

section Group

variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F] (K : Type) [Field K] [Algebra K Ω]

def field_stabilizer : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {τ | ResidueBasisLifts F τ}
  one_mem' := ⟨RingEquiv.refl F, fun _ => rfl⟩
  mul_mem' := by
    rintro τ₁ τ₂ ⟨j₁, h₁⟩ ⟨j₂, h₂⟩
    exact ⟨j₂.trans j₁, fun c => by simp [h₁, h₂]⟩
  inv_mem' := by
    rintro τ ⟨j, h⟩
    refine ⟨j.symm, fun c => j.injective ?_⟩
    rw [RingEquiv.apply_symm_apply, h]
    simp

end Group

theorem dual_pairing_dimension_bound {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (M : IntermediateField ℂ Ω) [Algebra.IsAlgebraic M Ω] (i e : Ω →+* Ω')
    (h_loc_7060 : ∀ m ∈ M, i m = e m) (z : Ω) : ∃ r, e z = i r := by
  set P := (minpoly M z).map (algebraMap M Ω) with hP
  have hP0 : P ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))
  have hcomp : i.comp (algebraMap M Ω) = e.comp (algebraMap M Ω) := by
    ext m
    exact h_loc_7060 m m.2
  have hz : (P.map i).eval (e z) = 0 := by
    rw [hP, Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))] at hz
  simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
    hP0, sub_eq_zero] at hz
  obtain ⟨a, -, ha⟩ := hz
  exact ⟨a, ha⟩

theorem mem_generated_field_of_fixed {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    [Algebra.IsAlgebraic (derivation_vanishes_on_generated_field Ω F) Ω] (hC : absolute_value_valuation_compatibility_1) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F) (x : Ω)
    (hx : ∀ τ ∈ field_stabilizer F (derivation_vanishes_on_generated_field Ω F), τ x = x) : x ∈ derivation_vanishes_on_generated_field Ω F := by
  have : IsAlgClosed Ω := IsCurveFunctionField.is_alg_closed F
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have h_loc_19329 : ∀ m ∈ derivation_vanishes_on_generated_field Ω F, i.toRingHom m = e.toRingHom m :=
    fun m hm => hm Ω' F' i e j j' hi he
  choose ρ hρ using dual_pairing_dimension_bound (derivation_vanishes_on_generated_field Ω F) i.toRingHom e.toRingHom h_loc_19329
  choose ρ' h_loc_17569 using dual_pairing_dimension_bound (derivation_vanishes_on_generated_field Ω F) e.toRingHom i.toRingHom fun m hm => (h_loc_19329 m hm).symm
  have h_inj_57 : Function.Injective i := i.toRingHom.injective
  have h_inj_73 : Function.Injective e := e.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hρ h_loc_17569
  let r : Ω ≃ₐ[derivation_vanishes_on_generated_field Ω F] Ω :=
    { toFun := ρ
      invFun := ρ'
      left_inv := fun z => h_inj_73 (by rw [← h_loc_17569, hρ])
      right_inv := fun z => h_inj_57 (by rw [← hρ, h_loc_17569])
      map_mul' := fun a b => h_inj_57 (by rw [← hρ, map_mul, map_mul, hρ, hρ])
      map_add' := fun a b => h_inj_57 (by rw [← hρ, map_add, map_add, hρ, hρ])
      commutes' := fun m => h_inj_57 (by rw [← hρ]; exact (h_loc_19329 m m.2).symm) }
  have ring_hom_ext_of_surjective_mod : i.toRingHom.comp r.toRingEquiv.toRingHom = e.toRingHom := by
    ext z
    exact (hρ z).symm
  have hr : r ∈ field_stabilizer F (derivation_vanishes_on_generated_field Ω F) :=
    hC Ω F Ω' F' i.toRingHom j hi hg r.toRingEquiv j' (ring_hom_ext_of_surjective_mod ▸ he)
  rw [hρ x]
  exact congrArg i (hx r hr).symm

end IntegralAscent

open IntegralAscent in
theorem integral_polynomial_relation_6 : polynomial_extension_condition_38 := by
  intro hC hD g Ω F _ _ _ _ hG hg σ hσ
  have := hG.has_100
  have : IsAlgClosed Ω := hG.has_100.is_alg_closed
  have := hG.alg
  have : IsAlgClosure (derivation_vanishes_on_generated_field Ω F) Ω := ⟨inferInstance, hG.alg⟩
  have : CharZero (derivation_vanishes_on_generated_field Ω F) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have : IsGalois (derivation_vanishes_on_generated_field Ω F) Ω := {}
  have hg' : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F := hG.integral_basis_comparison ▸ hg
  obtain ⟨s, hs⟩ := hD Ω F 0
  let K : IntermediateField (derivation_vanishes_on_generated_field Ω F) Ω := IntermediateField.adjoin (derivation_vanishes_on_generated_field Ω F) (s : Set Ω)
  have : FiniteDimensional (derivation_vanishes_on_generated_field Ω F) K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h_subset_84 : K.fixingSubgroup ≤ field_stabilizer F (derivation_vanishes_on_generated_field Ω F) := by
    intro τ hτ
    obtain ⟨j, hj, -⟩ := hs τ.toRingEquiv fun c hc =>
      (mem_fixingSubgroup_iff _).1 hτ c (IntermediateField.subset_adjoin _ _ hc)
    exact ⟨j, hj⟩
  have hopen :=
    Subgroup.isOpen_mono h_subset_84 K.fixingSubgroup_isOpen
  let H : ClosedSubgroup (Ω ≃ₐ[derivation_vanishes_on_generated_field Ω F] Ω) :=
    ⟨field_stabilizer F (derivation_vanishes_on_generated_field Ω F), Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : IntermediateField.fixedField H.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_bot]
    exact ⟨⟨x, mem_generated_field_of_fixed hC hg' x fun τ hτ => hx ⟨τ, hτ⟩⟩, rfl⟩
  have htop : field_stabilizer (Ω := Ω) F (derivation_vanishes_on_generated_field Ω F) = ⊤ := by
    have := InfiniteGalois.fixingSubgroup_fixedField H
    rw [hfix, IntermediateField.fixingSubgroup_bot] at this
    exact this.symm
  let σ' : Ω ≃ₐ[derivation_vanishes_on_generated_field Ω F] Ω := AlgEquiv.ofRingEquiv (f := σ) fun m => hσ m m.2
  have hσ' : σ' ∈ field_stabilizer (Ω := Ω) F (derivation_vanishes_on_generated_field Ω F) := htop ▸ Subgroup.mem_top σ'
  exact hσ'

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
