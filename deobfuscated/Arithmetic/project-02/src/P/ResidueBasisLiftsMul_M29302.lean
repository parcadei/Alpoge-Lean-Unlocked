import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

namespace PolynomialIntermediateField

open Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

theorem residue_basis_lifts_mul {σ τ : Ω ≃ₐ[ℂ] Ω} (hσ : ResidueBasisLifts F σ) (hτ : ResidueBasisLifts F τ) : ResidueBasisLifts F ⇑(σ * τ) := by
  obtain ⟨a, ha⟩ := hσ
  obtain ⟨b, hb⟩ := hτ
  exact ⟨b.trans a, fun c => by simp [ha, hb]⟩

theorem residue_basis_lifts_one : ResidueBasisLifts F ⇑(1 : Ω ≃ₐ[ℂ] Ω) := ⟨RingEquiv.refl F, fun c => by simp⟩

variable (F) in
def associated_field_set (x : Ω) : Set Ω := {y | ∃ σ : Ω ≃ₐ[ℂ] Ω, ResidueBasisLifts F σ ∧ σ x = y}

theorem finite_orbit_of_flat_derivation_rigidity [IsCurveFunctionField Ω F] (hU : coefficients_in_subfield) (hO : intermediate_field_polynomial_hypothesis) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, ParameterIdentities d → Flat F d → d = 0)
    (x : Ω) : (associated_field_set F x).Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  have hσ : ∀ n, ∃ σ : Ω ≃ₐ[ℂ] Ω, ResidueBasisLifts F σ ∧ σ x = f n := fun n => (f n).2
  choose σ hl hx using hσ
  obtain ⟨Ω', F', _, _, _, _, _, i, e, j, j', hi, he, H⟩ := hU Ω F hg σ hl
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  obtain ⟨μ, hμ⟩ : e x ∈ Set.range i := hr ▸ Set.mem_range_self x
  refine H x μ hμ.symm (Set.Subsingleton.finite fun m hm n hn => f.injective (Subtype.ext ?_))
  rw [← hx m, ← hx n]
  exact hm.trans hn.symm

theorem fixed_element_of_residue_basis_lifts [IsCurveFunctionField Ω F] (hC : absolute_value_valuation_compatibility_1) (hO : intermediate_field_polynomial_hypothesis) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, ParameterIdentities d → Flat F d → d = 0)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[ℂ] Ω, ResidueBasisLifts F σ → σ c = c) : c ∈ derivation_vanishes_on_generated_field Ω F := by
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  have h_loc_7060 : e.range = i.range := SetLike.coe_injective (by simpa [AlgHom.coe_range] using hr.symm)
  let σ : Ω ≃ₐ[ℂ] Ω := (AlgEquiv.ofInjectiveField e).trans
    ((Subalgebra.equivOfEq _ _ h_loc_7060).trans (AlgEquiv.ofInjectiveField i).symm)
  have key : ∀ y, i (σ y) = e y := by
    intro y
    have h1 : ∀ z : i.range, i ((AlgEquiv.ofInjectiveField i).symm z) = z := fun z => by
      conv_rhs => rw [← (AlgEquiv.ofInjectiveField i).apply_symm_apply z]
      rfl
    exact h1 _
  have ring_hom_ext_of_surjective_mod : GeneratingFieldBaseChange (i.toRingHom.comp σ.toRingEquiv.toRingHom) j' := by
    have : i.toRingHom.comp σ.toRingEquiv.toRingHom = e.toRingHom := RingHom.ext key
    rw [this]
    exact he
  have hl : ResidueBasisLifts F σ := hC Ω F Ω' F' i.toRingHom j hi hg σ.toRingEquiv j' ring_hom_ext_of_surjective_mod
  rw [← key c, hc σ hl]

theorem is_algebraic_of_finite_orbit_1 (M : IntermediateField ℂ Ω) (x : Ω) (hfin : (associated_field_set F x).Finite)
    (hM : ∀ c, (∀ σ : Ω ≃ₐ[ℂ] Ω, ResidueBasisLifts F σ → σ c = c) → c ∈ M) : IsAlgebraic M x := by
  classical
  set s := hfin.toFinset with hs
  have hp : ∀ σ : Ω ≃ₐ[ℂ] Ω, ResidueBasisLifts F σ →
      (∏ y ∈ s, (X - C y)).map (σ : Ω →+* Ω) = ∏ y ∈ s, (X - C y) := by
    intro σ hσ
    have h_loc_2541 : s.image σ = s := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · simp only [Finset.mem_image, hs, Set.Finite.mem_toFinset] at hz ⊢
        obtain ⟨y, ⟨τ, hτ, rfl⟩, rfl⟩ := hz
        exact ⟨σ * τ, residue_basis_lifts_mul hσ hτ, rfl⟩
      · rw [Finset.card_image_of_injective _ σ.injective]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe]
    conv_rhs => rw [← h_loc_2541]
    rw [Finset.prod_image fun a _ b _ h => σ.injective h]
  have hcoeff : ∀ n, (∏ y ∈ s, (X - C y)).coeff n ∈ M := fun n => hM _ fun σ hσ => by
    simpa [coeff_map] using congrArg (coeff · n) (hp σ hσ)
  obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap M Ω) _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩)
  have h_monic_17 : (∏ y ∈ s, (X - C y)).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hxs : x ∈ s := by
    rw [hs, Set.Finite.mem_toFinset]
    exact ⟨1, residue_basis_lifts_one, rfl⟩
  refine ⟨q, fun h0 => h_monic_17.ne_zero ?_, ?_⟩
  · rw [← hq, h0, Polynomial.map_zero]
  · rw [aeval_def, eval₂_eq_eval_map, hq, eval_prod]
    exact Finset.prod_eq_zero hxs (by simp)

end PolynomialIntermediateField

open PolynomialIntermediateField in
theorem intermediate_field_polynomial_relation_13 : field_polynomial_criterion_1 := by
  intro hC h_ne_zero_462 hO hU g hg
  obtain ⟨Ω, F, _, _, _, _, _, hgen, hdim, exists_chain_preimage⟩ := h_ne_zero_462 g hg
  have hg2 : 2 ≤ prime_matrix_condition_of_siegel_geometry Ω F := hgen ▸ hg
  have hd : Algebra.trdeg ℂ Ω = (3 * prime_matrix_condition_of_siegel_geometry Ω F - 3 : ℕ) := by rw [hgen]; exact hdim
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, hgen, hdim, ⟨fun x => ?_⟩⟩⟩
  exact is_algebraic_of_finite_orbit_1 _ x (finite_orbit_of_flat_derivation_rigidity hU hO hg2 hd exists_chain_preimage x)
    fun c hc => fixed_element_of_residue_basis_lifts hC hO hg2 hd exists_chain_preimage c hc

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
