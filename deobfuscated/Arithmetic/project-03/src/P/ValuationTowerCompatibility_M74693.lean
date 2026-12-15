module
public import P.IntermediateValuationConditionHolds_M50325

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Polynomial IsLocalRing

private theorem valuation_comap_of_local_hom {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    (B : ValuationSubring E) (W : ValuationSubring Ω)
    (hW : ∀ x : B, ((algebraMap E Ω).comp B.subtype) x ∈ W.toSubring)
    (hloc : IsLocalHom (((algebraMap E Ω).comp B.subtype).codRestrict W.toSubring hW)) :
    W.comap (algebraMap E Ω) = B := by
  ext x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hx => ?_, fun hx => hW ⟨x, hx⟩⟩
  by_contra hxB
  have hx0 : x ≠ 0 := by rintro rfl; exact hxB B.zero_mem
  have hinv : x⁻¹ ∈ B := (B.mem_or_inv_mem x).resolve_left hxB
  have hu : IsUnit (((algebraMap E Ω).comp B.subtype).codRestrict W.toSubring hW ⟨x⁻¹, hinv⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap E Ω x, hx⟩, ?_⟩
    apply Subtype.ext
    simp [hx0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_left_inv
  have hb' : (b : E) * x⁻¹ = 1 := congrArg Subtype.val hb
  rw [mul_inv_eq_one₀ hx0] at hb'
  exact hxB (hb' ▸ b.2)

private theorem exists_nonunit_of_prod_nonunit {Ω : Type} [Field Ω] (W : ValuationSubring Ω)
    (s : Multiset Ω) (hs : ∀ a ∈ s, a ∈ W) (h : s.prod ∈ W.nonunits) :
    ∃ a ∈ s, a ∈ W.nonunits := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, ValuationSubring.mem_nonunits_iff, map_one] at h
    exact absurd h (lt_irrefl _)
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    by_cases ha : a ∈ W.nonunits
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · have h1 : W.valuation a = 1 := le_antisymm
        ((W.valuation_le_one_iff a).2 (hs a (Multiset.mem_cons_self _ _)))
        (not_lt.1 (fun h' => ha ((W.mem_nonunits_iff).2 h')))
      rw [ValuationSubring.mem_nonunits_iff, map_mul, h1, one_mul,
        ← ValuationSubring.mem_nonunits_iff] at h
      obtain ⟨b, hb, hb'⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) h
      exact ⟨b, Multiset.mem_cons_of_mem hb, hb'⟩

private theorem is_unit_add_mem_maximal_ideal {R : Type} [CommRing R] [IsLocalRing R] {u m : R}
    (hu : IsUnit u) (hm : m ∈ maximalIdeal R) : IsUnit (u + m) := by
  by_contra h
  have h' : u + m ∈ maximalIdeal R := (mem_maximalIdeal _).2 h
  have : u ∈ maximalIdeal R := by simpa using (maximalIdeal R).sub_mem h' hm
  exact (mem_maximalIdeal _).1 this hu

private theorem henselian_of_unique_valuation_extension {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    [IsAlgClosed Ω] [IsGalois E Ω] (B : ValuationSubring E)
    (hU : ∀ W₁ W₂ : ValuationSubring Ω, W₁.comap (algebraMap E Ω) = B →
      W₂.comap (algebraMap E Ω) = B → W₁ = W₂) :
    HenselianLocalRing B := by
  set φ : B →+* Ω := (algebraMap E Ω).comp B.subtype with hφ
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing φ
  have h_loc_4403 : W.comap (algebraMap E Ω) = B := valuation_comap_of_local_hom B W hW hloc
  set ψ : B →+* W := φ.codRestrict W.toSubring hW
  have hσ : ∀ (σ : Ω ≃ₐ[E] Ω) (x : Ω), σ x ∈ W ↔ x ∈ W := by
    intro σ x
    have h := hU (W.comap (σ : Ω →+* Ω)) W ?_ h_loc_4403
    · have h' := ValuationSubring.mem_comap (A := W) (f := (σ : Ω →+* Ω)) (x := x)
      rw [h] at h'
      exact h'.symm
    · rw [ValuationSubring.comap_comap]
      convert h_loc_4403 using 2
      ext y
      simp
  have h_loc_5199 : ∀ (σ : Ω ≃ₐ[E] Ω) (x : Ω), σ x ∈ W.nonunits ↔ x ∈ W.nonunits := by
    intro σ x
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
      hσ, map_eq_zero]
  have trace_bound_of_entry_bounds : ∀ y : E, algebraMap E Ω y ∈ W.nonunits ↔ y ∈ B.nonunits := by
    intro y
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
      ← ValuationSubring.mem_comap (A := W), h_loc_4403, map_eq_zero]
  have hfix : ∀ (σ : Ω ≃ₐ[E] Ω) (b : B), σ (φ b) = φ b := fun σ b => σ.commutes _
  have hcoe : ∀ (f : B[X]) (a : W), ((((f.map ψ).eval a : W)) : Ω) = f.eval₂ φ (a : Ω) := by
    intro f a
    rw [eval_map]
    exact hom_eval₂ f ψ W.subtype a
  refine { is_henselian := fun f hf a₀ h₀ h₁ => ?_ }
  set G : Polynomial Ω := f.map φ with hG
  have h_measurable_43 : G.Monic := hf.map φ
  have hroots : ∀ α ∈ G.roots, α ∈ W := by
    intro α hα
    have hint : IsIntegral W α := by
      refine ⟨f.map ψ, hf.map ψ, ?_⟩
      have h := (mem_roots h_measurable_43.ne_zero).1 hα
      rw [IsRoot, hG, eval_map] at h
      rw [eval₂_map]
      exact h
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    exact hy ▸ y.2
  have hsplit : G = (G.roots.map fun a => X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_measurable_43
      (IsAlgClosed.card_roots_eq_natDegree)).symm
  have heval : G.eval (φ a₀) = (G.roots.map fun a => φ a₀ - a).prod := by
    conv_lhs => rw [hsplit]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  have hne_106 : G.eval (φ a₀) ∈ W.nonunits := by
    rw [hG, eval_map, eval₂_at_apply, hφ, RingHom.comp_apply, trace_bound_of_entry_bounds,
]
    exact ValuationSubring.coe_mem_nonunits_iff.2 h₀
  rw [heval] at hne_106
  obtain ⟨d, hd, hdn⟩ := exists_nonunit_of_prod_nonunit W _ (by
    intro d hd
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hd
    exact W.sub_mem (hW a₀) (hroots α hα)) hne_106
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hd
  have h_loc_23836 := hroots α hα
  have h_loc_25239 : f.eval₂ φ α = 0 := by
    have h := (mem_roots h_measurable_43.ne_zero).1 hα
    rwa [IsRoot, hG, eval_map] at h
  have h_le_4205 : α - φ a₀ ∈ W.nonunits := by
    rw [← neg_sub]
    exact neg_mem hdn
  have huniq : ∀ β : Ω, β ∈ W → f.eval₂ φ β = 0 → β - φ a₀ ∈ W.nonunits → β = α := by
    intro β h_loc_467 h_loc_20098 h_loc_13390
    have hmax : ∀ (γ : W), (γ : Ω) - φ a₀ ∈ W.nonunits → γ - ψ a₀ ∈ maximalIdeal W := by
      intro γ hγ
      rw [← ValuationSubring.coe_mem_nonunits_iff]
      exact hγ
    have has_deriv_at_radial_eval : IsUnit ((f.map ψ).derivative.eval ⟨α, h_loc_23836⟩) := by
      have hu : IsUnit ((f.map ψ).derivative.eval (ψ a₀)) := by
        rw [derivative_map, eval_map, eval₂_at_apply]
        exact h₁.map ψ
      have hdvd := sub_dvd_eval_sub (⟨α, h_loc_23836⟩ : W) (ψ a₀) (f.map ψ).derivative
      have hm : (f.map ψ).derivative.eval ⟨α, h_loc_23836⟩ - (f.map ψ).derivative.eval (ψ a₀) ∈
          maximalIdeal W := by
        obtain ⟨c, hc⟩ := hdvd
        rw [hc]
        exact (maximalIdeal W).mul_mem_right _ (hmax ⟨α, h_loc_23836⟩ h_le_4205)
      simpa using is_unit_add_mem_maximal_ideal hu hm
    have key := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub
      (f := f.map ψ) (a := ⟨α, h_loc_23836⟩) (b := ⟨β, h_loc_467⟩)
      (Subtype.ext (by rw [hcoe]; exact h_loc_25239)) (Subtype.ext (by rw [hcoe]; exact h_loc_20098)) (by
        rw [← mem_nonunits_iff, ← mem_maximalIdeal]
        have := (maximalIdeal W).sub_mem (hmax ⟨α, h_loc_23836⟩ h_le_4205) (hmax ⟨β, h_loc_467⟩ h_loc_13390)
        simpa using this) has_deriv_at_radial_eval
    exact (congrArg Subtype.val key).symm
  have h_loc_19325 : ∀ σ : Ω ≃ₐ[E] Ω, σ α = α := by
    intro σ
    refine huniq (σ α) ((hσ σ α).2 h_loc_23836) ?_ ?_
    · have h := hom_eval₂ f φ (σ : Ω →+* Ω) α
      have hc : (σ : Ω →+* Ω).comp φ = φ := RingHom.ext (hfix σ)
      rw [hc, h_loc_25239, map_zero] at h
      exact h.symm
    · rw [← hfix σ a₀, ← map_sub, h_loc_5199]
      exact h_le_4205
  obtain ⟨e, he⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed α).2 h_loc_19325
  have heB : e ∈ B := by
    rw [← h_loc_4403, ValuationSubring.mem_comap, he]
    exact h_loc_23836
  refine ⟨⟨e, heB⟩, ?_, ?_⟩
  · have hinj : Function.Injective φ :=
      (algebraMap E Ω).injective.comp Subtype.val_injective
    apply hinj
    rw [map_zero, ← eval₂_at_apply, hφ, RingHom.comp_apply]
    simpa [he] using h_loc_25239
  · rw [← ValuationSubring.coe_mem_nonunits_iff, ← trace_bound_of_entry_bounds]
    show algebraMap E Ω (e - (a₀ : E)) ∈ W.nonunits
    rw [map_sub, he]
    exact h_le_4205

theorem valuation_tower_compatibility_1 : valuation_restriction_condition_9 := by
  intro hU L' N _ _ _ _ F h_arg_13499 _ _ h_arg_7099 E hFE
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toRingHom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L' E).injective
  have : IsGalois E (AlgebraicClosure E) := inferInstance
  refine henselian_of_unique_valuation_extension (Ω := AlgebraicClosure E) _ fun W₁ W₂ h₁ h₂ => ?_
  have hcomap : ∀ W : ValuationSubring (AlgebraicClosure E),
      W.comap (algebraMap E (AlgebraicClosure E)) = h_arg_13499.comap (algebraMap E N) →
      W.comap (algebraMap F (AlgebraicClosure E)) = h_arg_13499.comap (algebraMap F N) := by
    intro W hW
    rw [IsScalarTower.algebraMap_eq F E (AlgebraicClosure E), ← ValuationSubring.comap_comap, hW,
      ValuationSubring.comap_comap]
    rfl
  have : Algebra.IsAlgebraic F N := Algebra.IsAlgebraic.of_finite F N
  have h_loc_11983 : Algebra.IsAlgebraic F E := by
    refine ⟨fun x => ?_⟩
    let g : E →ₐ[F] N := { E.val.toRingHom with commutes' := fun _ => rfl }
    exact (isAlgebraic_algHom_iff g Subtype.val_injective).1
      (Algebra.IsAlgebraic.isAlgebraic (g x))
  have halg : Algebra.IsAlgebraic F (AlgebraicClosure E) := Algebra.IsAlgebraic.trans F E _
  exact hU F (AlgebraicClosure E) halg W₁ W₂ (by rw [hcomap W₁ h₁]; exact h_arg_7099)
    (by rw [hcomap W₁ h₁, hcomap W₂ h₂])

end w_arith.AbelianHeights_1
