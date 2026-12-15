import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_tower_compatibility

theorem automorphism_fixes_intermediate_field {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : IntermediateField K Ω}
    (γ : Ω ≃ₐ[B] Ω) {a : Ω} (ha : a ∈ B) : γ a = a :=
  γ.commutes ⟨a, ha⟩

def exists_bounded_stabilizer_lift {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) : (Ω ≃ₐ[B] Ω) →* (Ω ≃ₐ[A] Ω) where
  toFun γ := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun a => automorphism_fixes_intermediate_field γ (h a.2)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem coe_restricted_derivation {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) (γ : Ω ≃ₐ[B] Ω) (a : Ω) : exists_bounded_stabilizer_lift h γ a = γ a := rfl

theorem coordinate_transcendental {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω] (z : F)
    (hz : ∀ c : Ω, z ≠ algebraMap Ω F c) : Transcendental Ω z := by
  intro ha
  have hi := ha.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω z
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hi))
  exact hz c hc.symm

theorem finite_dimensional_isup_fields {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {ι : Type} [Finite ι]
    (N : ι → IterateUpperBound L t) :
    FiniteDimensional L⟮t⟯ (⨆ i, (N i).1 : IntermediateField L⟮t⟯ Ω) := by
  have : ∀ i, FiniteDimensional L⟮t⟯ (N i).1 := fun i => (N i).2
  exact IntermediateField.finiteDimensional_iSup_of_finite

end valuation_tower_compatibility

theorem valuation_tower_compatibility : valuation_degree_condition_2 := by
  intro k L Ω F _ _ _ _ _ _ t ht C Φ
  have := ht.closed
  choose norm_kronecker_eq_mul h_loc_9611 using C.cont
  refine ⟨?_, ?_⟩
  ·
    let is_compatible_lie_extension : IntermediateField L⟮t⟯ Ω := ⨆ u : Φ, (norm_kronecker_eq_mul u.1).1
    have h0 : FiniteDimensional L⟮t⟯ is_compatible_lie_extension := valuation_tower_compatibility.finite_dimensional_isup_fields fun u : Φ => norm_kronecker_eq_mul u.1
    have := C.N.2
    let N' : IterateUpperBound L t := ⟨C.N.1 ⊔ is_compatible_lie_extension, IntermediateField.finiteDimensional_sup _ _⟩
    have hle : C.N.1 ≤ N'.1 := le_sup_left
    refine ⟨⟨N', C.X, C.ρ.comp (valuation_tower_compatibility.exists_bounded_stabilizer_lift hle), fun γ c => C.map_aeval_eq_aeval_map_of_compatible _ c, fun γ => C.fix _,
      fun f => ⟨norm_kronecker_eq_mul f, fun γ hγ => h_loc_9611 f _ hγ⟩⟩, rfl, hle, fun γ u hu => ?_⟩
    show C.ρ (valuation_tower_compatibility.exists_bounded_stabilizer_lift hle γ) u = u
    refine h_loc_9611 u _ fun a ha => ?_
    rw [valuation_tower_compatibility.coe_restricted_derivation]
    refine valuation_tower_compatibility.automorphism_fixes_intermediate_field γ ?_
    exact le_sup_right (a := C.N.1) ((le_iSup (fun u : Φ => (norm_kronecker_eq_mul u.1).1) ⟨u, hu⟩) ha)
  · intro b w z hw
    have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := by
      intro c hc
      have := (hw c).2
      rw [hc, sub_self, map_zero] at this
      exact absurd this (ne_of_lt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have trace_bound_of_entry_bounds := valuation_tower_compatibility.coordinate_transcendental z hnc
    have hfin : FiniteDimensional Ω⟮z⟯ F := (k.has_100.divisor_degree_1 Ω F z hnc).1
    obtain ⟨n, v, hinj, hlist⟩ := k.place_index_condition L Ω F b.1 (k.alg_closed_extension_of_trivial_reduction ht b) z trace_bound_of_entry_bounds hfin
    have hs : ∀ i j : Fin (n + 1), ∃ f : F, i ≠ j → v i f ≠ v j f := by
      intro i j
      by_cases hij : i = j
      · exact ⟨0, fun h => absurd hij h⟩
      · by_contra hc
        push Not at hc
        exact hij (hinj (Valuation.ext fun f => (hc f).2))
    choose sep hsep using hs
    let S : Finset F :=
      insert z (Finset.univ.image fun p : Fin (n + 1) × Fin (n + 1) => sep p.1 p.2)
    refine ⟨⟨⨆ f : S, (norm_kronecker_eq_mul f.1).1, valuation_tower_compatibility.finite_dimensional_isup_fields fun f : S => norm_kronecker_eq_mul f.1⟩,
      fun γ hγ h_cont_63 => ?_⟩
    have hfix : ∀ f ∈ S, C.ρ γ f = f := fun f hf =>
      h_loc_9611 f γ fun a ha => hγ a ((le_iSup (fun f : S => (norm_kronecker_eq_mul f.1).1) ⟨f, hf⟩) ha)
    let w' : Valuation F ℝ≥0 := w.comap (C.ρ γ : F →+* F)
    have hg : IntegralValuationPresentation b.1 w' z := by
      intro c
      have hz : C.ρ γ z = z := hfix z (Finset.mem_insert_self _ _)
      have hb : b.1 (γ c) = b.1 c := (h_cont_63 c).symm
      refine ⟨?_, ?_⟩
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [C.map_aeval_eq_aeval_map_of_compatible, (hw _).1, hb]
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [map_sub, C.map_aeval_eq_aeval_map_of_compatible, hz, (hw _).2, hb]
    obtain ⟨i, hi⟩ := (hlist w').1 hg
    obtain ⟨j, hj⟩ := (hlist w).1 hw
    have hij : i = j := by
      by_contra eva_108
      apply hsep i j eva_108
      rw [hi, hj]
      simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
      rw [hfix]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
    intro f
    have := congrArg (fun v : Valuation F ℝ≥0 => v f) (hi.symm.trans (hij ▸ hj))
    simpa [w', Valuation.comap_apply, RingEquiv.coe_toRingHom] using this

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
