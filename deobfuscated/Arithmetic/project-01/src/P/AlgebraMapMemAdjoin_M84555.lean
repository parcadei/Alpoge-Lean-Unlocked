module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.DedekindFactorizationConditionHolds_M73065
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual

open NumberField IsDedekindDomain Neron_1 IntermediateField

namespace has_class_group_bound

section adjoin_base_change_eq_top

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
  {b : L →+* L'} {g : ℕ} {x : Fin g → K}

theorem algebra_map_mem_adjoin (hK : IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) {c : K}
    (hc : c ∈ adjoin L (Set.range x)) : algebraMap K K' c ∈ adjoin L' (Set.range (algebraMap K K' ∘ x)) := by
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap L' K').comp b).toAlgebra
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_loc_9112 : K →ₐ[L] K' := { algebraMap K K' with commutes' := fun l => RingHom.congr_fun hK.1 l }
  have h1 : h_loc_9112 c ∈ (adjoin L (Set.range x)).map h_loc_9112 := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : adjoin L (h_loc_9112 '' Set.range x) ≤ (adjoin L' (Set.range (algebraMap K K' ∘ x))).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin L' _ ⟨j, rfl⟩
  exact h2 h1

theorem finite_dimensional_adjoin_base_change_1 (hK : IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (hfin : FiniteDimensional (adjoin L (Set.range x)) K) :
    FiniteDimensional (adjoin L' (Set.range (algebraMap K K' ∘ x))) K' := by
  set K₀ := adjoin L (Set.range x)
  set M := adjoin L' (Set.range (algebraMap K K' ∘ x))
  let e := Module.finBasis K₀ K
  let f : K₀ →+* M := ((algebraMap K K').comp (algebraMap K₀ K)).codRestrict M fun c => algebra_map_mem_adjoin hK c.2
  have hint : ∀ i, IsIntegral M (algebraMap K K' (e i)) := fun i =>
    IsIntegral.map_of_comp_eq f (algebraMap K K') (RingHom.ext fun _ => rfl) (IsIntegral.of_finite K₀ (e i))
  let N := adjoin M (Set.range (algebraMap K K' ∘ e))
  haveI : FiniteDimensional M N := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  have hN : N = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) :=
      hK.2.2 ▸ Subfield.mem_top z
    refine (Subfield.closure_le (t := N.toSubfield)).2 ?_ hz
    rintro _ (⟨q, rfl⟩ | ⟨k, rfl⟩)
    · exact N.algebraMap_mem ⟨algebraMap L' K' q, M.algebraMap_mem q⟩
    · rw [← e.sum_repr k, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (N.algebraMap_mem (f (e.repr k i))) (IntermediateField.subset_adjoin M _ ⟨i, rfl⟩)
  exact LinearEquiv.finiteDimensional ((IntermediateField.equivOfEq hN).trans IntermediateField.topEquiv).toLinearEquiv

theorem dual_tangent_family_map (hK : IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (hx : Dua_100 L x) :
    Dua_100 L' (algebraMap K K' ∘ x) := by
  letI : Algebra L L' := b.toAlgebra
  exact ⟨number_ring_factorization.dedekind_factorization_condition_holds L K L' K' x hK hx.1, finite_dimensional_adjoin_base_change_1 hK hx.2⟩

end adjoin_base_change_eq_top

theorem number_field_embedding_property {L : Type} [Field L] [NumberField L] (a : L →+* base_field) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L base_field) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L base_field := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ base_field) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

theorem mem_valuation_ring_of_map_mem {K' F : Type} [Field K'] [Field F] (ψ : K' →+* F) (O : ValuationSubring K')
    (B : ValuationSubring F) (hB : O.toLocalSubring.map ψ ≤ B.toLocalSubring) {y : K'} (hy : ψ y ∈ B) : y ∈ O := by
  by_contra h_mem_1530
  have hy0 : y ≠ 0 := fun h => h_mem_1530 (h ▸ O.zero_mem)
  have hinv : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left h_mem_1530
  obtain ⟨hle, hloc⟩ := hB
  have h_analytic_18 : ψ y⁻¹ ∈ (O.toLocalSubring.map ψ).toSubring := by
    rw [LocalSubring.map_toSubring]
    exact ⟨y⁻¹, hinv, rfl⟩
  let z : (O.toLocalSubring.map ψ).toSubring := ⟨ψ y⁻¹, h_analytic_18⟩
  have hunit : IsUnit (Subring.inclusion hle z) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ψ y, hy⟩, Subtype.ext ?_⟩
    change ψ y⁻¹ * ψ y = 1
    rw [← map_mul, inv_mul_cancel₀ hy0, map_one]
  haveI := hloc
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (isUnit_of_map_unit (Subring.inclusion hle) z hunit)
  obtain ⟨o, ho, h_arg_8498⟩ := Subring.mem_map.1 (show (w : F) ∈ O.toLocalSubring.toSubring.map ψ from w.2)
  have h1 : ψ (y⁻¹ * o) = ψ 1 := by
    rw [map_mul, h_arg_8498, map_one]
    exact congrArg Subtype.val hw
  have h2 := ψ.injective h1
  rw [inv_mul_eq_one₀ hy0] at h2
  exact h_mem_1530 (h2 ▸ ho)

end has_class_group_bound

open has_class_group_bound in
public theorem dedekind_arithmetic_bound_4 : core_condition_rho := by
  intro _ h_le_5627 h_loc_18930 special_linear backward_orbit_weight L K F _ _ _ _ _ _ a ψ nonvanishing_on_closed_ball_of_frequently g m hcov
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, height_linear_forms_le⟩ := backward_orbit_weight L K F a ψ nonvanishing_on_closed_ball_of_frequently
  obtain ⟨L₁, hL₁, extension_size_le, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : Dua_100 L (fun j => (m.coord j : K)) := ((h_loc_18930 L K g).1 m).1
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hK' => ?_⟩
  obtain ⟨a', ha'⟩ := (special_linear L₁ (algebraMap L₁ base_field)).2.2.2 L' b
  have hab : a'.comp (b.comp a₁) = a := by rw [← RingHom.comp_assoc, ha']; rfl
  obtain ⟨ψ', h_loc_19099, h_arg_14072, hrange⟩ := (height_linear_forms_le L' (b.comp a₁) a' hab).2 K' hK'
  have hme_104 : c ∈ L₁ := extension_size_le (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have hc' : a' (b ⟨c, hme_104⟩) = c := RingHom.congr_fun ha' ⟨c, hme_104⟩
  have h_loc_9247 : ψ' (algebraMap L' K' (b ⟨c, hme_104⟩)) = algebraMap base_field F c := by
    rw [← RingHom.comp_apply, h_loc_19099.1, RingHom.comp_apply, hc']
  have h_loc_10293 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, h_arg_14072]
  have h_mem_1343 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S h_arg_12149 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap base_field F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, h_arg_12149, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨b ⟨q, hq⟩, RingHom.congr_fun ha' ⟨q, hq⟩⟩, rfl⟩
  refine ⟨b ⟨c, hme_104⟩, fun O' h_loc_12522 _ => ?_, (map_ne_zero b).2 fun h => hc0 (congrArg Subtype.val h)⟩
  let LocalAutomorphismCompatibility : ValuationSubring K' := { O'.toSubring with mem_or_inv_mem' := h_loc_12522.1 }
  obtain ⟨B, hB⟩ := (LocalAutomorphismCompatibility.toLocalSubring.map ψ').exists_le_valuationSubring
  obtain ⟨S, h_arg_12149, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (h_mem_1343 S h_arg_12149 z hz)
    exact ⟨y, mem_valuation_ring_of_map_mem ψ' LocalAutomorphismCompatibility B hB (hSB _ hz), rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S h_arg_12149
  choose A' hA' h_loc_12833 using fun j => hpre _ (hmem j).1
  choose f' hf' h_loc_5425 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨n, A', f', fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((h_le_5627 L' K' base_field F a' ψ' g (n + 1)
    (Fin.cons (algebraMap L' K' (b ⟨c, hme_104⟩) * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') h_loc_19099.1).2 (number_field_embedding_property a')
    ⟨_, dual_tangent_family_map hK' hxb⟩ ?_)
  · rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    simp only [gram_form_eq_quadratic_of_sum, neg_smul, neg_neg] at hsum
    rw [AffineFunctionFieldModel.base_change_volume_form, smul_smul]
    exact hsum
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, h_loc_9247, h_loc_10293, h_loc_12833]
    have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
      funext fun j => h_loc_10293 _
    have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (h_loc_5425 j)
    rw [hx']
    simp only [hf'']
    rw [heq]
    simp only [gram_form_eq_quadratic_of_sum, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]

end w_arith.AbelianHeights_1.Dual
