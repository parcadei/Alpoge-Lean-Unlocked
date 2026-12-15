import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M53115

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace valued_subfield_property

variable {n : ℕ}

theorem transcendence_basis_bot {F : Type} [Field F] [CharZero F] {T : Fin n → F}
    (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis (⊥ : IntermediateField ℚ F) T := by
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ F) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hT

theorem map_adjoint_polynomial (ext : FieldExtensionData.absolute_value_valuation_condition_1) (X Y : Mie_100 n) (ι : X.K →+* Y.K)
    (h : ι ∘ X.τ = Y.τ) (j : Fin n) (a : X.K) : ι (X.D j a) = Y.D j (ι a) := by
  let _ : Algebra X.K Y.K := ι.toAlgebra
  have : IsScalarTower ℚ X.K Y.K := IsScalarTower.of_algebraMap_eq fun q => by
    simp [RingHom.algebraMap_toAlgebra, map_ratCast]
  let d₁ : Derivation ℚ X.K Y.K := (Algebra.linearMap X.K Y.K).compDer (X.D j)
  let d₂ : Derivation ℚ X.K Y.K := (Y.D j).compAlgebraMap X.K
  have hd₁ : ∀ x, d₁ x = ι (X.D j x) := fun x => rfl
  have hd₂ : ∀ x, d₂ x = Y.D j (ι x) := fun x => rfl
  have key := ext X.K ⊥ Y.K (Fin n) X.τ (transcendence_basis_bot X.basis) (d₁ - d₂) ?_ ?_
  · have h' := congrArg (fun d : Derivation ℚ X.K Y.K => d a) key
    simp only [Derivation.sub_apply, hd₁, hd₂, Derivation.zero_apply] at h'
    exact sub_eq_zero.mp h'
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    rw [Derivation.map_algebraMap]
  · intro i
    have hi : ι (X.τ i) = Y.τ i := congrFun h i
    rw [Derivation.sub_apply, hd₁, hd₂, hi, X.dual, Y.dual]
    split_ifs <;> simp

theorem map_derivation_height (X Y : Mie_100 n) (ι : X.K →+* Y.K)
    (hD : ∀ j a, ι (X.D j a) = Y.D j (ι a)) (u : Fin n → X.K) :
    ι (derivation_height X.D u) = derivation_height Y.D (ι ∘ u) := by
  unfold derivation_height
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [RingHom.mapMatrix_apply, map_div₀, hD]

theorem alg_of_size_map_iff (X Y : Mie_100 n) (ι : X.K →+* Y.K) (h : ι ∘ X.τ = Y.τ) (s : ℕ) (a : X.K) :
    Alg_102 s Y.τ (ι a) ↔ Alg_102 s X.τ a := by
  have hf : (fun o : Option (Fin n) => o.elim (ι a) Y.τ) = ι ∘ fun o => o.elim a X.τ := by
    funext o
    cases o with
    | none => rfl
    | some l => exact (congrFun h l).symm
  have wed_100 : ∀ H : MvPolynomial (Option (Fin n)) ℤ,
      aeval (fun o : Option (Fin n) => o.elim (ι a) Y.τ) H =
        ι (aeval (fun o : Option (Fin n) => o.elim a X.τ) H) := by
    intro H
    rw [hf, MvPolynomial.map_aeval, MvPolynomial.aeval_def,
      RingHom.ext_int (ι.comp (algebraMap ℤ X.K)) (algebraMap ℤ Y.K)]
    rfl
  unfold Alg_102 Exceptional_1
  simp only [wed_100, map_eq_zero_iff ι ι.injective]

theorem exists_ideal_character_extension (X Y : Mie_100 n) (ι : X.K →+* Y.K) (O : ValuationSubring X.K) :
    ∃ O' : ValuationSubring Y.K, O'.comap ι = O := by
  obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.map ι O.toLocalSubring)
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hV
  have is_unit_of_matrix_base_change : ∀ z, z ∈ O → ι z ∈ (LocalSubring.map ι O.toLocalSubring).toSubring := by
    intro z hz
    rw [LocalSubring.map_toSubring]
    exact ⟨z, hz, rfl⟩
  refine ⟨V, le_antisymm ?_ fun z hz => ValuationSubring.mem_comap.2 (hle (is_unit_of_matrix_base_change z hz))⟩
  intro x hx
  rw [ValuationSubring.mem_comap] at hx
  by_contra h_loc_13692
  have hx0 : x ≠ 0 := fun h => h_loc_13692 (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_loc_13692
  have h_loc_4304 : ι x ≠ 0 := (map_ne_zero ι).2 hx0
  have hunit : IsUnit (Subring.inclusion hle ⟨ι x⁻¹, is_unit_of_matrix_base_change _ hinv⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ι x, hx⟩, ?_⟩
    apply Subtype.ext
    show ι x⁻¹ * ι x = 1
    rw [map_inv₀, inv_mul_cancel₀ h_loc_4304]
  have hu := isUnit_of_map_unit (Subring.inclusion hle) _ hunit
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have hb' : (b : Y.K) = ι x := by
    have h1 := congrArg Subtype.val hb
    change ι x⁻¹ * (b : Y.K) = 1 at h1
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀, inv_inv]
  have dedekind_bound_of_eliminant : (b : Y.K) ∈ Subring.map ι O.toLocalSubring.toSubring := by
    rw [← LocalSubring.map_toSubring]
    exact b.2
  obtain ⟨z, hz, hzb⟩ := dedekind_bound_of_eliminant
  exact h_loc_13692 (ι.injective (hzb.trans hb') ▸ hz)

theorem exists_filtered_section_pair (dual : FieldExtensionData.valuation_compatibility_with_absolute_values) (ext : FieldExtensionData.absolute_value_valuation_condition_1)
    {F : Type} [Field F] [CharZero F] (τ : Fin n → F) (hb : IsTranscendenceBasis ℚ τ) :
    ∃ D : Basis (Fin n) F (Derivation ℚ F F), rational_derivation_coordinate_condition D τ := by
  obtain ⟨D', -, h_loc_16134⟩ := dual F ⊥ (Fin n) τ (transcendence_basis_bot hb)
  have hlo_136 : ∀ d : Derivation ℚ F F, d = ∑ i, d (τ i) • D' i := by
    intro d
    have h := ext F ⊥ F (Fin n) τ (transcendence_basis_bot hb) (d - ∑ i, d (τ i) • D' i) ?_ ?_
    · exact sub_eq_zero.mp h
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      rw [Derivation.sub_apply, Derivation.map_algebraMap, Derivation.map_algebraMap, sub_zero]
    · intro i
      simp [Derivation.smul_apply, h_loc_16134]
  have hli : LinearIndependent F D' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h' := congrArg (fun d : Derivation ℚ F F => d (τ j)) hg
    simpa [Derivation.smul_apply, h_loc_16134] using h'
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span F (Set.range D') := by
    intro d _
    rw [hlo_136 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Basis.mk hli commuting_matrix_polynomial_relation, fun i j => ?_⟩
  rw [Basis.coe_mk]
  exact h_loc_16134 i j

theorem fg_of_lie_word_values_mem (Y : Mie_100 n) (K : IntermediateField ℚ Y.K) (hK : ∀ l, Y.τ l ∈ K) : K.FG := by
  let F₀ := IntermediateField.adjoin ℚ (Set.range Y.τ)
  have h_le_4352 : F₀ ≤ K := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hK)
  have : Algebra.EssFiniteType ℚ Y.K := IntermediateField.fg_top_iff.1 Y.fg
  have : Algebra.EssFiniteType F₀ Y.K := Algebra.EssFiniteType.of_comp ℚ F₀ Y.K
  have : Algebra.IsAlgebraic F₀ Y.K := Y.basis.isAlgebraic_field
  have : Module.Finite F₀ Y.K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨t, ht⟩ := IntermediateField.fg_of_noetherian (IntermediateField.extendScalars h_le_4352)
  have polynomial_height_condition_holds_8 : K = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ ↑t) := by
    rw [← IntermediateField.adjoin_adjoin_left, ht, IntermediateField.extendScalars_restrictScalars]
  rw [polynomial_height_condition_holds_8]
  exact IntermediateField.fg_adjoin_of_finite ((Set.finite_range _).union t.finite_toSet)

theorem exists_spanning_selection (dual : FieldExtensionData.valuation_compatibility_with_absolute_values) (ext : FieldExtensionData.absolute_value_valuation_condition_1) (Y : Mie_100 n)
    (K : IntermediateField ℚ Y.K) (hK : ∀ l, Y.τ l ∈ K) :
    ∃ (X : Mie_100 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K := by
  let τ' : Fin n → K := fun l => ⟨Y.τ l, hK l⟩
  have hb : IsTranscendenceBasis ℚ τ' :=
    IsTranscendenceBasis.of_comp K.val Subtype.val_injective Y.basis
  obtain ⟨D, hD⟩ := exists_filtered_section_pair dual ext τ' hb
  have hfg : (⊤ : IntermediateField ℚ K).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (fg_of_lie_word_values_mem Y K hK))
  exact ⟨{ K := K, τ := τ', D := D, basis := hb, dual := hD, fg := hfg }, algebraMap K Y.K, rfl,
    Subtype.range_coe⟩

end valued_subfield_property

theorem valued_subfield_property : valued_field_condition_11 := by
  intro dual ext n Y
  refine ⟨fun X ι h => ?_, fun K hK => valued_subfield_property.exists_spanning_selection dual ext Y K hK⟩
  have hD := valued_subfield_property.map_adjoint_polynomial ext X Y ι h
  exact ⟨hD, valued_subfield_property.map_derivation_height X Y ι hD, valued_subfield_property.alg_of_size_map_iff X Y ι h,
    valued_subfield_property.exists_ideal_character_extension X Y ι⟩

end w_arith.PolynomialLinearAlgebra_1.Cone
