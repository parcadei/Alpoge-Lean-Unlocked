module
public import P.ResidueEqZeroIffValLtOne_M04743

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open _root_.w_arith.AbelianHeights_1.Dual
open scoped NNReal

namespace ValuedFieldEvaluation
variable [Algebra base_field ℂ] {s : AbsoluteValueExtensionPoint} {w : Valuation ℂ ℝ≥0} {J : Type} {T : J → ℂ}

theorem stalk_closed_point_to_apply (hG : is_gauss_valuation_on_family s w T) (c : base_field) : w (algebraMap base_field ℂ c) = s.v c := by
  classical
  have h := hG (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases h0 : c = 0
  · simp [h0]
  refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
  · rw [MvPolynomial.coeff_C]
    split_ifs <;> simp
  · simp [MvPolynomial.mem_support_iff, h0]
  · simp

theorem valuation_eq_sup_coeff (hG : is_gauss_valuation_on_family s w T) (K : Ground_1) (P : MvPolynomial J K) :
    w (MvPolynomial.eval₂ (exists_valuation_adapted_coordinates K) T P) = P.support.sup fun d => w (exists_valuation_adapted_coordinates K (P.coeff d)) := by
  classical
  have h := hG (P.map (algebraMap K base_field))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h
  refine h.trans ?_
  rw [MvPolynomial.support_map_of_injective _ (algebraMap K base_field).injective]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_map, ← stalk_closed_point_to_apply hG]
  rfl

theorem exists_base_element_same_valuation_3 (hG : is_gauss_valuation_on_family s w T) {K : Ground_1} {E : Subfield ℂ}
    (hE : E = Subfield.closure (Set.range (exists_valuation_adapted_coordinates K) ∪ Set.range T)) {z : ℂ} (hz : z ∈ E) :
    ∃ c : K, w z = w (exists_valuation_adapted_coordinates K c) := by
  classical
  let _ : Algebra K ℂ := (exists_valuation_adapted_coordinates K).toAlgebra
  have key : ∀ P : MvPolynomial J K, ∃ c : K, w (MvPolynomial.aeval T P) = w (exists_valuation_adapted_coordinates K c) := fun P => by
    have h : w (MvPolynomial.aeval T P) = P.support.sup fun d => w (exists_valuation_adapted_coordinates K (P.coeff d)) :=
      valuation_eq_sup_coeff hG K P
    rcases P.support.eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, by rw [h, h0]; simp⟩
    · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ h0 fun d => w (exists_valuation_adapted_coordinates K (P.coeff d))
      exact ⟨P.coeff d, h.trans hd⟩
  have hz' : z ∈ IntermediateField.adjoin K (Set.range T) := by
    rw [hE] at hz
    exact hz
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := ht
  obtain ⟨a, ha⟩ := key P
  obtain ⟨b, hb⟩ := key Q
  exact ⟨a / b, by simp only [map_div₀]; exact congrArg₂ (· / ·) ha hb⟩

omit [Algebra base_field ℂ] in
theorem is_algebraic_of_map_of_field_le {Ω A B : Type} [Field Ω] [Field A] [Field B] [Algebra A B] (j : B →+* Ω)
    {E : Subfield Ω} (hE : E ≤ (j.comp (algebraMap A B)).fieldRange) {y : B} (hy : IsAlgebraic E (j y)) :
    IsAlgebraic A y := by
  let _ : Algebra E (j.comp (algebraMap A B)).fieldRange := (Subfield.inclusion hE).toAlgebra
  have _ : IsScalarTower E (j.comp (algebraMap A B)).fieldRange Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hS : IsAlgebraic (j.comp (algebraMap A B)).fieldRange (j y) :=
    hy.extendScalars (Subfield.inclusion hE).injective
  exact hS.of_ringHom_of_comp_eq (j.comp (algebraMap A B)).rangeRestrictField j
    (RingHom.rangeRestrictField_bijective _).2 j.injective (RingHom.ext fun _ => rfl)

end ValuedFieldEvaluation

open ValuedFieldEvaluation in
public theorem finite_condition_of_witt_homogeneity : WittHomogeneityHypotheses → number_field_ideal_principle → valuation_range_and_basis_condition := by
  intro k _ _ K _ J _ s w T E M hG hE h_le_7173 hM F _ _ g x ζ hx hζ h_loc_22117
  have h_loc_18873 : ∀ c : K, ζ (algebraMap K F c) = exists_valuation_adapted_coordinates K c := fun c => RingHom.congr_fun hζ c
  constructor
  · intro y
    obtain ⟨c, h_loc_15537, hc⟩ := (hM (ζ y) (h_loc_22117 y)).2.1
    obtain ⟨a, ha⟩ := exists_base_element_same_valuation_3 hG hE h_loc_15537
    exact ⟨a, by rw [Valuation.comap_apply, Valuation.comap_apply, hc, ha, h_loc_18873]⟩
  let ζ' : F →+* M := ζ.codRestrict M h_loc_22117
  let _ : Algebra F M := ζ'.toAlgebra
  let _ : Algebra K M := (ζ'.comp (algebraMap K F)).toAlgebra
  have _ : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hKM : ∀ c : K, (algebraMap K M c : ℂ) = exists_valuation_adapted_coordinates K c := h_loc_18873
  have h_ne_zero_976 : ∀ j, T j ∈ E := fun j => hE ▸ Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
  let TM : J → M := fun j => ⟨T j, h_le_7173 (h_ne_zero_976 j)⟩
  have h_loc_3028 : ∀ P : MvPolynomial J K, w.comap M.subtype (MvPolynomial.aeval TM P) =
      P.support.sup fun d => w.comap M.subtype (algebraMap K M (P.coeff d)) := fun P => by
    have hsub : M.subtype.comp (algebraMap K M) = exists_valuation_adapted_coordinates K := RingHom.ext hKM
    rw [Valuation.comap_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hsub]
    exact (valuation_eq_sup_coeff hG K P).trans (Finset.sup_congr rfl fun d _ => congrArg w (hKM (P.coeff d)).symm)
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range TM)) M := by
    refine ⟨fun y => is_algebraic_of_map_of_field_le M.subtype ?_ (hM y y.2).1⟩
    rw [hE, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact RingHom.mem_fieldRange.2 ⟨algebraMap K _ c, hKM c⟩
    · exact RingHom.mem_fieldRange.2 ⟨⟨TM j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩, rfl⟩
  have hN : Algebra.trdeg K M ≤ Cardinal.mk J := by
    have _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range TM)) M :=
      IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
    exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range TM)).trans Cardinal.mk_range_le
  have hF : Algebra.trdeg K F = g := by
    have hB : IsTranscendenceBasis K x := by
      refine hx.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
      rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
      have _ := hx.2
      infer_instance
    rw [← hB.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  obtain ⟨T', hind, h_loc_17349⟩ := transcendence_degree_bound_of_gauss_norm (w.comap M.subtype) TM h_loc_3028 hN hF
  exact ⟨T', ((k.dual_intermediate_valuation_restriction K F g x).2.2 hx).2.1 T' hind, h_loc_17349⟩

end w_arith.AbelianHeights_1.RelativeForm_1
