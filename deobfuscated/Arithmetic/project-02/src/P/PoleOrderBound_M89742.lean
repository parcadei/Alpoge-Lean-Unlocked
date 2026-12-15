import P.NumberFieldCoordinateConditions_M92955
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem CommonFormallyEtaleHypersurfaceChart.pole_order_bound (hC : Bou_101) (hL : field_extension_parameter_condition) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] {u : F}
    (hu : u ≠ 0) (P : Place_1 Ω F) : exists_monic_division_degree_bound Ω {1, u} P = max 0 (-P.valuation_pow_degree_le_of_total_degree_le u) := by
  obtain ⟨h1, -, h2⟩ := (hL Ω F).1 {1, u} (pair_one_admissible u)
  have a1 := (P.filtration_iff_le_valuation one_ne_zero).1 ((hC.algebraic_extension_condition_1 Ω F _ _).1 (h1 1 (by simp)) P)
  have a2 := (P.filtration_iff_le_valuation hu).1 ((hC.algebraic_extension_condition_1 Ω F _ _).1 (h1 u (by simp)) P)
  have a3 := P.neighborhood_condition_prod hC.intermediate_field_polynomial_condition_holds_6
  obtain ⟨-, s, hs, -, e⟩ := h2 P
  rcases Finset.mem_insert.1 hs with rfl | hs
  · omega
  · rw [Finset.mem_singleton.1 hs] at e
    omega

theorem weighted_eval_linear : uniform_polynomial_growth := by
  intro ⟨hC, _⟩ hV hL L Ω K _ _ _ _ _ t x ht hx B hB
  have := hx.closed
  have local_orbit_comparison : ∀ S : Finset K, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
      (_ : IsCurveFunctionField Ω F) (y : F), algebraMap F K y = x ∧ ∀ s : S, ∃ a, algebraMap F K a = s := fun S =>
    let ⟨F, hF, h, hS⟩ := hV L Ω K t x ht hx S
    ⟨F, _, _, _, inferInstance, hF, ⟨x, h⟩, rfl, fun s => ⟨⟨s, hS s s.2⟩, rfl⟩⟩
  obtain ⟨F, _, _, _, _, _, y, h, -⟩ := local_orbit_comparison ∅
  have key : ∀ S : Finset F, polynomial_family_relation S → finrank Ω⟮y⟯ F * B (exi_113 K t) (is_algebraic_of_mem_adjoin_1 K S) = (exists_monic_division_degree_bound Ω S).finrank_adjoin_le_card_of_galois_labels := fun S hS =>
    (hB.has_100 F y h S _ hS.eval_ne_zero_iff_eventually).fibre
  have d0 := (zero_lt_one.trans_le (flag_rank_pos hC hx h)).ne'
  have s1 : SamePowerClasses L Ω (exi_113 K t) (is_algebraic_of_mem_adjoin_1 K ({1, algebraMap Ω F t} : Finset F)) := fun V _ => by
    rw [vanishing_bound_eq_valuation, pair_valuation_eq_max, ← IsScalarTower.algebraMap_apply]
  have t0 : t ≠ 0 := fun e => ht.trans (e ▸ isAlgebraic_zero)
  refine ⟨mul_left_cancel₀ d0 ?_, fun D => ?_, mul_left_cancel₀ d0 ?_, s1.polynomial_expression_bound_map_of_monomials.effective_form_of_parameter_identities (effective_form_of_polynomial_relation (pair_one_admissible _)), fun D hD => ?_⟩
  · have : exists_monic_division_degree_bound Ω ({1, algebraMap Ω F t} : Finset F) = 0 := Finsupp.ext fun P => by
      rw [CommonFormallyEtaleHypersurfaceChart.pole_order_bound hC hL (by simpa using t0), hC.field_algebra_condition Ω F P t t0]
      simp
    rw [s1.polynomial_expression_bound_map_of_monomials.right hB, key _ (pair_one_admissible _), this]
    simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
  · induction D using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add D D' h h' =>
      obtain ⟨q, h⟩ := h
      obtain ⟨q', h'⟩ := h'
      exact ⟨q + q', by simp [h, h']⟩
    | single S q =>
      obtain ⟨F, _, _, _, _, _, y, h, hS⟩ := local_orbit_comparison S.1
      choose a ha using hS
      have d0 := (zero_lt_one.trans_le (flag_rank_pos hC hx h)).ne'
      obtain ⟨s, hs, s0⟩ := S.2
      have a0 : algebraMap F K ∘ a ≠ 0 := Function.ne_iff.2 ⟨⟨s, hs⟩, by simpa [ha] using s0⟩
      have s2 : SamePowerClasses L Ω (Finsupp.single S 1) (exists_multiple_of_eigenvalue_mem (algebraMap F K ∘ a)) := fun V _ => by
        simp only [valuation_bound_single, valuation_bound_eq_sup a0, Function.comp, ha]
        exact (Finset.sup_attach _ _).symm
      refine ⟨q * ((exists_linear_derivation_matrix Ω a).finrank_adjoin_le_card_of_galois_labels / finrank Ω⟮y⟯ F), ?_⟩
      rw [← Finsupp.smul_single_one, map_smul, s2.polynomial_expression_bound_map_of_monomials.right hB, Rat.smul_def]
      push_cast
      rw [← (hB.has_100 F y h _ a fun e => a0 (by simp [e])).fibre, mul_div_cancel_left₀ _ d0]
  · have s2 : SamePowerClasses L Ω (is_algebraic_of_mem_adjoin_1 K ({1, x} : Finset K)) (is_algebraic_of_mem_adjoin_1 K ({1, y} : Finset F)) := fun V _ => by
      rw [pair_valuation_eq_max, pair_valuation_eq_max, h]
      rfl
    have mv := singleton_relation_of_trivial_reduction hx h _ (List.mem_singleton_self _)
    have frame_residual : y ≠ 0 := by simpa only [map_zero] using mv 0
    have : exists_monic_division_degree_bound Ω ({1, y} : Finset F) = (hol_100 Ω y).mapRange (fun n => max 0 (-n)) (by simp) :=
      Finsupp.ext fun P => by rw [CommonFormallyEtaleHypersurfaceChart.pole_order_bound hC hL frame_residual, Finsupp.mapRange_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation frame_residual]
    rw [s2.polynomial_expression_bound_map_of_monomials.right hB, key _ (pair_one_admissible _), this, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_mapRange_index fun _ => rfl, mul_one]
    exact_mod_cast (hC.divisor_degree_1 Ω F _ mv).2
  · rw [s1.polynomial_expression_bound_map_of_monomials.both hB ParameterIdentities.rfl]
    exact effective_form_bound_nonneg hB (pair_one_admissible _) hD

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
