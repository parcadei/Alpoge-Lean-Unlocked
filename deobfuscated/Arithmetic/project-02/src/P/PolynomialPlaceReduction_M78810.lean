import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220
import P.OrderSubConstIff_M18351

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem polynomial_place_reduction : valued_extension_property_3 := by
  intro hC hK h_le_3895 hO L Ω F _ _ _ _ _ _ b S V hb hV f β y hn hβ hy
  have k := hK L Ω F b S V hb hV
  have ch := h_le_3895 L Ω F b S V hb hV f hn.full
  have exists_theta_mem_mul_with_smul_identity := (hO L Ω F b S V hb hV f hn).2.1
  let Y : ∀ i, S.K i := Function.update (fun i => algebraMap L _ (β.2.val y)) β.1 y
  have AnalyticPolynomials_1 : Y β.1 = y := Function.update_self ..
  have DedekindArithmetic_10 : ∀ i, i ≠ β.1 → Y i = algebraMap L _ (β.2.val y) := fun i h => Function.update_of_ne h ..
  have weierstrass_aux_coordinates : ∀ γ : S.monodromy_comparison_condition, γ = β ∨ γ = S.adj_100 β → γ.2.finrank_le_sum_local_contributions 0 (Y γ.1) ∧ γ.2.val (Y γ.1) = β.2.val y := by
    have h0 : β.2.finrank_le_sum_local_contributions 0 (Y β.1) ∧ β.2.val (Y β.1) = β.2.val y := by rw [AnalyticPolynomials_1]; exact ⟨hy, rfl⟩
    rintro γ (rfl | rfl)
    · exact h0
    · by_cases h : S.adj_100 β = β
      · rw [h]; exact h0
      · rw [DedekindArithmetic_10 _ (S.other β h)]
        exact ⟨Place_1.constant_regular_at_place _ hC.field_algebra_condition _, Place_1.constant_mem_and_eval _ hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 _⟩
  let χ : S.monodromy_comparison_condition → L := fun γ => if γ = β ∨ γ = S.adj_100 β then 1 else 0
  have : ∀ i, ∃ q : S.K i, (i ≠ β.1 → i ≠ (S.adj_100 β).1 → q = 0) ∧ ∀ P, V.EquivariantDomainMap f ⟨i, P⟩ → P.finrank_le_sum_local_contributions 0 q ∧ P.finrank_le_sum_local_contributions 0 (Y i * q) ∧
      (⟨i, P⟩ ∈ insert β S.filtration_data_of_injective_cast → P.val q = χ ⟨i, P⟩ ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩) := fun i => by
    by_cases hi : i ≠ β.1 ∧ i ≠ (S.adj_100 β).1
    · have v0 : ∀ P : Place_1 L (S.K i), P.val 0 = 0 := fun P => (P.place_val_eq_zero_iff hC (Or.inl rfl)).2 (Or.inl rfl)
      refine ⟨0, fun _ _ => rfl, fun P _ => ⟨Or.inl rfl, Or.inl (mul_zero _), fun _ => ?_⟩⟩
      have : χ ⟨i, P⟩ = 0 := if_neg fun h => h.elim (fun h => hi.1 (congrArg Sigma.fst h)) fun h =>
        hi.2 (congrArg Sigma.fst h)
      simp [this, v0]
    obtain ⟨Q, hQ⟩ := exists_of_prescribed_valuation hC ((k.pow_dvd_of_mem_sup_span i f).1 (ch.pow_dvd_of_mem_sup_span i)).2
    have fin : {P : Place_1 L (S.K i) | V.EquivariantDomainMap f ⟨i, P⟩ ∧ (⟨i, P⟩ ∈ insert β S.filtration_data_of_injective_cast ∨ ¬P.finrank_le_sum_local_contributions 0 (Y i))}.Finite := by
      refine (((insert β S.filtration_data_of_injective_cast).finite_toSet.preimage
        (sigma_mk_injective (β := fun i => Place_1 L (S.K i)) (i := i)).injOn).union
        (t := {P : Place_1 L (S.K i) | ¬P.finrank_le_sum_local_contributions 0 (Y i)}) ?_).subset fun P h => h.2.imp Finset.mem_coe.2 id
      by_cases h0 : Y i = 0
      · simp [h0, Place_1.finrank_le_sum_local_contributions]
      · exact (hC.algebraic_relation _ _ _ h0).subset fun x h h1 => h (Or.inr h1.ge)
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hC.finite_field_condition_14 L (S.K i) fin.toFinset Q (fun P => algebraMap L _ (χ ⟨i, P⟩))
      (fun P => 1 + |P.valuation_pow_degree_le_of_total_degree_le (Y i)|) fun hh => hQ (fin.mem_toFinset.1 hh).1
    refine ⟨q, fun h1 h2 => absurd ⟨h1, h2⟩ hi, fun P hP => ?_⟩
    by_cases hT : P ∈ fin.toFinset
    · have h1 := (order_sub_const_iff hC P _ _).1 (P.place_order_antitone (le_add_of_nonneg_right (abs_nonneg _)) (bracket_quadratic_form_le P hT))
      suffices P.finrank_le_sum_local_contributions 0 (Y i * q) ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩ from ⟨h1.1, this.1, fun _ => ⟨h1.2, this.2⟩⟩
      by_cases h : (⟨i, P⟩ : S.monodromy_comparison_condition) = β ∨ ⟨i, P⟩ = S.adj_100 β
      · have h2 := weierstrass_aux_coordinates _ h
        exact ⟨by simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h2.1 h1.1, by
          rw [P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h2.1 h1.1, h1.2, ← h2.2]⟩
      · have h2 := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (Or.inr (le_refl (P.valuation_pow_degree_le_of_total_degree_le (Y i)))) (bracket_quadratic_form_le P hT)
        rw [← order_sub_const_iff hC]
        simp only [χ, if_neg h, map_zero, sub_zero, mul_zero] at h2 ⊢
        exact P.place_order_antitone (by have := neg_abs_le (P.valuation_pow_degree_le_of_total_degree_le (Y i)); omega) h2
    · have h1 := definable_formula_exists_arrays P hT (by rintro rfl; exact hQ hP)
      have h2 := not_or.1 fun h => hT (fin.mem_toFinset.2 ⟨hP, h⟩)
      exact ⟨h1, by simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (not_not.1 h2.2) h1, fun h => absurd h h2.1⟩
  choose q q0 hq using this
  have sym : ∀ γ, χ γ = χ (S.adj_100 γ) := fun γ => by
    refine if_congr (or_comm.trans (or_congr ?_ S.adjoint_relation_injective_1.eq_iff.symm)) rfl rfl
    exact ⟨fun h => by rw [h]; exact S.pointwise_refl_eq_1 β, fun h => by rw [← h]; exact (S.pointwise_refl_eq_1 γ).symm⟩
  have nd := fun γ (hγ : γ ∈ S.filtration_data_of_injective_cast) => (hq γ.1 γ.2 (hn.glue γ hγ).1).2.2 (Finset.mem_insert_of_mem hγ)
  obtain ⟨s, hs, e1⟩ := exists_theta_mem_mul_with_smul_identity q (fun γ hγ => (hq _ _ hγ).1) fun γ hγ => by
    rw [(nd γ hγ).1, (nd _ (S.adjoint_mem_iff.2 hγ)).1]; exact sym γ
  obtain ⟨a, ha, e2⟩ := exists_theta_mem_mul_with_smul_identity (fun i => Y i * q i) (fun γ hγ => (hq _ _ hγ).2.1) fun γ hγ => by
    rw [(nd γ hγ).2, (nd _ (S.adjoint_mem_iff.2 hγ)).2]; exact congrArg _ (sym γ)
  refine ⟨s, hs, a, ha, ?_, fun i h1 h2 => (hV.ad_mul_vec_eq_zero_map _ _ (hs.2 i)).1 (by rw [e1, q0 i h1 h2]), by rw [e1, e2, AnalyticPolynomials_1],
    fun h => by rw [e1, e2, DedekindArithmetic_10 _ (S.other β (S.mem_moved_set_iff_1.1 h)), Algebra.smul_def]⟩
  unfold ResidueValuationFamily.ev
  rw [e1, ((hq β.1 β.2 hβ).2.2 (Finset.mem_insert_self _ _)).1]
  exact if_pos (Or.inl rfl)

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
