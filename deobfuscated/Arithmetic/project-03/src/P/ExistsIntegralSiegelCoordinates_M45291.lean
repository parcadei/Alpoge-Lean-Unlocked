module
public import P.FrameIndexWeight_M53790

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}
theorem exists_integral_siegel_coordinates {G : ℕ → ℕ} (hC : field_extension_type G) (E : FinitelyIndexedField) (ψ : relative_polynomial g →+* E.K) {s : ℕ}
    (hw : E.Inv_100 s fun o => ψ (relative_polynomial_of_index g M o)) :
    ∃ z : Fin (G s) → relative_polynomial g, E.Inv_100 (G s) (fun i => ψ (z i)) ∧
      (∀ i, z i ∈ level_subfield g M ∧ IsIntegral (relative_level_subalgebra g M) (z i)) ∧
      ∀ x ∈ level_subfield g M, IsIntegral (relative_level_subalgebra g M) x →
        x ∈ Submodule.span (relative_level_subalgebra g M) (Set.range z) := by
  classical
  set w := fun o => ψ (relative_polynomial_of_index g M o)
  obtain ⟨z', map_product_le_add_degree_1, hz', hlo_136⟩ := hC E s _ w hw
  set psi_lift_eq_phi : relative_polynomial g →ₐ[ℚ] E.K := ψ.toRatAlgHom
  have hinj : Function.Injective ψ := ψ.injective
  have hgen : ∀ y ∈ gen w, ∃ x ∈ level_subfield g M, ψ x = y := by
    intro y hy
    have hle : (gen w).toSubfield ≤ (level_subfield g M).map ψ := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · rintro _ ⟨o, rfl⟩
        exact Subfield.mem_map.2 ⟨relative_polynomial_of_index g M o, Subfield.subset_closure ⟨o, rfl⟩, rfl⟩
    exact Subfield.mem_map.1 (hle hy)
  have h_loc_9932 : ∀ r ∈ relative_level_subalgebra g M, ψ r ∈ rat_adjoin_range w := by
    have hle : relative_level_subalgebra g M ≤ (rat_adjoin_range w).comap psi_lift_eq_phi := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Algebra.subset_adjoin ⟨o, rfl⟩)
    exact fun r hr => hle hr
  have h_exists_193 : ∀ t ∈ rat_adjoin_range w, ∃ r ∈ relative_level_subalgebra g M, ψ r = t := by
    have hle : rat_adjoin_range w ≤ (relative_level_subalgebra g M).map psi_lift_eq_phi := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Subalgebra.mem_map.2 ⟨relative_polynomial_of_index g M o, Algebra.subset_adjoin ⟨o, rfl⟩, rfl⟩)
    exact fun t ht => Subalgebra.mem_map.1 (hle ht)
  let f : relative_level_subalgebra g M →ₐ[ℚ] rat_adjoin_range w :=
    (psi_lift_eq_phi.comp (relative_level_subalgebra g M).val).codRestrict _ fun r => h_loc_9932 r r.2
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨r, hr, rfl⟩ := h_exists_193 t ht
    exact ⟨⟨r, hr⟩, rfl⟩
  have hcomm : (algebraMap (rat_adjoin_range w) E.K).comp f.toRingHom =
      ψ.comp (algebraMap (relative_level_subalgebra g M) (relative_polynomial g)) := RingHom.ext fun _ => rfl
  have hlo_120 : ∀ x, IsIntegral (rat_adjoin_range w) (ψ x) → IsIntegral (relative_level_subalgebra g M) x := by
    rintro x ⟨p, projection_intertwines_matrix, hp⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f.toRingHom hf p)) projection_intertwines_matrix
    refine ⟨q, hqm, hinj ?_⟩
    rw [Polynomial.hom_eval₂, ← hcomm, ← Polynomial.eval₂_map, hq, hp, map_zero]
  choose z h_loc_4881 h_lt_119 using fun i => hgen (z' i) (hz' i).1
  obtain rfl : z' = fun i => ψ (z i) := funext fun i => (h_lt_119 i).symm
  refine ⟨z, map_product_le_add_degree_1, fun i => ⟨h_loc_4881 i, hlo_120 _ (hz' i).2⟩, fun x hx hxi => ?_⟩
  have hmem : ψ x ∈ gen w := by
    have hle : level_subfield g M ≤ (gen w).toSubfield.comap ψ := Subfield.closure_le.2 (by
      rintro _ ⟨o, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩)
    exact hle hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (hlo_136 _ hmem (IsIntegral.map_of_comp_eq f.toRingHom ψ hcomm hxi))
  choose r hr using fun i => hf (c i)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨r, hinj ?_⟩
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hr i]
  rfl

end w_arith.AbelianHeights_1.PolynomialRelations_11
