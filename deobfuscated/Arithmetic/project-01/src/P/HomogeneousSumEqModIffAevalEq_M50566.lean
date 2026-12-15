import P.PolynomialExpressionBoundMapOfMonomial_M15281
import P.WittCoordinateLift_M17593
import P.ExistsAuxiliaryPolynomialDegreeBound_M40849
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
open E291425 (finrank_adjoin_le_card_of_galois_labels Place_1)
abbrev Φ : Type := RatFunc base_field
instance : E291425.IsCurveFunctionField base_field Φ := E291425.curve_function_field_of_generator RatFunc.transcendental_X RatFunc.adjoin_X
def hom_200 : Fin 2 → Φ := ![RatFunc.X, 1]
theorem homogeneous_sum_ne_zero : hom_200 ≠ 0 := fun h => one_ne_zero (congrFun h 1)
theorem homogeneous_eq_zero_of_aeval_eq_zero {G : GeneratedDegreeBound base_field 1} {d : ℕ} (h : G.IsHomogeneous d) (z : aeval hom_200 G = 0) : G = 0 := by
  rw [← Polynomial.homogenize_eq_of_isHomogeneous h rfl, transcendental_iff.1 RatFunc.transcendental_X _
    ((comp_aeval_apply _ (Polynomial.aeval RatFunc.X) G).trans ((congrArg (aeval · G) (funext fun i => by
      fin_cases i <;> simp [hom_200])).trans z)), Polynomial.homogenize_zero]
theorem height_homogeneous_scaling {ι : Type} [Fintype ι] {G : ι → GeneratedDegreeBound base_field 1} {m : ℕ} (h : ∀ i, (G i).IsHomogeneous m)
    (z : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : E291425.ht base_field (fun i => aeval hom_200 (G i)) = m * E291425.ht base_field hom_200 := by
  have : ∀ v : Place_1 base_field Φ, v.valuation_pair_one_supported (fun i => aeval hom_200 (G i)) = m * v.valuation_pair_one_supported hom_200 := fun v => by
    obtain ⟨x, hx⟩ := v.exists_center_of_proper_1 homogeneous_sum_ne_zero
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (z x h)
    exact Place_1.valuation_eq_of_exact_order (i := i) (fun j => ((Place_1.pullback_place_iff (h j)).1 (v.eq_zero_of_valuation_independence hom_200 _)).mono (add_zero _).ge)
      fun k => hi ((hx.pullback_place_iff (h i)).1 ((Place_1.pullback_place_iff (h i)).2 k))
  simp only [E291425.ht, this, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (m : ℤ)).map_finsum (E291425.negative_valuation_support_finite hom_200)).symm
theorem base_scalar_height_eq_zero (c : base_field) : finrank_adjoin_le_card_of_galois_labels base_field (algebraMap base_field Φ c) = 0 := by
  simpa [-RatFunc.algebraMap_eq_C] using (E291425.sum_positive_orders_eq_degree (k := base_field) (algebraMap base_field Φ c)).symm
theorem galois_label_degree_one : finrank_adjoin_le_card_of_galois_labels base_field (1 : Φ) = 0 := map_one (algebraMap base_field Φ) ▸ base_scalar_height_eq_zero 1
theorem adjoin_bound_inv (u : Φ) : finrank_adjoin_le_card_of_galois_labels base_field u⁻¹ = finrank_adjoin_le_card_of_galois_labels base_field u := by
  have := E291425.sum_positive_orders_eq_degree (k := base_field) u⁻¹
  simp only [Place_1.valuation_exponent_inv_3, E291425.pole_degree_formula] at this
  exact_mod_cast this.symm
theorem height_pair_one (u : Φ) : E291425.ht base_field ![u, 1] = finrank_adjoin_le_card_of_galois_labels base_field u :=
  le_antisymm (by simpa [galois_label_degree_one] using E291425.height_le_sum_ratio_degrees (k := base_field) ![u, 1] (j := 1) one_ne_zero)
    (by simpa using E291425.coordinate_ratio_le_height (k := base_field) ![u, 1] 0 1)
theorem homogeneous_height_pos : 0 < E291425.ht base_field hom_200 := (Nat.cast_pos.2 (E291425.flag_rank_pos RatFunc.transcendental_X)).trans_eq (height_pair_one _).symm
theorem height_affine_pair_le (u w : Φ) : E291425.ht base_field ![1, u, w] ≤ finrank_adjoin_le_card_of_galois_labels base_field u + finrank_adjoin_le_card_of_galois_labels base_field w := by
  simpa [galois_label_degree_one, Fin.sum_univ_succ] using E291425.height_le_sum_ratio_degrees (k := base_field) ![1, u, w] (j := 0) one_ne_zero
theorem support_partial_degree_add (u w : Φ) : finrank_adjoin_le_card_of_galois_labels base_field (u + w) ≤ finrank_adjoin_le_card_of_galois_labels base_field u + finrank_adjoin_le_card_of_galois_labels base_field w := by
  exact_mod_cast (E291425.adjoin_rank_le_height (k := base_field) (y := ![1, u, w]) (u := u + w) (j := 0) fun h => ⟨one_ne_zero, fun v _ => by
    simpa using (v.domain_condition_iff_valuation_le h).1 ((v.domain_vector_at_coordinate ![1, u, w] 1).add (v.domain_vector_at_coordinate ![1, u, w] 2))⟩).trans (height_affine_pair_le u w)
theorem product_preserves_vanishing_order (u w : Φ) : finrank_adjoin_le_card_of_galois_labels base_field (u * w) ≤ finrank_adjoin_le_card_of_galois_labels base_field u + finrank_adjoin_le_card_of_galois_labels base_field w := by
  have := (E291425.coordinate_ratio_le_height (k := base_field) ![1, u, w⁻¹] 1 2).trans (height_affine_pair_le u w⁻¹)
  rw [adjoin_bound_inv, show ![1, u, w⁻¹] 1 / ![1, u, w⁻¹] 2 = u * w from div_inv_eq_mul u w] at this
  exact_mod_cast this

end AlgebraicCoordinates_1.admissible_local_sections.U
