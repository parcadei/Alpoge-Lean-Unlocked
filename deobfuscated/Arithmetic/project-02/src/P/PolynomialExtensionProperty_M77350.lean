import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

section

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem coeff_expansion_sum_smul (hC : Bou_101) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (i : ℤ)
    {m : ℕ} (c : Fin m → k) (r : Fin m → F) :
    P.exists_nonzero_coeff_expansion z i (∑ j, c j • r j) = ∑ j, c j * P.exists_nonzero_coeff_expansion z i (r j) := by
  obtain ⟨φ, hφ, -⟩ := hC.extension_algebra_condition_1 k F P z hz
  have key : ∀ f, P.exists_nonzero_coeff_expansion z i f = (φ f).coeff i := by
    intro f
    have h_loc_15932 : (Function.support fun i => P.exists_nonzero_coeff_expansion z i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.valuation_pow_degree_le_of_total_degree_le f, fun j hj => ?_⟩).isPWO
      by_contra h
      exact Function.mem_support.mp hj (by simp [Place_1.exists_nonzero_coeff_expansion, not_le.mp h])
    simp only [hφ f, Place_1.exists_dual_tangent_expansion, h_loc_15932, dite_true]
  rw [key, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC' : algebraMap k (LaurentSeries k) (c j) = HahnSeries.C (c j) := by
    exact LaurentSeries.algebraMap_apply k (c j)
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, hC', HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    key, smul_eq_mul]

end

theorem polynomial_extension_property_5 : valuation_transfer_of_height_interpolation := by
  intro hC k F _ _ _ _ C u n r hu hint hsum
  obtain ⟨T, hT⟩ : ∃ T : Finset (Place_1 k F), ∀ x, x ∈ T ↔ C x ∧ x.valuation_pow_degree_le_of_total_degree_le u ≠ 0 :=
    ⟨_, fun x => (exists_scalar_iterate hC C hu).mem_toFinset⟩
  have h_loc_11950 : ∀ x, C x → 0 ≤ x.valuation_pow_degree_le_of_total_degree_le u := fun x hx => (x.filtration_iff_le_valuation hu).1 (hint x hx).1
  have h_loc_18314 : ∑ x ∈ T, (x.valuation_pow_degree_le_of_total_degree_le u).toNat = n := by
    have h1 : ∑ x ∈ T with C x, x.valuation_pow_degree_le_of_total_degree_le u = n :=
      (finsum_eq_sum_filter C (fun x => x.valuation_pow_degree_le_of_total_degree_le u) T fun x h1 h2 => (hT x).2 ⟨h1, h2⟩).symm.trans hsum
    rw [Finset.filter_true_of_mem fun x hx => ((hT x).1 hx).1] at h1
    have h2 : ((∑ x ∈ T, (x.valuation_pow_degree_le_of_total_degree_le u).toNat : ℕ) : ℤ) = n := by
      rw [Nat.cast_sum, ← h1]
      exact Finset.sum_congr rfl fun x hx => Int.toNat_of_nonneg (h_loc_11950 x ((hT x).1 hx).1)
    exact_mod_cast h2
  let I := T.sigma fun x => Finset.range (x.valuation_pow_degree_le_of_total_degree_le u).toNat
  let Φ : (Fin (n + 1) → k) →ₗ[k] (I → k) :=
    { toFun := fun c p => ∑ j, c j * p.1.1.exists_nonzero_coeff_expansion p.1.1.exists_bounded_homogeneous_reduction (p.1.2 : ℤ) (r j)
      map_add' := by
        intro c c'
        funext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext p
        simp [Finset.mul_sum, mul_assoc] }
  have hdim : finrank k (I → k) < finrank k (Fin (n + 1) → k) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Finset.card_sigma, Fintype.card_fin]
    simp only [Finset.card_range]
    omega
  obtain ⟨c, h_le_8713, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  refine ⟨c, hc0, fun x hx => ?_⟩
  have hg0 : x.finrank_le_sum_local_contributions 0 (∑ j, c j • r j) := x.local_bound_sum hC.to_add_valuation_1 _ _ _ fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.constant_regular_at_place hC.field_algebra_condition (c j)) ((hint x hx).2 j)
  by_cases hg : ∑ j, c j • r j = 0
  · left
    rw [hg, zero_div]
  by_cases h_loc_6446 : x ∈ T
  · have hz := x.rec_101 hC.algebraic_extension_condition_3
    have h_loc_16179 : ∀ i : ℕ, i < (x.valuation_pow_degree_le_of_total_degree_le u).toNat → x.exists_nonzero_coeff_expansion x.exists_bounded_homogeneous_reduction i (∑ j, c j • r j) = 0 := by
      intro i hi
      have h : Φ c ⟨⟨x, i⟩, Finset.mem_sigma.2 ⟨h_loc_6446, Finset.mem_range.2 hi⟩⟩ = 0 := by
        rw [LinearMap.mem_ker.mp h_le_8713]
        rfl
      rw [coeff_expansion_sum_smul hC x hz]
      exact h
    have hgn : 0 ≤ x.valuation_pow_degree_le_of_total_degree_le (∑ j, c j • r j) := (x.filtration_iff_le_valuation hg).1 hg0
    have hle : x.valuation_pow_degree_le_of_total_degree_le u ≤ x.valuation_pow_degree_le_of_total_degree_le (∑ j, c j • r j) := by
      by_contra hlt
      apply (hC.field_algebra_condition_21 k F x x.exists_bounded_homogeneous_reduction _ hz hg).2
      have h := h_loc_16179 (x.valuation_pow_degree_le_of_total_degree_le (∑ j, c j • r j)).toNat (by omega)
      rwa [Int.toNat_of_nonneg hgn] at h
    right
    rw [x.ord_div hC.intermediate_field_polynomial_condition_holds_6 hg hu]
    omega
  · have h0 : x.valuation_pow_degree_le_of_total_degree_le u = 0 := by
      by_contra h
      exact h_loc_6446 ((hT x).2 ⟨hx, h⟩)
    rw [div_eq_mul_inv]
    simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 hg0 (x.inverse_local_contribution hC hu h0)

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
