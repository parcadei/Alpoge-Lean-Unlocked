import P.PolynomialParameterBoundOfPowLe_M65275
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem sum_add_single_one {J : Type} [Fintype J] (α : J →₀ ℕ) (j : J) :
    ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

theorem valuation_field_comparison : valued_intermediate_field_locality := by
  intro _ h_loc_845 h_loc_10133 h_loc_10724 h_loc_1522 h_loc_6388 h_loc_8475 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S R hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_loc_10724 L Ω K t x ht hx B hB F y hy
  choose tez_100 twm_100 q bracket_quadratic_form_le definable_formula_exists_arrays using hW
  have n0 := (tez_100 j₀).1
  obtain ⟨T, hT⟩ : ∃ T : J ⊕ J → Finset F, T = Sum.elim S R := ⟨_, rfl⟩
  have hW : ∀ j, AdmissibleScale Ω S₀ (T j) := by rintro (j | j) <;> simp [hT, tez_100, twm_100]
  have coordinate_not_mem : ∀ j, polynomial_family_relation (T j) := fun j => (hW j).2.1
  obtain ⟨C, h_le_1259⟩ := h_loc_1522 L Ω K t x ht hx B hB F y hy _ S₀ T hW
  have up : ∀ β a, BaseChangeCompatibility L t y B (exists_branched_fibers_and_pullback F (norm_kronecker_eq_mul K S₀ T β)) (fun _ : Unit => norm_kronecker_eq_mul K S₀ T β) a → ∀ γ,
      BaseChangeCompatibility L t y B (exists_branched_fibers_and_pullback F (norm_kronecker_eq_mul K S₀ T (β + γ))) (fun _ : Unit => norm_kronecker_eq_mul K S₀ T (β + γ)) (a + C * ∑ i, (γ i : ℝ)) := by
    intro β a h γ
    induction γ using finsupp_single_induction with
    | h0 => simpa using h
    | h γ j ih =>
      obtain ⟨ν, U, h1, h2, h3⟩ := ih
      obtain ⟨c, s, hs, k⟩ := h_le_1259 j
      rw [← add_assoc]
      obtain ⟨ν', U', a1, a2, a3, le_one_sub_inv_mul⟩ := h_loc_845 L Ω t ht F ν U (LinearMap.mulLeft Ω s)
        (prods_1 S₀ T (β + γ + Finsupp.single j 1)) h1.1
      have hI : sub_100 (exists_branched_fibers_and_pullback F (norm_kronecker_eq_mul K S₀ T (β + γ + Finsupp.single j 1))) ν' U' := ⟨a1, fun b V hV ψ hψ hn => by
        obtain ⟨φ, m1, dot_product_singleton_words, e, ad_cube_apply_eq_ad_apply, rfl⟩ := le_one_sub_inv_mul b ψ hψ hn
        refine (closed_pullback (Ω := Ω) _ V).2.1 _ ?_ _
          ((closed_pullback _).pol_100 hV ad_cube_apply_eq_ad_apply fun s hs => mem_local_family_of_mem_products n0 coordinate_not_mem _ hV.over hs)
        have number_field_polynomial_data_2 : V.valuation (algebraMap F K φ) ≤ hom_100 (norm_kronecker_eq_mul K S₀ T (β + γ)) V := h1.2 b V hV φ m1 dot_product_singleton_words
        have core_condition_22 : V.valuation (algebraMap F K s) ≤ hom_100 (is_algebraic_of_mem_adjoin_1 K (T j)) V := by
          rw [hs, map_sum]
          refine V.valuation.map_sum_le fun r _ => ?_
          rw [map_mul, map_mul, algebraic_relation_of_cofinite_specializations, ← IsScalarTower.algebraMap_apply]
          exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hV.over _))).trans (matrix_lift_vanishing_bound (coordinate_not_mem j) V r.2)
        change V.valuation (algebraMap F K (s * φ)) ≤ hom_100 _ V
        rw [kronecker_bound_add_single, vanishing_bound_add, map_mul, map_mul, mul_comm]
        exact mul_le_mul' number_field_polynomial_data_2 core_condition_22⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2 h3
      obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := k _ _ rfl ν ν' U U' h1 h2 hI a2 a3
      refine ⟨ν', U', hI, by simpa using shifted_commutator_sandwich_eq_zero, ?_⟩
      rw [sum_add_single_one]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      linarith
  obtain ⟨n, hn⟩ := (Set.finite_range fun j => ((q j).length : ℝ)).bddAbove
  have ex : ∀ α : J →₀ ℕ, ∃ (β γ : J ⊕ J →₀ ℕ) (z : List F), norm_kronecker_eq_mul K S₀ T β = norm_kronecker_eq_mul K S₀ S α ∧
      ∑ i, (γ i : ℝ) = ∑ i, (α i : ℝ) ∧ four_term_relation Ω z ∧ (z.length : ℝ) ≤ n * ∑ i, (α i : ℝ) ∧
      SamePowerClasses L Ω (norm_kronecker_eq_mul K S₀ T (β + γ)) (is_algebraic_of_mem_adjoin_1 K S₀ + (0 + interpolant_of_list K z)) := fun α => by
    induction α using finsupp_single_induction with
    | h0 => exact ⟨0, 0, [], by simp [norm_kronecker_eq_mul, mono], by simp, by simp [four_term_relation], by simp, fun V _ => by
        simp [norm_kronecker_eq_mul, mono, interpolant_nil]⟩
    | h α j ih =>
      obtain ⟨β, γ, z, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := ih
      refine ⟨β + Finsupp.single (.inl j) 1, γ + Finsupp.single (.inr j) 1, z ++ q j, ?_, ?_, fun u hu => ?_, ?_,
        fun V hV => ?_⟩
      · rw [kronecker_bound_add_single, kronecker_bound_add_single, e1, hT]; rfl
      · rw [sum_add_single_one, sum_add_single_one, e2]
      · exact (List.mem_append.mp hu).elim (spe_100 u) (bracket_quadratic_form_le j u)
      · rw [sum_add_single_one, List.length_append]
        push_cast
        linarith [hn ⟨j, rfl⟩]
      · rw [← add_assoc, add_right_comm β, kronecker_bound_add_single, kronecker_bound_add_single, add_assoc, vanishing_bound_add, integral_polynomial_hypothesis_of_aux_conditions V hV, interpolant_append, hT,
          Sum.elim_inl, Sum.elim_inr, ← definable_formula_exists_arrays j V hV, ← vanishing_bound_add]
        congr 1; abel
  have hP : AlgebraicCoordinateData L t y B (is_algebraic_of_mem_adjoin_1 K S₀ + 0) := by simpa [norm_kronecker_eq_mul, mono] using algebraic_coordinate_data_norm h_loc_10133 hL hW (.inl j₀) 0
  obtain ⟨C', hC'⟩ := h_loc_8475 L Ω K t x ht hx B hB F y hy _ y hP (singleton_relation_of_trivial_reduction hx hy)
  refine ⟨max (C + n) (C' - dot_singleton_coordinate Ω y B (is_algebraic_of_mem_adjoin_1 K S₀) (is_algebraic_of_mem_adjoin_1 K S₀) / 2), fun α ν U hI hr => ?_⟩
  obtain ⟨β, γ, z, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := ex α
  obtain ⟨ν₁, U₁, h1, h2, h3⟩ := up β (dot_singleton_coordinate Ω y B (norm_kronecker_eq_mul K S₀ S α) (norm_kronecker_eq_mul K S₀ S α) / 2 - weighted_subspace_height ν U)
    ⟨ν, U, e1 ▸ hI, by simpa [e1] using hr, by simp [e1]⟩ γ
  obtain ⟨ν₂, U₂, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h_loc_6388 L Ω K t x ht hx B hB F y hy F Unit _ _ (stable_constant_adjoin_family (is_algebraic_of_mem_adjoin_1 K S₀)) z 0 _ trivial spe_100
    (fun _ => hP) ⟨ν₁, U₁, h1.sta_101 integral_polynomial_hypothesis_of_aux_conditions, by simpa only [integral_polynomial_hypothesis_of_aux_conditions.polynomial_expression_bound_map_of_monomials.commute_or_bounded_common_multiple hB] using h2, by
      simpa only [integral_polynomial_hypothesis_of_aux_conditions.polynomial_expression_bound_map_of_monomials.dot_singleton_coordinate hB integral_polynomial_hypothesis_of_aux_conditions.polynomial_expression_bound_map_of_monomials] using h3⟩
  have scaled_product_le_scaled_sq := hC' 0 ν₂ U₂ (by simpa using shifted_commutator_sandwich_eq_zero) (by simpa using mul_106)
  simp only [Finset.univ_unique, Finset.sum_singleton, add_zero, e2, Nat.cast_zero, zero_mul, zero_add] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  have s0 : 0 ≤ ∑ i, (α i : ℝ) := by positivity
  nlinarith [le_max_right (C + n) (C' - dot_singleton_coordinate Ω y B (is_algebraic_of_mem_adjoin_1 K S₀) (is_algebraic_of_mem_adjoin_1 K S₀) / 2),
    mul_le_mul_of_nonneg_right (le_max_left (C + n) (C' - dot_singleton_coordinate Ω y B (is_algebraic_of_mem_adjoin_1 K S₀) (is_algebraic_of_mem_adjoin_1 K S₀) / 2)) s0]

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
