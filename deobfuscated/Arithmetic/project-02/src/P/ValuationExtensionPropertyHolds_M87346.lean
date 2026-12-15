import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem valuation_extension_property_holds_2 : valuation_extension_property_2 := by
  intro k hY hH hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d hd ι _ s m z s0 hs hz hm
  have exi_136 := k.valuation_matrix_of_block_normal_form hb
  have := hb.infinite_of_trivial_reduction
  obtain ⟨⟨analytic_at_of_local_condition, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨u0, u1⟩, ⟨symmetric_shear_conjugation, g1⟩, -⟩ := hh n d hd
  have option_equiv_left_rename_some := hI.has_100 F _ rfl ι s s0
  obtain ⟨Z₁, map_zeta_ratio_inv_action, h1⟩ := option_equiv_left_rename_some.exists_marked_curve_family _ _ u0
  obtain ⟨Z₂, determinant_product_equations_of_fintype, h2⟩ := option_equiv_left_rename_some.exists_marked_curve_family _ _ analytic_at_of_local_condition
  obtain ⟨Z₃, unit_equation_ratio_height_le, h3⟩ := option_equiv_left_rename_some.exists_marked_curve_family _ _ symmetric_shear_conjugation
  obtain ⟨h_arg_657, four_tuple_coordinates, h4⟩ := hm
  obtain ⟨l', l, hl, -⟩ := (hY L Ω F ι s).1 (fun q => ∃ l : ι → L, (∀ z ∈ Z₁ ∪ Z₂ ∪ Z₃ ∪ h_arg_657, l ⬝ᵥ z ≠ 0) ∧ True)
    ⟨Z₁ ∪ Z₂ ∪ Z₃ ∪ h_arg_657, by simp [map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates], fun l hl => ⟨l, hl, trivial⟩⟩
  have transpose_mul_form_eq_form_mul := h4 l fun z hz => hl z (by simp [hz])
  generalize hσ : ∑ i, algebraic_relation_of_cofinite_specializations Ω (l i) * s i = σ at transpose_mul_form_eq_form_mul
  obtain ⟨h_loc_2974, -, p1⟩ := h1 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, p2⟩ := h2 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, projection_eq_of_bracket_eq_zero⟩ := h3 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  have p0 := option_equiv_left_rename_some.fibre
  choose ψ hψ h_measurable_40 h_diff_43 using hG L Ω F t hb hg ρ r E η ξ hE n d hd
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 s0
  have fs : ∀ y : Place_1 Ω F, {n | ∃ i, s i ≠ 0 ∧ y.valuation_pow_degree_le_of_total_degree_le (s i) = n}.Finite := fun y =>
    (Set.finite_range fun i => y.valuation_pow_degree_le_of_total_degree_le (s i)).subset fun _ ⟨i, _, e⟩ => ⟨i, e⟩
  have h_loc_15076 : ∀ (y : Place_1 Ω F) i, y.finrank_le_sum_local_contributions (low s y) (s i) := fun y i => (em _).imp id fun h =>
    csInf_le (fs y).bddBelow ⟨i, h, rfl⟩
  have fin : (Function.support fun y : Place_1 Ω F => -low s y).Finite := by
    refine (Set.finite_iUnion fun i : {i // s i ≠ 0} => k.has_100.algebraic_relation Ω F _ i.2).subset fun y hy => ?_
    obtain ⟨i, hi, e⟩ : low s y ∈ {n | ∃ i, s i ≠ 0 ∧ y.valuation_pow_degree_le_of_total_degree_le (s i) = n} := Set.Nonempty.csInf_mem ⟨_, i₀, hi₀, rfl⟩
      (fs y)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, fun h => hy (by simp [← e, h])⟩
  have pos : ∀ y, 0 ≤ (hol_100 Ω σ + exists_linear_derivation_matrix Ω s) y := fun y => by
    have : y.finrank_le_sum_local_contributions (low s y) σ := hσ ▸ y.local_bound_sum k.has_100.to_add_valuation_1 _ _ _ fun i _ => by
      simpa using y.place_bound_const_mul k.has_100.intermediate_field_polynomial_condition_holds_6 (y.constant_regular_at_place k.has_100.field_algebra_condition _) (h_loc_15076 y i)
    rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent k.has_100.algebraic_relation h_loc_2974, exists_linear_derivation_matrix, CartierDivisor.divisor_of_function_apply _ fin]
    linarith [(y.filtration_iff_le_valuation h_loc_2974).1 this]
  have dg : ((exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels : ℝ) = (hol_100 Ω σ + exists_linear_derivation_matrix Ω s).sum fun _ c => (c : ℝ) := by
    have : (hol_100 Ω σ + exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels = (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels := by rw [CartierDivisor.support_partial_degree_add, k.has_100.algebra_condition_12 Ω F σ h_loc_2974, zero_add]
    rw [← this, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  set A := hol_100 Ω σ + exists_linear_derivation_matrix Ω s with hA
  have cont_diff_at_smul_fderiv_apply : ∀ y ∈ A.support, Isn_100 ((A y : ℝ) • ψ y) := fun y _ =>
    exi_136.map₂ (fun u _ => (A y : ℝ) * u) _ _ (by simp) (hψ y) (hψ y)
  obtain ⟨s1, s2⟩ := exi_136.valuation_extension_condition_77.pol_100 exi_136.both A.support _ cont_diff_at_smul_fderiv_apply
  have le := exi_136.valuation_extension_condition_77.mono exi_136.both s1 hz fun b => by
    obtain ⟨μ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := transpose_mul_form_eq_form_mul b
    rw [sum_eq_zero_of_moments_eq_zero, ← hs, ← hA, Finsupp.sum] at definable_formula_exists_arrays
    rw [Finset.sum_apply]
    exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h_diff_43 y b μ bracket_quadratic_form_le) (by exact_mod_cast pos y)).trans definable_formula_exists_arrays
  rw [s2, Finset.sum_congr rfl fun y _ => exi_136.valuation_extension_condition_77.smul _ _ (hψ y)] at le
  have e : 3 * ∑ y ∈ A.support, (A y : ℝ) * mul_volume_ball_le_lintegral_of_circle_average (ψ y) = 3 * A.sum (fun y c => c * affineHeight_1 L (fun i : d => i.1.s) t y) +
      A.sum (fun y c => c * affineHeight_1 L (fun q : E.l => q.1) t y) - E.k * A.sum (fun _ c => (c : ℝ)) -
        3 * A.sum fun y c => c * affineHeight_1 L (fun i : d => i.1.g.2) t y := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by linear_combination (A y : ℝ) * h_measurable_40 y
  rw [u1, CartierDivisor.integral_relation_over_fraction_field] at p1
  rw [l1, CartierDivisor.integral_relation_over_fraction_field] at p2
  rw [g1, CartierDivisor.integral_relation_over_fraction_field] at projection_eq_of_bracket_eq_zero
  rw [dg] at p0
  push_cast at p1 p2 projection_eq_of_bracket_eq_zero
  simp only [le_iterate_succ_of_le_cube, extension_set_of_finset, continuous_dbar_norm_sq_sum, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Rat.smul_def]
  push_cast
  linear_combination le - e / 3 + p1 + p2 / 3 - E.k / 3 * p0 - projection_eq_of_bracket_eq_zero

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
