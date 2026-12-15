import P.NumberFieldCoordinateConditions_M92955
import P.CommuteOrBoundedCommonMultiple_M03498
import P.FgAdjoinAndIsTranscendenceBasis_M69477

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace EquivariantVectorCovectorFamily

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem exists_unit_scalar_local_factorization (b : AbsoluteValueExtensionPoint L t) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : ∃ c : Ω, c ≠ 0 ∧ b.1 c = 1 ∧
    ∀ V : ValuationSubring F, (∀ a, b.1 a ≤ 1 → algebraMap Ω F a ∈ V) →
      ∃ i, ∃ a ∈ V, ∑ i, algebraic_relation_of_cofinite_specializations Ω (l i) * s i = c • (a * s i ^ 1) := by
  refine ⟨1, one_ne_zero, map_one _, fun V hV => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (s i)) ⟨i₀, Finset.mem_univ _⟩
  have hp : s i ≠ 0 :=
    (map_ne_zero _).1 (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))).ne'
  refine ⟨i, ∑ e, algebraic_relation_of_cofinite_specializations Ω (l e) * (s e / s i), sum_mem fun e _ => mul_mem (hV _ (b.valuation_algebra_map_le_one _))
    ((V.valuation_le_one_iff _).1 ?_), by simp [Finset.sum_mul, mul_assoc, hp]⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hi e (Finset.mem_univ _)) zero_le'

theorem divisor_sum_single (Z : Finset (Place_1 Ω F)) (g : Place_1 Ω F → ℝ) :
    (∑ P ∈ Z, Finsupp.single P 1 : CartierDivisor Ω F).sum (fun P k => (k : ℝ) * g P) = ∑ P ∈ Z, g P := by
  rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]
  simp

end EquivariantVectorCovectorFamily

theorem integral_descent_condition_holds : integral_descent_condition_4 := by
  intro ⟨hC, hA⟩ h_loc_16413 hK hG L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S hS hd J _ R hR
  have := hx.closed
  have hm := hA.mean L Ω t ht
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun j => (hB.has_100 F y hy _ _ hS.eval_ne_zero_iff_eventually).exists_marked_curve_family _ _ (hR j).eval_ne_zero_iff_eventually
  obtain ⟨c, a, Z, c1, rfl, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := hG L Ω K t x ht hx F S hS hd (Finset.univ.biUnion Q) (by simp [bracket_quadratic_form_le])
  obtain ⟨s1, -, s2⟩ := (h_loc_16413 Ω F).1 S hS
  have h1 : ∀ b : AbsoluteValueExtensionPoint L t, valuation_at_level (fun s : S => (s : F)) 1 b.1 (∑ s : S, algebraic_relation_of_cofinite_specializations Ω (c s) * (s : F)) = 1 := fun b => by
    refine IsLeast.csInf_eq ⟨EquivariantVectorCovectorFamily.exists_unit_scalar_local_factorization b hS.eval_ne_zero_iff_eventually c, ?_⟩
    rintro _ ⟨e, -, rfl, he⟩
    obtain ⟨P, hP⟩ := integer_ring_criterion_of_saturation b
    obtain ⟨V, v1, v2⟩ := hK L Ω K t x ht hx F P b
    obtain ⟨i, u, hu, e1⟩ := he (V.comap (algebraMap F K)) fun a ha => by
      have := v1 a ha
      rwa [IsScalarTower.algebraMap_apply Ω F K] at this
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := (v2 u).1 hu
    have triple_sub_one_mul_eq_zero := place_reduction_bound hC (s1 i i.2) P
    have u4 : b.1 (P.val (i * P.exists_bounded_homogeneous_reduction ^ exists_monic_division_degree_bound Ω S P)) ≤ exists_column_choice_for_det_product (fun s : S => (s : F)) P b.1 := by
      rw [(s2 P).1, zpow_neg, ← div_eq_mul_inv]
      exact Finset.le_sup (f := fun s : S => b.1 (P.val (s / P.exists_bounded_homogeneous_reduction ^ low (fun s : S => (s : F)) P)))
        (Finset.mem_univ i)
    rw [e1, pow_one, smul_mul_assoc, mul_assoc, P.exists_integral_fraction_of_valuation_le_one hC e (by simpa using P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 u1 triple_sub_one_mul_eq_zero),
      P.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 u1 triple_sub_one_mul_eq_zero, map_mul, map_mul] at hP
    have h0 := (hL.size _ (absval_matrix_of_finite_lift hS) P).localized_indicator_weight_sub_eq b
    rw [(hL.cl S hS).2] at h0
    refine le_of_mul_le_mul_right ?_ h0
    rw [one_mul]
    exact hP.symm.trans_le (mul_le_mul_right ((mul_le_of_le_one_left' mem_subfield_of_algebraic_sequence).trans u4) _)
  have h2 : ∀ j, dot_singleton_coordinate Ω y B (is_algebraic_of_mem_adjoin_1 K (R j)) (is_algebraic_of_mem_adjoin_1 K S) = -∑ P ∈ Z, mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K (R j)) P b) := fun j => by
    have := (definable_formula_exists_arrays j c (fun z hz => c1 z (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩)) _ rfl).2.2
    rw [show exists_linear_derivation_matrix Ω (fun s : S => (s : F)) = exists_monic_division_degree_bound Ω S from rfl, curve_point_vanishing_of_fiber_hypotheses.2.2, EquivariantVectorCovectorFamily.divisor_sum_single] at this
    simp only [bivariate_polynomial_size, h1, multiplier_one, projection_eq_zero_of_galois hA ht, zero_mul, add_zero, affineHeight_1, ← (hL.cl _ (hR j)).2,
      Finset.sum_neg_distrib] at this
    exact this
  refine ⟨_, Z, curve_point_vanishing_of_fiber_hypotheses, fun α => ?_⟩
  have h3 : ∀ P, (mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K (∏ j, R j ^ α j)) P b)) =
      ∑ j, α j * mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K (R j)) P b) := fun P => by
    have mul : ∀ T T' : Finset F, polynomial_family_relation T → polynomial_family_relation T' → (mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K (T * T')) P b)) =
        (mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K T) P b)) + mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K T') P b) := fun T T' h h' => by
      have z := hL.size _ (absval_matrix_of_finite_lift h) P
      have z' := hL.size _ (absval_matrix_of_finite_lift h') P
      rw [(hL.add _ _ _ (absval_matrix_of_finite_lift h) (absval_matrix_of_finite_lift h') fun V _ => by rw [vanishing_bound_mul h h', vanishing_bound_add]).2,
        ← hm.valuation_extension_condition_77.add _ _ z.2 z'.2]
      exact congrArg _ (funext fun b => val_131 (z.localized_indicator_weight_sub_eq b).ne' (z'.localized_indicator_weight_sub_eq b).ne')
    have one : (mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K (1 : Finset F)) P b)) = 0 := by simpa using mul 1 1 polynomial_family_one polynomial_family_one
    have pow : ∀ T : Finset F, polynomial_family_relation T → ∀ n : ℕ, (mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K (T ^ n)) P b)) =
        n * mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (l (is_algebraic_of_mem_adjoin_1 K T) P b) := fun T h n => by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ, mul _ _ (h.pow n) h, ih]; push_cast; ring
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simpa using one
    | insert j A hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul _ _ ((hR j).pow _) (polynomial_family_relation.witt_filtration_finset_prod _ fun i _ => (hR i).pow _),
        ih, pow _ (hR j)]
  simp only [h3]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, dot_singleton_coordinate, mono, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_neg, ← h2, dot_singleton_coordinate, map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast]
  ring

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
