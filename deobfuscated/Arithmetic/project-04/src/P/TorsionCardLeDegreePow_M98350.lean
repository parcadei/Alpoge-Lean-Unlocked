import P.ExistsResidueDerivationBounds_M12331
import P.WeierstrassNumberFieldCondition_M47328

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace InvariantPolynomialCorrespondence

theorem iterate_embedding_smul {K : Type} [Field K] {de : ℕ} (f : HomogeneousBinaryMap K de) (x : Option K) (n : ℕ) :
    ∃ c : K, c ≠ 0 ∧ f.arithmeticAction_1^[n] (derivation_embedding_entry_1 x) = c • derivation_embedding_entry_1 ((prime_degree_bounds_map_cast_int_matrix f)^[n] x) := by
  obtain ⟨-, -, -, -, -, -, -, ne, cont_diff_at_smul_fderiv_apply⟩ := M.integer_exponents_for_box_approximation K de f
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨a, ha, e'⟩ := WittCoordinateLift.exists_nonzero_smul_of_common_image (ne _ (WittCoordinateLift.reduction_ne_zero_of_even ((prime_degree_bounds_map_cast_int_matrix f)^[n] x)))
    refine ⟨c ^ de * a⁻¹, mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, cont_diff_at_smul_fderiv_apply, prime_degree_bounds_map_cast_int_matrix.eq_1 f ((prime_degree_bounds_map_cast_int_matrix f)^[n] x), e', smul_smul,
      inv_mul_cancel_right₀ ha]

theorem orbit_condition_of_iterate_collision {K : Type} [Field K] {de : ℕ} (f : HomogeneousBinaryMap K de) (x : Option K) {m n : ℕ} (h : m ≠ n)
    (e : (prime_degree_bounds_map_cast_int_matrix f)^[m] x = (prime_degree_bounds_map_cast_int_matrix f)^[n] x) : binary_map_point_condition f x := by
  wlog hmn : m < n generalizing m n
  · exact this h.symm e.symm (by omega)
  obtain ⟨a, ha, e₁⟩ := iterate_embedding_smul f x m
  obtain ⟨b, hb, e₂⟩ := iterate_embedding_smul f x n
  exact ⟨m, n, hmn, b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by rw [e₁, e₂, e, smul_smul, inv_mul_cancel_right₀ ha]⟩

theorem height_pair_log_bound (de : ℕ) : weierstrass_degree_condition_4 de := by
  intro hde exi_138
  obtain ⟨c, hc, h⟩ := exists_residue_derivation_bounds de hde exi_138
  have t := graded_word_laws
  have h_le_4384 := t.ad_cube_apply_eq_ad_apply t.m0 (t.dot_product_singleton_words local_correction_hypotheses.integer_ring_criterion_of_saturation t.m0)
  obtain ⟨C, -, ad_cube_apply_eq_ad_apply⟩ := h_le_4384 de hde
  refine ⟨2 * c, fun K _ _ f x hx => ?_⟩
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (t.condition_of_index_lists h_le_4384 (t.number_field_polynomial_data_2 t.m0 h_le_4384) de hde K f ∅).1
  have h := h K f
  rw [← Nat.cast_pow, ← Nat.cast_mul] at h
  have is_compatible_lie_extension : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h is_compatible_lie_extension ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, binary_map_height f ((prime_degree_bounds_map_cast_int_matrix f)^[n] x) = (de : ℝ) ^ n * binary_map_height f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', binary_map_height_eq, prime_degree_bounds_map_cast_int_matrix.eq_1 f ((prime_degree_bounds_map_cast_int_matrix f)^[n] x),
        (ad_cube_apply_eq_ad_apply K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (WittCoordinateLift.reduction_ne_zero_of_even _))).2.2.2.2.2, (ad_cube_apply_eq_ad_apply K f _ (WittCoordinateLift.reduction_ne_zero_of_even _)).2.2.2.1,
        ← binary_map_height_eq, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (prime_degree_bounds_map_cast_int_matrix f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (ad_cube_apply_eq_ad_apply K f _ (WittCoordinateLift.reduction_ne_zero_of_even x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 is_compatible_lie_extension)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (orbit_condition_of_iterate_collision f x hmn e), card_range,
    Nat.cast_le] at this
  omega

open MvPolynomial in
def exists_theta_fourth_power_expansion_1 {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] : HomogeneousBinaryMap K 4 where
  F := M.gram_form_eq_quadratic_of_sum 4 ![-W.b₈, -2 * W.b₆, -W.b₄, 0, 1]
  G := M.gram_form_eq_quadratic_of_sum 4 ![W.b₆, 2 * W.b₄, W.b₂, 4, 0]
  first_coordinate_spec := M.binary_form_is_homogeneous _ _
  second_coordinate_spec := M.binary_form_is_homogeneous _ _
  eq_zero_of_residue_pairings v wed_100 := by
    by_contra hn
    push Not at hn
    rw [M.combined_theta_values_eval, M.combined_theta_values_eval] at hn
    refine (W.map (algebraMap K (AlgebraicClosure K))).addSubMap_ne_zero (x := ![v 0 ^ 2, 2 * v 0 * v 1, v 1 ^ 2])
      (fun h => wed_100 (funext fun i => ?_)) (funext fun i => ?_)
    · fin_cases i
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 0)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 2)
    · obtain ⟨h₁, h₂⟩ := hn
      simp [Fin.sum_univ_five, map_ofNat] at h₁ h₂
      fin_cases i <;> simp [WeierstrassCurve.addSubMap]
      · linear_combination h₁
      · linear_combination h₂
      · ring

theorem doubling_polynomials_eq {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (x z : K) : (exists_theta_fourth_power_expansion_1 W).arithmeticAction_1 ![x, z] =
    ![x ^ 4 - W.b₄ * x ^ 2 * z ^ 2 - 2 * W.b₆ * x * z ^ 3 - W.b₈ * z ^ 4,
      4 * x ^ 3 * z + W.b₂ * x ^ 2 * z ^ 2 + 2 * W.b₄ * x * z ^ 3 + W.b₆ * z ^ 4] := by
  rw [HomogeneousBinaryMap.arithmeticAction_1, exists_theta_fourth_power_expansion_1]
  simp only [M.eval_binary_form]
  congr 1
  · simp [Fin.sum_univ_five]; ring
  · congr 1; simp [Fin.sum_univ_five]; ring

open WeierstrassCurve.Affine in
theorem coordinate_lift_double {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    prime_degree_bounds_map_cast_int_matrix (exists_theta_fourth_power_expansion_1 W) (adapted_coordinate_lift P.xRep) = adapted_coordinate_lift (P + P).xRep := by
  cases P with
  | zero =>
    change prime_degree_bounds_map_cast_int_matrix (exists_theta_fourth_power_expansion_1 W) (adapted_coordinate_lift (derivation_embedding_entry_1 none)) = adapted_coordinate_lift ((0 : W.toAffine.Point) + 0).xRep
    rw [WittCoordinateLift.adapted_lift_embedding, add_zero, prime_degree_bounds_map_cast_int_matrix, derivation_embedding_entry_1, doubling_polynomials_eq, Point.xRep_zero]
    simp [adapted_coordinate_lift]
  | some x y h =>
    have e := (equation_iff x y).1 h.1
    have g : 4 * x ^ 3 * 1 + W.b₂ * x ^ 2 * 1 ^ 2 + 2 * W.b₄ * x * 1 ^ 3 + W.b₆ * 1 ^ 4 =
        (y - W.toAffine.negY x y) ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination -4 * e
    rw [Point.xRep_some, show ![x, 1] = derivation_embedding_entry_1 (some x) from rfl, WittCoordinateLift.adapted_lift_embedding, prime_degree_bounds_map_cast_int_matrix, derivation_embedding_entry_1, doubling_polynomials_eq, g]
    by_cases hy : y = W.toAffine.negY x y
    · rw [Point.add_self_of_Y_eq hy, Point.xRep_zero, ← hy]
      simp [adapted_coordinate_lift]
    · have hy' := sub_ne_zero.2 hy
      rw [Point.add_self_of_Y_ne hy, Point.xRep_some, slope_of_Y_ne rfl hy]
      simp only [adapted_coordinate_lift, Matrix.cons_val_one, Matrix.cons_val_zero, pow_ne_zero 2 hy', one_ne_zero, if_false, div_one,
        Option.some.injEq, addX]
      field_simp
      simp only [WeierstrassCurve.b₈, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * e

theorem torsion_card_le_degree_pow : weierstrass_number_field_condition_5 := by
  intro exi_138
  obtain ⟨c, -, h⟩ := number_field_finset_bound_5 4 (by norm_num) exi_138
  refine ⟨2 * c, fun K _ _ _ W _ T hT => ?_⟩
  have it : ∀ (P : W.toAffine.Point) n, (prime_degree_bounds_map_cast_int_matrix (exists_theta_fourth_power_expansion_1 W))^[n] (adapted_coordinate_lift P.xRep) = adapted_coordinate_lift (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, coordinate_lift_double, pow_succ', mul_smul, two_smul]
  have a := h K (exists_theta_fourth_power_expansion_1 W) (T.image fun P => adapted_coordinate_lift P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact orbit_condition_of_iterate_collision _ _ hmn (by rw [it, it, e])
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at a
  have back : ∀ P : W.toAffine.Point, derivation_embedding_entry_1 (adapted_coordinate_lift P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg derivation_embedding_entry_1 (WittCoordinateLift.adapted_lift_embedding none)
    | some x y h => exact congrArg derivation_embedding_entry_1 (WittCoordinateLift.adapted_lift_embedding (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => adapted_coordinate_lift P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg derivation_embedding_entry_1 (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)

end InvariantPolynomialCorrespondence

end NumberFieldPolynomials_1.RationalBoxApproximation

theorem NumberFieldPolynomials_1.number_field_weierstrass_property : NumberFieldPolynomials_1.weierstrass_number_field_condition_5 := NumberFieldPolynomials_1.RationalBoxApproximation.InvariantPolynomialCorrespondence.torsion_card_le_degree_pow

theorem NumberFieldPolynomials_1.number_field_property_of_degree (de : ℕ) : NumberFieldPolynomials_1.weierstrass_degree_condition_4 de := NumberFieldPolynomials_1.RationalBoxApproximation.InvariantPolynomialCorrespondence.height_pair_log_bound de
