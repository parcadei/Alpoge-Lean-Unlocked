import P.Core_M92971
import P.WeightedDegreeSequenceCondition_M01073
import P.AevalPreservesCongruence_M99008
import P.HeightEqNormalizedLogHeight_M14619
import P.ScalarTowerPolynomialComparison_M58762
import P.EventuallyReduceMulSpanPow_M70710
set_option autoImplicit false
noncomputable section
namespace FieldCoordinates_2.NumberFieldExtensions_1
open Polynomial NumberField Height Module IntermediateField
open PolynomialExtensions_1 (Alg_100 ad_action_eq_commutator)
open ArithmeticPolynomials_5 (T Le flat_local_transfer_1 exists_alg_hom_of_relations box_integer_coordinates)
variable {g : ℕ} {a : Alg_100}
theorem annihilator_iff_exists_polynomial : NormalizedWeightCoordinates g a ↔ ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ exists_quartic_decomposition p ≤ 2 ^ g ∧ aeval a p = 0 :=
  ⟨fun ⟨H, u, b, c⟩ => by
    obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    exact ⟨p, fun z => u (by rw [z, map_zero]), total_degree_le_iff_nat_degree_le.1 b.1, sum_nat_abs_coeff_eq_height.symm.trans_le b.2, (pair_transform_and_property _).symm.trans c⟩,
  fun ⟨p, u, b, c, d⟩ => ⟨aeval_preserves_congruence p, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 u, ⟨total_degree_le_iff_nat_degree_le.2 b, sum_nat_abs_coeff_eq_height.trans_le c⟩, (pair_transform_and_property _).trans d⟩⟩
theorem normalized_coordinates_of_size_bounds (h : Pol_100 g a) : NormalizedWeightCoordinates (g + 2) a := let ⟨p, u, b, c, d⟩ := h; annihilator_iff_exists_polynomial.2 ⟨p, u, by omega, bounded_of_degree_and_coeffs b c, d⟩
theorem lie_102 (g : ℕ) : ∃ s : Finset Alg_100, {a | NormalizedWeightCoordinates g a} = ↑s ∧ s.card ≤ T 10 g := by
  classical
  have c := ArithmeticPolynomials_5.B.PolynomialElimination_1.scalar_tower_polynomial_comparison Unit g
  have f := Set.finite_of_encard_le_coe c
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_unique] at c
  have t : T 8 (g + 1) ≤ T 9 g := (ArithmeticPolynomials_5.matrix_diff_mono 8 ((Nat.add_right_comm _ _ _).trans_le (ArithmeticPolynomials_5.add_le_refinement 1 _))).trans_eq (ArithmeticPolynomials_5.map_polynomial_map 8 1 _)
  refine ⟨(f.toFinset.biUnion fun H => ((MvPolynomial.uniqueAlgEquiv ℤ Unit H).aroots Alg_100).toFinset).filter (NormalizedWeightCoordinates g),
    Set.ext fun a => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, h⟩), fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩,
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (flat_local_transfer_1 1 9 ((Le.measure_singleton_eq_zero (c.trans t)).mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 9 le_rfl)))))⟩
  · obtain ⟨p, u, b, c, d⟩ := annihilator_iff_exists_polynomial.1 h
    refine Finset.mem_biUnion.2 ⟨aeval_preserves_congruence p, f.mem_toFinset.2 ⟨total_degree_le_iff_nat_degree_le.2 b, sum_nat_abs_coeff_eq_height.trans_le c⟩, ?_⟩
    rw [AlgEquiv.apply_symm_apply, Multiset.mem_toFinset, mem_aroots]
    exact ⟨u, d⟩
  · obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    rw [AlgEquiv.apply_symm_apply]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (total_degree_le_iff_nat_degree_le.1 (f.mem_toFinset.1 m).1)))
theorem exists_map_of_aeval_eq_zero_iff {K : Type} [Field K] [NumberField K] (x : K) (φ : K →+* ℂ) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
      one_le_pow₀ (le_max_right _ _)) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _)))
theorem adjoin_generator_comparison {K : Type} [Field K] [NumberField K] {x : K} (r : finrank ℚ K ≤ T 12 g) (h : logHeight₁ x ≤ g * finrank ℚ K) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ T 19 g ∧ (∀ i, (p.coeff i).natAbs ≤ T 19 g) ∧ aeval x p = 0 := by
  have b : mulHeight₁ x ≤ (3 ^ (g * finrank ℚ K) : ℕ) := by
    rw [← Real.exp_log (mulHeight₁_pos x)]
    refine (Real.exp_le_exp.2 h).trans ?_
    rw [← Nat.cast_mul, ← Real.exp_one_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have pairing_degree_bound_1 : Le 3 (T 12 g) (3 ^ (g * finrank ℚ K)) := Le.pow Le.exists_exponential_counting_parameters ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 12 le_rfl)).mul (Le.measure_singleton_eq_zero r))
  have H1 : 1 ≤ 3 ^ (g * finrank ℚ K) := Nat.one_le_pow _ _ three_pos
  generalize 3 ^ (g * finrank ℚ K) = H at b pairing_degree_bound_1 H1
  obtain ⟨n, n0, l, i⟩ := exists_nat_le_mulHeight₁ x
  obtain ⟨d, c⟩ := PolynomialMethods.K.IntermediateFieldArithmetic_1.exists_map_of_cone_preserving i (Nat.mul_le_mul H1 H1) fun φ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul (l.trans b) ((exists_map_of_aeval_eq_zero_iff x φ).trans b) (norm_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(minpoly ℤ ((n : K) * x)).comp (C (n : ℤ) * X), fun z => ?_, (natDegree_le_iff_coeff_eq_zero.2 fun j u => ?_).trans (d.trans (box_integer_coordinates r)),
    fun j => ?_, by simp [aeval_comp]⟩
  · have := comp_C_mul_X_coeff (p := minpoly ℤ ((n : K) * x)) (r := n) (n := (minpoly ℤ ((n : K) * x)).natDegree)
    rw [z, coeff_zero, (minpoly.monic i).coeff_natDegree, one_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 n0) this.symm
  · rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt u, zero_mul]
  rw [comp_C_mul_X_coeff]
  rcases lt_or_ge (minpoly ℤ ((n : K) * x)).natDegree j with u | u
  · simp [coeff_eq_zero_of_natDegree_lt u]
  have c' := c j
  rw [← Int.natCast_natAbs, Nat.cast_le] at c'
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.mul_le_mul c' (Nat.pow_le_pow_left (Nat.cast_le.1 (l.trans b)) j)).trans ((mul_assoc _ _ _).trans_le (flat_local_transfer_1 7 12 ?_))
  exact ((pairing_degree_bound_1.mul pairing_degree_bound_1).pow (Le.measure_singleton_eq_zero r)).mul (((Le.measure_singleton_eq_zero r).pow (Le.measure_singleton_eq_zero r)).mul (pairing_degree_bound_1.pow (Le.measure_singleton_eq_zero ((u.trans d).trans r))))
end FieldCoordinates_2.NumberFieldExtensions_1
namespace FieldCoordinates_2
open NumberFieldExtensions_1 Polynomial Module IntermediateField
open PolynomialExtensions_1 (Alg_100 ad_action_eq_commutator)
open ArithmeticPolynomials_5 (T Le flat_local_transfer_1 exists_alg_hom_of_relations box_integer_coordinates)
theorem exists_exponential_counting_parameters : finite_fiber_closure := fun g => by
  obtain ⟨s, e, c⟩ := lie_102 g
  choose! P p0 p1 p2 projection_eq_of_bracket_eq_zero using fun a (h : NormalizedWeightCoordinates g a) => annihilator_iff_exists_polynomial.1 h
  have q : ∀ z ∈ s, ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval z q = 0 := fun z m => ⟨(P z).map (algebraMap ℤ ℚ),
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 (p0 z (e.ge m)), natDegree_map_le.trans (p1 z (e.ge m)),
    (aeval_map_algebraMap ℚ z _).trans (projection_eq_of_bracket_eq_zero z (e.ge m))⟩
  have fd : FiniteDimensional ℚ (LevelFieldConditions g) := by
    rw [LevelFieldConditions, e]
    exact finiteDimensional_adjoin fun z m => let ⟨q, a, _, b⟩ := q z m; IsAlgebraic.isIntegral ⟨q, a, b⟩
  have r : finrank ℚ (LevelFieldConditions g) ≤ T 12 g := by
    rw [LevelFieldConditions, e]
    exact (NumberFieldExtensions_1.finrank_add_one_of_cyclic_ker s q).trans (flat_local_transfer_1 2 10 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 10 le_rfl)).pow (Le.measure_singleton_eq_zero c)))
  haveI exists_extension_matrix_data : NumberField (LevelFieldConditions g) := { to_finiteDimensional := fd }
  have hq : ∀ x : LevelFieldConditions g, ad_action_eq_commutator x.1 = Height.logHeight₁ x / finrank ℚ (LevelFieldConditions g) := PolynomialExtensions_1.exists_small_irreducible_factor_set_1.height_eq_normalized_log_height_1 ⟨LevelFieldConditions g, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ (LevelFieldConditions g) := Nat.cast_pos.2 finrank_pos
  have ev : ∀ (x : (LevelFieldConditions g)) (p : ℤ[X]), aeval x.1 p = (aeval x p).1 := aeval_algHom_apply (algebraMap (LevelFieldConditions g) Alg_100).toIntAlgHom
  have m : ∀ a, NormalizedWeightCoordinates g a → a ∈ (LevelFieldConditions g) := fun a h => subset_adjoin ℚ {a | NormalizedWeightCoordinates g a} h
  have z : ∀ a h, aeval (⟨a, m a h⟩ : (LevelFieldConditions g)) (P a) = 0 := fun a h => Subtype.ext ((ev _ _).symm.trans (projection_eq_of_bracket_eq_zero a h))
  refine ⟨by rw [e, Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 c,
    fun a h => (hq ⟨a, m a h⟩).trans_le ((div_le_iff₀ d0).2 (ht (p0 a h) (z a h) (p2 a h))), fun a u h => ?_,
    fun _ => normalized_coordinates_of_size_bounds, fun n h => ⟨MvPolynomial.X () - MvPolynomial.C n, fun o => ?_, ?_, by simp⟩, fun a h => ?_,
    exists_extension_matrix_data, box_integer_coordinates r, ?_⟩
  · obtain ⟨p, a0, a1, a2, a3⟩ := adjoin_generator_comparison (K := (LevelFieldConditions g)) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
    exact ArithmeticPolynomials_5.B.Z.exceptional_mono_genus (normalized_coordinates_of_size_bounds ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩) (flat_local_transfer_1 1 19 ((Le.measure_singleton_eq_zero le_rfl).add Le.exists_exponential_counting_parameters))
  · simpa using congrArg (MvPolynomial.eval fun _ => n + 1) o
  · rcases g with _ | g
    · rw [show n = 0 by omega, map_zero, sub_zero]; exact ArithmeticPolynomials_5.B.Z.variable_degree_and_coeff_sum_le _
    · exact ArithmeticPolynomials_5.B.Z.bounded_sub_of_same_bound (ArithmeticPolynomials_5.B.Z.bounded_mv_polynomial_mono (ArithmeticPolynomials_5.B.Z.variable_degree_and_coeff_sum_le _)) (ArithmeticPolynomials_5.B.Z.bounded_constant (h.trans Nat.lt_two_pow_self.le))
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (LevelFieldConditions g), mem_fixedField_iff]
    exact fun σ u => h σ fun c v => (IntermediateField.mem_fixingSubgroup_iff _ _).1 u c (m c v)
  · have n : ∀ j, NormalizedWeightCoordinates g (s.equivFin.symm j).1 := fun j => e.ge (s.equivFin.symm j).2
    refine (scaled_ball_mean_le_integral (K := (LevelFieldConditions g)) (h := 2 ^ g) (t := T 12 g) (fun j => ((P (s.equivFin.symm j).1).leadingCoeff : (LevelFieldConditions g)) * ⟨_, m _ (n j)⟩)
      (fun j => int (z _ (n j))) (fun φ ψ u => adjoin_algHom_ext ℚ fun x v => ?_)
      (fun φ j => (conj (p0 _ (n j)) (z _ (n j)) φ).trans (Nat.cast_le.2 (p2 _ (n j)))) (le_trans (by norm_num) (ArithmeticPolynomials_5.contains_special_linear_growth 12 g)) (box_integer_coordinates c)
      (flat_local_transfer_1 2 0 (Le.pow Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 le_rfl)))) r).trans (flat_local_transfer_1 4 12 (Le.pow Le.exists_exponential_counting_parameters ((Le.measure_singleton_eq_zero le_rfl).pow Le.exists_exponential_counting_parameters)))
    have := u (s.equivFin ⟨x, e.le v⟩)
    simp only [Equiv.symm_apply_apply, map_mul, map_intCast] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (p0 x v))) this
end FieldCoordinates_2
