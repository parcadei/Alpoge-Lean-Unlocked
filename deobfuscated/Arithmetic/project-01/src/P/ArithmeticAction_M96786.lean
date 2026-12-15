import P.DerivationEmbeddingInvariance_M42459
import P.IntegerRingCriterionOfSaturation_M14437
import P.PowMulMemOfSpanMulLe_M15561
import P.ScaledBallMeanLeIntegral_M52004
import P.RiemannThetaAddition_M29784
import P.SkewPairingOfTendsto_M62452
import P.ReductionEqScaledSubstitution_M66285
set_option autoImplicit false

namespace CanonicalHeights_1.P.FiniteIndexBounds
open is_dependent_over_set Matrix
open ComplexArithmetic.K (FiniteRelationWitnesses)
variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r : ℕ} {e : ℚ → k} {θ : auxiliary_index_type n → k} (h : EvenThetaCharacter r e θ)
theorem transpose_mul_form_eq_form_mul (b : FiniteRelationWitnesses n 4) : 4 • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation n := PolynomialSystems.smul_coordinate_mem (by norm_num) b
theorem ad_sq_sub_two_i_smul_ad_eq_zero : exists_coordinate_slice_degree_lt_three (0 : FiniteRelationWitnesses n 4) = 0 := by ext <;> simp [exists_coordinate_slice_degree_lt_three]
theorem dependent_of_analytic_membership (x : auxiliary_index_type n) : auxiliary_polynomial_substitution_1 0 x = 0 := by simp [auxiliary_polynomial_substitution_1]
include h
theorem ev {s t : ℚ} (z : ℤ) (q : s = t + 2 * z) : e s = e t := by rw [q, h.add, MonomialExpansion.character_double_eq_one h, mul_one]
theorem definable_of_prime_presentations (t : ℚ) : IsOfFinOrder (e t) := isOfFinOrder_iff_pow_eq_one.2 ⟨2 * t.den, Nat.mul_pos two_pos t.den_pos, by
  rw [← zpow_natCast, ← (PolynomialSystems.theta_character_int_mul_ne_zero h _ t).1, ← MonomialExpansion.character_double_eq_one h t.num, Int.cast_natCast, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, Nat.cast_two]⟩
theorem shift {c : auxiliary_index_type n} (m : 4 • c ∈ NondegenerateAdjointRepresentation n) (a : auxiliary_index_type n) (b : FiniteRelationWitnesses n 4) :
    exists_homogeneous_polynomial_over_algebra 4 e θ (a + c) b = e ((4 • c).1 ⬝ᵥ (4 • c).2 + auxiliary_polynomial_substitution_1 (4 • a) (4 • c) + 2 * auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (4 • c)) * exists_homogeneous_polynomial_over_algebra 4 e θ a b := by
  unfold exists_homogeneous_polynomial_over_algebra
  rw [smul_add, add_right_comm (4 • a), h.eve_101 _ _ m, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  refine congrArg (fun t => e t * θ (4 • a + exists_coordinate_slice_degree_lt_three b)) ?_
  simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_add, LinearMap.add_apply]
  ring
theorem prod_map_permuted_ratio {a : auxiliary_index_type n} {N : ℕ} (u : N • a ∈ NondegenerateAdjointRepresentation n) (m : ℕ) : exists_homogeneous_polynomial_over_algebra 4 e θ ((m + N) • a) = exists_homogeneous_polynomial_over_algebra 4 e θ (m • a) := funext fun b => by
  obtain ⟨z, hz⟩ := PolynomialSystems.exists_int_dot_product (PolynomialSystems.pow_mul_mem_of_span_mul_le.1 u).1 (PolynomialSystems.pow_mul_mem_of_span_mul_le.1 u).2
  obtain ⟨y, hy⟩ := PolynomialSystems.auxiliary_substitution_mem (transpose_mul_form_eq_form_mul b) u
  have w := MonomialExpansion.witt_pairing_skew a a
  have q : (4 • N • a).1 ⬝ᵥ (4 • N • a).2 + auxiliary_polynomial_substitution_1 (4 • m • a) (4 • N • a) + 2 * auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (4 • N • a) = 0 + 2 * (8 * z + y : ℤ) := by
    simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hz hy ⊢
    push_cast
    linear_combination 16 * hz + 2 * hy + 8 * m * N * w
  rw [add_smul, shift h (nsmul_mem u 4), ev h _ q, MonomialExpansion.aeval_sum_eq_zero_iff_coeff h, one_mul]
theorem arithmeticAction_1 {g : k → k} (exists_congruent_lift_of_small_coordinates : ∀ x y, g (x * y) = g x * g y) {N : ℕ} {U : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n} (A : DualLieFrames.ContinuousAutomorphismLift e θ g (32 * N) U)
    (f : ∀ a, 32 • a ∈ NondegenerateAdjointRepresentation n → U a - a ∈ NondegenerateAdjointRepresentation n) {a : auxiliary_index_type n} (u : N • a ∈ NondegenerateAdjointRepresentation n) : g ∘ exists_homogeneous_polynomial_over_algebra 4 e θ a = exists_homogeneous_polynomial_over_algebra 4 e θ (U a) := funext fun b => by
  have pb : (32 * N) • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation n := PolynomialSystems.up (Dvd.dvd.mul_right (by norm_num) N) (transpose_mul_form_eq_form_mul b)
  have pa : (32 * N) • 4 • a ∈ NondegenerateAdjointRepresentation n := by
    rw [smul_comm]
    exact nsmul_mem (PolynomialSystems.up (dvd_mul_left N 32) u) 4
  have pc : (32 * N) • (4 • a + exists_coordinate_slice_degree_lt_three b) ∈ NondegenerateAdjointRepresentation n := by
    rw [smul_add]
    exact add_mem pa pb
  obtain ⟨l, m, q⟩ : ∃ l ∈ NondegenerateAdjointRepresentation n, U (exists_coordinate_slice_degree_lt_three b) = exists_coordinate_slice_degree_lt_three b + 8 • l :=
    ⟨_, f ((8 : ℚ)⁻¹ • exists_coordinate_slice_degree_lt_three b) (by rw [show 32 • (8 : ℚ)⁻¹ • exists_coordinate_slice_degree_lt_three b = 4 • exists_coordinate_slice_degree_lt_three b by module]; exact transpose_mul_form_eq_form_mul b), by rw [map_smul]; module⟩
  obtain ⟨z, hz⟩ := PolynomialSystems.exists_int_dot_product (PolynomialSystems.pow_mul_mem_of_span_mul_le.1 m).1 (PolynomialSystems.pow_mul_mem_of_span_mul_le.1 m).2
  obtain ⟨y, hy⟩ := PolynomialSystems.auxiliary_substitution_mem (transpose_mul_form_eq_form_mul b) m
  have w := MonomialExpansion.witt_pairing_skew l (U a)
  rw [Function.comp_apply]
  unfold exists_homogeneous_polynomial_over_algebra
  rw [exists_congruent_lift_of_small_coordinates, (A.2 _ pb).2 _ pa, (A.2 _ pc).1, map_add U, map_nsmul U, q, ← add_assoc (4 • U a), h.eve_101 _ _ (nsmul_mem m 8), ← mul_assoc, ← h.add]
  refine congrArg (· * θ (4 • U a + exists_coordinate_slice_degree_lt_three b)) (ev h (32 * z + y) ?_)
  · simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hy ⊢
    push_cast
    linear_combination 64 * hz + 2 * hy + 32 * w
theorem exists_galois_equivariant_injection [CharZero k] {i : FiniteRelationWitnesses n 4} (i0 : i ≠ 0) : ∑ j : FiniteRelationWitnesses n 4, e (2 * auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three i) (4 • exists_coordinate_slice_degree_lt_three j)) = 0 := by
  obtain ⟨j, q⟩ : ∃ j : FiniteRelationWitnesses n 4, e (2 * auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three i) (4 • exists_coordinate_slice_degree_lt_three j)) ≠ 1 := by
    by_contra! q
    have d := fun x => dot_singleton_coordinate (exists_coordinate_slice_degree_lt_three i).1 (exists_coordinate_slice_degree_lt_three i).2 x (f := fun c y => ((c y : ℕ) : ℚ) / (4 : ℕ)) fun _ _ => rfl
    refine i0 (Prod.ext (funext fun x => not_not.1 fun m => mat_110 h.add h.one m ?_) (funext fun x => not_not.1 fun m => mat_110 h.add h.one m ?_))
    · exact (congrArg e ((d x).1.trans (definable_chart_fiber_condition _)).symm).trans (q (0, Pi.single x 1))
    · have a : e (-((i.2 x : ℕ) / 2)) = 1 := (congrArg e ((d x).2.trans (congrArg Neg.neg (definable_chart_fiber_condition _))).symm).trans (q (Pi.single x 1, 0))
      rw [← mul_one (e _), ← a, ← h.add, add_neg_cancel, MonomialExpansion.aeval_sum_eq_zero_iff_coeff h, a]
  refine sum_nontrivial_character_eq_zero (χ := fun j : FiniteRelationWitnesses n 4 => e (2 * auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three i) (4 • exists_coordinate_slice_degree_lt_three j))) (fun a b => ?_) q
  have m : exists_coordinate_slice_degree_lt_three (a + b) - (exists_coordinate_slice_degree_lt_three a + exists_coordinate_slice_degree_lt_three b) ∈ NondegenerateAdjointRepresentation n := PolynomialSystems.pow_mul_mem_of_span_mul_le.2 ⟨fun x => integer_ring_criterion_of_saturation (a.1 x) (b.1 x), fun x => integer_ring_criterion_of_saturation (a.2 x) (b.2 x)⟩
  obtain ⟨y, hy⟩ := PolynomialSystems.auxiliary_substitution_mem (transpose_mul_form_eq_form_mul i) m
  refine (ev h y ?_).trans (h.add _ _)
  · simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_add, map_sub, map_nsmul, LinearMap.smul_apply] at hy ⊢
    linear_combination 2 * hy
end CanonicalHeights_1.P.FiniteIndexBounds

open CanonicalHeights_1.P.FiniteIndexBounds is_dependent_over_set Matrix in
theorem CanonicalHeights_1.P.canonical_height_condition_of_polynomial (homogeneous_system_of_integral_extension : CanonicalHeights_1.etale_solution_specialization_lift) : CanonicalHeights_1.automorphism_lift_equivariance := by
  intro g e W c ε θ dyadic_quadratic_valuation_bound k lv
  have c0 : c ≠ 0 := fun z => dyadic_quadratic_valuation_bound.sg.reduction_ne_zero_of_even (m := 4) (by decide) (by norm_num) (chain_of_injective_reindexing 0) (funext fun b => by rw [finite_place_sum.MatrixParameterBounds.reduction_eq_scaled_substitution dyadic_quadratic_valuation_bound, z, zero_mul]; rfl)
  have h : EvenThetaCharacter 2 ε θ := EvenThetaCharacter.matrix_bound_of_split_map e.injective (RingHom.id _) c0 (by simpa only [dyadic_quadratic_valuation_bound.ex, ← dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing] using automorphic_norm_of_orbit_approximation dyadic_quadratic_valuation_bound.sg two_ne_zero)
  refine ⟨⟨(homogeneous_system_of_integral_extension g e W c ε θ dyadic_quadratic_valuation_bound).1, fun a => ?_, fun s a b => ?_, 0, _, fun j => exists_coordinate_slice_degree_lt_three ((Fintype.equivFin (ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) 4)).symm j), Fintype.card_pos,
    by convert smooth_transition_chain_rule g, fun a i => ⟨a + (4 : ℚ)⁻¹ • exists_coordinate_slice_degree_lt_three i, _, definable_of_prime_presentations h (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three i) (4 • a)), ?_⟩, fun a => ?_⟩, fun s N U a _ A f u => arithmeticAction_1 h (map_mul s) A f u⟩
  · obtain ⟨N, n, u⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    exact FiniteIndexBounds.fin n (prod_map_permuted_ratio h u)
  · obtain ⟨N, n, u⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    obtain ⟨M, m, v⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem b
    obtain ⟨U, A, f, -⟩ := lv s (N * M) (mul_ne_zero n m)
    refine ⟨U.toAddMonoidHom, fun x y => arithmeticAction_1 h (map_mul s) A f ?_⟩
    rw [smul_add, smul_comm _ x, smul_comm _ y]
    exact add_mem (zsmul_mem (PolynomialSystems.up (dvd_mul_right N M) u) x) (zsmul_mem (PolynomialSystems.up (dvd_mul_left M N) v) y)
  · unfold exists_homogeneous_polynomial_over_algebra
    rw [ad_sq_sub_two_i_smul_ad_eq_zero, show 4 • (a + (4 : ℚ)⁻¹ • exists_coordinate_slice_degree_lt_three i) = 4 • a + exists_coordinate_slice_degree_lt_three i by module, add_zero, dependent_of_analytic_membership, MonomialExpansion.aeval_sum_eq_zero_iff_coeff h, one_mul]
  · generalize (Fintype.equivFin (ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) 4)).symm = E
    have key : ∀ i, ∑ j, ε (-((4 • exists_coordinate_slice_degree_lt_three (E j)).1 ⬝ᵥ (4 • exists_coordinate_slice_degree_lt_three (E j)).2 + auxiliary_polynomial_substitution_1 (4 • a) (4 • exists_coordinate_slice_degree_lt_three (E j)))) * exists_homogeneous_polynomial_over_algebra 4 ε θ (a + exists_coordinate_slice_degree_lt_three (E j)) i =
        (∑ j : ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) 4, ε (2 * auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three i) (4 • exists_coordinate_slice_degree_lt_three j))) * exists_homogeneous_polynomial_over_algebra 4 ε θ a i := fun i =>
      (Finset.sum_congr rfl fun j _ => by rw [shift h (transpose_mul_form_eq_form_mul _), ← mul_assoc, ← h.add, neg_add_cancel_left]).trans
        ((E.sum_comp fun j => ε (2 * auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three i) (4 • exists_coordinate_slice_degree_lt_three j)) * exists_homogeneous_polynomial_over_algebra 4 ε θ a i).trans (Finset.sum_mul _ _ _).symm)
    refine ⟨_, fun j => definable_of_prime_presentations h _, (key 0).trans ?_, fun i n => (key i).trans (by rw [exists_galois_equivariant_injection h n, zero_mul])⟩
    simp only [ad_sq_sub_two_i_smul_ad_eq_zero, dependent_of_analytic_membership, mul_zero, MonomialExpansion.aeval_sum_eq_zero_iff_coeff h, Finset.sum_const, Finset.card_univ, nsmul_one]
