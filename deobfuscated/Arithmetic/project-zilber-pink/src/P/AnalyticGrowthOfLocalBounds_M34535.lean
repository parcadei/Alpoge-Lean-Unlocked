import P.ProjectiveGeneratorsTrdegBound_M34195
import P.OneMatrixAction_M26240
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix finite_scale_index.integral_matrix_polynomial_bound
open L (SurjectiveParabolicLieEndomorphism killing_det_ne_zero)
namespace exists_minor_with_bounded_coordinates_1
variable {D : IsHypersurfacePresentation} {d M n : ℕ} {α β : transform_compatible D.n ℚ}
theorem exists_matrix_difference_multiple {A B : transform_compatible n ℤ} : ConjugatePeriodLattice M A B ↔ ∃ X : transform_compatible n ℤ, A = B + (M : ℤ) • X :=
  ⟨fun h => by
    choose X e using h
    exact ⟨of X, Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (e i j)⟩, fun ⟨X, e⟩ i j => ⟨X i j, sub_eq_iff_eq_add'.2 (congrFun₂ e i j)⟩⟩
theorem cast_nat_smul_int_matrix (e : ℕ) (A : transform_compatible n ℤ) : pairing_condition_of_abs_det_le ((e : ℤ) • A) = (e : ℚ) • pairing_condition_of_abs_det_le A :=
  Matrix.ext fun _ _ => (Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast e))
theorem determinant_bound_add (A B : transform_compatible n ℤ) : pairing_condition_of_abs_det_le (A + B) = pairing_condition_of_abs_det_le A + pairing_condition_of_abs_det_le B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem analytic_growth_of_local_bounds {e : ℕ} (p : 0 < e) {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {a b : V}
    (h : (e : K) • a = (e : K) • b) : a = b := smul_right_injective _ (Nat.cast_ne_zero.2 p.ne' : (e : K) ≠ 0) h
theorem exists_witness_of_equiv_pullbacks (h : WeightedPullbackData D D d α) {A : transform_compatible D.n ℤ} (e : pairing_condition_of_abs_det_le A = α) (c : ConjugatePeriodLattice M A 1) : ∃ γ ∈ D.norm_kronecker_eq_mul M, γ.1 = A := by
  have k := congrArg det (SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (L := D.L) h.2.1.1 (mul_inv_eq_one_of_weighted_pullback h))
  rw [det_mul, det_mul, det_transpose, ← e, show (pairing_condition_of_abs_det_le A).det = (A.det : ℚ) from (Int.cast_det A).symm] at k
  have u : IsUnit A.det := isUnit_iff_exists_inv.2 ⟨A.det, by
    exact_mod_cast mul_right_cancel₀ (killing_det_ne_zero (R := ℚ) D.mem)
      (show (A.det : ℚ) * A.det * (scaled_mul_mem_filtration D.L ℚ).det = 1 * (scaled_mul_mem_filtration D.L ℚ).det by linear_combination k)⟩
  obtain ⟨γ, a, rfl⟩ := transformation_condition_of_mem h e (B := A⁻¹) (inv_eq_right_inv (by rw [← e, ← coordinate_map_mul_vec, mul_nonsing_inv _ u, det_bound_one])).symm
  exact ⟨γ, mem_congruence_image_iff.2 ⟨a, c⟩, rfl⟩
theorem exists_factor_cyclic_quotient (h' : WeightedPullbackData D D d β) {A B W : transform_compatible D.n ℤ} (a : pairing_condition_of_abs_det_le A = (d : ℚ) • α) (b : pairing_condition_of_abs_det_le B = (d : ℚ) • β) (c : ConjugatePeriodLattice (M * d ^ 2) A (W * B)) :
    ∃ G, pairing_condition_of_abs_det_le G = α * β⁻¹ ∧ ConjugatePeriodLattice M G W := by
  obtain ⟨B', b'⟩ := (weighted_pullback_self_iff.1 h').2.2.2.2.2
  obtain ⟨X, e⟩ := exists_matrix_difference_multiple.1 c
  refine ⟨W + (M : ℤ) • (X * B'), analytic_growth_of_local_bounds (K := ℚ) h'.1 ?_, exists_matrix_difference_multiple.2 ⟨_, rfl⟩⟩
  rw [← smul_mul_assoc (d : ℚ) α, ← a, e, determinant_bound_add, determinant_bound_add, cast_nat_smul_int_matrix, cast_nat_smul_int_matrix, coordinate_map_mul_vec, coordinate_map_mul_vec, b, b', add_mul, mul_assoc]
  simp only [smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_eq_one_of_weighted_pullback h', mul_one]
  congr 2
  push_cast
  ring
theorem symplectic_similitude_product_transport (h : WeightedPullbackData D D d α) : D.OrderedFamilyIso D α :=
  ⟨(rank_of_isUnit α (isUnit_iff_exists.2 ⟨_, mul_inv_eq_one_of_weighted_pullback h, inv_mul_of_weighted_pullback h⟩)).trans (Fintype.card_fin _), rfl, h.2.1⟩
end exists_minor_with_bounded_coordinates_1
open exists_minor_with_bounded_coordinates_1
theorem residue_matrix_finset_property : eq_one_of_centralizer_action := fun D => by
  refine ⟨fun M γ m => ⟨exists_intertwining_congruence_element m, (mem_congruence_image_iff.1 m).2, matrix_action_eq_arithmetic_action γ, fun M' c => mem_congruence_image_iff.2 ⟨(mem_congruence_image_iff.1 m).1, c⟩⟩, fun d α h =>
    ⟨isUnit_iff_exists.2 ⟨_, mul_inv_eq_one_of_weighted_pullback h, inv_mul_of_weighted_pullback h⟩, exists_left_inverse_pullback h, fun _ _ => weighted_pullback_comp h, fun _ _ => exists_intertwining_level_element h⟩, fun d M l => ?_,
    fun d α h a b => ext_iff_mulVec.2 fun x => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  · obtain rfl | p := d.eq_zero_or_pos
    · exact ⟨∅, fun α h => h.1.false.elim⟩
    have : NeZero (M * d ^ 2) := ⟨(mul_pos l.1 (pow_pos p 2)).ne'⟩
    let z : transform_compatible D.n ℚ → transform_compatible D.n ℤ := fun α => of fun i j => (d * α i j).num
    let f : transform_compatible D.n ℚ → transform_compatible D.n (ZMod (M * d ^ 2)) := fun α => (z α).map Int.cast
    have k : ∀ α, WeightedPullbackData D D d α → pairing_condition_of_abs_det_le (z α) = (d : ℚ) • α := fun α h => Matrix.ext fun i j =>
      Rat.coe_int_num_of_den_eq_one (h.2.2.choose_spec.2.2.2 i j).1
    refine ⟨(Set.finite_range (Function.invFunOn f {α | WeightedPullbackData D D d α})).toFinset, fun α h =>
      ⟨_, (Set.Finite.mem_toFinset _).2 ⟨f α, rfl⟩, ?_⟩⟩
    have h' : WeightedPullbackData D D d _ := Function.invFunOn_apply_mem (f := f) (s := {α | WeightedPullbackData D D d α}) h
    have e := Function.invFunOn_apply_eq (f := f) (s := {α | WeightedPullbackData D D d α}) h
    obtain ⟨G, g, c⟩ := exists_factor_cyclic_quotient (M := M) (W := 1) h' (k _ h) (k _ h') fun i j => by
      rw [one_mul]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    obtain ⟨γ, m, rfl⟩ := exists_witness_of_equiv_pullbacks (weighted_pullback_comp h (exists_left_inverse_pullback h')) g c
    exact ⟨γ, m, by rw [g, mul_assoc, inv_mul_of_weighted_pullback h', mul_one]⟩
  · rw [← sub_mulVec] at z
    have e : ((α - 1) *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ (α - 1) *ᵥ x = 0 := by
      have k := b _ (a x)
      generalize hc : (α - 1) *ᵥ x = c at k
      conv_lhs => enter [1]; rw [← hc]
      rw [sub_mulVec, one_mulVec, sub_dotProduct, sub_eq_zero]
      conv_lhs => rw [← k, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (L := D.L) h.2.1.1 (mul_inv_eq_one_of_weighted_pullback h)]
    have y := a x D.y₀ (mem_connectedComponentIn D.mem)
    generalize (α - 1) *ᵥ x = c at z e y
    have p := D.mem.2.dotProduct_mulVec_pos (x := cartier_operator_of_perfect_field c) fun q => z (funext fun i => Rat.cast_eq_zero.1 (congrFun q i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, show ad D.L ℝ D.y₀ *ᵥ cartier_operator_of_perfect_field c = 0 from y,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, show cartier_operator_of_perfect_field c ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field c =
        ((c ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ c : ℚ) : ℝ) by simp [scaled_mul_mem_filtration, cartier_operator_of_perfect_field, mulVec, dotProduct], e] at p
    simp at p
end finite_scale_index.extended_lie_algebra
