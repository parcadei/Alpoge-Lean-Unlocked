import P.PadicComplexValuation_M34871
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix IsHypersurfacePresentation
open L (lift_mul_eq_lift_add lift_mul_inv_and_inv_mul matrix_lift_one)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses pairing_condition_of_abs_det_le)
variable {D : IsHypersurfacePresentation} {d d' M n : ℕ} {α β : transform_compatible D.n ℚ}
theorem coordinate_map_mul_vec (A B : transform_compatible n ℤ) : pairing_condition_of_abs_det_le (A * B) = pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem action_iff_mul_action (α β : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (D' := D) (α * β) y = trdeg_of_independent_coordinate_polynomials (D := D) α (trdeg_of_independent_coordinate_polynomials β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem trace_one_ne_zero_of_finite_extension (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (D' := D) 1 y = y := (congrArg (· *ᵥ y) (map_one (Rat.castHom ℝ).mapMatrix)).trans (one_mulVec y)
theorem hom_one_coeff : D.Hom D 1 := ⟨by simp, fun y hy => (congrArg (· ∈ D.X) (trace_one_ne_zero_of_finite_extension y)).mpr hy⟩
theorem homogenize_mul_2 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [mul_assoc, h'.1, ← mul_assoc, h.1, mul_assoc, mulVec_mulVec], fun y m => (congrArg (· ∈ D.X) (action_iff_mul_action α β y)).mpr (h.2 _ (h'.2 y m))⟩
theorem is_integral_adjoin_iff_monic_eval_eq_zero {α : transform_compatible n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem weighted_pullback_self_iff : WeightedPullbackData D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • α) ∧
    ∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨is_integral_adjoin_iff_monic_eval_eq_zero.2 h4 i j, is_integral_adjoin_iff_monic_eval_eq_zero.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => (h4 i j).1, is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => (h4 j i).2⟩
theorem mul_inv_eq_one_of_weighted_pullback (h : WeightedPullbackData D D d α) : α * α⁻¹ = 1 := (weighted_pullback_self_iff.1 h).2.1
theorem inv_mul_of_weighted_pullback (h : WeightedPullbackData D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (mul_inv_eq_one_of_weighted_pullback h)
theorem exists_left_inverse_pullback (h : WeightedPullbackData D D d α) : WeightedPullbackData D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := weighted_pullback_self_iff.1 h
  exact ⟨h0, h3, _, h2, h1, inv_mul_of_weighted_pullback h, fun i j => ⟨is_integral_adjoin_iff_monic_eval_eq_zero.2 h5 i j, is_integral_adjoin_iff_monic_eval_eq_zero.2 h4 j i⟩⟩
theorem weighted_pullback_comp (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d' β) : WeightedPullbackData D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := weighted_pullback_self_iff.1 h
  obtain ⟨symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining, ⟨A', level_subgroup_of_matrix_and_polynomial⟩, B', polynomial_bound_of_joint_filtration⟩ := weighted_pullback_self_iff.1 h'
  rw [weighted_pullback_self_iff, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 symmetric_shear_conjugation, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], homogenize_mul_2 h2 g2, homogenize_mul_2 lift_compatibility_of_intertwining h3,
    ⟨A * A', by rw [coordinate_map_mul_vec, h4, level_subgroup_of_matrix_and_polynomial, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [coordinate_map_mul_vec, h5, polynomial_bound_of_joint_filtration, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem weighted_pullback_self (h : 0 < d) : WeightedPullbackData D D d 1 := ⟨h, hom_one_coeff, 1, hom_one_coeff, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem mem_congruence_image_iff {γ : matrix_transformation_group D.n} : γ ∈ D.norm_kronecker_eq_mul M ↔ real_matrix_condition D.L D.y₀ γ ∧ ConjugatePeriodLattice M γ.1 1 := (L.canonical_heights D M).1 γ
theorem matrix_cast_mul_1 (γ δ : matrix_transformation_group n) : pairing_condition_of_abs_det_le (γ * δ).1 = pairing_condition_of_abs_det_le γ.1 * pairing_condition_of_abs_det_le δ.1 := lift_mul_eq_lift_add γ δ
theorem matrix_mul_inv_and_inv_mul (γ : matrix_transformation_group n) : (pairing_condition_of_abs_det_le γ.1)⁻¹ = pairing_condition_of_abs_det_le γ⁻¹.1 := inv_eq_right_inv (lift_mul_inv_and_inv_mul γ).1
theorem matrix_action_eq_arithmetic_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (pairing_condition_of_abs_det_le γ.1) y = arithmeticAction_1 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem complex_matrix_eq_int_cast (γ : matrix_transformation_group n) : intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_lift_mul_2 (α β : transform_compatible n ℚ) : intermediate_field_of_polynomial_hypotheses (α * β) = intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem transform_single_one : intermediate_field_of_polynomial_hypotheses (1 : transform_compatible n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem exists_intertwining_congruence_element {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : WeightedPullbackData D D 1 (pairing_condition_of_abs_det_le γ.1) := by
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul M, D.Hom D (pairing_condition_of_abs_det_le γ.1) := fun γ h => ((L.canonical_heights D M).2 γ (mem_congruence_image_iff.1 h).1).2.2
  rw [weighted_pullback_self_iff, matrix_mul_inv_and_inv_mul, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (lift_mul_inv_and_inv_mul γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem generated_le_of_subset {M' : ℕ} (h : M ∣ M') : D.norm_kronecker_eq_mul M' ≤ D.norm_kronecker_eq_mul M := fun _ u =>
  mem_congruence_image_iff.2 ⟨(mem_congruence_image_iff.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((mem_congruence_image_iff.1 u).2 i j)⟩
theorem representation_ext : Function.Injective (pairing_condition_of_abs_det_le : transform_compatible n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem det_bound_one : pairing_condition_of_abs_det_le (1 : transform_compatible n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem transformation_condition_of_mem (h : WeightedPullbackData D D d α) {A B : transform_compatible D.n ℤ} (e : pairing_condition_of_abs_det_le A = α) (e' : pairing_condition_of_abs_det_le B = α⁻¹) : ∃ γ, real_matrix_condition D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := weighted_pullback_self_iff.1 h
  have i : A * B = 1 := representation_ext (by rw [coordinate_map_mul_vec, e, e', h1, det_bound_one])
  let γ : matrix_transformation_group D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, arithmeticAction_1 γ y = trdeg_of_independent_coordinate_polynomials α y := fun y => e ▸ (matrix_action_eq_arithmetic_action γ y).symm
  have z : ∀ x, pairing_condition_of_abs_det_le (ad D.L ℤ x) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) := fun x => by
    ext i j; simp [pairing_condition_of_abs_det_le, ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => representation_ext ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((action_iff_mul_action _ _ y).symm.trans (by rw [h1, trace_one_ne_zero_of_finite_extension]))⟩⟩, rfl⟩
  rw [coordinate_map_mul_vec, coordinate_map_mul_vec, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem exists_conjugate_of_deeper_level (h : WeightedPullbackData D D d α) {δ : matrix_transformation_group D.n} (u : δ ∈ D.norm_kronecker_eq_mul (M * d ^ 2)) : ∃ γ ∈ D.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ.1 = α⁻¹ * pairing_condition_of_abs_det_le δ.1 * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := weighted_pullback_self_iff.1 h
  have k : ∀ δ ∈ D.norm_kronecker_eq_mul (M * d ^ 2), ∃ Z : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le (1 + (M : ℤ) • Z) = α⁻¹ * pairing_condition_of_abs_det_le δ.1 * α := fun δ u => by
    choose Z int_109 using (mem_congruence_image_iff.1 u).2
    have e : pairing_condition_of_abs_det_le δ.1 = 1 + ((M : ℚ) * d ^ 2) • pairing_condition_of_abs_det_le (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (int_109 i j)
      rw [← det_bound_one]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, pairing_condition_of_abs_det_le, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, inv_mul_of_weighted_pullback h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (pairing_condition_of_abs_det_le B * pairing_condition_of_abs_det_le (of Z) * pairing_condition_of_abs_det_le A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := transformation_condition_of_mem (weighted_pullback_comp (weighted_pullback_comp (exists_left_inverse_pullback h) (exists_intertwining_congruence_element u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, matrix_mul_inv_and_inv_mul, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, mem_congruence_image_iff.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg pairing_condition_of_abs_det_le g2).trans e⟩

theorem orbit_approximation_even_scale : WeightedPullbackData D D 1 1 := weighted_pullback_self one_pos
theorem pullback_mem_domain (h : WeightedPullbackData D D d α) {y : complex_coordinate_condition D.n ℝ} (m : y ∈ D.X) : trdeg_of_independent_coordinate_polynomials α y ∈ D.X := h.2.1.2 y m
theorem matrix_action_mem_of_maps_le {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) {y : complex_coordinate_condition D.n ℝ} (m : y ∈ D.X) : arithmeticAction_1 γ y ∈ D.X := matrix_action_eq_arithmetic_action γ y ▸ pullback_mem_domain (exists_intertwining_congruence_element h) m
theorem matrix_mul_action_eq_comp_apply (γ δ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 (γ * δ) y = arithmeticAction_1 γ (arithmeticAction_1 δ y) := by rw [← matrix_action_eq_arithmetic_action, ← matrix_action_eq_arithmetic_action, ← matrix_action_eq_arithmetic_action, matrix_cast_mul_1, action_iff_mul_action]
theorem one_matrix_action (y : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 1 y = y := by rw [← matrix_action_eq_arithmetic_action, Units.val_one, det_bound_one, trace_one_ne_zero_of_finite_extension]
theorem exists_intertwining_level_element (h : WeightedPullbackData D D d α) {δ : matrix_transformation_group D.n} (u : δ ∈ D.norm_kronecker_eq_mul (M * d ^ 2)) : ∃ γ ∈ D.norm_kronecker_eq_mul M, α * pairing_condition_of_abs_det_le δ.1 = pairing_condition_of_abs_det_le γ.1 * α := by
  obtain ⟨γ, m, e⟩ := exists_conjugate_of_deeper_level (exists_left_inverse_pullback h) u
  exact ⟨γ, m, by rw [e, inv_eq_left_inv (mul_inv_eq_one_of_weighted_pullback h), mul_assoc, inv_mul_of_weighted_pullback h, mul_one]⟩
section
variable {A B E : transform_compatible n ℤ}
theorem conjugate_period_lattice_refl : ConjugatePeriodLattice M A A := fun _ _ => by simp
theorem is_symm_congr (h : ConjugatePeriodLattice M A B) : ConjugatePeriodLattice M B A := fun i j => by simpa using (h i j).neg_right
theorem conjugate_period_lattice_trans (h : ConjugatePeriodLattice M A B) (h' : ConjugatePeriodLattice M B E) : ConjugatePeriodLattice M A E := fun i j => by simpa using (h i j).add (h' i j)
theorem conjugate_period_lattice_of_dvd_1 {M' : ℕ} (l : M' ∣ M) (h : ConjugatePeriodLattice M A B) : ConjugatePeriodLattice M' A B := fun i j => (Int.natCast_dvd_natCast.2 l).trans (h i j)
theorem congruent_mul_left {A' B' : transform_compatible n ℤ} (h : ConjugatePeriodLattice M A B) (h' : ConjugatePeriodLattice M A' B') : ConjugatePeriodLattice M (A * A') (B * B') := fun i j => by
  rw [show A * A' - B * B' = (A - B) * A' + B * (A' - B') by rw [sub_mul, mul_sub, sub_add_sub_cancel], Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  exact (Finset.dvd_sum fun k _ => (h i k).mul_right _).add (Finset.dvd_sum fun k _ => (h' k j).mul_left _)
end
variable {C : D.LevelIndexedCoordinateFamily} {σ : ℂ ≃+* ℂ} {y y' : complex_coordinate_condition D.n ℝ} {u : ℕ → transform_compatible D.n ℤ}
theorem galois_compatibility_refl {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 3) (m : y ∈ D.X) : C.GaloisLevelCompatibility (.refl ℂ) y (arithmeticAction_1 γ y) fun _ => γ.1 :=
  (C.one y m _ _).2 ⟨γ, h, rfl, fun _ _ => conjugate_period_lattice_refl⟩
theorem galois_level_compatibility_action (h : C.GaloisLevelCompatibility σ y y' u) {γ : matrix_transformation_group D.n} (m : γ ∈ D.norm_kronecker_eq_mul 3) : C.GaloisLevelCompatibility σ y (arithmeticAction_1 γ y') fun N => γ.1 * u N :=
  C.mul σ (.refl ℂ) _ _ _ _ _ h (galois_compatibility_refl m (C.wf _ _ _ _ h).2.1)
theorem galois_level_compatibility_mul {γ : matrix_transformation_group D.n} (h : C.GaloisLevelCompatibility σ (arithmeticAction_1 γ y) y' u) (m : γ ∈ D.norm_kronecker_eq_mul 3) (k : y ∈ D.X) : C.GaloisLevelCompatibility σ y y' fun N => u N * γ.1 :=
  C.mul (.refl ℂ) σ _ _ _ _ _ (galois_compatibility_refl m k) h
theorem exists_action_and_conjugate_lattices {y'' u'} (h : C.GaloisLevelCompatibility σ y y' u) (h' : C.GaloisLevelCompatibility σ y y'' u') :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, y'' = arithmeticAction_1 γ y' ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (u' N) (γ.1 * u N) := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  have k := C.mul _ _ _ _ _ _ _ a h'
  rw [RingEquiv.symm_trans_self] at k
  obtain ⟨γ, m, e, c⟩ := (C.one y' (C.wf _ _ _ _ h).2.1 _ _).1 k
  exact ⟨γ, m, e, fun N n => conjugate_period_lattice_trans (by simpa only [mul_one, mul_assoc] using congruent_mul_left (conjugate_period_lattice_refl (A := u' N)) (is_symm_congr (b N n)))
    (congruent_mul_left (c N n) conjugate_period_lattice_refl)⟩
theorem exists_compatible_conjugate_point (h : C.GaloisLevelCompatibility σ y y' u) (m : 0 < M) (m' : 3 ∣ M) {x : complex_coordinate_condition D.n ℝ} (k : x ∈ D.X) : ∃ x' w, C.GaloisLevelCompatibility σ x x' w ∧ ConjugatePeriodLattice M (w M) (u M) :=
  let ⟨_, _, a⟩ := C.lin M σ y y' u m m' h; (a x k).1
theorem level_reduction_eq_of_congruence (h : C.GaloisLevelCompatibility σ y y' u) {M' : ℕ} (m : 0 < M) (l : M' ∣ M) : ConjugatePeriodLattice M' (u M') (u M) := (C.wf _ _ _ _ h).2.2.2.1 M' M m l

end finite_scale_index.extended_lie_algebra
