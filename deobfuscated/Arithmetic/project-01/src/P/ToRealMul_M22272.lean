import P.EquivariantCoordinateAlgebra_M96394
import P.PowerBasisDifferentBound_M94213

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.MatrixSpecialization
open Matrix Complex SiegelGeometry.scaled_corrections_mem_valuation_subring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelGeometry.finite_place_chordal_distance_properties (weierstrass_series_ideal assemble_complex_blocks coordinate_algebra_intermediate_integrality lie_lift_compatible LieWeightReduction)

theorem derivation_extension_add (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A + B) = exists_derivation_over_algebraic_extension A + exists_derivation_over_algebraic_extension B := by ext i j; simp [exists_derivation_over_algebraic_extension]
theorem extended_derivation_sub (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A - B) = exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension B := by ext i j; simp [exists_derivation_over_algebraic_extension]
theorem extended_derivation_nsmul (n : ℤ) (A : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (n • A) = (n : ℚ) • exists_derivation_over_algebraic_extension A := by
  ext i j; simp only [exists_derivation_over_algebraic_extension, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem to_real_mul (A B : upper_half_plane_relation g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem to_real_sub (A B : upper_half_plane_relation g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem to_real_mem_lie {𝔩 : Lie g} {A : upper_half_plane_relation g ℚ} (h : A ∈ 𝔩) : toR A ∈ derivation_residue_set 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem trace_to_real (A : upper_half_plane_relation g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, Matrix.trace]
theorem trace_integral_lift (A : upper_half_plane_relation g ℤ) : (exists_derivation_over_algebraic_extension A).trace = (A.trace : ℤ) := by simp [exists_derivation_over_algebraic_extension, Matrix.trace]
theorem trace_lift (N : ℕ) (A : upper_half_plane_relation g ℤ) : (pow_100 N A).trace = (A.trace : ℤ) := by simp [pow_100, Matrix.trace]
theorem matrix_anticommutator_eq_zero {τ : WittCoordinateLift g} {Y : upper_half_plane_relation g ℝ} : Y ∈ dist_le_of_approximates_linear τ ↔ complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0 := Iff.rfl

theorem trace_orthogonal_lie_reduction (l1 : coefficientNorm_1) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (exists_affine_fourth_power_repr : exponential_coordinate_list) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) {𝔥 𝔩 : Lie g} {τ : WittCoordinateLift g}
    (a : lie_lift_compatible 𝔥 τ) (hl : LieWeightReduction 𝔩 τ) {C : upper_half_plane_relation g ℚ} (hC : C ∈ 𝔥) (o : ∀ Y ∈ 𝔩, (C * Y).trace = 0) :
    complex_of_rooted_direction_system τ * toR C = toR C * complex_of_rooted_direction_system τ := by
  have mutual_dependence_and_separation_1 := ((l1 g).1 τ a.1.1).1
  have am := ((exists_affine_fourth_power_repr g).2.2.2.2 τ a.1.1).1
  have evr_100 : ∀ Z ∈ derivation_residue_set 𝔥, Z * toR C - toR C * Z ∈ derivation_residue_set (subobject_of_weighted_submodule τ) := fun Z int_109 => by
    induction int_109 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have := to_real_mem_lie (a.2 A hA C hC)
      rwa [to_real_sub, to_real_mul, to_real_mul] at this
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul c x _ hx => convert Submodule.smul_mem _ c hx using 1; rw [smul_sub, smul_mul_assoc, mul_smul_comm]
  have blm_100 : complex_of_rooted_direction_system τ * toR C - toR C * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 := by
    refine (((polynomial_continuity_2 g _ τ ((polynomial_matrix_data_5 g τ).2.1 _ am).1).2.2.2.1 𝔩 hl.1.1).1.1 hl.2.2.ge) ⟨evr_100 _ a.1.2.2, matrix_anticommutator_eq_zero.2 ?_⟩
    rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc (toR C), mutual_dependence_and_separation_1]; noncomm_ring
  have o' : ∀ Z ∈ derivation_residue_set 𝔩, (toR C * Z).trace = 0 := fun Z int_109 => by
    induction int_109 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact (congrArg Matrix.trace (to_real_mul C A)).symm.trans (by rw [trace_to_real, o A hA, Rat.cast_zero])
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine sub_eq_zero.1 ((count_le_succ_height_mul_pi g 𝔩 τ hl.1.1).2.1 _ blm_100 fun Z int_109 => ?_)
  induction int_109 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := o' _ (hl.1.1.2.2 A hA)
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (toR C * toR A), ← mul_assoc] at this
    rw [sub_mul, trace_sub, ← neg_sub, neg_eq_zero]
    exact this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

theorem congruence_cancel_factor {D N : ℕ} (h : 0 < D) {A B : upper_half_plane_relation g ℤ} (c : congruent_at_prime (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    congruent_at_prime N A B := fun i j => by
  have := c i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) this

theorem automorphism_matrix_sequence_compatibility (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (c0 : uniformized_torsion_subgroup) (g2 : weierstrass_series_ideal) (lift_compatibility_of_intertwining : assemble_complex_blocks)
    (continuous_polynomial_of_lie_reduction : coordinate_algebra_intermediate_integrality) {σ : ℂ ≃+* ℂ} {τ : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (mk : GaloisLevelCompatibility σ τ τ u)
    (h4 : congruent_at_prime 4 (u 4) 1 ∨ congruent_at_prime 4 (u 4) (-1)) {𝔥 : Lie g} (a : lie_lift_compatible 𝔥 τ) : FinitePrefixPermutation u 𝔥 𝔥 := by
  intro N is_compatible_lie_extension A hA
  obtain ⟨𝔩, hl⟩ := (continuous_polynomial_of_lie_reduction g τ mk.src).2.2.1
  have le : 𝔩 ≤ 𝔥 := hl.2.1.trans (((exists_affine_fourth_power_repr g).2.2.2.2 τ mk.src).2 𝔥 a.1.2.2)
  obtain ⟨D, padic_field_derivation, hD⟩ := (count_le_succ_height_mul_pi g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨B, hB, o⟩ := hD A
  have p : 0 < D * N := by positivity
  have assemble_modular_levels : exists_derivation_over_algebraic_extension ((D : ℤ) • A - B) = (D : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension B := by rw [extended_derivation_sub, extended_derivation_nsmul, Int.cast_natCast]
  have polynomial_scale_index : exists_derivation_over_algebraic_extension ((D : ℤ) • A - B) ∈ 𝔥 := assemble_modular_levels ▸ sub_mem (𝔥.smul_mem _ hA) (le hB)
  have tot_100 : congruent_at_prime (D * N) _ _ := g2 g σ τ u mk h4 _ p ((D : ℤ) • A - B) (by
    have := trace_orthogonal_lie_reduction l1 count_le_succ_height_mul_pi polynomial_continuity_2 exists_affine_fourth_power_repr polynomial_matrix_data_5 a hl polynomial_scale_index (assemble_modular_levels ▸ o)
    rw [neg_mul, mul_neg]; exact congrArg Neg.neg this)
  obtain ⟨B', hB', coordinate_transform⟩ := (lift_compatibility_of_intertwining g σ τ u _ mk p).2 𝔩 hl B hB
  replace coordinate_transform : congruent_at_prime (D * N) _ _ := coordinate_transform
  have c1 : congruent_at_prime (D * N) ((D : ℤ) • (u (D * N) * A)) ((B' + ((D : ℤ) • A - B)) * u (D * N)) := by
    rw [congruent_iff_eq_add_smul] at coordinate_transform tot_100 ⊢
    rw [add_mul, map_add, ← coordinate_transform, ← tot_100, ← map_add, ← mul_add, add_sub_cancel, mul_smul_comm]
  obtain ⟨u', -, hu⟩ := (c0 g σ τ τ u mk).1
  have c2 : ∀ i j, (D : ℤ) ∣ (B' + ((D : ℤ) • A - B)) i j := fun i j => by
    have e := congruent_intertwiner_mul (congruent_at_prime_refl _ (B' + ((D : ℤ) • A - B))) (hu _ p).2.1
    rw [← mul_assoc] at e
    have := congruent_of_dvd (Dvd.intro N rfl) (congruent_at_prime_trans (congruent_intertwiner_mul c1 (congruent_at_prime_refl _ (u' (D * N)))) e) i j
    rw [mul_one, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact (dvd_sub_right (Dvd.intro _ rfl)).1 this
  choose E hE using c2
  have odd_box_size_mul_square : B' + ((D : ℤ) • A - B) = (D : ℤ) • Matrix.of E := by ext i j; exact hE i j
  refine ⟨Matrix.of E, ?_, ?_⟩
  · have m : exists_derivation_over_algebraic_extension (B' + ((D : ℤ) • A - B)) ∈ 𝔥 := derivation_extension_add B' _ ▸ add_mem (le hB') polynomial_scale_index
    rw [odd_box_size_mul_square, extended_derivation_nsmul] at m
    have := 𝔥.smul_mem ((D : ℤ) : ℚ)⁻¹ m
    rwa [inv_smul_smul₀ (by positivity)] at this
  · rw [odd_box_size_mul_square, smul_mul_assoc] at c1
    have co := mk.cyclotomic_exponents_compatible N (D * N) p (Dvd.intro_left D rfl)
    exact congruent_at_prime_trans (congruent_intertwiner_mul co (congruent_at_prime_refl _ A))
      (congruent_at_prime_trans (congruence_cancel_factor padic_field_derivation c1) (congruent_intertwiner_mul (congruent_at_prime_refl _ _) (congruent_at_prime_symm co)))

theorem trace_transformed_mul {𝔥 : Lie g} {D : ℕ} {v : HomogeneousDerivationPolynomial g ℤ} (p : HomogeneousMetricData 𝔥 D v) (A : upper_half_plane_relation g ℤ) {Y : upper_half_plane_relation g ℤ} (h : exists_derivation_over_algebraic_extension Y ∈ 𝔥) :
    (cont_diff_at_complex_linear_apply v A * Y).trace = D * (A * Y).trace := by
  have := (p.2 A).2 _ h
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, ← germ_value_mul, ← germ_value_mul, trace_integral_lift, trace_integral_lift, sub_eq_zero,
    smul_eq_mul] at this
  exact_mod_cast this.symm
theorem linear_application_comparison {N : ℕ} (v : HomogeneousDerivationPolynomial g ℤ) {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime N A B) : congruent_at_prime N (cont_diff_at_complex_linear_apply v A) (cont_diff_at_complex_linear_apply v B) := fun i j => by
  simp only [cont_diff_at_complex_linear_apply, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun q _ => mul_sub (v _ q) _ _ ▸ (h q.1 q.2).mul_left _

theorem finite_prefix_permutation_comparison {u u' : ℕ → upper_half_plane_relation g ℤ} (cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u N) (u N'))
    (inv : ∀ N, 0 < N → congruent_at_prime N (u' N * u N) 1 ∧ congruent_at_prime N (u N * u' N) 1) {𝔥 h_arg_9587 : Lie g} (k : FinitePrefixPermutation u 𝔥 h_arg_9587)
    (k' : FinitePrefixPermutation u' h_arg_9587 𝔥) {D : ℕ} {v v' : HomogeneousDerivationPolynomial g ℤ} (p : HomogeneousMetricData 𝔥 D v) (p' : HomogeneousMetricData h_arg_9587 D v') {N : ℕ} (is_compatible_lie_extension : 0 < N)
    {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime N (u N * A) (B * u N)) : congruent_at_prime N (u N * cont_diff_at_complex_linear_apply v A) (cont_diff_at_complex_linear_apply v' B * u N) := by
  have q : 0 < D * N := Nat.mul_pos p.1 is_compatible_lie_extension
  have d : N ∣ D * N := Dvd.intro_left D rfl
  have co := cyclotomic_exponents_compatible N _ q d
  obtain ⟨ist_101, ite_101⟩ := inv _ q
  obtain ⟨E, hE, block_matrix_complexity_bound⟩ := k _ q (cont_diff_at_complex_linear_apply v A) (p.2 A).1
  have mul_106 := k' _ q
  generalize u (D * N) = U at *
  generalize u' (D * N) = U' at *
  have coordinate_transform : congruent_at_prime N (U * A * U') B := by
    have a := congruent_iff_eq_add_smul.1 h
    have b := congruent_iff_eq_add_smul.1 (congruent_of_dvd d ite_101)
    rw [congruent_iff_eq_add_smul] at co ⊢
    simp only [map_mul, map_one] at *
    rw [co] at a
    rw [a, mul_assoc, b, mul_one]
  have mZ : exists_derivation_over_algebraic_extension (E - cont_diff_at_complex_linear_apply v' (U * A * U')) ∈ h_arg_9587 := extended_derivation_sub E _ ▸ sub_mem hE (p'.2 _).1
  have nat_matrix_cast : congruent_at_prime N E (cont_diff_at_complex_linear_apply v' (U * A * U')) := fun i j => by
    obtain ⟨Y', hY', weierstrass_coordinate_data⟩ := mul_106 _ (p'.2 (single j i 1)).1
    have t1 := trace_transformed_mul p' (single j i 1) mZ
    have t2 := trace_transformed_mul p' (U * A * U') (p'.2 (single j i 1)).1
    have matrix_submodule_bound_combined := trace_transformed_mul p A hY'
    generalize cont_diff_at_complex_linear_apply v' (single j i 1) = Y at *
    have integral_base_of_positive_level : ((D * N : ℕ) : ℤ) ∣ (Y * (E - cont_diff_at_complex_linear_apply v' (U * A * U'))).trace := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, trace_mul_comm, sub_mul, trace_sub, t2]
      have s : ∀ X : upper_half_plane_relation g ℤ, (((U * X * U' * Y).trace : ℤ) : ZMod (D * N)) = ((X * Y').trace : ℤ) := fun X => by
        rw [← trace_lift, ← trace_lift, mul_assoc, mul_assoc, map_mul, trace_mul_comm, map_mul, congruent_iff_eq_add_smul.1 weierstrass_coordinate_data, mul_assoc,
          map_mul, mul_assoc, ← map_mul _ U', congruent_iff_eq_add_smul.1 ist_101, map_one, mul_one, map_mul]
      have s2 : (((E * Y).trace : ℤ) : ZMod (D * N)) = ((U * cont_diff_at_complex_linear_apply v A * U' * Y).trace : ℤ) := by
        rw [← trace_lift, ← trace_lift, map_mul _ _ Y, map_mul _ _ Y, map_mul _ _ U', congruent_iff_eq_add_smul.1 block_matrix_complexity_bound, map_mul, mul_assoc _ (pow_100 _ U),
          ← map_mul _ U, congruent_iff_eq_add_smul.1 ite_101, map_one, mul_one]
      rw [Int.cast_sub, Int.cast_mul, s2, s, s, matrix_submodule_bound_combined, Int.cast_mul, sub_self]
    rw [t1, trace_single_mul, one_smul, Nat.cast_mul] at integral_base_of_positive_level
    exact Int.dvd_of_mul_dvd_mul_left (by have := p.1; positivity) integral_base_of_positive_level
  exact congruent_at_prime_trans (congruent_intertwiner_mul co (congruent_at_prime_refl _ _)) (congruent_at_prime_trans (congruent_of_dvd d block_matrix_complexity_bound)
    (congruent_intertwiner_mul (congruent_at_prime_trans nat_matrix_cast (linear_application_comparison v' coordinate_transform)) (congruent_at_prime_symm co)))

theorem complex_automorphism_period_relation (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (c0 : uniformized_torsion_subgroup) (g2 : weierstrass_series_ideal) (lift_compatibility_of_intertwining : assemble_complex_blocks)
    (continuous_polynomial_of_lie_reduction : coordinate_algebra_intermediate_integrality) {σ : ℂ ≃+* ℂ} {τ : WittCoordinateLift g} {u : ℕ → upper_half_plane_relation g ℤ} (mk : GaloisLevelCompatibility σ τ τ u)
    (h4 : congruent_at_prime 4 (u 4) 1 ∨ congruent_at_prime 4 (u 4) (-1)) {𝔥 : Lie g} (a : lie_lift_compatible 𝔥 τ) {D : ℕ} {v : HomogeneousDerivationPolynomial g ℤ} (p : HomogeneousMetricData 𝔥 D v)
    {N : ℕ} (is_compatible_lie_extension : 0 < N) {A B : upper_half_plane_relation g ℤ} (h : congruent_at_prime N (u N * A) (B * u N)) :
    congruent_at_prime N (u N * cont_diff_at_complex_linear_apply v A) (cont_diff_at_complex_linear_apply v B * u N) := by
  obtain ⟨u', mk', hu⟩ := (c0 g σ τ τ u mk).1
  refine finite_prefix_permutation_comparison mk.cyclotomic_exponents_compatible (fun N h => ⟨(hu N h).1, (hu N h).2.1⟩)
    (automorphism_matrix_sequence_compatibility l1 exists_affine_fourth_power_repr count_le_succ_height_mul_pi polynomial_continuity_2 polynomial_matrix_data_5 c0 g2 lift_compatibility_of_intertwining continuous_polynomial_of_lie_reduction mk h4 a)
    (automorphism_matrix_sequence_compatibility l1 exists_affine_fourth_power_repr count_le_succ_height_mul_pi polynomial_continuity_2 polynomial_matrix_data_5 c0 g2 lift_compatibility_of_intertwining continuous_polynomial_of_lie_reduction mk' (h4.imp (fun h => ?_) fun h => ?_) a) p p is_compatible_lie_extension h
  all_goals
    have e := congruent_iff_eq_add_smul.1 (hu 4 (by norm_num)).1
    rw [congruent_iff_eq_add_smul] at h ⊢
    rw [map_mul, h] at e
    simpa [neg_eq_iff_eq_neg] using e

end SiegelGeometry.MatrixSpecialization
