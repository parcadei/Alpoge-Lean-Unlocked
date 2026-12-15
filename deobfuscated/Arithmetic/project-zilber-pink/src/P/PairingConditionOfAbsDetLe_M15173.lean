import P.DistLeOfRareResidueError_M67491
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.ResidueMatrices
open Matrix Complex Filter Topology finite_scale_index.L PolynomialMatrixEvaluation_1 MatrixIdeal_1
def IteratedIdealBounds : Subalgebra ℚ (ℕ → ℚ) where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∀ m, ∃ z : ℤ, d * x m = z}
  mul_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨z * z', by push_cast; rw [← h, ← h', Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨d' * z + d * z', by push_cast; rw [← h, ← h', Pi.add_apply]; ring⟩⟩
  algebraMap_mem' := fun q => ⟨q.den, q.den_pos, fun _ => ⟨q.num, q.den_mul_eq_num⟩⟩
def growth_ideal : Ideal IteratedIdealBounds where
  carrier := {x | ∀ M : ℕ, 0 < M → ∀ᶠ m in atTop, ∃ z : ℤ, x.1 m = M * z}
  add_mem' := fun a b M h => ((a M h).and (b M h)).mono fun _ ⟨⟨z, u⟩, z', v⟩ =>
    ⟨z + z', (congrArg₂ (· + ·) u v).trans (by push_cast; ring)⟩
  zero_mem' := fun _ _ => .of_forall fun _ => ⟨0, by simp⟩
  smul_mem' := fun ⟨c, d, d0, hc⟩ x a M h => (a (M * d) (mul_pos h d0)).mono fun m ⟨z, u⟩ => by
    obtain ⟨w, v⟩ := hc m
    exact ⟨w * z, (congrArg (c m * ·) u).trans (by push_cast; rw [← v]; ring)⟩
abbrev ArithmeticConvexChart := IteratedIdealBounds ⧸ growth_ideal
abbrev mk : IteratedIdealBounds →+* ArithmeticConvexChart := Ideal.Quotient.mk growth_ideal
def ev (m : ℕ) : IteratedIdealBounds →+* ℚ := (Pi.evalRingHom _ m).comp IteratedIdealBounds.val.toRingHom
def polynomial_index_of_pair : (ℕ → ℤ) →+* IteratedIdealBounds := ((Int.castRingHom ℚ).compLeft ℕ).codRestrict IteratedIdealBounds fun x => ⟨1, one_pos, fun m => ⟨x m, by simp⟩⟩
def sum_mul_vec_smul (N m : ℕ) : (ℕ → ℤ) →+* ZMod N := (Int.castRingHom _).comp (Pi.evalRingHom _ m)
def automorphy_factor_norm_bounds : (ℕ → ℤ) →+* ArithmeticConvexChart := mk.comp polynomial_index_of_pair
abbrev pairing_condition_of_abs_det_le {n : ℕ} (R : Type) [CommRing R] : transform_compatible n ℤ →+* transform_compatible n R := (Int.castRingHom R).mapMatrix
def matrix_of_sequence {n : ℕ} (B : ℕ → transform_compatible n ℤ) : transform_compatible n (ℕ → ℤ) := of fun i j m => B m i j
variable {n : ℕ} {D : IsHypersurfacePresentation} {e : transform_compatible D.n ℝ} {π : transform_compatible D.n ℚ}
theorem ext {A B : transform_compatible n IteratedIdealBounds} (h : ∀ m, (ev m).mapMatrix A = (ev m).mapMatrix B) : A = B :=
  Matrix.ext fun i j => Subtype.ext (funext fun m => congrFun₂ (h m) i j)
theorem eval_matrix_sequence (B : ℕ → transform_compatible n ℤ) (m) : (ev m).mapMatrix (polynomial_index_of_pair.mapMatrix (matrix_of_sequence B)) = pairing_condition_of_abs_det_le ℚ (B m) := rfl
theorem map_integral_transform {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : transform_compatible n ℤ) : f.mapMatrix (pairing_condition_of_abs_det_le R A) = pairing_condition_of_abs_det_le S A :=
  Matrix.ext fun _ _ => map_intCast f _
theorem eventually_eq_of_equal_invariants {x y} (h : automorphy_factor_norm_bounds x = automorphy_factor_norm_bounds y) {N} (is_compatible_lie_extension : 0 < N) : ∀ᶠ m in atTop, sum_mul_vec_smul N m x = sum_mul_vec_smul N m y :=
  (Ideal.Quotient.eq.1 h N is_compatible_lie_extension).mono fun m ⟨z, u⟩ => ((ZMod.intCast_eq_intCast_iff_dvd_sub (y m) (x m) N).2 ⟨z, by
    have : (x m : ℚ) - y m = N * z := u
    exact_mod_cast this⟩).symm
theorem derivation_coordinate_eq_sum {A B : transform_compatible n (ℕ → ℤ)} (h : automorphy_factor_norm_bounds.mapMatrix A = automorphy_factor_norm_bounds.mapMatrix B) {N} (is_compatible_lie_extension : 0 < N) :
    ∀ᶠ m in atTop, (sum_mul_vec_smul N m).mapMatrix A = (sum_mul_vec_smul N m).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all] at h ⊢
  exact fun i j => eventually_eq_of_equal_invariants (h i j) is_compatible_lie_extension
theorem conjugate_period_lattice_iff_local {N : ℕ} {A B : transform_compatible n ℤ} : ConjugatePeriodLattice N A B ↔ pairing_condition_of_abs_det_le (ZMod N) A = pairing_condition_of_abs_det_le (ZMod N) B :=
  (forall₂_congr fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).symm.trans eq_comm)).trans Matrix.ext_iff
theorem generated_le_of_subset {N N' : ℕ} (h : N ∣ N') : D.norm_kronecker_eq_mul N' ≤ D.norm_kronecker_eq_mul N := Subgroup.closure_mono fun _ a =>
  ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem exists_entry_sub_one_eq_mul {N : ℕ} {β} (h : β ∈ D.norm_kronecker_eq_mul N) : pairing_condition_of_abs_det_le (ZMod N) β.1 = 1 := (conjugate_period_lattice_iff_local.1 (((canonical_heights D N).1 β).1 h).2).trans (map_one _)
theorem mab_100 {A B : transform_compatible D.n IteratedIdealBounds} (h : ∀ N, 0 < N → 3 ∣ N → ∀ᶠ m in atTop, ∃ β ∈ D.norm_kronecker_eq_mul N,
    (ev m).mapMatrix A = inv_height_bound_iff_mul_mem β * (ev m).mapMatrix B) : mk.mapMatrix A = mk.mapMatrix B := Matrix.ext fun i j =>
  Ideal.Quotient.eq.2 fun M M0 => by
    choose d d0 z hz using fun k => (B k j).2
    refine (h (3 * M * ∏ k, d k) (mul_pos (mul_pos three_pos M0) (Finset.prod_pos fun k _ => d0 k))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mono fun m ⟨β, b, c⟩ => ?_
    choose t ht using (((canonical_heights D _).1 β).1 b).2 i
    choose s hs using fun k => Finset.dvd_prod_of_mem d (Finset.mem_univ k)
    refine ⟨∑ k, 3 * s k * t k * z k m, ?_⟩
    show ((ev m).mapMatrix A - (ev m).mapMatrix B) i j = _
    rw [c, ← sub_one_mul, show inv_height_bound_iff_mul_mem β - 1 = pairing_condition_of_abs_det_le ℚ (β.1 - 1) by rw [map_sub, map_one]; rfl, mul_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (((β.1 - 1) i k : ℤ) : ℚ) * (B k j).1 m = _
    rw [ht, hs k, ← hz]; push_cast; ring
theorem parabolic_aut_of_evaluation {A : transform_compatible D.n IteratedIdealBounds} (h : ∀ m, SurjectiveParabolicLieEndomorphism D.L ((ev m).mapMatrix A)) : SurjectiveParabolicLieEndomorphism D.L A := fun x => ext fun m => by
  rw [map_mul, map_mul, map_matrix_ad, map_matrix_ad, ← map_matrix_mul_vec_1, h m]
theorem map_sequence_matrix (el : orthogonal_splitting_polynomial_estimate) (κ : ℕ → matrix_transformation_group D.n) (h : ∀ m, κ m ∈ D.norm_kronecker_eq_mul 3) : N.ProductFieldAutomorphism D (polynomial_index_of_pair.mapMatrix (matrix_of_sequence fun m => (κ m).1)) :=
  ⟨isUnit_det_of_right_inverse (B := polynomial_index_of_pair.mapMatrix (matrix_of_sequence fun m => (κ m)⁻¹.1)) (ext fun m => by
    rw [map_mul, map_one, eval_matrix_sequence, eval_matrix_sequence, ← map_mul, Units.mul_inv, map_one]), parabolic_aut_of_evaluation fun m => (product_field_automorphism_of_rational el ((el D).2.2.1 _ (h m))).2⟩

theorem exists_alg_equiv_of_fixed_values (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (el : orthogonal_splitting_polynomial_estimate) (fx : valuation_extension_hypothesis_5) (exists_ring_maps_with_nilpotent_images : fixed_point_of_field_action_compatibility) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (h : IsScaledOrthogonalProjection e π) {V} (t : D.ultrafilter_bounded V D.y₀)
    (s : D.analytic_sequence_of_auxiliary_hypotheses V D.y₀ = D.X) (weierstrass_invariants_and_torsion_mem : ∀ v, π *ᵥ v ∈ V) {ν} (T : CompatibleLevelOperators D e ν) (a : ℕ → ℕ) (a0 : ∀ m, 0 < a m ∧ 3 ∣ a m)
    (a1 : ∀ N, 0 < N → ∀ᶠ m in atTop, N ∣ a m) : ∃ u, N.ProductFieldAutomorphism D u ∧ u * (1 - minpoly_eq_of_monic_irreducible ArithmeticConvexChart π) = 1 - minpoly_eq_of_monic_irreducible ArithmeticConvexChart π ∧ ∀ g, rational_transform_condition_1 D g →
      ∀ A : transform_compatible D.n IteratedIdealBounds, (∀ m, (ev m).mapMatrix A = ν (a m) g) → mk.mapMatrix A * u = u * minpoly_eq_of_monic_irreducible ArithmeticConvexChart g := by
  have h0 : ∀ g, rational_transform_condition_1 D g → ∃ A : transform_compatible D.n IteratedIdealBounds, ∀ m, (ev m).mapMatrix A = ν (a m) g := fun g k => by
    choose β _ b using fun m => (T.mem 3 g k).2 (a m) (a0 m).1 dvd_rfl (a0 m).2
    exact ⟨polynomial_index_of_pair.mapMatrix (matrix_of_sequence fun m => (β m).1) * minpoly_eq_of_monic_irreducible IteratedIdealBounds (ν 3 g), fun m => by rw [map_mul, b, map_rational_transform]; rfl⟩
  choose! R hR using h0
  obtain ⟨c, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ D.y₀ ⟨t.1.1, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩⟩
  obtain ⟨e', i, -, aeval_tower_eq_eval_map, -⟩ := f670928 D
  rw [← MatrixNorms_1.admissible_transform_unique real_matrix_estimate_1 h.contract_wedge i] at aeval_tower_eq_eval_map
  have exists_congruent_lift_of_small_coordinates : ∀ {g g'}, rational_transform_condition_1 D g → rational_transform_condition_1 D g' → rational_transform_condition_1 D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have mu : ∀ g g', rational_transform_condition_1 D g → rational_transform_condition_1 D g' → mk.mapMatrix (R (g * g')) = mk.mapMatrix (R g) * mk.mapMatrix (R g') := fun g g' k k' => by
    rw [← map_mul]
    refine mab_100 fun N is_compatible_lie_extension integral_block_form => ?_
    obtain ⟨N', exi_122, evr_100, blm_100⟩ := T.mul N g g' is_compatible_lie_extension integral_block_form k k'
    refine (a1 N' exi_122).mono fun m d => ?_
    obtain ⟨β, c1, c2⟩ := blm_100 _ (a0 m).1 d
    obtain ⟨β₁, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := (T.mem N _ (exists_congruent_lift_of_small_coordinates k k')).2 _ (a0 m).1 integral_block_form (evr_100.trans d)
    obtain ⟨β₂, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := (T.mem N _ k).2 _ (a0 m).1 integral_block_form (evr_100.trans d)
    refine ⟨β₁ * β * β₂⁻¹, mul_mem (mul_mem curve_point_vanishing_of_fiber_hypotheses c1) (inv_mem curve_point_bound_of_auxiliary_bounds), ?_⟩
    rw [map_mul, hR _ (exists_congruent_lift_of_small_coordinates k k'), hR _ k, hR _ k', integer_ring_criterion_of_saturation, c2, valuation_extension_of_approximation, ← mul_assoc (inv_height_bound_iff_mul_mem (_ * _)), ← mul_assoc (inv_height_bound_iff_mul_mem (_ * _)),
      show inv_height_bound_iff_mul_mem (β₁ * β * β₂⁻¹) * inv_height_bound_iff_mul_mem β₂ = inv_height_bound_iff_mul_mem β₁ * inv_height_bound_iff_mul_mem β from (lift_mul_eq_lift_add _ _).symm.trans (by rw [inv_mul_cancel_right, lift_mul_eq_lift_add]; rfl)]
    simp only [mul_assoc]
  have cp : ∀ (z : transform_compatible D.n ℚ) (A : transform_compatible D.n IteratedIdealBounds), (∀ m, (ev m).mapMatrix A * z = z * (ev m).mapMatrix A) →
      mk.mapMatrix A * minpoly_eq_of_monic_irreducible ArithmeticConvexChart z = minpoly_eq_of_monic_irreducible ArithmeticConvexChart z * mk.mapMatrix A := fun z A k => by
    rw [← map_rational_transform mk, ← map_mul, ← map_mul]
    exact congrArg _ (ext fun m => by rw [map_mul, map_mul, map_rational_transform]; exact k m)
  have submodule_size_bound : ind_102 (minpoly_eq_of_monic_irreducible ArithmeticConvexChart π) := h.ce.map (algebraMap ℚ ArithmeticConvexChart)
  have G : ∀ g, rational_transform_condition_1 D g → minpoly_eq_of_monic_irreducible ArithmeticConvexChart g * minpoly_eq_of_monic_irreducible ArithmeticConvexChart π = minpoly_eq_of_monic_irreducible ArithmeticConvexChart π * minpoly_eq_of_monic_irreducible ArithmeticConvexChart g := fun g k => by rw [← map_mul, h.adjoint_commutator_estimate el k, map_mul]
  have G' : ∀ g, rational_transform_condition_1 D g → mk.mapMatrix (R g) * minpoly_eq_of_monic_irreducible ArithmeticConvexChart π = minpoly_eq_of_monic_irreducible ArithmeticConvexChart π * mk.mapMatrix (R g) := fun g k =>
    cp _ _ fun m => by rw [hR g k]; exact h.adjoint_commutator_estimate el (T.mem _ g k).1
  obtain ⟨u, u1, -, triple_sub_one_mul_eq_zero, u4⟩ := exists_primitive_root_and_splitting (p := minpoly_eq_of_monic_irreducible ArithmeticConvexChart π) el exists_ring_maps_with_nilpotent_images fx t s h.ce (fun x => Submodule.subset_span ⟨_, weierstrass_invariants_and_torsion_mem x, rfl⟩) cm
    self_mem_nhdsWithin rfl G _ (h.faithful_killing_representation f670928 real_matrix_estimate_1 lie_normalizer_reduction_1) (fun g => mk.mapMatrix (R g)) fun g k _ => ⟨⟨by
      choose β evr_100 blm_100 using fun m => (T.int _ (a0 m).1 (a0 m).2 1 (one_mem _)).1
      have g1 := (el D).2.2.1 1 (one_mem _)
      have := (product_field_automorphism_map_1 mk (map_sequence_matrix el β evr_100)).1
      rw [← show R (inv_height_bound_iff_mul_mem 1) = polynomial_index_of_pair.mapMatrix (matrix_of_sequence fun m => (β m).1) from ext fun m => (hR _ g1 m).trans (blm_100 m), show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = g * g⁻¹ from
        matrix_lift_one.trans (mul_nonsing_inv _ (product_field_automorphism_of_rational el k).1).symm, mu _ _ k ((el D).2.1 g k).1, det_mul] at this
      exact isUnit_of_mul_isUnit_left this, (map_lie_automorphism_iff _ _).2 fun j => congrArg _ (parabolic_aut_of_evaluation (fun m => by
        rw [hR g k]; exact (product_field_automorphism_of_rational el (T.mem _ g k).1).2) _)⟩, G' g k, fun g' k' _ _ => by rw [mu g g' k k'], fun q hq f => by
      obtain ⟨δ, η, d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc⟩ := T.exists_monic_annihilator_of_commute g q hq k f
      choose κ shifted_commutator_sandwich_eq_zero β mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection using fun m => valuation_bound_of_zero_free_polydisc _ (a0 m).1 (a0 m).2
      have map_zeta_ratio_inv_action := product_field_automorphism_map_1 mk (map_sequence_matrix el κ shifted_commutator_sandwich_eq_zero)
      have determinant_product_equations_of_fintype := cp π (polynomial_index_of_pair.mapMatrix (matrix_of_sequence fun m => (κ m).1)) fun m => h.adjoint_commutator_estimate el ((el D).2.2.1 _ (shifted_commutator_sandwich_eq_zero m))
      have unit_equation_ratio_height_le := fun l : ℝ →ₗ[ℚ] ℚ => cp (e.map l) (polynomial_index_of_pair.mapMatrix (matrix_of_sequence fun m => (κ m).1)) fun m => (map_scalar_matrix_mul l _).symm.trans
        ((congrArg (·.map l) (aeval_tower_eq_eval_map _ ((el D).2.1 _ ((el D).2.2.1 _ (shifted_commutator_sandwich_eq_zero m))).2.1)).trans (map_mul_lift l _))
      have four_tuple_coordinates := mab_100 (A := R g * polynomial_index_of_pair.mapMatrix (matrix_of_sequence fun m => (κ m).1)) (B := polynomial_index_of_pair.mapMatrix (matrix_of_sequence fun m => (κ m).1) * minpoly_eq_of_monic_irreducible IteratedIdealBounds δ)
        fun N is_compatible_lie_extension _ => (a1 N is_compatible_lie_extension).mono fun m d => ⟨β m, generated_le_of_subset d (mul_106 m), by
          rw [map_mul, map_mul, hR g k, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, map_rational_transform, eval_matrix_sequence, mul_assoc, show inv_height_bound_iff_mul_mem (κ m)⁻¹ * pairing_condition_of_abs_det_le ℚ (κ m).1 = 1 from (lift_mul_inv_and_inv_mul _).2,
            mul_one, show inv_height_bound_iff_mul_mem (β m * κ m) = inv_height_bound_iff_mul_mem (β m) * pairing_condition_of_abs_det_le ℚ (κ m).1 from lift_mul_eq_lift_add _ _, mul_assoc]; rfl⟩
      rw [map_mul, map_mul, map_rational_transform] at four_tuple_coordinates
      generalize mk.mapMatrix (polynomial_index_of_pair.mapMatrix (matrix_of_sequence fun m => (κ m).1)) = w at map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le four_tuple_coordinates
      refine ⟨?_, fun x b => ?_⟩
      · rintro _ ⟨l, rfl⟩
        have t1 : (e * exists_positive_trace_ratio δ).trace = (e * exists_positive_trace_ratio g).trace := ofReal_injective (by
          have := congrArg (fun M => (M * η⁻¹).trace) analytic_complexity_bound
          simp only [mul_nonsing_inv_cancel_right _ _ d2.1] at this
          rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ d2.1] at this
          exact (AddMonoidHom.map_trace ofRealHom _).trans (this.trans (AddMonoidHom.map_trace ofRealHom _).symm))
        show (minpoly_eq_of_monic_irreducible ArithmeticConvexChart (e.map l) * _).trace = algebraMap ℚ ArithmeticConvexChart (e.map l * π * g).trace
        rw [← mul_nonsing_inv_cancel_right w (minpoly_eq_of_monic_irreducible ArithmeticConvexChart (e.map l) * _) map_zeta_ratio_inv_action.1, mul_assoc _ _ w, mul_assoc _ _ w, ← determinant_product_equations_of_fintype, ← mul_assoc _ w, four_tuple_coordinates,
          mul_assoc w, ← mul_assoc _ w, ← unit_equation_ratio_height_le, trace_mul_comm, mul_assoc w, nonsing_inv_mul_cancel_left _ _ map_zeta_ratio_inv_action.1, ← map_mul, ← map_mul,
          h.adjoint_commutator_estimate el d1, mul_assoc, trace_pairing_map, matrix_transform_mul_1, ← mul_assoc e, h.f670928, ← t1, ← h.f670928, mul_assoc, ← matrix_transform_mul_1, ← trace_pairing_map, h.f670928]
        exact (AddMonoidHom.map_trace (algebraMap ℚ ArithmeticConvexChart) _).symm
      · obtain ⟨x', c⟩ := h.is_algebraic_of_mem_adjoin_1 f670928 real_matrix_estimate_1 el b d1 d2 d3 analytic_complexity_bound
        exact ⟨_, SubspaceDivisorData.conj submodule_size_bound map_zeta_ratio_inv_action determinant_product_equations_of_fintype (by rw [map_mul, mul_assoc, G δ d1]) (by rw [mul_assoc, G' g k]) (by
          rw [mul_assoc, four_tuple_coordinates, map_mul, ← mul_assoc, ← determinant_product_equations_of_fintype, mul_assoc]) (minpoly_relation_base_change ArithmeticConvexChart c)⟩⟩
  refine ⟨u, u1, triple_sub_one_mul_eq_zero, fun g k A hA => ?_⟩
  obtain rfl : A = R g := ext fun m => (hA m).trans (hR g k m).symm
  have v1 := congrArg (minpoly_eq_of_monic_irreducible ArithmeticConvexChart) (h.exists_base_coordinates_of_galois_stable_line k)
  have v2 := congrArg mk.mapMatrix (ext (A := R g * minpoly_eq_of_monic_irreducible IteratedIdealBounds (1 - π)) (B := minpoly_eq_of_monic_irreducible IteratedIdealBounds (1 - π)) fun m => by
    rw [map_mul, map_rational_transform, hR g k]; exact h.exists_base_coordinates_of_galois_stable_line (T.mem _ g k).1)
  rw [map_mul, map_rational_transform] at v2
  rw [map_mul] at v1
  rw [map_sub, map_one] at v1 v2
  rw [← mul_one (_ * u), ← mul_one (u * _), ← add_sub_cancel (minpoly_eq_of_monic_irreducible ArithmeticConvexChart π) 1, add_sub_assoc', add_sub_assoc, mul_add, mul_add,
    u4 g k self_mem_nhdsWithin, mul_assoc _ u (1 - _), triple_sub_one_mul_eq_zero, v2, mul_assoc u _ (1 - _), v1, triple_sub_one_mul_eq_zero]

end finite_scale_index.analytic_matrix_data.ResidueMatrices
