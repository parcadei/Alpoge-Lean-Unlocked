import P.ExistsRightInverseMinorBound_M72383
import P.PairedRepresentationBounds_M36061
import P.ExistsIntegralAdjointSeparator_M58252
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
open PolynomialMatrix_4 (E ContainsSpecialLinear_1 Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n m' n' : Type} {X Y : ℕ}
def submatrix_linear_map_1 (e : m' → m) (f : n' → n) : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ :=
  ⟨⟨fun A => A.submatrix e f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem rational_matrix_size_bound.fraction_field_evaluation [Fintype n] {A : Matrix n n ℚ} (h : rational_matrix_size_bound X A) : ∃ z : ℤ, |z| ≤ (Fintype.card n * X : ℕ) ∧ (z : ℚ) = A.trace := by
  obtain ⟨B, b, rfl⟩ := h
  exact ⟨B.trace, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X : ℤ) fun i _ => b i i).trans
    (le_of_eq (by rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]))), by simp [trace]⟩
theorem block_normal_form_orthogonal [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)} (h : finite_index_span_condition U X)
    (β : LinearMap.BilinForm ℚ (Matrix m n ℚ)) (hβ : ∀ x, rational_matrix_size_bound X x → SmoothHypersurfaces_1 Y (β x)) : BlockNormalFormConditions (β.orthogonal U) Y :=
  ⟨β '' {x ∈ U | rational_matrix_size_bound X x}, by rintro _ ⟨x, hx, rfl⟩; exact hβ x hx.2, fun y => ⟨by
    rintro hy _ ⟨x, hx, rfl⟩; exact hy x hx.1, fun hy x hx => by
    have := push (s := {0}) h (LinearMap.flip β y) (fun B b m => hy _ ⟨_, ⟨m, B, b, rfl⟩, rfl⟩) x hx
    rwa [Submodule.span_zero_singleton, Submodule.mem_bot] at this⟩⟩
end
theorem matrix_cardinality_expansion {Y : ℕ} {t : upper_half_plane_relation g ℚ} (h : rational_matrix_size_bound Y t) {𝔷 : Lie g} (z : ∀ A, A ∈ 𝔷 ↔ A * t = t * A) :
    BlockNormalFormConditions 𝔷.toSubmodule (Fintype.card (power_series_order_ideal g) * (1 * Y) + Fintype.card (power_series_order_ideal g) * (Y * 1)) :=
  ⟨Set.range fun p : power_series_order_ideal g × power_series_order_ideal g => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ (LinearMap.mulRight ℚ t - LinearMap.mulLeft ℚ t), by
    rintro _ ⟨p, rfl⟩
    exact bounded_matrix_iff.2 fun a b => bounded_matrix_iff.1 (((rational_size_single_one a b).mul h).fg_adjoin_and_is_transcendence_basis (h.mul (rational_size_single_one a b))) p.1 p.2,
  fun x => (z x).trans (sub_eq_zero.symm.trans ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
    fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩)⟩
theorem finite_index_span_estimate (m1 : block_coordinate_linearity_and_recovery) {𝔮 : Lie (g + r)} (hp : ∀ A ∈ 𝔮, rational_block_condition A) (hw : quotient_curve_label g r ∈ 𝔮) {X : ℕ}
    (h : finite_index_span_condition 𝔮.toSubmodule X) : finite_index_span_condition (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮).toSubmodule X ∧ finite_index_span_condition (analytic_composition_bound 𝔮) X ∧ finite_index_span_condition (ana_101 𝔮) X := by
  have e0 : ∀ c a v S, submatrix_linear_map_1 (fun i => spe_100 g r (.inl i)) (fun i => spe_100 g r (.inl i)) (bounded_aeval_of_common_denominator c a v S) = a :=
    fun c a v S => by ext i j; change bounded_aeval_of_common_denominator c a v S (spe_100 g r _) (spe_100 g r _) = _; rw [bounded_aeval_of_common_denominator, specialize_block_matrix]; rfl
  have e1 : ∀ c a v S, submatrix_linear_map_1 (fun i => spe_100 g r (.inl i)) (fun i => spe_100 g r (.inr (.inr i))) (bounded_aeval_of_common_denominator c a v S) = v :=
    fun c a v S => by ext i j; change bounded_aeval_of_common_denominator c a v S (spe_100 g r _) (spe_100 g r _) = _; rw [bounded_aeval_of_common_denominator, specialize_block_matrix]; rfl
  have e2 : ∀ c a v S, submatrix_linear_map_1 (fun i => spe_100 g r (.inr (.inl i))) (fun i => spe_100 g r (.inr (.inr i))) (bounded_aeval_of_common_denominator c a v S) = S :=
    fun c a v S => by ext i j; change bounded_aeval_of_common_denominator c a v S (spe_100 g r _) (spe_100 g r _) = _; rw [bounded_aeval_of_common_denominator, specialize_block_matrix]; rfl
  have k : ∀ A ∈ 𝔮, ∃ c, ∃ a ∈ ad_sq_sub_two_i_smul_ad_eq_zero 𝔮, ∃ v ∈ analytic_composition_bound 𝔮, ∃ S ∈ ana_101 𝔮, A = bounded_aeval_of_common_denominator c a v S := fun A hA => by
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (theta_elimination_iff m1).1 (hp A hA)
    obtain ⟨h0, h1, h2⟩ := eventually_filtration_succ_eq m1 hp (𝔮.le_normalizer hw) hA
    refine ⟨c, a, (lie_membership_iff m1 hp).2 (Set.mem_of_eq_of_mem ?_ (𝔮.sub_mem h0 (𝔮.smul_mem c hw))), v, h1, S, h2, rfl⟩
    change assemble_block_linear_map ℚ m1 (0, a, 0, 0) = assemble_block_linear_map ℚ m1 (c, a, 0, 0) - c • assemble_block_linear_map ℚ m1 (1, 0, 0, 0)
    rw [← map_smul, ← map_sub]; congr 1; simp
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [← e0 0 a 0 0]
    refine push h _ (fun B b m => ?_) _ ((lie_membership_iff m1 hp).1 ha)
    refine ⟨?_, rational_matrix_size_bound.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, ha, v, -, S, -, e⟩ := k _ m
    rwa [e, e0]
  · rw [← e1 0 0 a 0]
    refine push h _ (fun B b m => ?_) _ ((mem_coordinate_subspace_iff m1).1 ha)
    refine ⟨?_, rational_matrix_size_bound.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, ha, S, -, e⟩ := k _ m
    rwa [e, e1]
  · rw [← e2 0 0 0 a]
    refine push h _ (fun B b m => ?_) _ ((mem_iff_zero_block_mem m1).1 ha)
    refine ⟨?_, rational_matrix_size_bound.sub' _ _ ⟨B, b, rfl⟩⟩
    obtain ⟨c, a, -, v, -, S, ha, e⟩ := k _ m
    rwa [e, e2]
def lie_matrix_compatibility (𝔫 : Lie g) (t : upper_half_plane_relation g ℚ) : Prop := ∀ τ, SiegelGeometry.lie_subspace_compatible 𝔫 τ → ∃ τ' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, complex_of_rooted_direction_system τ' * toR t = toR t * complex_of_rooted_direction_system τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → complex_of_rooted_direction_system τ' * toR A = toR A * complex_of_rooted_direction_system τ'
theorem exists_lie_element_of_finite_index (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (t1 : finite_place_chordal_distance_properties.adjoint_mem_and_neg_eigenvalue) (g R : ℕ) (d1 : Fintype.card (power_series_order_ideal g) ≤ R) (d2 : Fintype.card (power_series_order_ideal g × power_series_order_ideal g) ≤ R) :
    ∃ f, PadicComplexValuation 18 R f ∧ ∀ (𝔫 : Lie g) X, finite_index_span_condition 𝔫.toSubmodule X → ∃ t ∈ 𝔫, rational_matrix_size_bound (f X) t ∧ lie_matrix_compatibility 𝔫 t := by
  have k := finite_matrix_bound_of_card_le R (power_series_order_ideal g × power_series_order_ideal g)
  have n := PadicComplexValuation.const R (Fintype.card (power_series_order_ideal g))
  refine ⟨_, (k.comp (k.add (k.comp ((k.comp (n.mul (n.mul ((PadicComplexValuation.const R 1).mul (PadicComplexValuation.analytic_at_matrix_of R))))).add
    (PadicComplexValuation.const R 1))))).mono, fun 𝔫 X h => ?_⟩
  let β : LinearMap.BilinForm ℚ (upper_half_plane_relation g ℚ) := (LinearMap.mul ℚ (upper_half_plane_relation g ℚ)).flip.compr₂ (traceLinearMap _ ℚ ℚ)
  have s1 := finite_index_span_of_local_estimate (block_normal_form_orthogonal h β fun x hx => bounded_matrix_iff.2 fun i j => ((rational_size_single_one i j).mul hx).fraction_field_evaluation)
  have hW : ∀ y, y ∈ β.orthogonal 𝔫.toSubmodule ↔ ∀ x ∈ 𝔫, (y * x).trace = 0 := fun _ => Iff.rfl
  generalize β.orthogonal 𝔫.toSubmodule = W at s1 hW
  beta_reduce
  generalize analytic_growth_bound_of_local_estimates (power_series_order_ideal g × power_series_order_ideal g) (Fintype.card (power_series_order_ideal g) * _) = Y at s1 ⊢
  have s2 : finite_index_span_condition (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}) (Y + 1) := sup_le
    (s1.trans (Submodule.span_mono fun A h => ⟨Submodule.mem_sup_left h.1, rational_matrix_size_bound.mono h.2 (Nat.le_succ Y)⟩))
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
      matrix_condition_pow_zero.mono (Nat.le_add_left 1 Y)⟩))
  have mul_vec_eq_zero_of_det_ne_zero := finite_index_span_of_local_estimate ((block_normal_form_of_finite_span h).log_quadratic_bound (block_normal_form_of_finite_span s2))
  generalize analytic_growth_bound_of_local_estimates (power_series_order_ideal g × power_series_order_ideal g) (analytic_growth_bound_of_local_estimates (power_series_order_ideal g × power_series_order_ideal g) X + _) = Z at mul_vec_eq_zero_of_det_ne_zero ⊢
  have sec_103 : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := map_symplectic_matrix_2 ℚ
  by_cases c : ∃ x ∈ 𝔫.toSubmodule ⊓ (W ⊔ Submodule.span ℚ {J (Fin g) ℚ}), rational_matrix_size_bound Z x ∧ x ∉ W
  · obtain ⟨_, ⟨x1, deformed_anticommutator⟩, ⟨B, b, rfl⟩, cubic_parameter_bound⟩ := c
    obtain ⟨w, hw, _, hy, e⟩ := Submodule.mem_sup.1 deformed_anticommutator
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have a0 : a.num ≠ 0 := Rat.num_ne_zero.2 (by rintro rfl; exact cubic_parameter_bound (by rwa [← e, zero_smul, add_zero]))
    have e1 : exists_derivation_over_algebraic_extension ((a.num * a.den) • B) = ((a.num : ℚ) * a.den) • B.map (Int.cast : ℤ → ℚ) := by
      ext i j; simp only [exists_derivation_over_algebraic_extension, map_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; rfl
    refine ⟨_, x1, ⟨B, b, rfl⟩, fun τ hτ => ?_⟩
    obtain ⟨τ', h4, h5⟩ := t1 g 𝔫 τ (a.num.natAbs * a.num.natAbs) ((a.num * a.den) • B) hτ
      (Nat.mul_pos (Int.natAbs_pos.2 a0) (Int.natAbs_pos.2 a0))
      (e1 ▸ 𝔫.smul_mem _ x1) ((hW _).1 (by
        rw [e1, ← e, sec_103, ← Int.cast_natCast, Int.natAbs_mul_self, smul_add, smul_smul, mul_assoc, mul_comm _ a,
          Rat.mul_den_eq_num, Int.cast_mul, sub_add_cancel_right]
        exact W.neg_mem (W.smul_mem _ hw)))
    have abv_100 : ∀ A ∈ 𝔫, A * B.map (Int.cast : ℤ → ℚ) = B.map (Int.cast : ℤ → ℚ) * A → complex_of_rooted_direction_system τ' * toR A = toR A * complex_of_rooted_direction_system τ' :=
      fun A hA h => h5.2 A hA (by rw [e1, mul_smul_comm, smul_mul_assoc, h])
    exact ⟨τ', h4, abv_100 _ x1 rfl, abv_100⟩
  · refine ⟨0, zero_mem _, matrix_condition_zero, fun τ hτ => ?_⟩
    obtain ⟨N, hN, h1⟩ := (count_le_succ_height_mul_pi g 𝔫 τ hτ).2.2.1
    obtain ⟨t, h2, h3⟩ := h1 (J (Fin g) ℤ)
    have h4 := (hW _).2 h3
    have h5 : exists_derivation_over_algebraic_extension t ∈ W := (mul_vec_eq_zero_of_det_ne_zero.trans (Submodule.span_le.2 fun x hx => not_not.1 fun n => c ⟨x, hx.1, hx.2, n⟩))
      ⟨h2, Submodule.mem_sup.2 ⟨_, W.neg_mem h4, _, Submodule.mem_span_singleton.2 ⟨(N : ℚ), rfl⟩, by
        rw [sec_103, neg_sub, sub_add_cancel]⟩⟩
    have z : exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
    obtain ⟨τ', abv_100, h7⟩ := t1 g 𝔫 τ N 0 hτ hN (z ▸ zero_mem _) ((hW _).1 (by
      rw [z, sub_zero]; exact sub_add_cancel ((N : ℚ) • exists_derivation_over_algebraic_extension (J (Fin g) ℤ)) (exists_derivation_over_algebraic_extension t) ▸ W.add_mem h4 h5))
    have h_loc_9582 : ∀ A ∈ 𝔫, A * 0 = 0 * A → complex_of_rooted_direction_system τ' * toR A = toR A * complex_of_rooted_direction_system τ' := fun A hA h => h7.2 A hA (by rwa [z])
    exact ⟨τ', abv_100, h_loc_9582 _ (zero_mem _) rfl, h_loc_9582⟩
theorem small_range_of_quotient_coordinate (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (m1 : block_coordinate_linearity_and_recovery) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (core_condition_22 : analytic_continuity_condition_1) (analytic_compatibility : analytic_continuation_condition_5) (algebra_identity_eq_1 : annihilator_analytic_extension_condition) {𝔮 𝔟 : Lie (g + r)}
    {T : WittCoordinateLift (g + r)} (hA : SmallRangeSequence 𝔮 T) (hw : quotient_curve_label g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer)
    {t : upper_half_plane_relation g ℚ} (ht : lie_matrix_compatibility (ad_sq_sub_two_i_smul_ad_eq_zero 𝔟) t) (L : Sub r) (hL : L = ana_101 𝔮) : ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ A * t = t * A) ∧
      IndicatorDecomposition (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 ⊓ 𝔷) (analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟)) L ∧
      LieSubalgebraReduction 𝔮 𝔟 (mk true (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 ⊓ 𝔷) (analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟)) L) (L ⊓ ana_101 𝔟) := by
  have exists_coordinate_slice_degree_lt_three := hA.2.1
  have pb : ∀ A ∈ 𝔟, rational_block_condition A := fun A h => exists_coordinate_slice_degree_lt_three A (h1 h)
  obtain ⟨exists_uniform_fixed_space_bounds, -, eq, -⟩ := (analytic_compatibility g r T hA.1).2.2.1 𝔮 exists_coordinate_slice_degree_lt_three (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, SmallRangeSequence 𝔮 T → lie_subspace_compatible 𝔟 T := fun T h =>
    (((core_condition_22 g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((core_condition_22 g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, SmallRangeSequence 𝔮 T → (SiegelGeometry.lie_subspace_compatible (ad_sq_sub_two_i_smul_ad_eq_zero 𝔟) (local_component_lifting T) ∧ ∀ b ∈ analytic_composition_bound 𝔟, complex_of_rooted_direction_system (local_component_lifting T) * exists_positive_trace_ratio b ∈ extend_matrix_subspace ℝ (analytic_composition_bound 𝔟)) ∧ _ := fun T h =>
    have a := (analytic_compatibility g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((analytic_compatibility g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := is_compl_orthogonal l1 hA.1.2 (gb T hA).1.2
  have mem_102 : ad_sq_sub_two_i_smul_ad_eq_zero 𝔟 ≤ ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 := fun _ h => (lie_membership_iff m1 exists_coordinate_slice_degree_lt_three).2 (h1 ((lie_membership_iff m1 pb).1 h))
  have diagonal_exponent_le_add_one : analytic_composition_bound 𝔟 ≤ analytic_composition_bound 𝔮 := fun _ h => (mem_coordinate_subspace_iff m1).2 (h1 ((mem_coordinate_subspace_iff m1).1 h))
  have term_le_of_neg_translate : ana_101 𝔟 ≤ ana_101 𝔮 := fun _ h => (mem_iff_zero_block_mem m1).2 (h1 ((mem_iff_zero_block_mem m1).1 h))
  have L2 := hL.le
  have period_coordinate_list : ana_101 𝔮 ≤ L ⊔ ana_101 𝔟 := hL.ge.trans le_sup_left
  have exponential_coordinate_list := fun x hx y hy => hL.ge (exists_uniform_fixed_space_bounds.2.2.2 x hx y hy)
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (exists_affine_fourth_power_repr g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  have tr : IndicatorDecomposition (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 ⊓ 𝔷) (analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟)) L := ⟨fun a h => exists_uniform_fixed_space_bounds.1 a h.1, fun S h => exists_uniform_fixed_space_bounds.2.1 S (L2 h),
    fun a ha v wed_100 => ⟨exists_uniform_fixed_space_bounds.2.2.1 a ha.1 v wed_100.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((lie_membership_iff m1 exists_coordinate_slice_degree_lt_three).1 ha.1)) _ ((mem_coordinate_subspace_iff m1).1 hx)
      rw [block_matrix_commutator _ _ _ _ _ _ m1 (exists_uniform_fixed_space_bounds.1 a ha.1) zero_family_of_tendsto_at_top] at h4
      have h5 := (eventually_filtration_succ_eq m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (pairing_mul_skew_1 (exists_uniform_fixed_space_bounds.1 a ha.1) x v).trans (neg_eq_zero.2 (wed_100.2 _ h5))⟩, fun x hx y hy => exponential_coordinate_list x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 ⊓ 𝔷) (analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, wed_100, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ exists_uniform_fixed_space_bounds).1 A).2 ⟨c, hc, a, ha.1, v, wed_100.1, S, L2 hS, e⟩)
  have hw' := curve_label_mem_normalizer m1 tr true
  have eventually_det_norm_controls_sum := fun T h => ((analytic_compatibility g r T h).2.1 _ _ _ tr).1.2
  clear hm
  refine ⟨𝔷, map_zeta_ratio_inv_action, tr, ?_⟩
  generalize mk true (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮 ⊓ 𝔷) (analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟)) L = h_arg_4013 at *
  refine ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(mem_iff_zero_block_mem m1).1 (e2.ge hS.1), (mem_iff_zero_block_mem m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((analytic_compatibility g r T h.1).2.1 _ _ _ exists_uniform_fixed_space_bounds).1.1 (eq ▸ h :)
  obtain ⟨τ', evr_100, blm_100, def_100⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (extend_subspace_le_sup ℝ (A := analytic_composition_bound 𝔟) (B := analytic_composition_bound 𝔮 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ diagonal_exponent_le_add_one, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, eval_sum_smul_basis⟩ := Submodule.mem_sup.1 (extend_subspace_le_sup ℂ period_coordinate_list a2)
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 τ' evr_100.1 v' s' (symmetric_of_mem_extended_subspace ℂ tr.2.1 _ hs')
  have d1 : SmallRangeSequence h_arg_4013 (field_range_le_of_ratios_generate τ' v' s') := eventually_det_norm_controls_sum _ c1 (by
    rw [c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation]
    refine ⟨⟨evr_100.1, tr.1, ?_⟩, hv', hs'⟩
    have := (exists_affine_fourth_power_repr g).1 {ad_sq_sub_two_i_smul_ad_eq_zero 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (complex_of_rooted_direction_system τ') (complex_of_rooted_direction_system (local_component_lifting T)) ▸ (derivation_residue_set (ad_sq_sub_two_i_smul_ad_eq_zero 𝔮)).add_mem (extend_matrix_subspace_mono ℝ (A := (ad_sq_sub_two_i_smul_ad_eq_zero 𝔟).toSubmodule) mem_102 evr_100.2)
      a0.2.2, (determinant_product_equations_of_fintype _).2 blm_100⟩)
  have d2 : field_range_le_of_ratios_generate τ' v' s' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ evr_100, ?_, ?_⟩
    · rw [curve_point_vanishing_of_fiber_hypotheses, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [integer_ring_criterion_of_saturation, ← eval_sum_smul_basis, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((algebra_identity_eq_1 g r _ _ (((core_condition_22 g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((algebra_identity_eq_1 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have analytic_complexity_bound := (((analytic_compatibility g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(h_arg_4013.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : analytic_composition_bound (h_arg_4013 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v wed_100 => cp.disjoint.le_bot
    ⟨(mem_coordinate_subspace_iff m1).2 ((mem_coordinate_subspace_iff m1).1 wed_100).2, (e1.le ((mem_coordinate_subspace_iff m1).2 ((mem_coordinate_subspace_iff m1).1 wed_100).1)).2⟩
  have f2 : ana_101 (h_arg_4013 ⊓ 𝔟) = L ⊓ ana_101 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, mem_iff_zero_block_mem m1, mem_iff_zero_block_mem m1, mem_iff_zero_block_mem m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, dyadic_valuation_bound_eq_zero l1 evr_100.1 fun A hA => by
    have := (lie_membership_iff m1 d3.2.1).1 hA
    exact def_100 A ((lie_membership_iff m1 pb).2 this.2) ((map_zeta_ratio_inv_action A).1 (e0.le ((lie_membership_iff m1 d1.2.1).2 this.1)).2)] at analytic_complexity_bound
  exact ⟨_, d2, d1, by omega⟩
theorem rational_local_matrix_comparison (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (linear_independence_eq : analytic_continuity_condition_11) {α : upper_half_plane_relation (g + r) ℚ} (exists_coordinate_slice_degree_lt_three : map_matrix_projector_formulas α) {𝔮 𝔟 𝔨 h_arg_10996 h_arg_2636 h_arg_1948 : Lie (g + r)}
    {𝔲 : Sub r} (cartier_operator_of_perfect_field : RationalAndLocalMatrixData α 𝔮 h_arg_10996) (valuation_det_le_of_span : RationalAndLocalMatrixData α 𝔟 h_arg_2636) (arithmetic_analytic_parametrization_base_change : RationalAndLocalMatrixData α 𝔨 h_arg_1948) (s : LieSubalgebraReduction h_arg_10996 h_arg_2636 h_arg_1948 𝔲) : LieSubalgebraReduction 𝔮 𝔟 𝔨 𝔲 := by
  have hu := is_unit_det_of_group_condition exists_coordinate_slice_degree_lt_three
  obtain ⟨pq', eventually_one_le_weighted_norm_sq, -, abv_100⟩ := linear_independence_eq g r _ exists_coordinate_slice_degree_lt_three
  obtain ⟨⟨com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, scaled_product_le_scaled_sq⟩ := s
  have ci : RationalAndLocalMatrixData α (𝔨 ⊓ 𝔟) (h_arg_1948 ⊓ h_arg_2636) := fun A => and_congr (arithmetic_analytic_parametrization_base_change A) (valuation_det_le_of_span A)
  refine ⟨⟨(lie_inclusion_iff hu valuation_det_le_of_span cartier_operator_of_perfect_field).2 com_109, (lie_inclusion_iff hu cartier_operator_of_perfect_field (normalizer_inter_integral_realization hu valuation_det_le_of_span)).2 shifted_commutator_sandwich_eq_zero, (lie_inclusion_iff hu arithmetic_analytic_parametrization_base_change cartier_operator_of_perfect_field).2 mul_106, (lie_inclusion_iff hu (eventually_one_le_weighted_norm_sq 𝔲) ci).2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩,
    fun T h => ?_⟩
  obtain ⟨X, a1, a2, a3⟩ := scaled_product_le_scaled_sq _ (((abv_100 _ _ cartier_operator_of_perfect_field).2.2 T h.1).2.1 h)
  rw [← ((abv_100 _ _ valuation_det_le_of_span).2.2 T h.1).2.2.1] at a1
  obtain ⟨T', a1, rfl⟩ := a1
  have le_one_sub_inv_mul := (((linear_independence_eq g r _ pq').2.2.2 _ _ (rational_and_local_matrix_data_symm hu arithmetic_analytic_parametrization_base_change)).2.2 _ a2.1).2.1 a2
  have iterate_two_pow_le_ack := upper_half_plane_action_inv_cancel exists_square_decomposition_of_quartic number_field_polynomial_data_2 linear_independence_eq pq' a1.1
  rw [nonsing_inv_nonsing_inv _ hu] at iterate_two_pow_le_ack
  exact ⟨T', a1, iterate_two_pow_le_ack ▸ le_one_sub_inv_mul, ((abv_100 _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩

theorem submodule_of_analytic_continuation_1 (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (t1 : finite_place_chordal_distance_properties.adjoint_mem_and_neg_eigenvalue) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound)
    (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (algebra_identity_eq_1 : annihilator_analytic_extension_condition) (pow_100 : PointedDifferentialAlgebra.paired_rep_number_field_matrix_condition) (exists_congruent_lift_of_small_coordinates : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (mu : differentiable_function_integral_estimate.symmetric_family_size_and_degree_bounds) :
    differentiable_function_integral_estimate.rational_local_matrix_span_bound := by
  intro g M lv r R₀ exists_common_period_mod_ideal 𝔲 𝔫 T hN hu' hS
  obtain ⟨hB, hg, hr, hM⟩ := exists_common_period_mod_ideal.exi_138 lv
  obtain ⟨c, c1, c0, c2⟩ := pow_100 g R₀ hB hg
  obtain ⟨e, lie_bracket_eq_zero_of_ne, he⟩ := matrix_bound_of_analytic_compatibility l1 exists_square_decomposition_of_quartic count_le_succ_height_mul_pi s1 mul_vec_eq_zero_of_det_ne_zero m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 linear_independence_eq analytic_compatibility g r c0 _ (hB.E 1) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hg) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 hr) c1
    (E 10 R₀) (PolynomialMatrix_4.exp_iterate_add 9 1 R₀).le
  have hd : ConvexCoordinateChart g r (E 10 R₀) := convex_chart_of_exponential_bound hB hg hr (PolynomialMatrix_4.exp_bound_mono (by decide) _)
  have d0 : Fintype.card (Fin r) ≤ E 10 R₀ := (Fintype.card_fin r).trans_le (PolynomialMatrix_4.exists_alg_hom_of_relations 10 hr)
  have variable_degree_and_coeff_sum_le : Le 57 (E 10 R₀) ((R₀ + 2) ^ e) := ((Le.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 10 R₀)).add Le.exists_exponential_counting_parameters).pow lie_bracket_eq_zero_of_ne
  have fin : ∀ {a}, Le 99 (E 10 R₀) a → a ≤ E 11 R₀ := PolynomialMatrix_4.con_101 hB
  generalize E 10 R₀ = R at hd d0 variable_degree_and_coeff_sum_le fin
  obtain ⟨d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩ := id hd
  obtain ⟨𝔭, hp1, -⟩ := (core_condition_22 g r).2.1
  obtain ⟨f, pf, hf⟩ := uniform_indicator_bound m1 dot_product_singleton_words g r R d1
  obtain ⟨fn, exists_factorial_unit_bound, hn⟩ := normalizer_block_normal_form (power_series_order_ideal (g + r)) R valuation_bound_of_zero_free_polydisc derivation_six_eq_zero
  obtain ⟨group_action_of_lie_data, pi, hi⟩ := exists_uniform_finite_index_bound m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  obtain ⟨finite_of_separating_valuations, dependent_pair_germ_bound, hz⟩ := exists_lie_element_of_finite_index count_le_succ_height_mul_pi t1 g R d1 d2
  have n := PadicComplexValuation.const R (Fintype.card (power_series_order_ideal g))
  have o := PadicComplexValuation.const R 1
  have BinaryPolynomial_1 := pi.comp (exists_factorial_unit_bound.comp pf)
  have finite_place_chordal_distance_properties := (finite_matrix_bound_of_card_le R (power_series_order_ideal g × power_series_order_ideal g)).comp (((finite_matrix_bound_of_card_le R (power_series_order_ideal g × power_series_order_ideal g)).comp BinaryPolynomial_1).add
    ((n.mul (o.mul dependent_pair_germ_bound)).add (n.mul (dependent_pair_germ_bound.mul o))))
  have height_condition_finitely_generated_subfield := (finite_matrix_bound_of_card_le R (power_series_order_ideal g × Fin r)).comp (((finite_matrix_bound_of_card_le R (power_series_order_ideal g × Fin r)).comp BinaryPolynomial_1).add
    ((PadicComplexValuation.const R (Fintype.card (Fin r))).mul (n.mul ((PadicComplexValuation.analytic_at_matrix_of R).mul (n.mul (o.mul o))))))
  have index_scale := fin ((PadicComplexValuation.mono (j := 57) (pf.comp ((((PadicComplexValuation.analytic_at_matrix_of R).add BinaryPolynomial_1).add finite_place_chordal_distance_properties).add height_condition_finitely_generated_subfield))).val variable_degree_and_coeff_sum_le).mono
  replace variable_degree_and_coeff_sum_le := fin variable_degree_and_coeff_sum_le.mono
  obtain ⟨γ, hγ, hT⟩ := (ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c c2 T hN.1
  have q_ne_gamma := ((dot_product_singleton_words g r).2.2.1 γ hγ).1
  obtain ⟨h_arg_2042, cn⟩ := exists_local_matrix_data_1 (is_unit_det_of_group_condition q_ne_gamma) 𝔫
  have determinant_bounds_of_local_subgroups := (linear_independence_eq g r _ q_ne_gamma).2.2.2 _ _ cn
  obtain ⟨q, v, s, 𝔨, q0, bracket_quadratic_form_le, hs, wed_100, hs', exists_alg_equiv_of_fixed_values, hw, -, s0, s1, s2⟩ := he h_arg_2042 _ R₀ hT
    (by rw [(exists_square_decomposition_of_quartic _).1]; exact (determinant_bounds_of_local_subgroups.2.2 T hN.1).1 hN) (determinant_bounds_of_local_subgroups.1 γ rfl _ hS)
  have exists_uniform_adjoint_residual_bound : rational_matrix_size_bound ((R₀ + 2) ^ e) (rational_box_approximation_of_definable_1 ℚ v) := ⟨v, by exact_mod_cast wed_100, rfl⟩
  have is : rational_matrix_size_bound ((R₀ + 2) ^ e) (rational_box_approximation_of_definable_1 ℚ s) := ⟨s, by exact_mod_cast hs', rfl⟩
  beta_reduce at index_scale
  generalize (R₀ + 2) ^ e = X at bracket_quadratic_form_le s0 s1 s2 exists_uniform_adjoint_residual_bound is variable_degree_and_coeff_sum_le index_scale
  obtain ⟨α, pa, exists_alg_equiv_of_fixed_values, key⟩ : ∃ α, map_matrix_projector_formulas α ∧ RationalAndLocalMatrixData α 𝔨 h_arg_2042 ∧ ∀ ε 𝔥 B L (h_arg_6425 : Lie (g + r)) Y, IndicatorDecomposition 𝔥 B L → X ≤ Y →
      RationalAndLocalMatrixData α (mk ε 𝔥 B L) h_arg_6425 → finite_index_span_condition 𝔥.toSubmodule Y → finite_index_span_condition B Y → finite_index_span_condition L Y → finite_index_span_condition h_arg_6425.toSubmodule (f Y) :=
    ⟨_, group_condition_of_symmetric dot_product_singleton_words (one_mem _) _ ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹), exists_alg_equiv_of_fixed_values, fun ε 𝔥 B L h_arg_6425 Y t mixed_anticommutator_eq_scaled_delta =>
      hf ε 𝔥 B L h_arg_6425 q Y _ _ t q0 (bracket_quadratic_form_le.trans mixed_anticommutator_eq_scaled_delta) (exists_uniform_adjoint_residual_bound.mono mixed_anticommutator_eq_scaled_delta) (is.mono mixed_anticommutator_eq_scaled_delta) (hs.map _)⟩
  have transform_germ_index := is_unit_det_of_group_condition pa
  have pa' := (linear_independence_eq g r _ pa).1
  have pb : map_matrix_projector_formulas (α⁻¹ * exists_derivation_over_algebraic_extension γ.1) := ⟨mul_mem pa'.1 q_ne_gamma.1, fun j => by rw [← mulVec_mulVec, q_ne_gamma.2, pa'.2]⟩
  have arithmetic_analytic_parametrization_base_change := local_matrix_data_trans cn (rational_and_local_matrix_data_symm transform_germ_index exists_alg_equiv_of_fixed_values)
  have hu := is_unit_det_of_group_condition pb
  obtain ⟨pb', valuation_extension_of_approximation, -, abv_100⟩ := linear_independence_eq g r _ pb
  have n1 := ((abv_100 _ _ arithmetic_analytic_parametrization_base_change).2.2 T hN.1).1 hN
  have iterate_two_pow_le_ack := upper_half_plane_action_inv_cancel exists_square_decomposition_of_quartic number_field_polynomial_data_2 linear_independence_eq pb' hN.1
  rw [nonsing_inv_nonsing_inv _ hu] at iterate_two_pow_le_ack
  have back := fun 𝔩 h_arg_6425 (c : RationalAndLocalMatrixData (α⁻¹ * exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425) => ((linear_independence_eq g r _ pb').2.2.2 _ _ (rational_and_local_matrix_data_symm hu c)).2.2 _ n1.1
  rw [iterate_two_pow_le_ack] at back
  generalize upper_half_plane_action (α⁻¹ * exists_derivation_over_algebraic_extension γ.1) T = T₂ at n1 back
  obtain ⟨-, -, a3, -⟩ := analytic_compatibility g r _ n1.1
  obtain ⟨u1, -, -, u4⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨power_growth_estimate_of_le_pow, tez_100, -⟩ := u4 n1
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ u1
  have exists_diagonalizing_matrix := curve_label_mem_normalizer m1 u1 false
  have twm_100 := ((a3 _ power_growth_estimate_of_le_pow.2.1 exists_diagonalizing_matrix).2.2.2 power_growth_estimate_of_le_pow).2.1
  rw [e0, e1, e2, ← tez_100] at twm_100
  have exists_subst_hom_preserving_constant := hf false _ _ _ (mk false (ad_sq_sub_two_i_smul_ad_eq_zero 𝔨) (analytic_composition_bound 𝔨) (ana_101 𝔨)) 1 X 0 0 u1 one_pos (q0.trans_le bracket_quadratic_form_le) matrix_condition_zero matrix_condition_zero isSymm_zero (by
    rw [smul_zero, smul_zero, ((dot_product_singleton_words g r).1 ℚ).2.1]
    exact fun A => by rw [Matrix.one_mul, inv_one, Matrix.mul_one]) s0 s1 s2
  have fr : ∀ ε 𝔥 B L (𝔩 : Lie (g + r)) Y, X ≤ Y → f Y ≤ E 11 R₀ → IndicatorDecomposition 𝔥 B L → RationalAndLocalMatrixData (α⁻¹ * exists_derivation_over_algebraic_extension γ.1) 𝔩 (mk ε 𝔥 B L) →
      finite_index_span_condition 𝔥.toSubmodule Y → finite_index_span_condition B Y → finite_index_span_condition L Y → ∃ h_arg_6425, RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension γ.1) 𝔩 h_arg_6425 ∧ finite_index_span_condition h_arg_6425.toSubmodule (E 20 R₀) :=
    fun ε 𝔥 B L 𝔩 Y mixed_anticommutator_eq_scaled_delta y2 t c a b d => by
      obtain ⟨h_arg_6425, c'⟩ := exists_local_matrix_data_1 transform_germ_index (mk ε 𝔥 B L)
      have := local_matrix_data_trans c c'
      rw [mul_nonsing_inv_cancel_left _ _ transform_germ_index] at this
      exact ⟨h_arg_6425, this, finite_index_span_condition_mono (key ε _ _ _ h_arg_6425 Y t mixed_anticommutator_eq_scaled_delta c' a b d) (PolynomialMatrix_4.up y2)⟩
  obtain ⟨𝔟, valuation_det_le_of_span⟩ := exists_rational_local_matrix_data hu (mk false (ad_sq_sub_two_i_smul_ad_eq_zero 𝔨) (analytic_composition_bound 𝔨) (ana_101 𝔨))
  have fb := fr _ _ _ _ _ _ (by omega) index_scale u1 valuation_det_le_of_span (finite_index_span_condition_mono s0 (by omega)) (finite_index_span_condition_mono s1 (by omega)) (finite_index_span_condition_mono s2 (by omega))
  have ub : bounded_doubled_coordinates g 𝔲 ≤ 𝔟 := (lie_inclusion_iff hu (valuation_extension_of_approximation 𝔲) valuation_det_le_of_span).2 fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (mem_iff_zero_block_mem m1).2 ((lie_inclusion_iff hu (valuation_extension_of_approximation 𝔲) arithmetic_analytic_parametrization_base_change).1 hu' hA), rfl⟩
  have auxiliary_polynomial_substitution_1 := u1.2.1
  rw [← e0] at s0
  rw [← e1] at s1
  rw [← e2] at s2 auxiliary_polynomial_substitution_1
  generalize mk false (ad_sq_sub_two_i_smul_ad_eq_zero 𝔨) (analytic_composition_bound 𝔨) (ana_101 𝔨) = h_arg_11567 at power_growth_estimate_of_le_pow exists_diagonalizing_matrix twm_100 exists_subst_hom_preserving_constant valuation_det_le_of_span s0 s1 s2 auxiliary_polynomial_substitution_1
  have am := (core_condition_22 g r).2.2 _ n1.1
  have exists_coordinate_slice_degree_lt_three : ∀ A ∈ h_arg_11567.normalizer ⊓ 𝔭, rational_block_condition A := fun A h => (hp1 A).1 h.2
  have matrix_relation_of_mem : SmallRangeSequence (h_arg_11567.normalizer ⊓ 𝔭) T₂ := ⟨n1.1, exists_coordinate_slice_degree_lt_three, mem_complexification_mono (le_inf ((am.2.2.2.1 _ power_growth_estimate_of_le_pow.2.1).1 power_growth_estimate_of_le_pow)
    fun A h => (hp1 A).2 (am.1.2.1 A h)) am.1.2.2⟩
  have exists_homogeneous_auxiliary_family : quotient_curve_label g r ∈ h_arg_11567.normalizer ⊓ 𝔭 := ⟨exists_diagonalizing_matrix, (hp1 _).2 ((theta_elimination_iff m1).2 ⟨1, 0, 0, 0, zero_family_of_tendsto_at_top, isSymm_zero, rfl⟩)⟩
  have lb : h_arg_11567 ≤ h_arg_11567.normalizer ⊓ 𝔭 := le_inf h_arg_11567.le_normalizer fun A h => (hp1 A).2 (power_growth_estimate_of_le_pow.2.1 A h)
  have lq : h_arg_11567.normalizer ⊓ 𝔭 ≤ h_arg_11567.normalizer := inf_le_left
  obtain ⟨tendsto_inv_pow_at_top_zero, r1, r2⟩ := finite_index_span_estimate m1 exists_coordinate_slice_degree_lt_three exists_homogeneous_auxiliary_family (hi _ _ (hn _ _ exists_subst_hom_preserving_constant))
  generalize h_arg_11567.normalizer ⊓ 𝔭 = h_arg_12585 at exists_coordinate_slice_degree_lt_three matrix_relation_of_mem exists_homogeneous_auxiliary_family lb lq tendsto_inv_pow_at_top_zero r1 r2
  obtain ⟨t, -, it, ht⟩ := hz _ _ s0
  obtain ⟨𝔷, map_zeta_ratio_inv_action, tr, sl⟩ := small_range_of_quotient_coordinate l1 exists_affine_fourth_power_repr m1 ad_cube_apply_eq_ad_apply core_condition_22 analytic_compatibility algebra_identity_eq_1 matrix_relation_of_mem exists_homogeneous_auxiliary_family lb lq ht _ rfl
  rw [show ana_101 h_arg_12585 ⊓ ana_101 h_arg_11567 = ana_101 h_arg_11567 from inf_eq_right.2 fun _ h => (mem_iff_zero_block_mem m1).2 (lb ((mem_iff_zero_block_mem m1).1 h))] at sl
  obtain ⟨exists_uniform_fixed_space_bounds, -, eq, -⟩ := a3 h_arg_12585 exists_coordinate_slice_degree_lt_three (h_arg_12585.le_normalizer exists_homogeneous_auxiliary_family)
  obtain ⟨𝔮, cartier_operator_of_perfect_field⟩ := exists_rational_local_matrix_data hu h_arg_12585
  obtain ⟨h_arg_4013, h_arg_4431⟩ := exists_rational_local_matrix_data hu (mk true (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_12585 ⊓ 𝔷) (analytic_composition_bound h_arg_12585 ⊓ (exists_integral_adjoint_separator g r ℚ).orthogonal (analytic_composition_bound h_arg_11567)) (ana_101 h_arg_12585))
  obtain ⟨D, D1, D2⟩ := mu g M _ _ (exists_congruent_lift_of_small_coordinates g M lv).good r _ _ (hB.E 11) (PolynomialMatrix_4.exists_alg_hom_of_relations 11 hg) (PolynomialMatrix_4.exists_alg_hom_of_relations 11 hr) (PolynomialMatrix_4.exists_alg_hom_of_relations 11 hM) auxiliary_polynomial_substitution_1
    (finite_index_span_condition_mono s2 variable_degree_and_coeff_sum_le)
  rw [PolynomialMatrix_4.exp_iterate_add] at D1 D2
  refine ⟨𝔮, 𝔟, h_arg_4013, _, D, γ, (back _ _ cartier_operator_of_perfect_field).2.1 matrix_relation_of_mem, ub, by rw [← (back _ _ valuation_det_le_of_span).2.2.1, twm_100, (back _ _ arithmetic_analytic_parametrization_base_change).2.2.1],
    rational_local_matrix_comparison exists_square_decomposition_of_quartic number_field_polynomial_data_2 linear_independence_eq pb cartier_operator_of_perfect_field valuation_det_le_of_span h_arg_4431 sl, ⟨⟨PolynomialMatrix_4.exists_alg_hom_of_relations 20 exists_common_period_mod_ideal.1, PolynomialMatrix_4.exists_alg_hom_of_relations 20 exists_common_period_mod_ideal.2⟩, PolynomialMatrix_4.up D1, fun i => PolynomialMatrix_4.up (D2 i),
      finite_index_span_condition_mono s2 (PolynomialMatrix_4.up variable_degree_and_coeff_sum_le)⟩, hγ, ?_⟩
  rintro _ (rfl | rfl | rfl)
  · exact fr true _ _ _ _ _ (by omega) index_scale exists_uniform_fixed_space_bounds (eq exists_homogeneous_auxiliary_family ▸ cartier_operator_of_perfect_field :) (finite_index_span_condition_mono tendsto_inv_pow_at_top_zero (by omega)) (finite_index_span_condition_mono r1 (by omega))
      (finite_index_span_condition_mono r2 (by omega))
  · exact fb
  · exact fr true _ _ _ _ _ (by omega) index_scale tr h_arg_4431 (finite_index_span_condition_mono (finite_index_span_of_local_estimate ((block_normal_form_of_finite_span tendsto_inv_pow_at_top_zero).log_quadratic_bound (matrix_cardinality_expansion it map_zeta_ratio_inv_action)))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
      (finite_index_span_condition_mono (finite_index_span_of_local_estimate ((block_normal_form_of_finite_span r1).log_quadratic_bound (block_normal_form_orthogonal s1 (exists_integral_adjoint_separator g r ℚ) fun x hx => bounded_matrix_iff.2 fun i j =>
        (hx.trdeg_of_independent_coordinate_polynomials.mul (matrix_condition_pow_zero.mul (rational_size_single_one i j))).fraction_field_evaluation))) (Nat.le_add_left _ _)) (finite_index_span_condition_mono r2 (by omega))
end is_admissible_matrix.period_coordinate_list
