import P.GradedFractionGenerators_M58596
import P.ExistsGeometricBoundOfGenerators_M57893
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.descends_to_subfield
open Matrix Module finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)

variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}

theorem mem_iff_centralizes (h : y ∈ D.X) {a : complex_coordinate_condition D.n ℚ} : a ∈ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) ↔ centralizes_rational_vector D y a := by
  refine ⟨fun e => mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span e) y (small_range_sequence_of_det h).2.2, fun e => mem_matrix_centralizer_iff.2 fun x hx => ?_⟩
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [exists_section_derivative_matrix, b, c, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ derivation_residue_set (LinearMap.ker (ad D.L ℚ a).mulVecLin) := mem_real_span_of_rational_duals.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [ad_mul_vec_eq_neg_swap, ← linear_map_ad_mul_vec, show ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.subobject_of_weighted_submodule y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [ad_mul_vec_eq_neg_swap, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem valuation_of_lie_reduction_1 (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) : finite_prime_condition := by
  refine fun D => ⟨fun U t y x inu_100 le ne hx p => lt_of_le_of_ne (sInf_le ⟨(small_range_sequence_of_det inu_100.1.1).2.1, ?_⟩) fun e => ne ?_,
    fun y hy => ⟨?_, fun N ⟨U, a, b, d⟩ => ⟨fun γ hγ => ?_, U, a, ?_, d⟩⟩⟩
  · exact sub_add_cancel x y ▸ add_mem (derivation_residue_set_le_iff.2 le hx.2) (small_range_sequence_of_det inu_100.1.1).2.2
  · have c := mem_matrix_centralizer_iff.1 ((mem_iff_centralizes hx.1).2 (p.2 _ p.1 (ad_mul_vec_self_1 _)))
    have k : ∀ w ∈ derivation_residue_set U, ad D.L ℝ x *ᵥ w ∈ (⊥ : Submodule ℝ (complex_coordinate_condition D.n ℝ)) :=
      ad_mem_of_mem_derivation_residue fun a ha => p.2 a ha (c a (e.ge (le ha)))
    refine le_bot_iff.1 ((((lie_normalizer_reduction_1 D U y).2 inu_100).1 x hx).2 ⊥ (local_approximation_bound.bot_lie_subspace_properties hx.1).2.1 fun w hw => ?_)
    have := ad_sq_eq_neg hx.1 hw.2
    rw [(Submodule.mem_bot ℝ).1 (k w hw.1), mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _
  · obtain ⟨N, d⟩ := (count_le_succ_height_mul_pi D _ y (lie_compatible_of_small_range (small_range_sequence_of_det hy))).1
    exact ⟨N, _, small_range_sequence_of_det hy, (small_range_sequence_of_det hy).2.1, d⟩
  · have weighted_projectors_mul_inverse := (((lv D 3).1 γ).1 hγ).1
    have is := (lv D 3).2 γ weighted_projectors_mul_inverse
    obtain ⟨c1, -, -, c2, -⟩ := lie_compatible_arithmetic_action D D _ U y is (lie_compatible_of_small_range a)
    rw [local_approximation_bound.action_matrix_mul_vec] at c1 c2
    refine ⟨_, ⟨c1.1, c1.2.1, local_approximation_bound.mem_residue_set_map a.2.2⟩, ?_, local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse d⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    refine c2.ge ⟨_, b z hz w hw, ?_⟩
    simp only [mulVecLin_apply]
    rw [mulVec_mulVec, is.2.2.1, mulVec_mulVec]
  · have l : D.subobject_of_weighted_submodule y ≤ U := sInf_le a.2
    have e : derivation_residue_set U ⊓ D.pp y = derivation_residue_set (D.subobject_of_weighted_submodule y) ⊓ D.pp y := by
      refine le_antisymm (fun w hw => ⟨?_, hw.2⟩) (inf_le_inf_right _ (derivation_residue_set_le_iff.2 l))
      have := ad_mem_of_rational_generators (L := D.L) (W := derivation_residue_set (D.subobject_of_weighted_submodule y)) (fun z hz w hw => rational_cast_mem_real_span (b z hz w hw)) y a.2.2 _
        (ad_mem_of_mem_derivation_residue (lie_compatible_of_small_range a).2.2 w hw.1)
      rw [ad_sq_eq_neg hy hw.2] at this
      exact neg_mem_iff.1 this
    rw [sd, dyadic_quadratic_valuation_bound, dyadic_quadratic_valuation_bound, e]

theorem ratio_eq_of_homogeneous_elimination_1 {κ : Type} {a b : κ → ℂ} (h : HomogeneousEliminationData a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0

theorem integral_base_of_positive_level (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) : multivariate_polynomial_condition_29 := by
  classical
  intro D C k y ⟨hy, coordinate_bound_of_growth, hζ, hr⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  have one : ∀ x ∈ D.X, ∀ γ ∈ D.norm_kronecker_eq_mul 3, C.GaloisLevelCompatibility (RingEquiv.refl ℂ) x (arithmeticAction_1 γ x) fun _ => γ.1 := fun x hx γ hγ =>
    (C.one x hx _ _).2 ⟨γ, hγ, rfl, fun N _ i j => by rw [sub_self]; exact dvd_zero _⟩
  have exists_alg_equiv_of_fixed_values : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ x x' v, C.GaloisLevelCompatibility σ x x' v → HomogeneousEliminationData (fun i => σ (C.θ 3 x i)) (C.θ 3 x') :=
    fun σ h x x' v m => ((C.ex 3 σ three_pos dvd_rfl (h _ hζ)).2 x x' v m (C.wf _ _ _ _ m).2.2.1).2.2
  refine ⟨fun γ hγ => ?_, fun σ h => ?_, fun x S H => ?_⟩
  · have m := (C.wf _ _ _ _ (one y hy γ hγ)).2.1
    exact ⟨m, coordinate_bound_of_growth, hζ, fun i j => ratio_eq_of_homogeneous_elimination_1 ((B.sep y hy _ m).2 ⟨γ, hγ, rfl⟩) i j ▸ hr i j⟩
  · obtain ⟨y', u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl (h _ hζ)).1 y hy
    have m' := (C.wf _ _ _ _ m).2.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y' m')
    have e : ∀ i, C.θ 3 y' i / C.θ 3 y' j = C.θ 3 y i / C.θ 3 y j := fun i =>
      (ratio_eq_of_homogeneous_elimination_1 (exists_alg_equiv_of_fixed_values σ h _ _ _ m) i j).trans ((map_div₀ σ _ _).symm.trans (h _ (hr i j)))
    replace hj : C.θ 3 y' j ≠ 0 := hj
    have eventually_eq_of_equal_invariants : C.θ 3 y j ≠ 0 := fun z => by
      have := e j
      rw [div_self hj, z, div_zero] at this
      exact one_ne_zero this
    obtain ⟨γ, hγ, e'⟩ := (B.sep y' m' y hy).1 ⟨C.θ 3 y j / C.θ 3 y' j, div_ne_zero eventually_eq_of_equal_invariants hj, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ eventually_eq_of_equal_invariants]⟩
    have := C.mul _ _ _ _ _ _ _ m (one y' m' γ hγ)
    rw [← e'] at this
    exact ⟨_, this⟩
  · obtain ⟨_, -, _, m⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
    obtain ⟨k₁, a1, a2, a3, le_one_sub_inv_mul⟩ := f1 k (Fin (C.r 3) × Fin (C.r 3)) (fun p => C.θ 3 x p.1 / C.θ 3 x p.2)
      (S.image fun z p => C.θ 3 z p.1 / C.θ 3 z p.2) fun σ hσ => by
        obtain ⟨x', hS, v, m⟩ := H σ hσ
        exact Finset.mem_image.2 ⟨x', hS, funext fun p => (ratio_eq_of_homogeneous_elimination_1 (exists_alg_equiv_of_fixed_values σ hσ _ _ _ m) _ _).trans (map_div₀ σ _ _).symm⟩
    exact ⟨k₁, ⟨(C.wf _ _ _ _ m).1, a1, a2 hζ, fun i j => le_one_sub_inv_mul (i, j)⟩, a3.trans (Nat.mul_le_mul_left _ Finset.card_image_le)⟩

end finite_scale_index.fib_100.descends_to_subfield
