import P.PeriodLatticeTransform_M23627
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)
namespace local_approximation_bound
open SiegelGeometry.F

theorem projective_image_closed_family (p2 : BinaryPolynomial_1) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (local_congruence_of_intertwining : ProjectiveImageCriterion X θ 𝒯)
    {𝒞 : Set (Set A)} (w : SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) W) (c : 𝒞.Countable) (cl : ∀ Z ∈ 𝒞, SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) Z)
    (s : W ⊆ ⋃₀ 𝒞) : ∃ Z ∈ 𝒞, W ⊆ Z := by
  by_contra ne
  have differential_lie_comparison_sigma : W ⊆ X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have : ∀ Z : 𝒞, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ z ∈ Z.1, eval (θ z) P = 0) ∧
      ∃ v ∈ W, eval (θ v) P ≠ 0 := fun Z => by
    obtain ⟨v, a, b⟩ := Set.not_subset.1 fun h => ne ⟨Z, Z.2, h⟩
    obtain ⟨T, hT, e⟩ := cl Z Z.2
    by_contra z
    refine b (e.symm.subset ⟨differential_lie_comparison_sigma a, fun f hf => by_contra fun h => ?_⟩)
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => (e.subset hu).2 _ hf, v, a, h⟩
  choose k P hP z v wed_100 nz using this
  have := c.to_subtype
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 local_congruence_of_intertwining).1 W _ w (Set.countable_range fun q : 𝒞 × (κ →₀ ℕ) => (P q.1).coeff q.2)
  obtain ⟨Z, a, b⟩ := s hp
  exact nz ⟨Z, a⟩ ((l (wed_100 ⟨Z, a⟩)).2 _ ⟨_, _, hP ⟨Z, a⟩, fun m => ⟨(_, m), rfl⟩, rfl⟩ (z _ p b))

theorem eq_of_bottom_sequence (p2 : BinaryPolynomial_1) (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (alg : alg_of_size_of_invariant_siegel_quot) : G.period_height_and_countable_cover_condition := by
  classical
  intro D M κ _ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b
  have sum_mul_map_sub_sum := fun U y o => (alg D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b U y o).1
  refine ⟨⟨by rintro _ ⟨U, y, o, rfl⟩; exact sum_mul_map_sub_sum U y o, fun W w => ?_⟩, fun W 𝒞 w => projective_image_closed_family p2 b.model w⟩
  have differential_lie_comparison_sigma : W ⊆ D.X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨y₁, h₁⟩ := w.2.1
  have ex : ∃ m, ∃ U y, D.lie_subspace_compatible U y ∧ W ⊆ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y) ∧ D.dyadic_quadratic_valuation_bound U y = m :=
    ⟨_, ⊤, y₁, ⟨differential_lie_comparison_sigma h₁, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩, fun v h => subset_group_saturation _ _ ⟨differential_lie_comparison_sigma h, L.mem_derivation_residue_set_top⟩, rfl⟩
  obtain ⟨U, y, o, s, e⟩ := Nat.find_spec ex
  refine ⟨_, ⟨⟨U, y, o, rfl⟩, s⟩, ?_⟩
  rintro _ ⟨⟨U', y', o', rfl⟩, s'⟩
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ∩ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y', ∃ V ≤ U, D.lie_subspace_compatible V x ∧
      D.analytic_sequence_of_auxiliary_hypotheses U y ∩ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y' = D.analytic_sequence_of_auxiliary_hypotheses V x := fun γ h x hx => by
    obtain ⟨t1, t2, -⟩ := trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (((lv D M).1 γ).1 h).1 o'
    rw [t2] at hx ⊢
    refine ⟨_, inf_le_left, L.lie_subspace_compatible_inf ((polynomial_continuity_2 D U y o).1 x hx.1).1 ((polynomial_continuity_2 D _ _ t1).1 x hx.2).1, ?_⟩
    rw [← chart_fiber_eq hx.1.2, ← chart_fiber_eq hx.2.2]
    exact Set.ext fun v => ⟨fun a => ⟨a.1.1, L.derivation_residue_inf.ge ⟨a.1.2, a.2.2⟩⟩,
      fun a => ⟨⟨a.1, (L.derivation_residue_inf.le a.2).1⟩, a.1, (L.derivation_residue_inf.le a.2).2⟩⟩
  obtain ⟨_, ⟨γ, ⟨h, x, hx⟩, rfl⟩, c⟩ := projective_image_closed_family p2 b.model w ((Set.to_countable
    {γ ∈ D.norm_kronecker_eq_mul M | (D.analytic_sequence_of_auxiliary_hypotheses U y ∩ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y').Nonempty}).image
      fun γ => mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) (D.analytic_sequence_of_auxiliary_hypotheses U y ∩ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U' y')) (by
    rintro _ ⟨γ, ⟨h, x, hx⟩, rfl⟩
    obtain ⟨V, -, a, d⟩ := k γ h x hx
    simp only [d]; exact (sum_mul_map_sub_sum V x a).1) fun v wed_100 => by
    obtain ⟨δ, a, x, hx, rfl⟩ := s wed_100
    obtain ⟨δ', a', x', hx', f⟩ := s' wed_100
    have m : x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y ∩ arithmeticAction_1 (δ⁻¹ * δ') '' D.analytic_sequence_of_auxiliary_hypotheses U' y' :=
      ⟨hx, x', hx', by rw [matrix_mul_action_eq_comp_apply, ← f, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action]⟩
    exact ⟨_, ⟨δ⁻¹ * δ', ⟨mul_mem (inv_mem a) a', x, m⟩, rfl⟩, δ, a, x, m, rfl⟩
  obtain ⟨V, le, a, d⟩ := k γ h x hx
  obtain ⟨h_loc_3758, em⟩ := (polynomial_continuity_2 D U y o).1 x hx.1
  simp only [d] at c
  have q := ((polynomial_continuity_2 D V x a).2.1 U h_loc_3758 fun v h => ⟨h.1, derivation_residue_set_mono_1 le h.2⟩).2
    (by rw [em, e]; exact Nat.find_min' ex ⟨V, x, a, c, rfl⟩)
  rw [chart_fiber_eq hx.1.2, ← d] at q
  rintro _ ⟨δ, a, v, wed_100, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (q.symm.subset wed_100).2
  exact ⟨δ * γ, mul_mem a h, u, hu, (matrix_mul_action_eq_comp_apply _ _ _).symm⟩
end local_approximation_bound

end finite_scale_index
