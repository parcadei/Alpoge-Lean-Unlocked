import P.IntegralityAndDegreeGrowthBounds_M11038
import P.FieldRangeLeOfRatiosGenerate_M83302
import P.ExistsUniformValuationBoundOfIsAlgebra_M87142

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.G
open finite_scale_index finite_scale_index.RationalBoxApproximation finite_scale_index.SeparatingPolynomialData Set
open differential_continuity_condition.ControlledDifferentialFactorization (closed_subset_cone)

theorem aeval_vanishes_iff_of_ordered_iso (v : RationalMatrixAlgebraConditions) {D : IsHypersurfacePresentation} {Γ} (ar : is_arithmetic_subgroup D.L D.y₀ Γ) {C : ℕ → ℕ} (h : uniform_genus_bound D.L D.y₀ Γ C) : zilber_pink_bound D.L D.y₀ Γ C :=
    fun δ V u => by
  classical
  have a := field_tower_polynomial_criterion v ar
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (h V (u.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ => And.right, t.2⟩)).2 δ u
  have k : ∀ 𝒲 ⊆ {W | domain_pair_condition D.L D.y₀ Γ V W}, bounded_family_complexity D.L D.y₀ Γ (C δ) 𝒲 := fun 𝒲 l =>
    ⟨c1.subset l, (ncard_le_ncard l c1).trans c2, fun W w => curve_point_vanishing_of_fiber_hypotheses W (l w)⟩
  unfold domain_pair_condition local_derivation_defect at k
  unfold dim exists_convex_interpolation_data matrix_domain_condition at k ⊢
  rw [a.e] at k ⊢
  change ∀ 𝒲 ⊆ {W | SiegelGeometry.F.domain_pair_condition D.X (finite_closure_of_mul_sub_mul D Γ) (dyadic_derivation_condition D.L D.y₀ Γ) V W}, _ at k
  refine ⟨k _ fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩, fun S (w : SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Γ) V) s => ?_⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := derivation_defect_eq_dim_sub (X := D.X) (𝓕 := finite_closure_of_mul_sub_mul D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨derivation_eighth_power_sum v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [defect_eq_dim_sub_of_is_least v.n1 a.n t]
    omega
  have f := k {W | SiegelGeometry.F.domain_pair_condition D.X (finite_closure_of_mul_sub_mul D Γ) (dyadic_derivation_condition D.L D.y₀ Γ) V W ∧ W ⊂ V} fun _ => And.left
  have o : ∀ T, dyadic_derivation_condition D.L D.y₀ Γ T → SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) V + SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) T < SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) S →
      V ∩ T ⊆ ⋃₀ {W | SiegelGeometry.F.domain_pair_condition D.X (finite_closure_of_mul_sub_mul D Γ) (dyadic_derivation_condition D.L D.y₀ Γ) V W ∧ W ⊂ V} := fun T t d J j => by
    obtain ⟨W, x1, deformed_anticommutator, cubic_parameter_bound⟩ := U.SubfieldPolynomials.exists_orbit_with_local_defect v.n1 a.n (dyadic_derivation_condition D.L D.y₀ Γ) (a.field_range_le_of_ratios_generate (closed_subset_cone w.1 j.1)).1
      (a.iterate_subset_of_closed w.1 (singleton_subset_iff.2 j.1))
    refine ⟨W, ⟨deformed_anticommutator, deformed_anticommutator.2.1, fun z => ?_⟩, x1 (subset_group_saturation _ _ rfl)⟩
    have := derivation_defect_eq_dim_sub (X := D.X) (𝓕 := finite_closure_of_mul_sub_mul D Γ) t (a.iterate_subset_of_closed ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [deformed_anticommutator.2.1.antisymm z, defect_eq_dim_sub_of_is_least v.n1 a.n s] at cubic_parameter_bound
    omega
  refine ⟨⟨_, f, fun _ => And.right, o⟩, fun (d : SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) V = 1) => ⟨f.1.toFinset.image fun Y => Classical.epsilon (· ∈ Y),
    Finset.card_image_le.trans ((ncard_eq_toFinset_card _ f.1).ge.trans f.2.1),
    fun T t (l : SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) T + 2 ≤ SiegelGeometry.F.dim D.X (finite_closure_of_mul_sub_mul D Γ) S) J j => ?_⟩⟩
  obtain ⟨Y, y, m⟩ := o T t (by omega) j
  have := ((v.n1 _ _ _ a.n).2.2.2.2 Y y.1.1).2 V w y.2
  obtain ⟨γ, g, _, rfl, z⟩ := (derivation_eighth_power_sum v.n1 a.n (a.field_range_le_of_ratios_generate (closed_subset_cone w.1 j.1)).1 y.1.1
    (a.iterate_subset_of_closed y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
  exact ⟨γ, g, Finset.mem_image.2 ⟨Y, f.1.mem_toFinset.2 y, z⟩⟩
theorem exists_arithmetic_estimate_threshold (v : RationalMatrixAlgebraConditions) (h : genus_bound_core_condition) : IntegralityAndDegreeGrowthBounds := fun n L J Γ s m a i =>
  aeval_vanishes_iff_of_ordered_iso (D := ⟨n, L, J, m⟩) v ⟨i.1, i.2.elim fun T t => ⟨T, T.finite_toSet, t.2⟩⟩ (h n L J Γ s m a i)

end PolynomialMethods.G
