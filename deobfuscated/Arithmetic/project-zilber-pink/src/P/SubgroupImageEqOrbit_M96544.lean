import P.SquareCornerBounds_M00159
import P.BoundedPolynomialProjection_M73714
import P.ThetaLevelHypotheses_M10256
import P.SumPullbackEqOfBilinearFormEq_M11771
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.PolynomialDifferentiation_1
open Set MvPolynomial differential_continuity_condition.Top
open differential_continuity_condition.intermediate_field_matrix_condition_8 (closed_iff_separated_by_functions)
open PolynomialMatrix_4 (CommonFormallyEtaleHypersurfaceChart is_bounded_polynomial_ideal)
open PolynomialMatrix_4.U (Sub ideal_rank_relation Ari_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open SiegelGeometry
variable {g M b b' : ℕ} {Y : Set (WittCoordinateLift g)}
theorem singular_etale_chart_mono {κ : Type} {P : MvPolynomial κ ℂ} (l : b ≤ b') (h : CommonFormallyEtaleHypersurfaceChart univ b P) : CommonFormallyEtaleHypersurfaceChart univ b' P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem local_mean_square_mono (l : b ≤ b') (h : is_bounded_polynomial_ideal univ M b Y) : is_bounded_polynomial_ideal univ M b' Y := h.imp fun _ k => ⟨fun P m => singular_etale_chart_mono l (k.1 P m), k.2⟩
theorem mem_ideal_of_vanishing_locus (h : is_bounded_polynomial_ideal univ M b Y) {Θ} (t : CommonFormallyEtaleHypersurfaceChart univ b Θ) : is_bounded_polynomial_ideal univ M b {σ ∈ Y | eval (number_field_evaluation_estimate M σ) Θ = 0} := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨insert Θ 𝒢, forall_mem_insert.2 ⟨t, a⟩, Set.ext fun σ => ⟨fun m => ⟨m.1.1, forall_mem_insert.2 ⟨m.2, m.1.2⟩⟩,
    fun m => ⟨⟨m.1, fun P u => m.2 P (.inr u)⟩, m.2 Θ (.inl rfl)⟩⟩⟩
theorem closed_and_bounded_of_bounded_family (h : is_bounded_polynomial_ideal univ M b Y) : Closed_1 (level_function_space M) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (number_field_evaluation_estimate M τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem exists_polynomial_family_bound (no : F.NoetherianHeightHypotheses (exi_130 g) (level_function_space M)) (h : Closed_1 (level_function_space M) Y) : ∃ b, is_bounded_polynomial_ideal univ M b Y := by
  obtain ⟨s, k⟩ := closed_iff_separated_by_functions.1 h
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, is_bounded_polynomial_ideal univ M b Z) ∧ Y ⊆ Z} ⟨exi_130 g, ⟨0, ∅, by simp, by simp⟩, s⟩
    fun Z z => z.1.elim fun _ => closed_and_bounded_of_bounded_family
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, P, p, q, rfl⟩, v, w⟩ := k σ ((closed_iff_separated_by_functions.1 (closed_and_bounded_of_bounded_family c)).1 u) n
  exact v (m ⟨⟨_, mem_ideal_of_vanishing_locus (local_mean_square_mono (le_max_left b e) c) ⟨⟨e, le_max_right b e, p⟩, q⟩⟩, fun x y => ⟨l y, w x y⟩⟩ (sep_subset _ _) u).2
theorem subgroup_image_eq_orbit (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (E : Set (WittCoordinateLift g)) : E ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) E := fun x u => ⟨1, one_mem _, x, u, (arithmetic_action_one_eq_id exists_square_decomposition_of_quartic x).symm⟩

theorem trace_sum_mul_of_commute (f : PolynomialMatrix_4.ThetaLevelHypotheses) (alg : multivariate_polynomial_system_condition) : arithmetic_family_polynomial_lifting := fun g M a C S V L _ le integral_coordinate_specialization s c l o => by
  obtain ⟨-, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := f.symplectic_shift _ _ _ (f.siegel_finiteness _ _ _ _ _ (f.siegel_finite_family g M _ L.1)).1
  have d : dim (level_function_space M) S < g ^ 2 + 2 := by
    obtain ⟨τ, t⟩ := s.2.1
    have u := (closed_iff_separated_by_functions.1 s.1).1
    obtain ⟨-, -, 𝔰, a, b, e⟩ := (f.siegel_matrix_data g τ).2.2.2 (u t)
    obtain ⟨n, w, -⟩ := (f.siegel_matrix_data g τ).2.1 𝔰 a
    refine ((eight_mul_sq_le_add_three_cube _ _ (u.trans ((b.symm.trans w).le.trans (subgroup_image_eq_orbit f.matrix_nondegenerate _)))).trans_eq (((alg g M _ L.1).1 𝔰 τ n).2.trans e)).trans_lt
      (Nat.div_lt_of_lt_mul ?_)
    nlinarith [Nat.le_mul_self g]
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := coordinate_sum_filtration_of_card_le (O := fun Z => {W | ideal_rank_relation M Z W}) (T := fun Y => {W | ideal_rank_relation M V W ∧ W ⊆ Y}) (P := fun Y => Sub M Y ∧ Y ⊆ S)
    (OrthogonalParitySystem := is_bounded_polynomial_ideal univ M) (r := dim (level_function_space M)) (a := a) le local_mean_square_mono integral_coordinate_specialization (fun b Y u p y => (em (Y ⊆ V)).imp (fun v W w => ⟨w.1.1, w.2, fun W' i j k => w.1.2.2 W' i j (k.trans v)⟩)
      fun v => by
        obtain ⟨Θ, t, ⟨σ, m, n⟩, z⟩ := o.2 Y p.1 p.2 v
        have k := mem_ideal_of_vanishing_locus y (singular_etale_chart_mono u t)
        refine ⟨_, k, fun W w => have i := w.2.1.trans (sep_subset _ _)
          ⟨⟨w.1, i.trans p.2⟩, (mixed_sum_le_cube W w.1).2 Y p.1 ⟨i, fun j => n (w.2.1 (j m)).2⟩⟩, fun W w => ?_⟩
        obtain ⟨q, e⟩ := power_growth_estimate_of_le_pow _ (closed_and_bounded_of_bounded_family k)
        obtain ⟨Z, i, j⟩ := (polynomial_bound_by_sixth_power _ q fun _ h => h.1.1.1).2 W w.1.1 fun x h => e.le ⟨w.2 h, z x ⟨w.2 h, w.1.2.1 h⟩⟩
        exact mem_biUnion (show ideal_rank_relation M _ Z from ⟨i.1.1, i.1.2, fun W' r s t => absurd (i.2 ⟨r, t⟩ s.1) s.2⟩) ⟨w.1, j⟩)
    _ a S le_rfl ⟨s, subset_rfl⟩ c d
  have e : {W | ideal_rank_relation M V W} ⊆ {W | ideal_rank_relation M V W ∧ W ⊆ S} := fun W w => ⟨w, w.2.1.trans l⟩
  exact ⟨t1.subset e, (ncard_le_ncard e t1).trans t2, fun W w => local_mean_square_mono (Nat.le_self_pow (by simp) _) (matrix_submodule_bound_combined W (e w))⟩

theorem exists_nonzero_specialization_factor (f : PolynomialMatrix_4.ThetaLevelHypotheses) (exists_affine_fourth_power_repr : exponential_coordinate_list) (coordinate_bound_of_growth : mv_polynomial_elimination_property) (L : Ari_100 g M) {𝔥 : Lie g} {τ} (h : SmallRangeSequence 𝔥 τ) (t1 : dyadic_derivation_condition (trace_span_of_paired_scalars g M) Y)
    (t2 : Y ⊆ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥)) : ∃ 𝔨 ≤ 𝔥, (exists_uniform_specialization_bounds 𝔨).Nonempty ∧ Y = mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔨) := by
  have exists_square_decomposition_of_quartic := f.matrix_nondegenerate
  obtain ⟨galois_valuation_estimate, lie_derivation_defects, -, ad, -⟩ := (f.siegel_matrix_data g τ).2.1 𝔥 h
  obtain ⟨𝔨, x, shifted_commutator_sandwich_eq_zero, rfl⟩ := ((f.siegel_polynomial_condition_8 g M _ L.1).1 Y).1 t1
  obtain ⟨s, s1, s2⟩ := ((coordinate_bound_of_growth g 𝔥 τ galois_valuation_estimate).2 (trace_span_of_paired_scalars g M)).2 𝔨 x ((f.siegel_matrix_data g x).2.1 𝔨 shifted_commutator_sandwich_eq_zero).1 (lie_derivation_defects ▸ (subgroup_image_eq_orbit exists_square_decomposition_of_quartic _).trans t2)
  obtain ⟨c1, -, c2⟩ := f.siegel_group_condition g _ ((exists_square_decomposition_of_quartic g).2.1 s⁻¹).1
  obtain ⟨h_loc_10035, c⟩ := c1 𝔨
  obtain ⟨-, -, evr_100, blm_100, -⟩ := (c2 𝔨 h_loc_10035 c).2.2 x shifted_commutator_sandwich_eq_zero.1
  obtain ⟨-, def_100, -, par_102, -⟩ := (f.siegel_matrix_data g _).2.1 h_loc_10035 (evr_100 shifted_commutator_sandwich_eq_zero)
  rw [← def_100, ← _root_.funext ((exists_square_decomposition_of_quartic g).1 (s⁻¹).1)] at blm_100
  rw [← lie_derivation_defects] at s2
  have polynomial_matrix_data_1 : exists_uniform_specialization_bounds (h_loc_10035 ⊓ 𝔥) = exists_uniform_specialization_bounds h_loc_10035 := (bounded_arithmetic_theta_mono_congr_1 inf_le_left).antisymm fun y u => by
    obtain ⟨m1, dot_product_singleton_words⟩ := (exists_affine_fourth_power_repr g).2.2.2.2 y u.1
    refine bounded_arithmetic_theta_mono_congr_1 (le_inf (dot_product_singleton_words _ ((par_102 y).1 u).2.2) (dot_product_singleton_words _ ((ad y).1 ?_).2.2)) ((((f.siegel_matrix_data g y).2.1 _ m1).2.2.2.1 y).2 m1)
    obtain ⟨z, map_zeta_ratio_inv_action, rfl⟩ := blm_100.superset u
    obtain ⟨z', determinant_product_equations_of_fintype, rfl⟩ := s2 map_zeta_ratio_inv_action
    rwa [inverse_action_action exists_square_decomposition_of_quartic s determinant_product_equations_of_fintype.1]
  refine ⟨h_loc_10035 ⊓ 𝔥, inf_le_right, polynomial_matrix_data_1.symm ▸ ⟨_, (par_102 _).2 (evr_100 shifted_commutator_sandwich_eq_zero)⟩, polynomial_matrix_data_1.symm ▸ Subset.antisymm
    (fun _ ⟨t, t1, y, mixed_anticommutator_eq_scaled_delta, e⟩ => ⟨t * s, mul_mem t1 s1, _, blm_100.subset ⟨y, mixed_anticommutator_eq_scaled_delta, rfl⟩, by
      rw [← arithmetic_action_mul_1 exists_square_decomposition_of_quartic _ _ mixed_anticommutator_eq_scaled_delta.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, mixed_anticommutator_eq_scaled_delta, e⟩ => ?_⟩
  obtain ⟨z, map_zeta_ratio_inv_action, rfl⟩ := blm_100.superset mixed_anticommutator_eq_scaled_delta
  exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, map_zeta_ratio_inv_action, e.trans (arithmetic_action_mul_1 exists_square_decomposition_of_quartic _ _ map_zeta_ratio_inv_action.1).symm⟩
end

open finite_scale_index
open SiegelGeometry (trace_span_of_paired_scalars level_function_space)
theorem projective_zero_count_invariant {D : IsHypersurfacePresentation} {Λ : Subgroup (matrix_transformation_group D.n)} (weighted_projectors_mul_inverse : ∀ γ ∈ Λ, real_matrix_condition D.L D.y₀ γ) {k f} (h : IsForm_1 D.L D.y₀ Λ k f) :
    mem_of_iterate_smul_relation Λ (projective_line_zero_count D f) = projective_line_zero_count D f := by
  have o : ∀ y : complex_coordinate_condition D.n ℝ, arithmeticAction_1 1 y = y := fun y => by simp [arithmeticAction_1]
  refine Subset.antisymm ?_ fun y m => ⟨1, one_mem _, y, m, (o y).symm⟩
  rintro _ ⟨γ, l, y, m, rfl⟩
  refine ⟨(weighted_projectors_mul_inverse γ l).2.le ⟨y, m.1, rfl⟩, fun B b => (h.inv _ (inv_mem l) _ B b).symm.trans (m.2 _ ?_)⟩
  have := Sym_100.MatrixDifferential.exists_transformed_coordinate_family (weighted_projectors_mul_inverse _ (inv_mem l)) b
  rwa [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, o] at this

theorem analytic_pullback_of_unit_mul (f : PolynomialMatrix_4.ThetaLevelHypotheses) (l1 : SiegelGeometry.coefficientNorm_1) (exists_affine_fourth_power_repr : SiegelGeometry.exponential_coordinate_list) (coordinate_bound_of_growth : SiegelGeometry.mv_polynomial_elimination_property) (lv : finite_scale_index.F.CanonicalHeights_1) (homogeneous_system_of_integral_extension : Sym_100.etale_solution_specialization_lift) (uniform_bounds_of_local_certificates : Sym_100.extension_valuation_hypothesis) : polynomial_method_condition_1 := by
  intro D g m c τ M Λ a w F affine_lie_morphism_of_torsion_fixed L lam map_tensor_action_1 wl iterated_directional_deriv off integral_coordinate_specialization
  have exists_square_decomposition_of_quartic := f.matrix_nondegenerate
  have dyadic_quadratic_valuation_bound := f.siegel_finite_family g M _ L.1
  have no := (f.siegel_finiteness _ _ _ _ _ dyadic_quadratic_valuation_bound).1
  have s0 := (f.finite_place_chordal_laws _ _ _ _ _ _ _ _ _ dyadic_quadratic_valuation_bound (f.siegel_polynomial_condition g M _ L.1 L.2)).1
  have inv := (f.binary_map_property_1 g M _ L.1).2.2.2.2.2.1
  obtain ⟨x1, deformed_anticommutator, -⟩ := uniform_bounds_of_local_certificates _ _ _ _ _ c D.mem
  have frame_residual := affine_lie_morphism_of_torsion_fixed _ (mem_connectedComponentIn D.mem)
  have on : ∀ σ ∈ SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds, ∃ x ∈ D.X, τ x = σ := fun σ h =>
    let ⟨x, u, o⟩ := homogeneous_system_of_integral_extension _ _ _ _ _ c D.mem σ h; ⟨x, u, (l1 g).2.1 (affine_lie_morphism_of_torsion_fixed x u).1.1 h.1 ((affine_lie_morphism_of_torsion_fixed x u).2.trans o.2.symm)⟩
  have weighted_projectors_mul_inverse : ∀ γ ∈ Λ, real_matrix_condition D.L D.y₀ γ := fun γ h => let ⟨_, _, t⟩ := (lam.1 γ).1 h; (((lv D 3).1 γ).1 t.1).1
  have affine_relation_system_and : ∀ γ ∈ Λ, ∀ x ∈ D.X, arithmeticAction_1 γ x ∈ D.X := fun γ h x u => (weighted_projectors_mul_inverse γ h).2.le ⟨x, u, rfl⟩
  have key : ∀ E ⊆ D.X, exists_simple_lie_algebra_realization D.X τ (SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (τ '' E)) = mem_of_iterate_smul_relation Λ E := fun E h => Set.ext fun x => by
    constructor
    · rintro ⟨u, δ, d, _, ⟨y, v, rfl⟩, e⟩
      obtain ⟨γ, t⟩ := lam.2 δ d y (h v) x u e
      have l := (lam.1 γ).2 ⟨δ, d, t⟩
      exact ⟨γ, l, y, v, Sym_100.B.mul_vec_injective c ((affine_lie_morphism_of_torsion_fixed x u).2.symm.trans ((congrArg SiegelGeometry.complex_of_rooted_direction_system (e.trans (t.2 y (h v)).symm)).trans
        (affine_lie_morphism_of_torsion_fixed _ (affine_relation_system_and γ l y (h v))).2))⟩
    · rintro ⟨γ, l, y, v, rfl⟩
      obtain ⟨δ, d, t⟩ := (lam.1 γ).1 l
      exact ⟨affine_relation_system_and γ l y (h v), δ, d, _, ⟨y, v, rfl⟩, t.2 y (h v)⟩
  have im : ∀ 𝔨 ≤ c.transfer_derivation_bounds, ∀ U, (∀ σ x, c.LocalAutomorphismCompatibility σ x → (σ ∈ SiegelGeometry.exists_uniform_specialization_bounds 𝔨 ↔ x ∈ exists_uniform_specialization_bounds D.L D.y₀ U)) → τ '' exists_uniform_specialization_bounds D.L D.y₀ U = SiegelGeometry.exists_uniform_specialization_bounds 𝔨 :=
    fun 𝔨 l U k => Subset.antisymm (image_subset_iff.2 fun x u => (k _ x (affine_lie_morphism_of_torsion_fixed x u.1)).2 u) fun σ u => by
      obtain ⟨x, v, rfl⟩ := on σ (bounded_arithmetic_theta_mono_congr_1 l u)
      exact ⟨x, (k _ x (affine_lie_morphism_of_torsion_fixed x v)).1 u, rfl⟩
  have hS : SiegelGeometry.dyadic_derivation_condition (trace_span_of_paired_scalars g M) (SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds)) := ⟨_, ⟨_, frame_residual.1⟩, rfl⟩
  have row_state_condition : ∀ x ∈ D.X, τ x ∈ SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds) := fun x u => subgroup_image_eq_orbit exists_square_decomposition_of_quartic _ (affine_lie_morphism_of_torsion_fixed x u).1
  have sp : ∀ Y, dyadic_derivation_condition D.L D.y₀ Λ Y ↔ ∃ T, SiegelGeometry.dyadic_derivation_condition (trace_span_of_paired_scalars g M) T ∧ T ⊆ SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds) ∧ Y = exists_simple_lie_algebra_realization D.X τ T := by
    refine fun Y => ⟨fun ⟨U, s, n, e⟩ => ?_, fun ⟨T, t1, t2, e⟩ => ?_⟩
    · obtain ⟨𝔨, l, k⟩ := x1 U s
      have i := im 𝔨 l U k
      exact ⟨_, ⟨𝔨, i ▸ n.image τ, rfl⟩, fun _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, bounded_arithmetic_theta_mono_congr_1 l v, e⟩,
        e.trans ((key _ (sep_subset _ _)).symm.trans (congrArg (fun E => exists_simple_lie_algebra_realization D.X τ (SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) E)) i))⟩
    · obtain ⟨𝔨, l, n, rfl⟩ := exists_nonzero_specialization_factor f exists_affine_fourth_power_repr coordinate_bound_of_growth L (Sym_100.B.valuation_bound_of_canonical_data exists_affine_fourth_power_repr frame_residual) t1 t2
      obtain ⟨U, s, k⟩ := deformed_anticommutator 𝔨 l n
      rw [← im 𝔨 l U k] at n e
      exact ⟨U, s, n.of_image, e.trans (key _ (sep_subset _ _))⟩
  have le : ∀ Z Z', SiegelGeometry.Closed_1 (level_function_space M) Z → SiegelGeometry.Closed_1 (level_function_space M) Z' → Z ⊆ SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds) →
      exists_simple_lie_algebra_realization D.X τ Z ⊆ exists_simple_lie_algebra_realization D.X τ Z' → Z ⊆ Z' := fun Z Z' z z' u v σ h => by
    obtain ⟨s, s1, y, mixed_anticommutator_eq_scaled_delta, rfl⟩ := u h
    obtain ⟨x, t, rfl⟩ := on y mixed_anticommutator_eq_scaled_delta
    exact (inv Z' z').subset ⟨s, s1, _, (v ⟨t, (inv Z z).subset ⟨s⁻¹, inv_mem s1, _, h, (inverse_action_action exists_square_decomposition_of_quartic s mixed_anticommutator_eq_scaled_delta.1).symm⟩⟩).2, rfl⟩
  have cS := closed_iff_separated_by_functions.1 (s0.1 _ hS).1
  generalize SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds) = S at *
  have mk : ∀ T : Set (DifferentialGeneratingSystem D.L D.y₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm_1 D.L D.y₀ Λ k f) →
      SiegelGeometry.Closed_1 (level_function_space M) {σ ∈ S | ∀ f ∈ T, σ ∈ SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (τ '' projective_line_zero_count D f)} ∧
      exists_simple_lie_algebra_realization D.X τ {σ ∈ S | ∀ f ∈ T, σ ∈ SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (τ '' projective_line_zero_count D f)} =
        {J ∈ prime_quotient_substitution_relations D.L D.y₀ | ∀ f ∈ T, ∀ B, IntegralDifferentialBasis D.L D.y₀ J B → f B = 0} := fun T t => by
    have z : ∀ f ∈ T, exists_simple_lie_algebra_realization D.X τ (SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (τ '' projective_line_zero_count D f)) = projective_line_zero_count D f := fun f u => (t f u).elim fun _ k =>
      (key _ (sep_subset _ _)).trans (projective_zero_count_invariant weighted_projectors_mul_inverse k)
    refine ⟨closed_iff_separated_by_functions.2 ⟨(sep_subset _ _).trans cS.1, fun σ u n => ?_⟩, Set.ext fun x => and_congr_right fun u =>
      ⟨fun v f i => ((z f i).le ⟨u, v.2 f i⟩).2, fun v => ⟨row_state_condition x u, fun f i => ((z f i).ge ⟨u, v f i⟩).2⟩⟩⟩
    by_cases s : σ ∈ S
    · obtain ⟨f, i, j⟩ := not_forall₂.1 fun v => n ⟨s, v⟩
      obtain ⟨k, q⟩ := t f i
      exact ((closed_iff_separated_by_functions.1 (off k f q).1).2 σ u j).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y (r.2 f i)⟩
    · exact (cS.2 σ u s).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y r.1⟩
  rintro V ⟨T₀, t₀, e₀⟩
  refine ⟨(exists_polynomial_family_bound no (mk T₀ t₀).1).elim fun b k => ⟨_, (congrArg (CutOutInWeight_1 D.L D.y₀ Λ (w b)) ((mk T₀ t₀).2.trans e₀.symm)).mp (iterated_directional_deriv b _ k)⟩,
    fun δ ⟨T, t, e⟩ => ?_⟩
  clear e₀
  obtain ⟨v1, v2⟩ := mk T fun f u => (t f u).imp fun _ k => k.2
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := integral_coordinate_specialization δ _ (sep_subset _ _) ⟨v1, fun Y y s n => by
    obtain ⟨f, i, j⟩ := not_forall₂.1 fun v : ∀ f ∈ T, Y ⊆ SiegelGeometry.mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (τ '' projective_line_zero_count D f) => n fun σ u => ⟨s u, fun f i => v f i u⟩
    obtain ⟨k, l, q⟩ := t f i
    exact ((off k f q).2 Y y s j).imp fun Θ v => ⟨singular_etale_chart_mono (map_tensor_action_1 l) v.1, v.2.1, fun σ u => v.2.2 σ ⟨u.1, u.2.2 f i⟩⟩⟩
  have i := symplectic_similitude_product_transport (X := D.X) (τ := τ) (SubspaceDivisorData := Closed_1 D.L D.y₀ Λ) (h_arg_5772 := SiegelGeometry.Closed_1 (level_function_space M)) (S := S) (fun Z z => (exists_polynomial_family_bound no z).elim fun b k => (iterated_directional_deriv b Z k).imp fun _ u =>
    ⟨fun f i => (u.1 f i).imp fun _ k => k.2, u.2⟩) (fun Y ⟨T, t, e⟩ => ⟨_, (mk T t).1, sep_subset _ _, (mk T t).2.trans e.symm⟩)
    le no.empty no.union sp hS (fun T t => (s0.1 T t).1) s0.2 (f.symplectic_shift _ _ _ no).2.2.2.1 v1 (sep_subset _ _)
  rw [v2, ← e] at i
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans (wl _))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, iterated_directional_deriv _ W (map_ring_bifiltration_exp_mul_exp W u), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩

end PolynomialMethods.B.PolynomialDifferentiation_1
