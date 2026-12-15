import P.TraceSumMulOfCommute_M37372
import P.PeriodSpaceHeightBound_M45829
import P.ExistsUniformValuationBoundOfIsAlgebra_M88452

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.has_prescribed_valuation_weights_1
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial
open SiegelGeometry.F (exists_valuation_comparison_family)
open differentiable_function_integral_estimate (FiniteMatrixPresentation EquivariantFiltrationFamily)
open PolynomialMethods (A)

theorem initial_filtration_closed {P κ : Type} {Y : Set P} {θ : P → κ → ℂ} {R : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : FiniteMatrixPresentation R 𝒢) :
    SiegelGeometry.F.Closed_1 Y (exists_valuation_comparison_family θ) (EquivariantFiltrationFamily Y θ 𝒢 0) := by
  refine ⟨(fun F p => aeval (Sum.elim 0 (θ p)) F) '' 𝒢, Set.forall_mem_image.2 fun F m => ?_,
    Set.ext fun p => and_congr_right' ⟨fun i _ ⟨F, m, e⟩ => (congrFun e p).symm.trans (i F m), fun i F m => i _ ⟨F, m, rfl⟩⟩⟩
  obtain ⟨k, i⟩ := (h F m).2
  rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
  refine ⟨k, _, ((show F.IsHomogeneous k from i).rename_isHomogeneous (f := Sum.elim Fin.elim0 id)).map (algebraMap ℤ ℂ), fun _ => trivial,
    funext fun p => ?_⟩
  rw [eval_map, eval₂_rename, aeval_def]
  exact congrArg (F.eval₂ _ ·) (funext (Sum.rec (·.elim0) fun _ => rfl))
theorem polynomial_bound_of_embedding_weights_1 (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (t : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (am : valued_extension_condition_7) (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (p1 : SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) (exists_uniform_valuation_bound_of_is_algebraic : PolynomialMethods.U.auxiliary_coefficient_polynomial) (exists_ring_maps_with_nilpotent_images : level_change_dimension_condition) (lm : separating_level_coordinates_of_base) (base_bound_of_witness : descent_polynomial_specialization_condition_1)
    (eventually_residue_span_bound : arithmetic_family_specialization_condition) (S : DerivationEmbeddingInvariance) (zp : even_theta_generation S) : even_theta_polynomial_condition S := fun g r M B h => by
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := h.mod
  obtain ⟨b₀, d⟩ := theta_family_bound_dim fx local_congruence_of_intertwining (top a t l1 h)
  have k : ∀ j, ∃ h_arg_2979 h_exists_141, TupleClosureAxioms (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M)) (is_subalgebra_orbit_image M ⊥) (period_function_space_2 M ⊥) j ((g + r) ^ 2 + B.E.n) h_arg_2979 h_exists_141 ∧ ∀ R, ∃ c,
      ∀ 𝒢, FiniteMatrixPresentation R 𝒢 → coordinate_lift_condition (integral_matrix_relation_1.elimination_ideal j (B.X r)) (integral_matrix_relation_1.exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M))) h_arg_2979 c
        (EquivariantFiltrationFamily (integral_matrix_relation_1.elimination_ideal j (B.X r)) (integral_matrix_relation_1.exists_uniform_valuation_bound_of_is_algebraic (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := fun j => by
    obtain ⟨E, e, p, -⟩ := exists_uniform_valuation_bound_of_is_algebraic B.D j
    obtain ⟨B', rfl⟩ := am (g * j) E
    obtain ⟨M₀, m0, z⟩ := is_admissible_matrix.ThresholdIndexedPath.eve_100 (lm (g * j)) (zp (g * j))
    have m := Nat.mul_pos h.norm_kronecker_eq_mul.1 m0
    have ad_cube_apply_eq_ad_apply := h.norm_kronecker_eq_mul.2.1.mul_right M₀
    obtain ⟨h', z⟩ := z (M * M₀) m (dvd_mul_left _ _)
    replace h' := h' ad_cube_apply_eq_ad_apply (r * j) B' _ _ _ ((S.C B'.D).base _ m ad_cube_apply_eq_ad_apply).1
    obtain ⟨c, h_arg_1246, g_of_lefschetz_and_symmetric_operators⟩ := h'.norm_kronecker_eq_mul.2.2.1
    obtain ⟨⟨h_arg_1630, dyadic_quadratic_valuation_bound⟩, -⟩ := a.b.finite_index_condition_24 _ (r * j) _ c h_arg_1246 g_of_lefschetz_and_symmetric_operators
    obtain ⟨𝒟, ε, -, q⟩ := differentiable_function_integral_estimate.subfield_descent.etale_matrix_lifting a.l.module_condition_1 (a.b.adm_100 _ _ _ c h_arg_1246 g_of_lefschetz_and_symmetric_operators) dyadic_quadratic_valuation_bound
    have u : exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (B := B') 𝒟.θ ((S.C B'.D).θ (M * M₀))) = exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co (M * M₀)) ((S.C B'.D).θ (M * M₀))) :=
      is_admissible_matrix.period_block_projection.weighted_eval_image (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B'.D).θ (M * M₀) x.2 i.2) (q x.1 i.1)) _
    replace z : SiegelGeometry.F.witt_lift_matrix_differential_condition (B'.X (r * j)) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B'.D).θ (M * M₀)))) (is_subalgebra_orbit_image (M * M₀) ⊥) := z (r * j) ⊥ 𝒟 ad_cube_apply_eq_ad_apply B'
    rw [u] at z
    obtain ⟨h_arg_12331, exists_projective_image_data⟩ := h'.mod
    obtain ⟨h_arg_10979, exists_uniform_theta_exponent⟩ := integral_matrix_relation_1.exists_projective_image_witness local_congruence_of_intertwining j
    obtain ⟨x1, deformed_anticommutator⟩ := base_bound_of_witness g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h'
    refine ⟨_, _, x1, fun R => ?_⟩
    choose! ω o using fun 𝒢 (i : FiniteMatrixPresentation R 𝒢) => exists_orbit_parameter_of_finite (is_subalgebra_orbit_image := polynomial_locus_condition_3 e M) fx exists_uniform_theta_exponent (((finite_orbit_parameters fx exists_projective_image_data z
      ((exists_ring_maps_with_nilpotent_images g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h').1 _ (initial_filtration_closed i))).image (exi_145 e M)).subset fun W w =>
        (deformed_anticommutator _ W (initial_filtration_closed i) w).imp fun _ v => ⟨v.1, v.2.symm⟩)
    obtain ⟨s, -, v⟩ := is_admissible_matrix.period_block_projection.box (Fin 0 ⊕ (Fin j → is_admissible_matrix.is_admissible_complex_matrix g r M × Fin ((S.C B.D).r M))) R
    obtain ⟨c, l⟩ := (s.finite_toSet.finite_subsets.image ω).bddAbove
    exact ⟨c, fun 𝒢 i => polynomial_condition_mono (o 𝒢 i) (l ⟨𝒢, fun F m => v F ⟨(p1 _ F R _ (i F m).1).1, fun μ => by
      exact_mod_cast (p1 _ F R _ (i F m).1).2 μ⟩, rfl⟩)⟩
  choose h_arg_2979 h_exists_141 k c k' using k
  obtain ⟨b, evr_100, blm_100, def_100, par_102⟩ : ∃ b, PolynomialMethods.ContainsSpecialLinear_1 b ∧ Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M × Fin ((S.C B.D).r M)) ≤ b ∧ b₀ ≤ b ∧ (g + r) ^ 2 + B.E.n ≤ b :=
    (((Filter.eventually_ge_atTop 65536).and ((Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      (Filter.eventually_ge_atTop _))))).exists
  obtain ⟨C, c1, c2⟩ : ∃ C : ℕ → ℕ, Monotone C ∧ ∀ R j, j ≤ R → c j R ≤ C R := ⟨_, (partialSups fun R => partialSups (c · R) R).monotone,
    fun R j l => (le_partialSups_of_le (c · R) l).trans (le_partialSups (fun R => partialSups (c · R) R) R)⟩
  have am : ∀ k, Monotone (A k) := (ack_mono_right 6).iterate
  have f1 : Monotone fun d => A 3 (C (A 3 (d + b)) + d + b) := fun x z l =>
    am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3 (Nat.add_le_add_right l b))) l) b)
  refine ⟨_, fun x z l => f1.iterate _ (Nat.add_le_add_right l b), trace_sum_mul_of_commute fx _ _ _ _ 𝒯 _ b _ local_congruence_of_intertwining (top a t l1 h) evr_100 blm_100 (differentiable_function_integral_estimate.A.theta_family_bound.mono d def_100) f1
    (fun x => (stage_bound_mono_1 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))) (eventually_residue_span_bound _ _ _ _ 𝒯 _ _ b C local_congruence_of_intertwining (orbit_image_height_bound a t l1 h) (period_space_height_bound a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) evr_100 blm_100 c1 fun R j l => ⟨h_arg_2979 j, h_exists_141 j, ⟨(k j).sub, (k j).lie_102,
        fun Y Z p ist_101 ite_101 T ite_102 fou_104 => ((k j).up Y Z p ist_101 ite_101 T ite_102 fou_104).imp fun _ v => ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 par_102) le_rfl)⟩,
          (k j).low⟩, fun 𝒢 i => polynomial_condition_mono (k' j R 𝒢 i) (c2 R j l)⟩)⟩
end ArithmeticAlgebra.has_prescribed_valuation_weights_1
