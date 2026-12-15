import P.HomogeneousEliminationOfMap_M12175
import P.FieldTowerPolynomialCriterion_M77839

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
open finite_scale_index PolynomialMethods.K PolynomialMethods.AckermannBounds_1 Matrix finite_scale_index.polynomial_differential_condition_15.K finite_scale_index.is_adjoint_weight_basis.PolynomialRelations_8 finite_scale_index.is_adjoint_weight_basis.Int_101
open SiegelGeometry (HomogeneousEliminationData)
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over TaggedMatrixPreservation rational_matrix_bound_2 differential_anticommutes_with_action)
variable {D : IsHypersurfacePresentation} {t α : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {B B' N M k k' : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ}
def WittCoordinateLift (t : transform_compatible D.n ℚ) (B : ℕ) (y : complex_coordinate_condition D.n ℝ) : Prop := ∃ l, polynomial_differentiation_condition_1.AffineLieMorphism D B t l ∧ aeval_eq_zero_iff_of_prime_relation l y = y ∧ W.GermExpressionBound D B y
def SubexponentialWeightedAction (M k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := D.OrthogonalTripotentDecomposition M k f ∧ ∃ y ∈ D.X, f y ≠ 0
theorem WittCoordinateLift.mono (h : WittCoordinateLift t B y) (l : B ≤ B') : WittCoordinateLift t B' y := h.imp fun _ u => ⟨affine_lie_morphism_mono_1 u.1 l, u.2.1, germ_bound_of_dvd u.2.2 l⟩
theorem WittCoordinateLift.pow_mul_mem_of_span_mul_le (h : WittCoordinateLift t B y) : y ∈ D.X := h.elim fun _ u => u.2.2.1.1
theorem WittCoordinateLift.aeval_preserves_congruence (gp : polynomial_differentiation_condition_1.prime_power_residue_ring) (a : D.OrderedFamilyIso D α) (m : bifiltration_and_deriv_compatibility_of_over α ∈ W.BoundedCentralizerWitness D) (d : rational_matrix_bound_2 N α) (d' : rational_matrix_bound_2 N α⁻¹) (h : WittCoordinateLift t B y) (l : N * B ≤ B')
    (l' : B * N ^ 2 * N ≤ B') : WittCoordinateLift t B' (aeval_eq_zero_iff_of_prime_relation α y) := by
  obtain ⟨u, ⟨β, ⟨evr_100, blm_100, def_100⟩, e⟩, e', s⟩ := h
  have i := mul_eq_one_comm.1 (ordered_iso_mul_inv a)
  exact ⟨α * u * α⁻¹, ⟨α * β, ⟨ordered_family_iso_mul_1 a evr_100, (congrArg (· ∈ W.BoundedCentralizerWitness D) (L.matrix_transform_mul_1 α β)).mpr (((gp D).2.2.1 _ m).2.2 _ blm_100),
    matrix_condition_mono (det_den_mul_1 d def_100) l⟩, by rw [mul_assoc, ← mul_assoc α⁻¹, i, one_mul, mul_assoc, e, mul_assoc]⟩,
    by rw [← rational_action_mul, mul_assoc, i, mul_one, rational_action_mul, e'], germ_bound_of_dvd (germ_expression_bound_transform a d d' s) l'⟩
theorem SubexponentialWeightedAction.mul (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (h : SubexponentialWeightedAction M k f) (h' : SubexponentialWeightedAction M k' g) : SubexponentialWeightedAction M (k + k') fun y => f y * g y := ⟨tripotent_decomposition_mul h.1 h'.1, by_contra fun n =>
  (det_pow_mul_prod_det_eq exists_integral_commutator_expansion h.1.1.1 h'.1.1.1 fun y m => by_contra fun z => n ⟨y, m, z⟩).elim (fun u => h.2.elim fun y m => m.2 (u y m.1))
    fun u => h'.2.elim fun y m => m.2 (u y m.1)⟩
theorem tripotent_decomposition_sub (h : D.OrthogonalTripotentDecomposition M k f) (h' : D.OrthogonalTripotentDecomposition M k g) : D.OrthogonalTripotentDecomposition M k fun y => f y - g y :=
  ⟨(analytic_on_complex_ball.P.intertwining_condition D).sub_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem tagged_matrix_preservation_mono {w r : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (E : TaggedMatrixPreservation D M w z B) (l : B ≤ B') : TaggedMatrixPreservation D M w z B' :=
  ⟨⟨E.pos.1, E.pos.2.1, E.pos.2.2.1, E.pos.2.2.2.1, E.pos.2.2.2.2.trans l⟩, E.exists_valuation_comparison_family, E.sep, E.scalar_eq_zero_of_tangent_relation, E.int, fun M' k n f a b c =>
    (E.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), E.homogeneous_dehomogenization_bound, E.exists_nilpotent_stabilizer, E.valuation_bound_of_matrix_estimates⟩
theorem factorial_mul_entry_integral (h : IteratedIdealBounds B α) : rational_matrix_bound_2 B.factorial α := ⟨_, B.factorial_pos, le_rfl, fun i j =>
  Nat.dvd_factorial (α i j).den_pos ((box_parametrization_principle.arithmetic_valuation_condition_holds B _ (ValuedSubfields_1.dependent_map (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1⟩
theorem exists_polynomial_of_unit_derivative {F : ℕ → ℕ} (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 B) : ∃ s : Sc, (∀ j, s.arithmetic_function_family_of_intertwining j = F^[j] B) ∧ (∀ j, F (s.arithmetic_function_family_of_intertwining j) = s.arithmetic_function_family_of_intertwining (j + 1)) ∧
    ∀ i j k, k ≤ 9 * i → A k (s.arithmetic_function_family_of_intertwining j) ≤ s.arithmetic_function_family_of_intertwining (i + j) := ⟨product_coordinate_model_of_automorphic_norm g b, fun _ => rfl, fun j => ((product_coordinate_model_of_automorphic_norm g b).resolution_step_of_smooth j).symm, fun i j _ h =>
  (generated_subring_le g h _).trans_eq (Function.iterate_add_apply F i j B).symm⟩

theorem associated_valuation : polynomial_specialization_condition_16 := fun exists_integral_commutator_expansion gp iso scalar_of_preserves_annihilator etale_solution_iff polynomial_generation_condition_holds exists_bounded_automorphy_factor_1 polynomial_relation_of_matrix_continuity intermediate_valuation_at_scale F g D R Q ⟨t, Z⟩ B hB M L => by
  have lv : ∀ {M b}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → polynomial_differentiation_condition_1.Sig_100 D (D.norm_kronecker_eq_mul M) b := fun p d i => ⟨(field_tower_polynomial_criterion p d).1, (field_tower_polynomial_criterion p d).2.1, (field_tower_polynomial_criterion p d).2.2.trans i⟩
  have sum_mul_map_sub_sum : ∀ b, B ≤ b → ∀ {M k k' f V}, 0 < M → 3 ∣ M → M ^ D.n ^ 2 ≤ b → k + k' ≤ b → D.OrthogonalTripotentDecomposition M k f → SubexponentialWeightedAction M k' V →
      (∀ y, WittCoordinateLift t (F b) y ∧ V y ≠ 0 → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun b hb M k k' f V p d i transfer_of_algebraic_independent_images a v h =>
    (det_pow_mul_prod_det_eq exists_integral_commutator_expansion a.1.1 v.1.1.1 ((Z b (le_trans hB hb)).1 _ _ transfer_of_algebraic_independent_images _ (lv p d i) (filtered_section_one_iff.2 (tripotent_decomposition_mul a v.1)) fun l y m e s =>
      mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => h y ⟨⟨l, m, e, s⟩, n⟩))).resolve_right fun n => v.2.elim fun y m => m.2 (n y m.1)
  obtain ⟨w, em, adjoint_conjugate_bracket_coordinates⟩ := (Z B hB).2 M L
  obtain ⟨s₀, e₀, h_arg_4327, -⟩ := exists_polynomial_of_unit_derivative g (le_trans Q.sd.1 hB)
  have b₀ : ∀ j, B ≤ s₀.arithmetic_function_family_of_intertwining j := fun j => (e₀ 0).ge.trans s₀.up
  obtain ⟨r, z, u, v, li, sp, k, n, p⟩ := adjoint_conjugate_bracket_coordinates (F (s₀.arithmetic_function_family_of_intertwining 3)) ((b₀ _).trans_eq (h_arg_4327 3).symm)
  have E := em r z li sp
  refine ⟨w, r, z, tagged_matrix_preservation_mono E (((e₀ 1).ge.trans s₀.up).trans_eq (e₀ 99)), fun B' hB' y cm => ?_⟩
  obtain ⟨s, e, exists_injective_matrix_extension, uniform_bound_self_adjoint_integral_matrix⟩ := exists_polynomial_of_unit_derivative g (le_trans Q.sd.1 (le_trans hB hB'))
  have is_semisimple_ad_of_commuting : ∀ j, s₀.arithmetic_function_family_of_intertwining j ≤ s.arithmetic_function_family_of_intertwining j := fun j => (e₀ j).trans_le ((g.mono.iterate j hB').trans_eq (e j).symm)
  have b : ∀ j, B ≤ s.arithmetic_function_family_of_intertwining j := fun j => (b₀ j).trans (is_semisimple_ad_of_commuting j)
  have norm_leading_coeff_mul_le : R ≤ B' := le_trans hB hB'
  obtain ⟨α, a1, a2, N⟩ := intermediate_valuation_at_scale D B' y ⟨le_trans Q.sd.1 norm_leading_coeff_mul_le, ⟨Q.sd.2.1.1.trans norm_leading_coeff_mul_le, fun i j k => (Q.sd.2.1.2 i j k).trans (Nat.cast_le.2 norm_leading_coeff_mul_le)⟩,
    fun i => is_dependent_over_set_mono_1 (Q.sd.2.2 i) norm_leading_coeff_mul_le⟩ cm
  have : ScaleDominates s (A 20 B') 3 := ⟨(generated_subring_le g (n := 3) (by omega) B').trans_eq (e 3).symm⟩
  obtain ⟨q, j, q0, ql, eventually_eq_of_equal_invariants, hs⟩ := exists_bounded_automorphy_factor_1 D α _ N.1.1 (factorial_mul_entry_integral a1) (factorial_mul_entry_integral a2)
  have mv : ∀ {x}, WittCoordinateLift t (F (s.arithmetic_function_family_of_intertwining 17)) x → WittCoordinateLift t (s.arithmetic_function_family_of_intertwining 21) x ∧ WittCoordinateLift t (s.arithmetic_function_family_of_intertwining 21) (aeval_eq_zero_iff_of_prime_relation α x) := fun h => by
    rw [exists_injective_matrix_extension] at h
    exact ⟨h.mono s.up, h.aeval_preserves_congruence gp N.1.1 N.2.1 (factorial_mul_entry_integral a1) (factorial_mul_entry_integral a2) (o097893 s _ _) (o097893 s _ _)⟩
  have : ScaleDominates s q 5 := ⟨ql.trans (o097893 s _ _)⟩
  have n₀ : ScaleDominates s₀ D.n 0 := ⟨Q.sd.2.1.1.trans (le_trans hB (b₀ 0))⟩
  have m₀ : ScaleDominates s₀ M 0 := ⟨L.2.2.trans (b₀ 0)⟩
  have : ScaleDominates s D.n 0 := ⟨n₀.le.trans (is_semisimple_ad_of_commuting 0)⟩
  have : ScaleDominates s (differential_anticommutes_with_action D) 0 := ⟨differential_index_le_dimension.trans (o097893 s _ _)⟩
  have : ScaleDominates s M 0 := ⟨m₀.le.trans (is_semisimple_ad_of_commuting 0)⟩
  have L₁ : Ari_100 (M * q) (s.arithmetic_function_family_of_intertwining 6) := ⟨mul_pos L.1 q0, L.2.1.mul_right q, o097893 s _ _⟩
  obtain ⟨w₁, em₁, h_arg_5788⟩ := (Z _ (le_trans hB (b 6))).2 _ L₁
  obtain ⟨r₁, z₁, u₁, v₁, h_arg_9835, h_arg_4776, k₁, n₁, p₁⟩ := h_arg_5788 (s.arithmetic_function_family_of_intertwining 21) s.up
  obtain ⟨r', z', u', v', h_loc_8641, h_exists_141, k', n', p'⟩ := adjoint_conjugate_bracket_coordinates (s.arithmetic_function_family_of_intertwining 21) (b 21)
  have E₁ := em₁ _ _ h_arg_9835 h_arg_4776
  have E' := em _ _ h_loc_8641 h_exists_141
  replace n : SubexponentialWeightedAction M u v := ⟨filtered_section_one_iff.1 n.1, n.2⟩
  replace n' : SubexponentialWeightedAction M u' v' := ⟨filtered_section_one_iff.1 n'.1, n'.2⟩
  replace n₁ : SubexponentialWeightedAction (M * q) u₁ v₁ := ⟨filtered_section_one_iff.1 n₁.1, n₁.2⟩
  replace p : ∀ x, WittCoordinateLift t (F (s₀.arithmetic_function_family_of_intertwining 3)) x → v x ≠ 0 → EventuallyRingHom (s.arithmetic_function_family_of_intertwining 22) (z x) := fun x ⟨l, c⟩ h =>
    eventually_ring_hom_mono (p l x c.1 c.2.1 c.2.2 h) (by rw [h_arg_4327, h_arg_4327]; exact (is_semisimple_ad_of_commuting _).trans s.up)
  replace p' : ∀ x, WittCoordinateLift t (s.arithmetic_function_family_of_intertwining 21) x → v' x ≠ 0 → EventuallyRingHom (s.arithmetic_function_family_of_intertwining 22) (z' x) := fun x ⟨l, c⟩ h => eventually_ring_hom_mono (p' l x c.1 c.2.1 c.2.2 h) (exists_injective_matrix_extension 21).le
  replace p₁ : ∀ x, WittCoordinateLift t (s.arithmetic_function_family_of_intertwining 21) x → v₁ x ≠ 0 → EventuallyRingHom (s.arithmetic_function_family_of_intertwining 22) (z₁ x) := fun x ⟨l, c⟩ h => eventually_ring_hom_mono (p₁ l x c.1 c.2.1 c.2.2 h) (exists_injective_matrix_extension 21).le
  clear em em₁ adjoint_conjugate_bracket_coordinates h_arg_5788 Z h_arg_9835 h_arg_4776 li
  have f₀ : ∀ {x}, x ≤ F B → ScaleDominates s₀ x 1 ∧ ScaleDominates s x 1 := fun h => ⟨⟨h.trans (e₀ 1).ge⟩, ⟨(h.trans (e₀ 1).ge).trans (is_semisimple_ad_of_commuting 1)⟩⟩
  obtain ⟨⟨_, _⟩, ⟨-, _⟩, ⟨-, _⟩, ⟨_, -⟩, _, _⟩ := And.intro (f₀ (le_of_add_le_left E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right
    E.pos.2.2.2.2)) (And.intro (f₀ (le_of_add_le_right E'.pos.2.2.2.2)) (And.intro (f₀ k) (f₀ k'))))
  have : ScaleDominates s w₁ 7 := ⟨(le_of_add_le_left E₁.pos.2.2.2.2).trans (exists_injective_matrix_extension 6).le⟩
  have : ScaleDominates s r₁ 7 := ⟨(le_of_add_le_right E₁.pos.2.2.2.2).trans (exists_injective_matrix_extension 6).le⟩
  have : ScaleDominates s u₁ 7 := ⟨k₁.trans (exists_injective_matrix_extension 6).le⟩
  have affine_relation_system_and : ∀ x ∈ D.X, aeval_eq_zero_iff_of_prime_relation α x ∈ D.X := N.1.1.2.2.2
  have hy : y ∈ D.X := cm.1.1
  have dependent_pair_germ_bound : ∀ x ∈ D.X, HomogeneousEliminationData (z' (aeval_eq_zero_iff_of_prime_relation α x)) (j x ^ w • z' (aeval_eq_zero_iff_of_prime_relation α x)) := fun x hx => ⟨_, pow_ne_zero _ (eventually_eq_of_equal_invariants x hx), rfl⟩
  obtain ⟨derivative_transformed_section, fx⟩ := polynomial_relation_of_matrix_continuity D M w r' z' (fun x => j x ^ w • z' (aeval_eq_zero_iff_of_prime_relation α x)) _ _ _ _ z₁ _ α y hy E' E₁ N (dvd_mul_right _ _) ⟨fun i => (hs M w _ (E'.exists_valuation_comparison_family i)).1, fun k f h => by
    obtain ⟨G, g1, g2⟩ := (hs _ _ f h).2
    obtain ⟨C, hC⟩ := (transcendence_data_of_level_multiple E' (mul_pos L₁.1 q0) ((dvd_mul_right _ _).mul_right _)).2 k G g1
    refine ⟨C, fun x hx => ?_⟩
    rw [g2 x hx, norm_mul, norm_smul, mul_pow, norm_pow, norm_pow, ← pow_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC _ (affine_relation_system_and x hx)) (by positivity)⟩ dependent_pair_germ_bound
  obtain ⟨nz, ind, -⟩ := etale_solution_iff D _ _ _ _ L₁.1 L₁.2.1 (Nat.add_pos_left E₁.pos.2.2.2.1 _) derivative_transformed_section
  have V : SubexponentialWeightedAction (M * q) (u₁ + (u' + u')) fun x => v₁ x * (v' x * (j x ^ u' * v' (aeval_eq_zero_iff_of_prime_relation α x))) :=
    n₁.mul exists_integral_commutator_expansion (SubexponentialWeightedAction.mul exists_integral_commutator_expansion ⟨orthogonal_decomposition_of_dvd n'.1 (dvd_mul_right _ _), n'.2⟩ ⟨(hs M u' _ n'.1).1, n'.2.elim fun x m =>
      have c : aeval_eq_zero_iff_of_prime_relation α⁻¹ x ∈ D.X := (ordered_family_iso_inv N.1.1).2.2.2 x m.1
      ⟨_, c, mul_ne_zero (pow_ne_zero _ (eventually_eq_of_equal_invariants _ c)) (by
        rw [← rational_action_mul, ordered_iso_mul_inv N.1.1, show aeval_eq_zero_iff_of_prime_relation 1 x = x from (congrArg (· *ᵥ x) finite_scale_index.L.trace_ratio_one).trans (one_mulVec x)]; exact m.2)⟩⟩)
  have bounded_polynomial_projection := polynomial_generation_condition_holds D (D.norm_kronecker_eq_mul (M * q)) _ _ _ (s.arithmetic_function_family_of_intertwining 9) (s.arithmetic_function_family_of_intertwining 14) (s.arithmetic_function_family_of_intertwining 23) {x | WittCoordinateLift t (F (s.arithmetic_function_family_of_intertwining 17)) x ∧ v₁ x * (v' x * (j x ^ u' * v' (aeval_eq_zero_iff_of_prime_relation α x))) ≠ 0}
    (fun _ h => h.1.pow_mul_mem_of_span_mul_le) (s.definable_vector_combination _) (o097893 s _ _) s.up (o097893 s _ _) (fun i => filtered_section_one_iff.2 (derivative_transformed_section.1 i))
    (fun k n f c d => (Q.dim (s.arithmetic_function_family_of_intertwining 8) (le_trans hB (b 8)) _ k n f (lv L₁.1 L₁.2.1 (o097893 s _ _)) c d).trans_eq (by rw [exists_injective_matrix_extension])) ind
    (fun x h => have c := right_ne_zero_of_mul h.2
      eventually_ring_hom_mono (eventual_bound_triple_product (s.definable_vector_combination 22) (nz x h.1.pow_mul_mem_of_span_mul_le) (p₁ x (mv h.1).1 (left_ne_zero_of_mul h.2)) (p' x (mv h.1).1 (left_ne_zero_of_mul c))
        (homogeneous_elimination_of_map (p' _ (mv h.1).2 (right_ne_zero_of_mul (right_ne_zero_of_mul c))) (dependent_pair_germ_bound x h.1.pow_mul_mem_of_span_mul_le))) (uniform_bound_self_adjoint_integral_matrix 1 22 1 (by omega)))
    fun i hi f c h => have : ScaleDominates s i 14 := ⟨hi⟩
      sum_mul_map_sub_sum (s.arithmetic_function_family_of_intertwining 17) (b 17) L₁.1 L₁.2.1 (o097893 s _ _) (o097893 s _ _) (filtered_section_one_iff.1 c) V h
  have ay : EventuallyRingHom (s.arithmetic_function_family_of_intertwining 26) (z' y) := eventually_ring_hom_mono (bounded_pair_of_isolated_product (s.definable_vector_combination 24) (o097893 s _ _) (o097893 s _ _) iso (P.expression_bound_condition_mono bounded_polynomial_projection (uniform_bound_self_adjoint_integral_matrix 1 23 1 (by omega))) (ne_zero_of_order_eq_one E₁ hy) (ne_zero_of_order_eq_one E' hy)
    fun c₁ c bracket_quadratic_form_le q => ⟨lattice_comparison_of_point hy (homogeneous_equivalence_triple_product bracket_quadratic_form_le q (field_range_le_of_ratios_generate (zero_free_polydisc_iff_ring_bifiltration (dependent_pair_germ_bound y hy)) (N.2.2.1.symm ▸ q))), fx c₁ c bracket_quadratic_form_le q⟩) (uniform_bound_self_adjoint_integral_matrix 2 24 16 (by omega))
  clear bounded_polynomial_projection fx derivative_transformed_section V nz ind
  choose L₀ hL using fun i => h_exists_141.2 _ (E.exists_valuation_comparison_family i)
  replace hL : ∀ x ∈ D.X, z x = of L₀ *ᵥ z' x := fun x hx => funext fun i => hL i x hx
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := exists_bounded_matrix_realizing_relation (S := {x | WittCoordinateLift t (F (s₀.arithmetic_function_family_of_intertwining 3)) x ∧ v x * v' x ≠ 0}) (s.definable_vector_combination 22) (o097893 s _ _) (o097893 s _ _)
    (fun x h => ⟨p x h.1 (left_ne_zero_of_mul h.2), p' x (h.1.mono (by rw [h_arg_4327]; exact (is_semisimple_ad_of_commuting _).trans s.up)) (right_ne_zero_of_mul h.2)⟩)
    (fun h => ne_zero_of_order_eq_one E hy (by rw [hL y hy, h, zero_mulVec])) fun x h => hL x h.1.pow_mul_mem_of_span_mul_le
  have exists_common_period_mod_ideal : ∀ i, D.OrthogonalTripotentDecomposition M w fun x => (T *ᵥ z' x) i := fun i => tripotent_decomposition_sum Finset.univ fun l _ => tripotent_decomposition_const_mul_1 (T i l) (E'.exists_valuation_comparison_family l)
  obtain ⟨τ, hτ⟩ := scalar_of_preserves_annihilator D _ _ w r (fun x => T *ᵥ z' x) z (field_tower_polynomial_criterion L.1 L.2.1) (fun i => ⟨filtered_section_one_iff.2 (exists_common_period_mod_ideal i), filtered_section_one_iff.2 (E.exists_valuation_comparison_family i)⟩)
    ⟨E.pos.2.2.2.1, fun i f h => is_adjoint_weight_basis.analytic_line_restriction.entry_le_of_scaled_matrix (E.int 3 i f three_pos h)⟩ fun x hx i l => sub_eq_zero.1
      (sum_mul_map_sub_sum (s₀.arithmetic_function_family_of_intertwining 3) (b₀ 3) L.1 L.2.1 (o097893 s₀ _ _) (o097893 s₀ _ _) (tripotent_decomposition_sub (tripotent_decomposition_mul (exists_common_period_mod_ideal i) (E.exists_valuation_comparison_family l)) (tripotent_decomposition_mul (exists_common_period_mod_ideal l) (E.exists_valuation_comparison_family i))) (n.mul exists_integral_commutator_expansion n')
        (fun x h => sub_eq_zero.2 (matrix_submodule_bound_combined x h i l)) x hx)
  have pa : HomogeneousEliminationData (z y) (T *ᵥ z' y) := ⟨τ, fun h => t1 (Matrix.ext fun i => Fintype.linearIndependent_iff.1 h_loc_8641 (T i) (funext fun x => by
    have := congrFun (hτ x x.2) i
    rw [h, zero_smul] at this
    exact (Finset.sum_apply _ _ _).trans this)), hτ y hy⟩
  exact eventually_ring_hom_mono (homogeneous_elimination_of_map (eventual_bound_mul_vec (s.definable_vector_combination 26) (o097893 s _ _) (fun i => is_dependent_over_set_mono_1 (t2 i) ((uniform_bound_self_adjoint_integral_matrix 1 22 4 (by omega)).trans s.up)) ay (exists_factorial_unit_bound pa (ne_zero_of_order_eq_one E hy))) (zero_free_polydisc_iff_ring_bifiltration pa))
    (((uniform_bound_self_adjoint_integral_matrix 1 26 1 (by omega)).trans s.up).trans_eq (e 99))

end PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition
