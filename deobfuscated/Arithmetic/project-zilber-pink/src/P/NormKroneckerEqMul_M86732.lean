import P.ExistsFixedTripotentOfIdempotent_M64916
import P.GeneratedLeOfSubset_M15673
import P.ExistsNearbyValueWithBoundedFinset_M50068

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.RationalBoxApproximation
open Matrix finite_scale_index Set is_admissible_matrix.subfield_descent
open PeriodDomainRepresentation hiding up
open SiegelGeometry.F (exists_valuation_comparison_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem norm_kronecker_eq_mul {P Q : ℕ → Prop} (h : SiegelGeometry.ThresholdIndexedPath P) (k : SiegelGeometry.ThresholdIndexedPath Q) : SiegelGeometry.ThresholdIndexedPath fun M => P M ∧ Q M :=
  let ⟨a, a0, h⟩ := h; let ⟨b, exi_122, k⟩ := k
  ⟨a * b, mul_pos a0 exi_122, fun M m d => ⟨h M m (dvd_of_mul_right_dvd d), k M m (dvd_of_mul_left_dvd d)⟩⟩
theorem optional_place_transition (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (power_growth_estimate_of_le_pow : SiegelGeometry.F.complex_binary_matrix) (le_pow_of_exponent_le : SiegelGeometry.F.zilber_pink_height_bound_8) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (tr : is_admissible_matrix.analytic_derivative_condition_23) (mu : is_admissible_matrix.matrix_submodule_hypothesis) : integral_polynomial_implication_and_descent := by
  rintro - - l1 wei_121 emb h_loc_9589 aut zero_free_polydisc_iff_ring_bifiltration grp analytic_estimate_of_local_identity homogeneous_pullback_vanishing exists_nonzero_specialization_factor geometric_reduction_of_coordinate_realization mod alg ⟨S, zp⟩ n D μ₀ Γ p a
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := norm_kronecker_eq_mul (norm_kronecker_eq_mul (norm_kronecker_eq_mul (wei_121 g) (grp n D μ₀ p g r B 𝔲 e)) (norm_kronecker_eq_mul (analytic_estimate_of_local_identity g) (homogeneous_pullback_vanishing g)))
    (norm_kronecker_eq_mul (norm_kronecker_eq_mul (norm_kronecker_eq_mul (geometric_reduction_of_coordinate_realization S g) (mod g)) (norm_kronecker_eq_mul (alg g) (zp g))) (mu g))
  have ad_cube_apply_eq_ad_apply := dvd_mul_right 3 M
  obtain ⟨⟨⟨wei_121, Γ₀, gp⟩, analytic_estimate_of_local_identity, homogeneous_pullback_vanishing⟩, ⟨⟨geometric_reduction_of_coordinate_realization, mod⟩, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.auxiliary_polynomial_substitution_1.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) ad_cube_apply_eq_ad_apply).1
  have gen := (wei_121 r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs).2
  replace analytic_estimate_of_local_identity := analytic_estimate_of_local_identity r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace homogeneous_pullback_vanishing := homogeneous_pullback_vanishing r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨_, -, geometric_reduction_of_coordinate_realization⟩ := geometric_reduction_of_coordinate_realization r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B
  obtain ⟨⟨𝒯, dyadic_quadratic_valuation_bound⟩, par⟩ := mod r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B
  beta_reduce at analytic_estimate_of_local_identity homogeneous_pullback_vanishing alg zp
  generalize exists_generators_with_coordinate_ratios 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen analytic_estimate_of_local_identity homogeneous_pullback_vanishing geometric_reduction_of_coordinate_realization dyadic_quadratic_valuation_bound par alg zp
  clear wei_121 mod mu bs h
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := l1 g r B
  replace l1 := l1 𝔲 e.auxiliary_polynomial_substitution_1.1
  obtain ⟨d1, d2, d3, analytic_complexity_bound⟩ := h_loc_9589 n D μ₀ p g r B 𝔲 e
  have no := (exists_bounded_integer_kernel_generators _ _ _ _ _ dyadic_quadratic_valuation_bound).1
  have m : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have valuation_bound_polynomial_eval : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, SiegelGeometry.HomogeneousEliminationData (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have total_degree_X_and_coeff_le_one : ∀ 𝓕, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) 𝓕 (prime_quotient_substitution_relations D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family fun μ => θ (e.σ μ)) W → SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀) W := fun W c =>
    ((zero_free_polydisc_iff_ring_bifiltration _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨analytic_estimate_of_local_identity W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (total_degree_X_and_coeff_le_one _)).le ⟨x, combine_coordinate_families c u, q⟩
      (mem_of_closed_of_elimination c (combine_coordinate_families c u) v ((valuation_bound_polynomial_eval _ (combine_coordinate_families c u) _ v).2 q)).2 u) fun x u => ⟨x, u, eqv_refl x⟩⟩
  have ul : ∀ {W Z}, W ⊆ prime_quotient_substitution_relations D μ₀ → SiegelGeometry.F.Closed_1 (B.X r) (exists_valuation_comparison_family θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (mem_of_closed_of_elimination c (m x (s u)) t q).2 (h x u)
  have lattice_span_locus_mono : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  have weight_sequence_element_2 : ∀ U, AbelianUniformizationData_1 D U → ∀ μ ∈ exists_uniform_specialization_bounds D μ₀ U, up (B.X r) θ e.σ (exists_uniform_specialization_bounds D μ₀ U) = mem_of_iterate_smul_relation (3 * M) (analytic_sequence_of_auxiliary_hypotheses (e.root_system_element U) (e.σ μ)) := fun U u μ v => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := d3 U u.1 μ v
    have c := (geometric_reduction_of_coordinate_realization.sub _ ⟨_, _, shifted_commutator_sandwich_eq_zero, mul_106 u.2, rfl⟩).1.1
    refine Subset.antisymm (ul (fun _ x => x.1) c fun x t => mem_orbit_closure_of_mem (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.ge ⟨x, t, rfl⟩)) fun T t => ?_
    obtain ⟨γ, b, δ, b', _, z, q⟩ := id t
    obtain ⟨x, y, rfl⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection.le z
    exact ⟨combine_coordinate_families c t, x, y, (par _ (m x y.1) _ (combine_coordinate_families c t)).2 ⟨γ, b, δ, b', _, ((exists_square_decomposition_of_quartic _ _).2 (l1 _ (m x y.1)).2.1).1, q⟩⟩
  have sU : ∀ U, AbelianUniformizationData_1 D U → (exists_uniform_specialization_bounds D μ₀ U).Nonempty → is_subalgebra_orbit_image (3 * M) 𝔲 (up (B.X r) θ e.σ (exists_uniform_specialization_bounds D μ₀ U)) := fun U u ⟨μ, v⟩ =>
    ⟨_, _, (d3 U u.1 μ v).1, (d3 U u.1 μ v).2.1 u.2, weight_sequence_element_2 U u μ v⟩
  have sum_vanishes_iff_on_uniqueness_sets : exists_uniform_specialization_bounds D μ₀ ⊤ = prime_quotient_substitution_relations D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun _ => trivial
  have h_loc_15320 : AbelianUniformizationData_1 D ⊤ := ⟨fun _ _ _ _ => trivial, le_top⟩
  have m0 : μ₀ ∈ exists_uniform_specialization_bounds D μ₀ ⊤ := sum_vanishes_iff_on_uniqueness_sets.ge (mem_connectedComponentIn p)
  have sY := sum_vanishes_iff_on_uniqueness_sets ▸ sU ⊤ h_loc_15320 ⟨_, m0⟩
  have unit_of_sub_mem_nonunits := fun {W} c => closed_lift_of_closed (geometric_reduction_of_coordinate_realization.sub _ sY).1.1 (homogeneous_pullback_vanishing W c)
  have mu := fun {W} c {x} => map_mem_up_iff m (homogeneous_pullback_vanishing W c) (p := x)
  have dyadic_weighted_fiber_estimate : ∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ₀) W → {x ∈ prime_quotient_substitution_relations D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨combine_coordinate_families c h, (mu c (combine_coordinate_families c h)).2 h⟩⟩
  have := @lie_102
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (SiegelGeometry.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (SiegelGeometry.upper_half_plane_relation (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (SiegelGeometry.upper_half_plane_relation (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  obtain ⟨bracket_quadratic_form_le, -, eva_104, definable_exists_finite_coefficient_data⟩ := tr _ _ _ (filtered_piece_le_homogeneous_image D μ₀ Γ₀) (dyadic_derivation_condition D μ₀ Γ₀) _ _ _ (up (B.X r) θ e.σ) no
    (differential_continuity_condition.ControlledDifferentialFactorization.exists_local_analytic_factorization (is_subalgebra_orbit_image := is_subalgebra_orbit_image (3 * M) 𝔲) (fun V v 𝒵 => gen V 𝒵 v) ((countable_range fun l : B.L r => mem_of_iterate_smul_relation (3 * M) {z | SmallRangeSequence l z}).mono (by
      rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((exists_square_decomposition_of_quartic l x).1 h).2).symm⟩)) (fun S h => (geometric_reduction_of_coordinate_realization.sub S h).1) fun x u => ⟨_, geometric_reduction_of_coordinate_realization.least x u⟩)
    ⟨⊤, h_loc_15320.1, le_top, ⟨_, m0⟩, by rw [sum_vanishes_iff_on_uniqueness_sets, hl _ (total_degree_X_and_coeff_le_one _)]⟩
    (fun W W₁ => by ext T; simp only [is_admissible_matrix.subfield_descent.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [is_admissible_matrix.subfield_descent.up]) ⟨fun W c => ⟨unit_of_sub_mem_nonunits c, lattice_span_locus_mono (combine_coordinate_families c)⟩, fun W c W₁ c₁ e => by rw [← dyadic_weighted_fiber_estimate W c, e, dyadic_weighted_fiber_estimate W₁ c₁],
      fun W' c => ⟨_, cl _ (exists_prime_le_of_derivative_det_not_mem m c.1), up_preimage_eq m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (exists_prime_le_of_derivative_det_not_mem m (no.union _ _ (unit_of_sub_mem_nonunits c) (unit_of_sub_mem_nonunits c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [dyadic_weighted_fiber_estimate W c, dyadic_weighted_fiber_estimate W₁ c₁] at this)
    (by simpa using cl _ (exists_prime_le_of_derivative_det_not_mem m no.empty)) fun Z => ⟨fun h => ⟨(exists_nonzero_specialization_factor _ D μ₀ p Γ₀ Z gp.1 h).1, by
      have c := combine_coordinate_families (exists_nonzero_specialization_factor _ D μ₀ p Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      have s := sU U ⟨u, u'⟩ t
      rwa [Subset.antisymm (ul c (geometric_reduction_of_coordinate_realization.sub _ s).1.1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (valuation_bound_polynomial_eval _ q.1.1 _ (c v)).2 q.2⟩)
        (lattice_span_locus_mono fun x v => ⟨x, v, eqv_refl x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (exists_uniform_specialization_bounds D μ₀ U)) ''
        {U | AbelianUniformizationData_1 D U ∧ (exists_uniform_specialization_bounds D μ₀ U).Nonempty ∧ exists_uniform_specialization_bounds D μ₀ U ⊆ Z}) (geometric_reduction_of_coordinate_realization.sub _ s).1 ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (geometric_reduction_of_coordinate_realization.sub _ (sU U u.1 u.2.1)).1.1) fun T ⟨t, x, v, q⟩ => by
          have w := l1 _ (m x (combine_coordinate_families c v))
          obtain ⟨U, u, u', k⟩ := analytic_complexity_bound _ x (combine_coordinate_families c v) w.1 le_sup_right
          have i := k.ge ⟨combine_coordinate_families c v, (((exists_square_decomposition_of_quartic _ _).1 w.1).2 _).2 w.1⟩
          exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, i⟩, fun y z => (mu c z.1).1 ((geometric_reduction_of_coordinate_realization.least _ (m x (combine_coordinate_families c v))).2 ⟨s, (mu c (combine_coordinate_families c v)).2 v⟩
            (mem_orbit_closure_of_mem (k.le z).2))⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t, Subset.antisymm (fun x v => (q ((mu c (combine_coordinate_families c v)).2 v)).2.imp fun y z => ⟨z.1, (valuation_bound_polynomial_eval _ z.1.1 _ (combine_coordinate_families c v)).1 z.2⟩)
        fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine fin aut zero_free_polydisc_iff_ring_bifiltration p n1 power_growth_estimate_of_le_pow le_pow_of_exponent_le exists_nonzero_specialization_factor gp.1 a bracket_quadratic_form_le (fun V v 𝒵 map_zeta_ratio_inv_action determinant_product_equations_of_fintype u => ?_) (definable_exists_finite_coefficient_data fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨unit_of_sub_mem_nonunits v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (combine_coordinate_families v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (exists_prime_le_of_derivative_det_not_mem m y)) (cl _ (exists_prime_le_of_derivative_det_not_mem m y')) fun x t => (s ((mu v.1 (combine_coordinate_families v.1 t)).2 t)).imp
        (And.intro (combine_coordinate_families v.1 t)) (And.intro (combine_coordinate_families v.1 t))).imp (fun h => ul (combine_coordinate_families v.1) y fun x t => (h t).2)
        fun h => ul (combine_coordinate_families v.1) y' fun x t => (h t).2⟩ (map_zeta_ratio_inv_action.image _) (forall_mem_image.2 fun Z z => unit_of_sub_mem_nonunits (determinant_product_equations_of_fintype Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (determinant_product_equations_of_fintype Z z) (combine_coordinate_families v.1 t)).1 (q ((mu v.1 (combine_coordinate_families v.1 t)).2 t))⟩
  · have := (alg _ _ ((exists_square_decomposition_of_quartic _ _).1 (d3 ⊤ h_loc_15320.1 _ m0).1).1 ((d3 ⊤ h_loc_15320.1 _ m0).2.1 le_top)).2
    rw [← weight_sequence_element_2 ⊤ h_loc_15320 _ m0, sum_vanishes_iff_on_uniqueness_sets, d1, d2] at this
    rw [eva_104, ← this, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ (geometric_reduction_of_coordinate_realization.sub _ sY).1).1
theorem exists_box_of_constructible (a : EmbeddingWeightHypotheses) : integral_polynomial_implication_and_descent := optional_place_transition a.G.f.symplectic_shift a.G.f.integral_extension_condition_13 a.G.f.group_condition_1 a.G.f.siegel_finiteness a.k.analytic_differential_condition_74 a.b.admissible_submodule_condition_1

end ArithmeticMatrix.RationalBoxApproximation
