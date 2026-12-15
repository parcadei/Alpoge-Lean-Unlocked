import P.ConjugateProjectorIntertwining_M95955
import P.ExistsMapOfProjectiveRelations_M75138
import P.GradedFractionGenerators_M58596

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data closed_subset_cone GeneralPosition_1)
open SiegelGeometry.F (exists_valuation_comparison_family NoetherianHeightHypotheses zilber_pink_height_bound_2)

structure RationalMatrixAlgebraConditions : Prop where
  n1 : SiegelGeometry.F.exists_symplectic_action_with_shift
  shifted_commutator_sandwich_eq_zero : SiegelGeometry.F.coordinate_field
  mul_106 : SiegelGeometry.F.projective_image_homogenization_principle
  exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture
  ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1
  p2 : SiegelGeometry.F.BinaryPolynomial_1
  projection_eq_of_bracket_eq_zero : SiegelGeometry.F.finite_place_chordal_distance_properties
  transpose_mul_form_eq_form_mul : SiegelGeometry.F.height_condition_finitely_generated_subfield
  mul_vec_mem : SiegelGeometry.F.is_admissible_complex_tuple
  tr : SiegelGeometry.F.monomial_parameter_count_condition
  weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13
  a2 : SiegelGeometry.F.complex_automorphism_orbit_laws
  lv : F.CanonicalHeights_1
  count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy
  polynomial_continuity_2 : F.polynomial_continuity_condition_17
  lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2
  polynomial_matrix_data_5 : F.small_range_lie_subspace_laws
  lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36
  polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4
  t0 : F.extension_polynomial_atlas_condition
  ch : N.analytic_matrix_condition_17
  bounded_aeval_int : absolute_value_hypothesis
  al : alg_of_size_of_invariant_siegel_quot
  symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover
  re : valuation_reduction_principle
  separating_coordinates_smul : unlikely_intersection_height_bound
  spec : special_locus_height_condition
  reindex_sigma_of_admissible : paired_indices_of_signed_level_realization
  ho : analytic_differential_condition_7
  zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15
  fr : weighted_irreducibility_automorphism_condition
  exists_valuation_comparison_family : dehomogenization_coeff_spec_1
  sp : valuative_field_condition_2
  nu : finite_fiber_closure
  finite_condition_of_analytic_bounds : fib_100.analytic_polynomial_bounds
  cont_diff_at_smul_fderiv_apply : fib_100.stabilizer_lift_compatibility
  weighted_monomial_mem : fib_100.tagged_matrix_inverse_separation_condition

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {is_subalgebra_orbit_image : Set A → Prop} {V W S : Set A} (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (n : NoetherianHeightHypotheses X 𝓕)
theorem derivation_defect_eq_dim_sub (s : is_subalgebra_orbit_image S) (l : W ⊆ S) : SiegelGeometry.F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image W ≤ SiegelGeometry.F.dim X 𝓕 S - SiegelGeometry.F.dim X 𝓕 W :=
  sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (Exists.intro S ⟨s, l, rfl⟩))) _
include n1 n
theorem bounded_arithmetic_theta_mono (l : W ⊆ V) : SiegelGeometry.F.dim X 𝓕 W ≤ SiegelGeometry.F.dim X 𝓕 V := (n1 _ _ _ n).2.2.2.1 _ _ l
theorem derivation_eighth_power_sum (a : SiegelGeometry.F.matrix_domain_condition X 𝓕 W) (b : SiegelGeometry.F.matrix_domain_condition X 𝓕 V) (l : W ⊆ V) (d : SiegelGeometry.F.dim X 𝓕 V ≤ SiegelGeometry.F.dim X 𝓕 W) :
    W = V := by_contra fun z => d.not_gt (((n1 _ _ _ n).2.2.2.2 W a).2 V b (l.ssubset_of_ne z))
theorem defect_eq_dim_sub_of_is_least (h : IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} S) : SiegelGeometry.F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image W = SiegelGeometry.F.dim X 𝓕 S - SiegelGeometry.F.dim X 𝓕 W :=
  congrArg (fun m : ℕ => (m : ℤ) - _) (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun _ ⟨_, a, b, e⟩ => e ▸ bounded_arithmetic_theta_mono n1 n (h.2 ⟨a, b⟩)⟩)
theorem exists_orbit_with_local_defect (w : SiegelGeometry.F.matrix_domain_condition X 𝓕 W) (l : W ⊆ V) :
    ∃ Y, SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V Y ∧ W ⊆ Y ∧ SiegelGeometry.F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image Y ≤ SiegelGeometry.F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image W := by
  obtain ⟨Y, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (s := SiegelGeometry.F.dim X 𝓕 '' {Y | SiegelGeometry.F.matrix_domain_condition X 𝓕 Y ∧ Y ⊆ V ∧ W ⊆ Y ∧
    SiegelGeometry.F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image Y ≤ SiegelGeometry.F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image W}) ⟨_, W, ⟨w, l, subset_rfl, le_rfl⟩, rfl⟩
    ⟨_, forall_mem_image.2 fun Y y => bounded_arithmetic_theta_mono n1 n y.2.1⟩
  refine ⟨Y, ⟨a, b, fun Z z u v => d.trans_lt (not_le.1 fun t => ?_)⟩, c, d⟩
  exact (((n1 _ _ _ n).2.2.2.2 Y a).2 Z z u).not_ge (e ▸ le_csSup ⟨_, forall_mem_image.2 fun Y y => bounded_arithmetic_theta_mono n1 n y.2.1⟩
    ⟨Z, ⟨z, v, c.trans u.1, t⟩, rfl⟩)
theorem exists_common_exceptional_integer (v : SiegelGeometry.F.matrix_domain_condition X 𝓕 V) (f : {W | SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W}.Finite) : ∃ Z, SiegelGeometry.F.Closed_1 X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ W, SiegelGeometry.F.matrix_domain_condition X 𝓕 W → W ⊆ V → ¬ W ⊆ Z → SiegelGeometry.F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image V ≤ SiegelGeometry.F.local_derivation_defect X 𝓕 is_subalgebra_orbit_image W := by
  obtain ⟨a, b⟩ := (n1 _ _ _ n).2.2.1 _ (f.inter_of_left {W | W ≠ V}) fun _ u => u.1.1.1
  refine ⟨_, a, fun u => ?_, fun W w l z => ?_⟩
  · obtain ⟨Y, y, u⟩ := b V v u
    exact y.2 (y.1.2.1.antisymm u)
  · obtain ⟨Y, y, c, d⟩ := exists_orbit_with_local_defect n1 n (is_subalgebra_orbit_image := is_subalgebra_orbit_image) w l
    exact (by_contra fun t => z (subset_sUnion_of_subset _ _ c ⟨y, t⟩) : Y = V) ▸ d
end

structure Ari_100 (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n)) (𝓕 : Set (complex_coordinate_condition D.n ℝ → ℂ)) : Prop where
  ar : is_arithmetic_subgroup D.L D.y₀ Γ
  g1 : Γ ≤ D.norm_kronecker_eq_mul 1
  e : Closed_1 D.L D.y₀ Γ = SiegelGeometry.F.Closed_1 D.X 𝓕
  cl : ∀ W, SiegelGeometry.F.Closed_1 D.X 𝓕 W ↔ SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W ∧ mem_of_iterate_smul_relation Γ W = W
  n : NoetherianHeightHypotheses D.X 𝓕
  gen : GeneralPosition_1 D.X 𝓕
  affine_lie_morphism_of_torsion_fixed : ∀ U y, D.lie_subspace_compatible U y → SiegelGeometry.F.matrix_domain_condition D.X 𝓕 (mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U y)) ∧ SiegelGeometry.F.dim D.X 𝓕 (mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U y)) = D.dyadic_quadratic_valuation_bound U y

variable {D : IsHypersurfacePresentation} {Γ : Subgroup (matrix_transformation_group D.n)} {𝓕 𝓕' : Set (complex_coordinate_condition D.n ℝ → ℂ)} {V W S : Set (complex_coordinate_condition D.n ℝ)} {p : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n}
theorem Ari_100.congr (h : Ari_100 D Γ 𝓕) (c : ∀ W, SiegelGeometry.F.Closed_1 D.X 𝓕' W ↔ SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W ∧ mem_of_iterate_smul_relation Γ W = W) : Ari_100 D Γ 𝓕' := by
  have e : SiegelGeometry.F.Closed_1 D.X 𝓕 = SiegelGeometry.F.Closed_1 D.X 𝓕' := funext fun W => propext ((h.cl W).trans (c W).symm)
  obtain ⟨a, b, d, -, ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩, g, l⟩ := h
  unfold SiegelGeometry.F.exists_convex_interpolation_data SiegelGeometry.F.matrix_domain_condition at eight_mul_sq_le_add_three_cube
  unfold GeneralPosition_1 SiegelGeometry.F.matrix_domain_condition at g
  unfold SiegelGeometry.F.dim SiegelGeometry.F.exists_convex_interpolation_data SiegelGeometry.F.matrix_domain_condition at l
  rw [e] at d n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube g l
  exact ⟨a, b, d, c, ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩, g, l⟩
theorem field_tower_polynomial_criterion (v : RationalMatrixAlgebraConditions) (ar : is_arithmetic_subgroup D.L D.y₀ Γ) : Ari_100 D Γ (finite_closure_of_mul_sub_mul D Γ) := by
  obtain ⟨r, θ, 𝒯, B⟩ := v.bounded_aeval_int D 3 three_pos dvd_rfl
  obtain ⟨Λ, g1, exi_119, le, iterate_bound_of_small_index, nm, c, c', n0, n, gen, sp, e⟩ := exists_map_of_projective_relations v.n1 v.exists_bounded_integer_kernel_generators v.p2 v.lv v.symplectic_comparison_of_auxiliary_bounds v.reindex_sigma_of_admissible v.ho v.zero_free_polydisc_iff_ring_bifiltration v.exists_valuation_comparison_family v.sp B ar
  refine ⟨ar, g1, e, (v.zero_free_polydisc_iff_ring_bifiltration D Γ g1).2.1, ⟨(c'.cl _).2 ⟨n.empty, differential_continuity_condition.ControlledDifferentialFactorization.lattice_span_saturation_empty⟩, fun Y Z y z => (c'.cl _).2
    ⟨n.union _ _ ((c'.cl _).1 y).1 ((c'.cl _).1 z).1, by rw [differential_continuity_condition.ControlledDifferentialFactorization.lattice_span_saturation_union, ((c'.cl _).1 y).2, ((c'.cl _).1 z).2]⟩,
    fun 𝒞 a b => n.wf 𝒞 a fun Y y => ((c'.cl _).1 (b Y y)).1, ?_⟩, fun V w 𝒵 a b u => ?_, fun U y u => ?_⟩
  · rw [differential_continuity_condition.ControlledDifferentialFactorization.interpolation_data_congr c'.cl v.n1 n c'.act c'.definable_of_prime_presentations (differential_continuity_condition.ControlledDifferentialFactorization.orbit_subset_of_invariant c'.act subset_rfl)]
    exact n.bdd
  · obtain ⟨Y, y, rfl⟩ := differential_continuity_condition.ControlledDifferentialFactorization.exists_ambient_component c'.cl v.n1 n c'.act c'.definable_of_prime_presentations w
    obtain ⟨Z, z, l⟩ := gen Y y 𝒵 a (fun Z z => ((c'.cl _).1 (b Z z)).1)
      ((differential_continuity_condition.ControlledDifferentialFactorization.subset_lattice_closure c'.act (closed_subset_cone y.1)).trans u)
    exact ⟨Z, z, (differential_continuity_condition.ControlledDifferentialFactorization.lattice_span_value_mono l).trans ((c'.cl _).1 (b Z z)).2.le⟩
  · have a := c'.fg_adjoin_and_is_transcendence_basis (sp U y u)
    have b := differential_continuity_condition.ControlledDifferentialFactorization.dim_saturation_eq c'.cl v.n1 n c'.act c'.definable_of_prime_presentations (sp U y u)
    rw [← differential_continuity_condition.ControlledDifferentialFactorization.dim_saturation_eq c.cl v.n1 n c.act c.definable_of_prime_presentations (sp U y u), subgroup_image_eq_orbit, subgroup_image_eq_orbit, relation_closure_subset le, relation_closure_subset iterate_bound_of_small_index,
      (v.al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2] at b
    rw [subgroup_image_eq_orbit, relation_closure_subset le] at a
    exact ⟨a, b⟩
theorem exists_uniform_integral_span_bound (lv : F.CanonicalHeights_1) (f : coordinate_expansion_condition D 1 Γ) : is_arithmetic_subgroup D.L D.y₀ Γ := by
  have := f.2
  refine ⟨fun _ g => algebraic_adjoin_of_dimension_gap lv (f.1 g), _, finite_range fun a : D.norm_kronecker_eq_mul 1 ⧸ Γ.subgroupOf (D.norm_kronecker_eq_mul 1) => a.out.1, fun γ g => ?_⟩
  obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.norm_kronecker_eq_mul 1)) ⟨γ, mem_unit_bound_of_transformation lv g⟩
  exact ⟨_, ⟨_, congrArg Subtype.val e⟩, by simpa using Γ.inv_mem ρ.2⟩
theorem arithmetic_family_of_base (v : RationalMatrixAlgebraConditions) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : Ari_100 D (D.norm_kronecker_eq_mul 3) (exists_valuation_comparison_family θ) :=
  (field_tower_polynomial_criterion v (exists_uniform_integral_span_bound v.lv ((v.reindex_sigma_of_admissible D).1 3 three_pos))).congr (v.symplectic_comparison_of_auxiliary_bounds D 3 _ θ 𝒯 three_pos dvd_rfl B)

instance : Countable (RootCorootAxioms D.n) := Function.Surjective.countable
  (f := fun s : Finset (complex_coordinate_condition D.n ℚ) => Submodule.span ℚ (s : Set (complex_coordinate_condition D.n ℚ))) fun U => IsNoetherian.noetherian U
theorem orbit_locus_mono (l : W ⊆ V) : mem_of_iterate_smul_relation Γ W ⊆ mem_of_iterate_smul_relation Γ V := fun _ ⟨γ, g, x, u, e⟩ => ⟨γ, g, x, l u, e⟩
theorem period_domain_image_eq {γ} (g : γ ∈ Γ) (W : Set (complex_coordinate_condition D.n ℝ)) : mem_of_iterate_smul_relation Γ (arithmeticAction_1 γ '' W) = mem_of_iterate_smul_relation Γ W := Subset.antisymm
  (by rintro _ ⟨δ, d, _, ⟨x, u, rfl⟩, rfl⟩; exact ⟨_, mul_mem d g, x, u, (matrix_mul_action_eq_comp_apply _ _ x).symm⟩)
  (by rintro _ ⟨δ, d, x, u, rfl⟩; exact ⟨_, mul_mem d (inv_mem g), _, ⟨x, u, rfl⟩, by rw [matrix_mul_action_eq_comp_apply, inverse_action_action]⟩)
theorem eq_zero_of_mem_bot_residue {n : ℕ} : derivation_residue_set (⊥ : RootCorootAxioms n) = ⊥ := eq_bot_iff.2 (L.mul_vec_mem_of_generators.2 fun x u => by
  rw [(Submodule.mem_bot ℚ).1 u]; exact funext fun _ => Rat.cast_zero)
theorem bot_lie_subspace_properties (u : p ∈ D.X) : D.lie_subspace_compatible ⊥ p ∧ D.analytic_sequence_of_auxiliary_hypotheses ⊥ p = {p} ∧ D.dyadic_quadratic_valuation_bound ⊥ p = 0 :=
  ⟨⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl, fun x v => by
    rw [(Submodule.mem_bot ℝ).1 (eq_zero_of_mem_bot_residue.le (L.rational_cast_mem_real_span v)), mulVec_zero]; exact zero_mem _⟩,
  Set.ext fun x => ⟨fun a => sub_eq_zero.1 (eq_zero_of_mem_bot_residue.le a.2), fun a => by rw [show x = p from a]; exact ⟨u, by simp⟩⟩,
  by rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, eq_zero_of_mem_bot_residue, bot_inf_eq, finrank_bot]⟩
theorem sandwiched_adjoint_mem {U' : RootCorootAxioms D.n} (l : U ≤ U') : D.dyadic_quadratic_valuation_bound U p ≤ D.dyadic_quadratic_valuation_bound U' p :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (L.derivation_residue_set_le_iff.2 l)))
theorem transform_subobject_le_lie (h : D.SmallRangeSequence U p) : D.subobject_of_weighted_submodule p ≤ U := sInf_le h.2
theorem valuative_field_condition_of_matrix_bounds (h : D.SmallRangeSequence U p) : dyadic_derivation_condition D.L D.y₀ Γ (mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U p)) :=
  ⟨U, h.2.1, ⟨p, h.1, h.2.2⟩, congrArg (mem_of_iterate_smul_relation Γ) (small_range_sequence_spec h).2.symm⟩
theorem conjugate_projector_eq : conjugate_projector_intertwining D.L D.y₀ Γ = fun U y => mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U y) := funext fun _ => funext fun _ => Set.ext fun _ =>
  ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩

namespace Ari_100
variable (h : Ari_100 D Γ 𝓕)
include h
theorem exi_104 (w : SiegelGeometry.F.Closed_1 D.X 𝓕 W) {γ} (g : γ ∈ Γ) (u : p ∈ W) : arithmeticAction_1 γ p ∈ W := saturation_eq_self_iff.1 ((h.cl W).1 w).2 γ g p u
theorem iterate_subset_of_closed (w : SiegelGeometry.F.Closed_1 D.X 𝓕 W) (l : V ⊆ W) : mem_of_iterate_smul_relation Γ V ⊆ W := (orbit_locus_mono l).trans ((h.cl W).1 w).2.le
theorem field_range_le_of_ratios_generate (u : p ∈ D.X) : SiegelGeometry.F.matrix_domain_condition D.X 𝓕 (mem_of_iterate_smul_relation Γ {p}) ∧ SiegelGeometry.F.dim D.X 𝓕 (mem_of_iterate_smul_relation Γ {p}) = 0 := by
  have := h.affine_lie_morphism_of_torsion_fixed ⊥ p (bot_lie_subspace_properties u).1
  rwa [(bot_lie_subspace_properties u).2.1, (bot_lie_subspace_properties u).2.2] at this
theorem opt (zp : matrix_differential_hypothesis_1) : SiegelGeometry.F.witt_lift_matrix_differential_condition D.X 𝓕 (dyadic_derivation_condition D.L D.y₀ Γ) := by
  have := (zp D.n D.L D.y₀ Γ D.mem h.ar).2.1
  unfold domain_pair_condition local_derivation_defect dim exists_convex_interpolation_data matrix_domain_condition at this
  rw [h.e] at this
  exact this
variable (v : RationalMatrixAlgebraConditions)
include v
theorem local_fields_at_chart_center (s : dyadic_derivation_condition D.L D.y₀ Γ S) (u : p ∈ S) : ∃ U, D.SmallRangeSequence U p ∧ S = mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses U p) := by
  obtain ⟨U, a, -, rfl⟩ := s
  obtain ⟨γ, g, x, t, rfl⟩ := u
  obtain ⟨U', a', e⟩ := specialization_bounds_eq v.lv (h.g1 g) a
  have b : D.SmallRangeSequence U' (arithmeticAction_1 γ x) := let k := e.le ⟨x, t, rfl⟩; ⟨k.1, a', k.2⟩
  exact ⟨U', b, by rw [← (small_range_sequence_spec b).2, ← e, period_domain_image_eq g]; rfl⟩
theorem exists_local_analytic_factorization (u : p ∈ D.X) : IsLeast {S | dyadic_derivation_condition D.L D.y₀ Γ S ∧ p ∈ S} (mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses (D.subobject_of_weighted_submodule p) p)) :=
  ⟨⟨valuative_field_condition_of_matrix_bounds (L.small_range_sequence_of_det u), subset_group_saturation _ _ (mem_analytic_sequence_of_transform (L.lie_compatible_of_small_range (L.small_range_sequence_of_det u)))⟩, fun _ s =>
    let ⟨_, a, e⟩ := h.local_fields_at_chart_center v s.1 s.2; e ▸ orbit_locus_mono fun _ t => ⟨t.1, L.derivation_residue_set_le_iff.2 (transform_subobject_le_lie a) t.2⟩⟩
theorem snd : zilber_pink_height_bound_2 D.X 𝓕 (dyadic_derivation_condition D.L D.y₀ Γ) := differential_continuity_condition.ControlledDifferentialFactorization.exists_local_analytic_factorization h.gen
  ((countable_range fun U => mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm)
  (fun _ s => let ⟨_, _, ⟨_, b⟩, e⟩ := id s; let ⟨U, a, e⟩ := h.local_fields_at_chart_center v s (e.ge (subset_group_saturation _ _ b)); e ▸ (h.affine_lie_morphism_of_torsion_fixed U _ (L.lie_compatible_of_small_range a)).1)
  fun _ u => ⟨_, h.exists_local_analytic_factorization v u⟩
theorem linearized_chart_bound (s : dyadic_derivation_condition D.L D.y₀ Γ S) (u : p ∈ S) : D.sd p ≤ SiegelGeometry.F.dim D.X 𝓕 S := by
  obtain ⟨U, a, rfl⟩ := h.local_fields_at_chart_center v s u
  exact (sandwiched_adjoint_mem (transform_subobject_le_lie a)).trans (h.affine_lie_morphism_of_torsion_fixed U p (L.lie_compatible_of_small_range a)).2.ge
theorem exists_common_exceptional_integer (zp : matrix_differential_hypothesis_1) (w : SiegelGeometry.F.matrix_domain_condition D.X 𝓕 V) : ∃ Z, SiegelGeometry.F.Closed_1 D.X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ p ∈ V, p ∉ Z → SiegelGeometry.F.local_derivation_defect D.X 𝓕 (dyadic_derivation_condition D.L D.y₀ Γ) V ≤ D.sd p := by
  obtain ⟨Z, a, b, c⟩ := WeightedAutomorphyFactor.exists_common_exceptional_integer v.n1 h.n w (h.opt zp V w)
  refine ⟨Z, a, b, fun p u z => ?_⟩
  have x := closed_subset_cone w.1 u
  have k := h.affine_lie_morphism_of_torsion_fixed _ p (L.lie_compatible_of_small_range (L.small_range_sequence_of_det x))
  have := (c _ (h.field_range_le_of_ratios_generate x).1 (h.iterate_subset_of_closed w.1 (singleton_subset_iff.2 u)) fun t => z (t (subset_group_saturation _ _ rfl))).trans
    (derivation_defect_eq_dim_sub (h.exists_local_analytic_factorization v x).1.1 (h.iterate_subset_of_closed k.1.1 (singleton_subset_iff.2 (h.exists_local_analytic_factorization v x).1.2)))
  rw [k.2, (h.field_range_le_of_ratios_generate x).2] at this
  simpa [IsHypersurfacePresentation.sd] using this
end Ari_100

end finite_scale_index.WeightedAutomorphyFactor
