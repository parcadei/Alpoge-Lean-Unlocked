import P.SumPullbackEqOfBilinearFormEq_M11771
import P.TransferOfClosedPreimages_M89152

set_option autoImplicit false
noncomputable section
namespace Sym_100.MatrixDifferential
open Matrix Complex differential_continuity_condition differential_continuity_condition.OrthogonalCoordinateConditions Sym_100.B
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound derivation_residue_set dist_le_of_approximates_linear PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list finite_type_of_open_fiber_point lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

theorem adjoin_transported_coordinates_eq_top (l1 : coefficientNorm_1) : analytic_matrix_condition_25 := by
  intro cont_diff_at_transition main bas pt exists_theta_mem_mul_with_smul_identity exists_homogeneous_of_bounded_polynomial nu finite_bound_of_valuation_reduction uniform_bound_of_auxiliary_estimates uniform_bounds_of_local_certificates n L J₀ Γ h ⟨g, m, ⟨c⟩⟩ ar
  obtain ⟨h_arg_13772, zero_dependent_over_transport, hd, -⟩ := bas g n m L J₀ c h
  replace pt := pt g n m L J₀ c h
  obtain ⟨B, T, d, evr_100, t1, d1, blm_100⟩ := exists_homogeneous_of_bounded_polynomial g n m L J₀ c h
  replace blm_100 : ∀ τ x, c.LocalAutomorphismCompatibility τ x → IntegralDifferentialBasis L J₀ x (B τ) ∧
      (of (B c.τ₀))ᴴ * scaled_mul_mem_filtration L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * scaled_mul_mem_filtration L ℂ * of (B c.τ₀) ∧ ∀ F, IntegralDifferentialBasis L J₀ x F → of (T F) = τ ∧
        ∃ u : Matrix (Fin (mollify_support_and_fderiv L J₀)) (Fin (mollify_support_and_fderiv L J₀)) ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det := blm_100
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := uniform_bounds_of_local_certificates g n m L J₀ c h
  choose! φ hφ using exists_theta_mem_mul_with_smul_identity g n m L J₀ c h
  have weighted_projectors_mul_inverse := fun γ : Γ => ar.1 γ.1 γ.2
  have paired_splitting_comparison : ∀ {τ τ' x}, c.LocalAutomorphismCompatibility τ x → c.LocalAutomorphismCompatibility τ' x → τ = τ' := fun a b => (l1 g).2.1 a.1.1 b.1.1 (a.2.trans b.2.symm)
  have h_loc_9338 : ∀ {τ x x'}, c.LocalAutomorphismCompatibility τ x → c.LocalAutomorphismCompatibility τ x' → x = x' := fun a b => mul_vec_injective c (a.2.symm.trans b.2)
  have exists_continuous_polynomial_divided_difference : ∀ {τ x} {u : Matrix (Fin (mollify_support_and_fderiv L J₀)) (Fin (mollify_support_and_fderiv L J₀)) ℂ}, c.LocalAutomorphismCompatibility τ x → ∀ F : DifferentialGeneratingSystem L J₀, u.det ≠ 0 → of F = of (B τ) * u → of (T F) = τ ∧ d F = u.det :=
    fun {τ x u} o F hu e => by
      obtain ⟨a, v, -, v2, v3⟩ := (blm_100 τ x o).2.2 F ((show F = (of (B τ) * u :) from e) ▸ lifted_basis_of_det_ne_zero (blm_100 τ x o).1 hu)
      exact ⟨a, by rw [v3, presentation_support_restriction (blm_100 τ x o).1.2.2 (v2.symm.trans e)]⟩
  obtain ⟨a, j, ha, hj, integral_of_derivation_valuation_bounds⟩ : ∃ (a : Γ → WittCoordinateLift g → WittCoordinateLift g) (j : Γ → WittCoordinateLift g → ℂ), c.AdmissibleSubobjectAction a ∧
      (∀ γ, ∀ τ ∈ exists_uniform_specialization_bounds c.transfer_derivation_bounds, ∃ u : Matrix (Fin (mollify_support_and_fderiv L J₀)) (Fin (mollify_support_and_fderiv L J₀)) ℂ, u.det ≠ 0 ∧
        exists_congruent_lift_of_small_coordinates ℂ γ.1 * of (B τ) = of (B (a γ τ)) * u ∧ j γ τ = u.det) ∧
      ∀ γ, DifferentiablePointGerm (exists_uniform_specialization_bounds c.transfer_derivation_bounds) (j γ) ∧ ∀ p q, DifferentiablePointGerm (exists_uniform_specialization_bounds c.transfer_derivation_bounds) fun τ => a γ τ p q := by
    have k : ∀ (γ : Γ) τ x, c.LocalAutomorphismCompatibility τ x → _ := fun γ τ x o => (blm_100 _ _ (hφ _ (exists_transformed_coordinate_family (weighted_projectors_mul_inverse γ) (blm_100 τ x o).1).1)).2.2 _
      (exists_transformed_coordinate_family (weighted_projectors_mul_inverse γ) (blm_100 τ x o).1)
    refine ⟨fun γ τ => of (T (exists_congruent_lift_of_small_coordinates ℂ γ.1 * of (B τ) :)), fun γ τ => d (exists_congruent_lift_of_small_coordinates ℂ γ.1 * of (B τ) :), fun γ τ x o => ?_,
      fun γ τ hτ => ?_, fun γ => ?_⟩
    · beta_reduce
      rw [(k γ τ x o).1]
      exact hφ _ (exists_transformed_coordinate_family (weighted_projectors_mul_inverse γ) (blm_100 τ x o).1).1
    · obtain ⟨x, -, o⟩ := pt τ hτ
      obtain ⟨e, u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := k γ τ x o
      exact ⟨u, u1, mem_subfield_of_algebraic_sequence.trans (congrArg (fun s => of (B s) * u) e.symm), triple_sub_one_mul_eq_zero⟩
    have ist_101 : DifferentiableOn ℂ (fun (τ : Fin g → Fin g → ℂ) => ((exists_congruent_lift_of_small_coordinates ℂ γ.1 * of (B (of τ)) :) : DifferentialGeneratingSystem L J₀))
        {τ | of τ ∈ exists_uniform_specialization_bounds c.transfer_derivation_bounds} := differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q =>
      DifferentiableOn.fun_sum (u := Finset.univ) fun r _ => DifferentiableOn.const_mul (evr_100 r q) (exists_congruent_lift_of_small_coordinates ℂ γ.1 p r)
    have ite_101 : Set.MapsTo (fun (τ : Fin g → Fin g → ℂ) => ((exists_congruent_lift_of_small_coordinates ℂ γ.1 * of (B (of τ)) :) : DifferentialGeneratingSystem L J₀))
        {τ | of τ ∈ exists_uniform_specialization_bounds c.transfer_derivation_bounds} {F | ∃ x, IntegralDifferentialBasis L J₀ x F} := fun τ hτ =>
      (pt _ hτ).elim fun x o => ⟨_, exists_transformed_coordinate_family (weighted_projectors_mul_inverse γ) (blm_100 _ x o.2).1⟩
    exact ⟨d1.differentiableOn.comp ist_101 ite_101, fun p q =>
      differentiableOn_pi.1 (differentiableOn_pi.1 (t1.differentiableOn.comp ist_101 ite_101) p) q⟩
  have h_analytic_25 : ∀ (γ : Γ), ∀ x ∈ prime_quotient_substitution_relations L J₀, finite_scale_index.arithmeticAction_1 γ.1 x ∈ prime_quotient_substitution_relations L J₀ ∧ φ (finite_scale_index.arithmeticAction_1 γ.1 x) = a γ (φ x) := fun γ x hx =>
    ⟨(weighted_projectors_mul_inverse γ).2.subset ⟨x, hx, rfl⟩, paired_splitting_comparison (hφ _ ((weighted_projectors_mul_inverse γ).2.subset ⟨x, hx, rfl⟩)) (ha γ _ x (hφ x hx))⟩
  have D : ModularDivisibilityData c.transfer_derivation_bounds a j fun τ => ‖((of (B τ))ᴴ * scaled_mul_mem_filtration L ℂ * of (B τ)).det‖ := by
    refine ⟨h_arg_13772.2.1, ⟨_, zero_dependent_over_transport.1⟩, fun τ hτ => ?_, integral_of_derivation_valuation_bounds, fun γ => ?_, fun γ τ hτ => ?_,
      nu g n m L J₀ c h B fun τ x o => ⟨(blm_100 τ x o).1, (blm_100 τ x o).2.1⟩, (finite_bound_of_valuation_reduction g n m L J₀ c h Γ a ar.1 ha).2,
      (finite_bound_of_valuation_reduction g n m L J₀ c h Γ a ar.1 ha).1⟩
    · obtain ⟨x, -, o⟩ := pt τ hτ
      refine ⟨paired_splitting_comparison (ha 1 τ x o) ((show finite_scale_index.arithmeticAction_1 1 x = x from (congrArg (· *ᵥ x) matrix_lift_one).trans (one_mulVec x)).symm ▸ o),
        fun γ => ⟨(ha γ τ x o).1, fun δ => ?_⟩⟩
      have e : a (δ * γ) τ = a δ (a γ τ) := paired_splitting_comparison (ha _ τ x o) ((show finite_scale_index.arithmeticAction_1 (δ.1 * γ.1) x = finite_scale_index.arithmeticAction_1 δ.1 (finite_scale_index.arithmeticAction_1 γ.1 x) from
        (congrArg (· *ᵥ x) (lift_mul_eq_lift_add δ.1 γ.1)).trans (mulVec_mulVec _ _ _).symm).symm ▸ ha δ _ _ (ha γ τ x o))
      obtain ⟨u, -, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hj γ τ hτ
      obtain ⟨v, -, v2, v3⟩ := hj δ _ (ha γ τ x o).1
      obtain ⟨w, -, twm_100, analytic_tensor_entry⟩ := hj (δ * γ) τ hτ
      rw [show exists_congruent_lift_of_small_coordinates ℂ (δ * γ).1 = _ from lift_mul_eq_lift_add δ.1 γ.1, Matrix.mul_assoc, mem_subfield_of_algebraic_sequence, ← Matrix.mul_assoc, v2, Matrix.mul_assoc,
        ← e] at twm_100
      exact ⟨e, by rw [analytic_tensor_entry, triple_sub_one_mul_eq_zero, v3, ← presentation_support_restriction (blm_100 _ _ (ha _ τ x o)).1.2.2 twm_100, det_mul]⟩
    · obtain ⟨f, ψ, u, v⟩ := mul_vec_eq_zero_of_det_ne_zero γ.1 (weighted_projectors_mul_inverse γ)
      exact ⟨f, ψ, u, fun τ hτ => (pt τ hτ).elim fun x o => by rw [(ha γ τ x o.2).2, v, o.2.2]⟩
    · obtain ⟨u, -, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hj γ τ hτ
      rw [triple_sub_one_mul_eq_zero, ← sum_100, ← mem_subfield_of_algebraic_sequence, preserves_hermitian_gram (weighted_projectors_mul_inverse γ)]
  have projective_line_zero_count : ∀ {k f}, finite_scale_index.IsForm_1 L J₀ Γ k f → ∀ x ∈ prime_quotient_substitution_relations L J₀, f (B (φ x)) = 0 ↔ ∀ F, IntegralDifferentialBasis L J₀ x F → f F = 0 :=
    fun {k f} hf x hx => ⟨fun e F u => by
      obtain ⟨-, v, v1, v2, -⟩ := (blm_100 _ x (hφ x hx)).2.2 F u
      have := hf.wt x _ (blm_100 _ x (hφ x hx)).1 v v1
      rw [← v2, e] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero k v1), fun e => e _ (blm_100 _ x (hφ x hx)).1⟩
  let 𝓕 : Set ((Fin n → ℝ) → ℂ) := {f' | ∃ f k, finite_scale_index.IsForm_1 L J₀ Γ k f ∧ f' = fun x => f (B (φ x))}
  have ce : finite_scale_index.Closed_1 L J₀ Γ = Closed_1 (prime_quotient_substitution_relations L J₀) 𝓕 := funext fun W => propext
    ⟨fun ⟨S, u, e⟩ => ⟨(fun f x => f (B (φ x))) '' S, fun _ ⟨f, v, w⟩ => (u f v).elim fun k y => ⟨f, k, y, w.symm⟩,
      e.trans (Set.ext fun x => and_congr_right fun hx => (forall₂_congr fun f v => (u f v).elim fun k y =>
        (projective_line_zero_count y x hx).symm).trans (Set.forall_mem_image (f := fun (f : DifferentialGeneratingSystem L J₀ → ℂ) x => f (B (φ x)))
          (p := fun f' => f' x = 0)).symm)⟩,
    fun ⟨S, u, e⟩ => ⟨{f | (∃ k, finite_scale_index.IsForm_1 L J₀ Γ k f) ∧ (fun x => f (B (φ x))) ∈ S}, fun _ v => v.1,
      e.trans (Set.ext fun x => and_congr_right fun hx => ⟨fun v f w => w.1.elim fun k y => (projective_line_zero_count y x hx).1 (v _ w.2),
        fun v f' w => by
          obtain ⟨f, k, y, rfl⟩ := u w
          exact (projective_line_zero_count y x hx).2 (v f ⟨⟨k, y⟩, w⟩)⟩)⟩⟩
  have sp : ∀ (𝔨 : Lie g) U, 𝔨 ≤ c.transfer_derivation_bounds → (∀ τ x, c.LocalAutomorphismCompatibility τ x → (τ ∈ exists_uniform_specialization_bounds 𝔨 ↔ x ∈ finite_scale_index.exists_uniform_specialization_bounds L J₀ U)) →
      ((exists_uniform_specialization_bounds 𝔨).Nonempty ↔ (finite_scale_index.exists_uniform_specialization_bounds L J₀ U).Nonempty) ∧ {x | ∃ γ ∈ Γ, ∃ y ∈ finite_scale_index.exists_uniform_specialization_bounds L J₀ U, x = finite_scale_index.arithmeticAction_1 γ y} =
        prime_quotient_substitution_relations L J₀ ∩ φ ⁻¹' exists_nsmul_mem_lattice_span a ⊤ (exists_uniform_specialization_bounds 𝔨) := fun 𝔨 U le e => by
    have up : ∀ τ ∈ exists_uniform_specialization_bounds 𝔨, ∃ y ∈ finite_scale_index.exists_uniform_specialization_bounds L J₀ U, c.LocalAutomorphismCompatibility τ y := fun τ ⟨u, Y, v, w⟩ =>
      (pt τ ⟨u, Y, Submodule.span_mono (Set.image_mono le) v, w⟩).imp fun y o => ⟨(e τ y o.2).1 ⟨u, Y, v, w⟩, o.2⟩
    refine ⟨⟨fun ⟨τ, u⟩ => (up τ u).imp fun _ o => o.1, fun ⟨x, u⟩ => ⟨_, (e _ x (hφ x u.1)).2 u⟩⟩, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨γ, u, y, v, rfl⟩
      exact ⟨(h_analytic_25 ⟨γ, u⟩ y v.1).1, ⟨γ, u⟩, trivial, _, (e _ y (hφ y v.1)).2 v, (h_analytic_25 ⟨γ, u⟩ y v.1).2⟩
    · rintro ⟨hx, γ, -, τ, u, v⟩
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := up τ u
      exact ⟨γ.1, γ.2, y, mixed_anticommutator_eq_scaled_delta, h_loc_9338 (hφ x hx) (v.symm ▸ ha γ τ y y2)⟩
  have z := differential_continuity_condition.local_section_transform_1.transfer_of_closed_preimages _ _ (prime_quotient_substitution_relations L J₀) (exists_uniform_specialization_bounds c.transfer_derivation_bounds) φ 𝓕
    (automorphic_forms_2 c.transfer_derivation_bounds a j (fun τ => ‖((of (B τ))ᴴ * scaled_mul_mem_filtration L ℂ * of (B τ)).det‖) ⊤) (finite_scale_index.dyadic_derivation_condition L J₀ Γ) (dyadic_derivation_condition c.transfer_derivation_bounds a ⊤)
    (fun p q => ∃ γ ∈ Γ, q = finite_scale_index.arithmeticAction_1 γ p) (fun p q => ∃ γ, q = a γ p) _
    (Set.Subset.antisymm (fun _ ⟨x, u, e⟩ => e ▸ (hφ x u).1) fun τ u => (pt τ u).imp fun x o => ⟨o.1, paired_splitting_comparison (hφ x o.1) o.2⟩)
    (by
      rintro _ ⟨f, k, hf, rfl⟩
      obtain ⟨C, hC⟩ := hf.bdd
      refine ⟨fun τ => f (B τ), ⟨k, hf.holo.differentiableOn.comp (differentiableOn_pi.2 fun p => differentiableOn_pi.2
        fun q => evr_100 p q) fun τ u => (pt _ u).imp fun x o => (blm_100 _ x o.2).1, fun γ _ τ u => ?_, C, fun τ u =>
          (pt τ u).elim fun x o => hC x _ (blm_100 τ x o.2).1⟩, fun _ _ => Iff.rfl⟩
      obtain ⟨x, -, o⟩ := pt τ u
      obtain ⟨v, v1, v2, v3⟩ := hj γ τ u
      have := hf.wt _ _ (blm_100 _ _ (ha γ τ x o)).1 v v1
      rw [← v2, hf.inv γ.1 γ.2 x _ (blm_100 τ x o).1, ← v3, mul_comm] at this
      exact this.symm)
    (by
      rintro f ⟨k, f1, f2, C, map_ring_bifiltration_exp_mul_exp⟩
      have fr : ∀ x F, IntegralDifferentialBasis L J₀ x F → _ := fun x F u => (blm_100 _ x (hφ x u.1)).2.2 F u
      refine ⟨_, ⟨fun F => f (of (T F)) * (d F ^ k)⁻¹, k, ⟨(((cont_diff_at_transition g _ _ h_arg_13772).1 f f1).comp t1 fun F ⟨x, u⟩ =>
        show of (T F) ∈ exists_uniform_specialization_bounds c.transfer_derivation_bounds from (fr x F u).1.symm ▸ (hφ x u.1).1).mul ((d1.pow k).inv fun F ⟨x, u⟩ =>
          pow_ne_zero k ((fr x F u).2.elim fun v w => w.2.2.symm ▸ w.1)), fun x F u v v1 => ?_, fun γ hγ x F u => ?_,
        C, fun x F u => ?_⟩, rfl⟩, fun x hx => ?_⟩
      · obtain ⟨e, w, tez_100, twm_100, analytic_tensor_entry⟩ := fr x F u
        obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_continuous_polynomial_divided_difference (hφ x u.1) (of F * v :) ((det_mul w v).symm ▸ mul_ne_zero tez_100 v1)
          ((congrArg (· * v) twm_100).trans (Matrix.mul_assoc _ _ _))
        rw [mixed_anticommutator_eq_scaled_delta, y2, e, analytic_tensor_entry, det_mul, mul_pow]
        field_simp
      · obtain ⟨e, w, tez_100, twm_100, analytic_tensor_entry⟩ := fr x F u
        obtain ⟨v, v1, v2, v3⟩ := hj ⟨γ, hγ⟩ _ (hφ x u.1).1
        obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_continuous_polynomial_divided_difference (ha ⟨γ, hγ⟩ _ x (hφ x u.1)) (exists_congruent_lift_of_small_coordinates ℂ γ * of F :) ((det_mul v w).symm ▸ mul_ne_zero v1 tez_100)
          ((congrArg (exists_congruent_lift_of_small_coordinates ℂ γ * ·) twm_100).trans (((Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * w) v2)).trans
            (Matrix.mul_assoc _ _ _)))
        rw [mixed_anticommutator_eq_scaled_delta, y2, e, analytic_tensor_entry, det_mul, mul_pow, f2 _ trivial _ (hφ x u.1).1, v3]
        field_simp
      · obtain ⟨e, w, tez_100, twm_100, analytic_tensor_entry⟩ := fr x F u
        refine le_trans (le_of_eq ?_) (map_ring_bifiltration_exp_mul_exp _ (hφ x u.1).1)
        have := norm_ne_zero_iff.2 tez_100
        rw [e, analytic_tensor_entry, twm_100, sum_100, norm_mul, norm_inv, norm_pow, mul_pow (‖w.det‖ ^ 2), ← pow_mul, mul_comm 2 k, pow_mul]
        field_simp
      · obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_continuous_polynomial_divided_difference (hφ x hx) (B (φ x)) (det_one.trans_ne one_ne_zero) (Matrix.mul_one _).symm
        beta_reduce
        rw [mixed_anticommutator_eq_scaled_delta, y2, det_one, one_pow, inv_one, mul_one])
    (fun W => ⟨fun ⟨U, u, v, e⟩ => (s1 U u).elim fun 𝔨 k => ⟨_, ⟨𝔨, k.1, (sp 𝔨 U k.1 k.2).1.2 v, rfl⟩,
      e.trans (sp 𝔨 U k.1 k.2).2⟩, fun ⟨_, ⟨𝔨, shifted_commutator_sandwich_eq_zero, mul_106, e⟩, e'⟩ => (s2 𝔨 shifted_commutator_sandwich_eq_zero mul_106).elim fun U u =>
        ⟨U, u.1, (sp 𝔨 U shifted_commutator_sandwich_eq_zero u.2).1.1 mul_106, (e'.trans (by rw [e])).trans (sp 𝔨 U shifted_commutator_sandwich_eq_zero u.2).2.symm⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, u, e⟩ => e ▸ ⟨(h_analytic_25 ⟨γ, u⟩ p hp).1, ⟨γ, u⟩, (h_analytic_25 ⟨γ, u⟩ p hp).2⟩, fun ⟨u, γ, e⟩ =>
      ⟨γ.1, γ.2, h_loc_9338 (hφ q u) (e.symm ▸ ha γ _ p (hφ p hp))⟩⟩)
    (main g _ _ a j _ D (uniform_bound_of_auxiliary_estimates g n m L J₀ c h Γ a ar ha) _ zero_dependent_over_transport.1)
  rw [← hd] at z
  unfold finite_scale_index.search_procedure_spec finite_scale_index.matrix_differential_condition_5 finite_scale_index.coordinate_triple_condition finite_scale_index.domain_pair_condition finite_scale_index.local_derivation_defect finite_scale_index.dim finite_scale_index.exists_convex_interpolation_data finite_scale_index.matrix_domain_condition
  rw [ce]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show exists_bounded_galois_extension (fun p q => ∃ γ ∈ Γ, q = finite_scale_index.arithmeticAction_1 γ p) {x} = {q | ∃ γ ∈ Γ, q = finite_scale_index.arithmeticAction_1 γ x} from
    Set.ext fun _ => exists_eq_left] at this

end Sym_100.MatrixDifferential
