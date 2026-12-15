import P.DifferentialGeneratingSystem_M86378
import P.LocalComponentLifting_M26917

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A RankedValueSpace Complex Filter Topology
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {D : IsHypersurfacePresentation} {l : ℕ} {𝔱 : RootCorootAxioms D.n} {H : WeightedLieBasis D.n l} {P : transform_compatible D.n ℂ} {σ τ : InvariantTensorStabilizer} {i j k o o' : Fin D.n} {x : complex_coordinate_condition D.n ℂ}

variable (P σ i j) in
abbrev CanonicalAnticommutationRelations : Prop := (P⁻¹ * P.map σ) i j ≠ 0
variable (P x) in
def RationalAutomorphismLevel : Prop := ∀ σ : InvariantTensorStabilizer, S σ (P *ᵥ x) = P *ᵥ x
theorem antilinear_part_fixed : S σ (antilinear_part_eq j) = antilinear_part_eq j := funext fun i => show σ (antilinear_part_eq j i) = _ by by_cases e : i = j <;> simp [e]
theorem weight_index_unique (s : Std H) {ν h h'} (a : WeightedAutomorphyFactor H ν h) (b : WeightedAutomorphyFactor H ν h') : h = h' :=
  sub_eq_zero.1 (eq_zero_of_simple_weights_vanish s (sub_mem a.1 b.1) fun i _ _ => by rw [map_sub, a.2, b.2, sub_self])
theorem projective_scaling_equivariant (c : x ∈ hypersurface_complexity_bound_1 H) : exists_bounded_projective_scaling H i (S σ x) = σ (exists_bounded_projective_scaling H i x) := smul_left_injective ℂ (antilinear_part_ne_zero (i := i)) (by
  simp only [← hypersurface_scaling_eq (stabilizer_preserves_hypersurface σ c)]
  rw [← antilinear_part_fixed (σ := σ), ← action_map_binary_operation, hypersurface_scaling_eq c, map_smul_semilinear])
theorem standard_action_fixes_weight (s : Std H) {ν h} (a : WeightedAutomorphyFactor H ν h) : S σ h = h := weight_index_unique s ⟨stabilizer_preserves_hypersurface σ a.1, fun i => by rw [projective_scaling_equivariant a.1, a.2, map_intCast]⟩ a
namespace PadicComplexRealization
variable (d : PadicComplexRealization D 𝔱 H P)
include d
theorem exists_ring_maps_with_nilpotent_images (σ x) : S σ (P *ᵥ x) = P *ᵥ (P⁻¹ * P.map σ) *ᵥ S σ x := by rw [← mulVec_mulVec, d.is_analytic_over_of_involution_preserving, apply_mul_vec]
theorem mul_vec_antilinear_ne_zero : P *ᵥ antilinear_part_eq j ≠ 0 := fun z => antilinear_part_ne_zero (by rw [← d.arithmetic_function_family_of_intertwining (antilinear_part_eq _), z, mulVec_zero])
theorem inj : Function.Injective P.mulVec := mulVec_injective_of_isUnit d.un
theorem anticommutation_of_bounded {c : ℂ} (e : S σ (P *ᵥ antilinear_part_eq j) = c • P *ᵥ antilinear_part_eq i) : CanonicalAnticommutationRelations P σ i j := fun z => stabilizer_map_ne_zero (σ := σ) d.mul_vec_antilinear_ne_zero (by
  have := congrFun (d.inj ((d.exists_ring_maps_with_nilpotent_images σ _).symm.trans (e.trans (mulVec_smul _ _ _).symm))) i
  rw [antilinear_part_fixed, mulVec_single_one, col_apply, z] at this
  rw [e, show c = 0 by simpa using this.symm, zero_smul])
theorem semilinear_image_eq_smul_column (r : CanonicalAnticommutationRelations P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ antilinear_part_eq j) = (P⁻¹ * P.map σ) i j • P *ᵥ antilinear_part_eq i := by
  rw [d.exists_ring_maps_with_nilpotent_images, antilinear_part_fixed, (d.sj σ).homogeneous_gradient_estimate r ((d.sj σ).weight_ne_zero_of_entry_ne_zero r f), mulVec_smul]
theorem exists_linear_relation_witness (σ j) : ∃ i, CanonicalAnticommutationRelations P σ i j := by
  by_contra! f
  exact stabilizer_map_ne_zero (σ := σ) (d.mul_vec_antilinear_ne_zero (j := j)) (by rw [d.exists_ring_maps_with_nilpotent_images, antilinear_part_fixed, show _ *ᵥ antilinear_part_eq j = 0 from funext fun i => by simpa using f i, mulVec_zero])
theorem weight_partner_unique (r : CanonicalAnticommutationRelations P σ i j) (r' : CanonicalAnticommutationRelations P σ k j) (f : H.wt j ≠ 0) : i = k := H.one _ _ ((d.sj σ).row_weight_eq_of_column_weight_eq r r' rfl) ((d.sj σ).weight_ne_zero_of_entry_ne_zero r f)
theorem anticommutation_trans (r : CanonicalAnticommutationRelations P σ i j) (r' : CanonicalAnticommutationRelations P τ j k) (f : H.wt k ≠ 0) : CanonicalAnticommutationRelations P (τ.trans σ) i k := d.anticommutation_of_bounded (by
  rw [← reindex_reindex_1, d.semilinear_image_eq_smul_column r' f, map_smul_semilinear, d.semilinear_image_eq_smul_column r ((d.sj τ).weight_ne_zero_of_entry_ne_zero r' f), smul_smul])
theorem anticommutation_symm (r : CanonicalAnticommutationRelations P σ i j) (f : H.wt j ≠ 0) : CanonicalAnticommutationRelations P σ.symm j i := d.anticommutation_of_bounded (c := (σ.symm ((P⁻¹ * P.map σ) i j))⁻¹) (by
  rw [← symm_action_action σ (P *ᵥ antilinear_part_eq j), d.semilinear_image_eq_smul_column r f, map_smul_semilinear, inv_smul_smul₀ ((map_ne_zero _).2 r)])
theorem anticommutation_refl (e : P.map σ = P) : CanonicalAnticommutationRelations P σ j j := by simp [CanonicalAnticommutationRelations, e, d.affine_lie_morphism_of_torsion_fixed]
theorem finite_family_of_ordered_iso (a : complex_coordinate_condition D.n ℚ) : RationalAutomorphismLevel P (P⁻¹ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) := fun σ => by rw [d.is_analytic_over_of_involution_preserving, ← LT.rational_coordinate_eq_block]; exact LT.automorphism_fixes_rational_coordinates σ a
theorem galois_map_projective_scaling (a : RationalAutomorphismLevel P x) (c : x ∈ hypersurface_complexity_bound_1 H) (r : CanonicalAnticommutationRelations P σ i j) : σ (exists_bounded_projective_scaling H j x) = exists_bounded_projective_scaling H i x := by
  rw [← projective_scaling_equivariant c, (d.sj σ).exists_uniform_residue_bound (stabilizer_preserves_hypersurface σ c) r, d.inj ((d.exists_ring_maps_with_nilpotent_images σ x).symm.trans (a σ))]
theorem semilinear_projected_coordinate_eq (a : RationalAutomorphismLevel P x) (r : CanonicalAnticommutationRelations P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ (x j • antilinear_part_eq j)) = P *ᵥ (x i • antilinear_part_eq i) := by
  obtain ⟨V, w⟩ := (d.sj σ).stable_under_fiber_extension
  rw [mulVec_smul, map_smul_semilinear, d.semilinear_image_eq_smul_column r f, smul_smul, mulVec_smul, ← congrFun (d.inj ((d.exists_ring_maps_with_nilpotent_images σ x).symm.trans (a σ))) i, mul_comm]
  exact congrArg (· • _) (Finset.sum_eq_single (f := fun b => (P⁻¹ * P.map σ) i b * σ (x b)) j (fun b _ u => mul_eq_zero_of_left (not_not.1 fun z => u
    (H.one _ _ ((w _ _ r).trans (w _ _ z).symm) f).symm) _) fun u => (u (Finset.mem_univ _)).elim).symm
theorem opposite_coordinate_neg {y} (m : y ∈ derivation_residue_set 𝔱) : star (exists_bounded_projective_scaling H j (P⁻¹ *ᵥ block_mem_lie_algebra_iff y)) = -exists_bounded_projective_scaling H j (P⁻¹ *ᵥ block_mem_lie_algebra_iff y) :=
  (LT.ad_kernel_stable D.mem (block_map_injective ((coordinates_ad_mul_vec _ _).trans ((M.bilinear_form_eq_zero_on_subspace d.exi_138 _ (M.block_mem_of_residue d.exi_138.1.2.2) _ (M.block_mem_of_residue m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 d.mul_vec_antilinear_ne_zero (by
      conv_lhs => rw [← d.is_analytic_over_of_involution_preserving (block_mem_lie_algebra_iff y)]
      rw [← bracket_eq_ad_mul_vec_1, ← d.period_embedding_of_projective_criterion, hypersurface_scaling_eq (d.coeff_add_2 (M.block_mem_of_residue m)), mulVec_smul])
theorem anticommutation_of_vanishing (f : H.wt j ≠ 0) (e : H.wt j + H.wt k = 0) : CanonicalAnticommutationRelations P exists_alg_equiv_of_fixed_values k j := by
  obtain ⟨i, r⟩ := d.exists_linear_relation_witness exists_alg_equiv_of_fixed_values j
  obtain ⟨y, m, -, u⟩ := derivation_frame_base_change d.σ
  have := M.linear_map_mem_of_span (W := LinearMap.eqLocus (exists_bounded_projective_scaling H k ∘ₗ P⁻¹.mulVecLin) (exists_bounded_projective_scaling H i ∘ₗ P⁻¹.mulVecLin)) (fun t b => by
    have c := d.coeff_add_2 (M.block_mem_of_residue (rational_cast_mem_real_span b))
    rw [LT.rational_coordinate_eq_block]
    exact (projective_scaling_sign_change d.σ c e).trans ((d.opposite_coordinate_neg (rational_cast_mem_real_span b)).symm.trans (d.galois_map_projective_scaling (d.finite_family_of_ordered_iso t) c r))) ((d.operator_relations_of_anticommutation y).2 m)
  rwa [H.one _ _ (u k i (by simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, d.arithmetic_function_family_of_intertwining] using this)) (binary_lie_comparison_property.opposite_weight_ne_zero e f)]
theorem transformed_form_ne_zero : ∃ a ∈ 𝔱, ∀ o, H.wt o ≠ 0 → exists_bounded_projective_scaling H o (P⁻¹ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) ≠ 0 := by
  obtain ⟨y, m, u, -⟩ := derivation_frame_base_change d.σ
  obtain ⟨a, b⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun o : {o // H.wt o ≠ 0} =>
    LinearMap.ker (((exists_bounded_projective_scaling H o.1 ∘ₗ P⁻¹.mulVecLin).restrictScalars ℚ) ∘ₗ LT.rational_to_complex_linear _ ∘ₗ 𝔱.subtype)) fun o z => u o.1 o.2 (by
      have := M.linear_map_mem_of_span (W := LinearMap.ker (exists_bounded_projective_scaling H o.1 ∘ₗ P⁻¹.mulVecLin)) (fun t b => LinearMap.mem_ker.2 (LinearMap.congr_fun (LinearMap.ker_eq_top.1 z) ⟨t, b⟩ :)) ((d.operator_relations_of_anticommutation y).2 m)
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, d.arithmetic_function_family_of_intertwining] using this)
  exact ⟨a, a.2, fun o f z => b ⟨o, f⟩ (LinearMap.mem_ker.2 (show exists_bounded_projective_scaling H o (P⁻¹ *ᵥ LT.rational_to_complex_linear _ a.1) = 0 by rwa [LT.rational_coordinate_eq_block]))⟩
variable {s : Finset (Fin D.n)} {op m ν h}
theorem mem_of_iterate_smul_relation (complexity_select_option : ∀ o, H.wt o ≠ 0 → ∃ W, is_lie_invariant D.L W ∧ P *ᵥ antilinear_part_eq o ∈ W ∧ ∀ σ, (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧
      S σ (P *ᵥ antilinear_part_eq o) = c • P *ᵥ antilinear_part_eq o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ antilinear_part_eq o)) z = 0) (r : WeightedAutomorphyData H ∅ op m ν h) (f : H.wt k ≠ 0) :
    ∃ s, WeightedAutomorphyData H s op m ν h ∧ k ∈ s ∧ ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, CanonicalAnticommutationRelations P σ a k := by
  classical
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ, binary_lie_comparison_property.BoundedProductRing H ⊤ ρ ∧ 0 < H.wt k ⬝ᵥ ρ := (binary_lie_comparison_property.bounded_product_of_standard d.σ k f (AddSubgroup.mem_top _)).lt_or_gt.elim
    (fun a => ⟨_, (binary_lie_comparison_property.bounded_product_of_standard d.σ).exi_106, by rwa [dotProduct_neg, neg_pos]⟩) fun a => ⟨_, binary_lie_comparison_property.bounded_product_of_standard d.σ, a⟩
  have cl : ∀ a b, (∃ σ, CanonicalAnticommutationRelations P σ a k) → b = a ∨ b = op a → ∃ σ, CanonicalAnticommutationRelations P σ b k := fun a b ⟨σ, u⟩ e => e.elim (fun e => ⟨σ, e ▸ u⟩) fun e =>
    have g := (d.sj σ).weight_ne_zero_of_entry_ne_zero u f
    ⟨_, d.anticommutation_trans (d.anticommutation_of_vanishing g (e ▸ (r.homogeneous_triple_comparison a g).adj_100)) u f⟩
  have pm : ∀ a b, H.wt a ≠ 0 → b = a ∨ b = op a → H.wt b = H.wt a ∨ H.wt b = -H.wt a := fun a b g e =>
    e.imp (congrArg _) fun e : b = op a => e ▸ (r.homogeneous_triple_comparison a g).exi_106
  refine ⟨Finset.univ.filter fun o => (∃ σ, CanonicalAnticommutationRelations P σ o k) ∧ 0 < H.wt o ⬝ᵥ ρ, ⟨r.σ, r.homogeneous_triple_comparison, r.co, fun o u => binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero (Finset.mem_filter.1 u).2.2.ne',
    fun o u o' u' ne a b v complex_linear_part_basis eb' => ?_⟩, by simpa [r2] using ⟨_, d.anticommutation_refl (σ := .refl ℂ) rfl⟩, fun a =>
      ⟨fun ⟨o, u, e⟩ => cl o a (Finset.mem_filter.1 u).2.1 e, fun ⟨σ, u⟩ => ?_⟩⟩
  · obtain ⟨-, u, p⟩ := Finset.mem_filter.1 u
    obtain ⟨-, u', p'⟩ := Finset.mem_filter.1 u'
    obtain ⟨σ, transform_germ_index⟩ := cl o a u complex_linear_part_basis
    obtain ⟨τ, ub⟩ := cl o' b u' eb'
    have g := (d.sj τ).weight_ne_zero_of_entry_ne_zero ub f
    have t := d.anticommutation_trans transform_germ_index (d.anticommutation_symm ub f) g
    obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := complexity_select_option b g
    rcases analytic_tensor_entry (τ.symm.trans σ) with ⟨c, z, e, w⟩ | w
    · obtain rfl := d.weight_partner_unique t (d.anticommutation_of_bounded w) g
      have e' : H.wt a = H.wt b ∨ H.wt a = -H.wt b := e.imp (congrArg _) eq_neg_of_add_eq_zero_right
      refine (ne (H.one _ _ (Or.resolve_right (b := H.wt o = -H.wt o') ?_ fun q => ?_) (binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero p.ne'))).elim
      · rcases pm _ _ (binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero p.ne') complex_linear_part_basis with e1 | e1 <;> rcases pm _ _ (binary_lie_comparison_property.weight_ne_zero_of_dot_ne_zero p'.ne') eb' with e2 | e2 <;>
          simpa [e1, e2, neg_eq_iff_eq_neg, or_comm] using e'
      · rw [q, neg_dotProduct] at p; omega
    · have := w _ (prod_linear_combinations_eq_det_smul (P *ᵥ antilinear_part_eq b) (P *ᵥ v) ▸ neg_mem (tez_100 _ _ twm_100))
      rw [d.semilinear_image_eq_smul_column t g, map_smul, LinearMap.smul_apply, ← d.period_embedding_of_projective_criterion, ← d.period_embedding_of_projective_criterion] at this
      exact d.inj (((smul_eq_zero.1 this).resolve_left t).trans (mulVec_zero _).symm)
  · have g := (d.sj σ).weight_ne_zero_of_entry_ne_zero u f
    have c := r.homogeneous_triple_comparison a g
    rcases (r1 a g (AddSubgroup.mem_top _)).lt_or_gt with e | e
    · exact ⟨op a, Finset.mem_filter.2 ⟨Finset.mem_univ _, cl a _ ⟨σ, u⟩ (.inr rfl), by rwa [c.exi_106, neg_dotProduct, neg_pos]⟩,
        .inr (H.one _ _ (by rw [(r.homogeneous_triple_comparison _ c.coroot_bracket_basis).exi_106, c.exi_106, neg_neg]) g)⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨σ, u⟩, e⟩, .inl rfl⟩
variable (r : WeightedAutomorphyData H s op m ν h)
include r
theorem exists_primitive_root_decomposition_1 {x₀ y : complex_coordinate_condition D.n ℂ} (a₀ : RationalAutomorphismLevel P x₀) (c : x₀ ∈ hypersurface_complexity_bound_1 H) (a : RationalAutomorphismLevel P y) (u : o ∈ s) (u' : o' ∈ s) (e : CanonicalAnticommutationRelations P σ o' o ∨ CanonicalAnticommutationRelations P σ (op o') o) :
    S σ (P *ᵥ (exists_bounded_projective_scaling H o x₀ • h o)) = P *ᵥ (exists_bounded_projective_scaling H o' x₀ • h o') ∧
    S σ (P *ᵥ (y o • antilinear_part_eq o + y (op o) • antilinear_part_eq (op o))) = P *ᵥ (y o' • antilinear_part_eq o' + y (op o') • antilinear_part_eq (op o')) ∧
    σ (exists_bounded_projective_scaling H o x₀) ^ 2 = exists_bounded_projective_scaling H o' x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = m o' / 2 * y o' * y (op o') := by
  have c0 := r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)
  have k : ∀ {a b μ ν' h'}, InvariantPolynomialCorrespondence H a b μ ν' → WeightedAutomorphyFactor H ν' h' → CanonicalAnticommutationRelations P σ a o → S σ (P *ᵥ (exists_bounded_projective_scaling H o x₀ • h o)) = P *ᵥ (exists_bounded_projective_scaling H a x₀ • h') ∧
      S σ (P *ᵥ (y o • antilinear_part_eq o + y (op o) • antilinear_part_eq (op o))) = P *ᵥ (y a • antilinear_part_eq a + y b • antilinear_part_eq b) ∧
      σ (exists_bounded_projective_scaling H o x₀) ^ 2 = exists_bounded_projective_scaling H a x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = μ / 2 * y a * y b := fun {a' b μ ν' h'} c1 co e => by
    have shifted_commutator_sandwich_eq_zero : S σ (P *ᵥ h o) = P *ᵥ h' := by rw [d.exists_ring_maps_with_nilpotent_images, standard_action_fixes_weight d.σ (r.co o), (d.sj σ).exists_uniform_section_coefficients e c1 c0 co (r.co o)]
    have mul_106 := d.semilinear_projected_coordinate_eq a e c0.specialize_at_vanishing_parameter
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := d.semilinear_projected_coordinate_eq a ((d.sj σ).adj_100 e c1.specialize_at_vanishing_parameter c1.adj_100 c0.adj_100) c0.coroot_bracket_basis
    have scaled_product_le_scaled_sq := action_map_binary_operation (L := D.L) σ (P *ᵥ (y o • antilinear_part_eq o)) (P *ᵥ (y (op o) • antilinear_part_eq (op o)))
    simp only [mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← d.period_embedding_of_projective_criterion _ _, map_smul (B H.L), map_smul (B H.L _), LinearMap.smul_apply, r.lie_generators_eq_smul u, pairing_antilinear_parts d.σ c1 co, smul_smul] at scaled_product_le_scaled_sq
    rw [mulVec_smul, map_smul_semilinear, shifted_commutator_sandwich_eq_zero, ← mulVec_smul] at scaled_product_le_scaled_sq
    have connected_invariant_open_comparison := congrArg (exists_bounded_projective_scaling H a') (d.inj scaled_product_le_scaled_sq)
    rw [map_smul, map_smul, co.2, c1.two] at connected_invariant_open_comparison
    refine ⟨by rw [mulVec_smul, map_smul_semilinear, shifted_commutator_sandwich_eq_zero, d.galois_map_projective_scaling a₀ c e, mulVec_smul], by rw [mulVec_add, map_add, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mulVec_add],
      by rw [d.galois_map_projective_scaling a₀ c e], ?_⟩
    convert smul_left_injective ℂ (by norm_num) connected_invariant_open_comparison using 1
    exacts [congrArg _ (by ring), by ring]
  have c1 := r.homogeneous_triple_comparison o' (r.definable_coordinate_bounds o' u')
  refine e.elim (k c1 (r.co o')) fun e => ?_
  have := k c1.symm (h' := -h o') ⟨neg_mem (r.co o').1, fun i => by rw [map_neg, (r.co o').2, dotProduct_neg, Int.cast_neg]⟩ e
  rwa [projective_scaling_sign_change d.σ c c1.adj_100, neg_smul_neg, neg_sq, add_comm (y (op o') • _), mul_right_comm _ (y (op o'))] at this
theorem mab_100 {a₀} {y : complex_coordinate_condition D.n ℂ} (m₀ : a₀ ∈ 𝔱) (n₀ : ∀ o ∈ s, exists_bounded_projective_scaling H o (P⁻¹ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a₀)) ≠ 0) (a : RationalAutomorphismLevel P y) : ∀ᶠ ε : ℝ in 𝓝 0,
    ∃ y₁ ∈ D.X, ∃ z : Fin D.n → ℂ, (∀ o ∈ s, z o ^ 2 = exists_bounded_projective_scaling H o (P⁻¹ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a₀)) ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      block_mem_lie_algebra_iff y₁ = P *ᵥ (P⁻¹ *ᵥ block_mem_lie_algebra_iff D.y₀ + ∑ o ∈ s, (exists_bounded_projective_scaling H o (P⁻¹ *ᵥ block_mem_lie_algebra_iff D.y₀) / 2) •
        ((z o)⁻¹ • (exists_bounded_projective_scaling H o (P⁻¹ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a₀)) • h o + (ε * y o) • antilinear_part_eq o + (ε * y (op o)) • antilinear_part_eq (op o)) - h o)) := by
  have c := d.coeff_add_2 (M.block_mem_of_residue (rational_cast_mem_real_span m₀))
  have i0 := fun o => d.opposite_coordinate_neg (j := o) (rational_cast_mem_real_span m₀)
  have h_loc_13222 := d.finite_family_of_ordered_iso a₀
  generalize P⁻¹ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a₀) = x₀ at *
  have t := fun o u => d.exists_primitive_root_decomposition_1 r h_loc_13222 c a u u (.inr (d.anticommutation_of_vanishing (r.definable_coordinate_bounds o u) (r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).adj_100))
  choose! K hK using fun o u => logarithmic_size_estimate (t o u).1
  choose! R hR using fun o u => logarithmic_size_estimate (t o u).2.1
  choose! w hw using fun o u => conj_eq_iff_real.1 (show starRingEnd ℂ (m o / 2 * y o * y (op o) / exists_bounded_projective_scaling H o x₀ ^ 2) = _ by
    rw [map_div₀, map_pow]; exact congrArg₂ _ (t o u).2.2.2 (t o u).2.2.1)
  choose b hb using fun o => conj_eq_iff_real.1 (show starRingEnd ℂ (exists_bounded_projective_scaling H o (P⁻¹ *ᵥ block_mem_lie_algebra_iff D.y₀) / exists_bounded_projective_scaling H o x₀) = _ by
    rw [map_div₀, starRingEnd_apply, starRingEnd_apply, i0, d.opposite_coordinate_neg d.exi_138.1.2.2, neg_div_neg_eq])
  let f : ℝ → complex_coordinate_condition D.n ℝ := fun ε => D.y₀ + ∑ o ∈ s, (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)
  have pair_eq_code_of_equality : f 0 = D.y₀ := by simp [f]
  have cf : ∀ ε, (∀ o, 0 < 1 + ε ^ 2 * w o) → ContinuousAt f ε := fun ε p => continuousAt_const.add (tendsto_finset_sum _ fun o _ => by
    have := (Real.sqrt_pos.2 (p o)).ne'
    exact show ContinuousAt (fun ε : ℝ => (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)) ε by fun_prop (disch := assumption))
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ o, 0 < 1 + ε ^ 2 * w o := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simp)
  have k : ∀ ε : ℝ, (∀ o, 0 < 1 + ε ^ 2 * w o) → (∀ o ∈ s, (exists_bounded_projective_scaling H o x₀ * √(1 + ε ^ 2 * w o)) ^ 2 = exists_bounded_projective_scaling H o x₀ ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      block_mem_lie_algebra_iff (f ε) = P *ᵥ (P⁻¹ *ᵥ block_mem_lie_algebra_iff D.y₀ + ∑ o ∈ s, (exists_bounded_projective_scaling H o (P⁻¹ *ᵥ block_mem_lie_algebra_iff D.y₀) / 2) •
        ((exists_bounded_projective_scaling H o x₀ * √(1 + ε ^ 2 * w o))⁻¹ • (exists_bounded_projective_scaling H o x₀ • h o + (ε * y o) • antilinear_part_eq o + (ε * y (op o)) • antilinear_part_eq (op o)) - h o)) := fun ε p =>
    ⟨fun o u => by
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (p o).le, (div_eq_iff (pow_ne_zero 2 (n₀ o u))).1 (hw o u)]; push_cast; ring, by
      rw [mulVec_add, d.is_analytic_over_of_involution_preserving, mulVec_sum, show block_mem_lie_algebra_iff (f ε) = block_mem_lie_algebra_iff D.y₀ + ∑ o ∈ s, (b o / 2 : ℂ) • ((√(1 + ε ^ 2 * w o) : ℂ)⁻¹ •
        (block_mem_lie_algebra_iff (K o) + (ε : ℂ) • block_mem_lie_algebra_iff (R o)) - block_mem_lie_algebra_iff (K o)) from funext fun i => by simp [f, block_mem_lie_algebra_iff]]
      refine congrArg _ (Finset.sum_congr rfl fun o u => ?_)
      have := n₀ o u
      have : (√(1 + ε ^ 2 * w o) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (p o)).ne'
      simp only [hK o u, hR o u, (div_eq_iff (n₀ o u)).1 (hb o), mulVec_add, mulVec_sub, mulVec_smul]
      match_scalars <;> field_simp⟩
  obtain ⟨δ, δ0, e2⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and ((cf 0 fun o => by simp).eventually (pair_eq_code_of_equality ▸ E.comm_ring_condition.eventually_neg_scaled_affine_pos_def D.mem)))
  refine eventually_of_mem (Metric.ball_mem_nhds 0 δ0) fun ε u => ⟨f ε, ?_, _, k ε (e2 ε u).1⟩
  refine ((convex_ball 0 δ).isPreconnected.image f fun ε u => (cf ε (e2 ε u).1).continuousWithinAt).subset_connectedComponentIn
    ⟨0, Metric.mem_ball_self δ0, pair_eq_code_of_equality⟩ ?_ ⟨ε, u, rfl⟩
  rintro _ ⟨ε, u, rfl⟩
  obtain ⟨p, q⟩ := e2 ε u
  obtain ⟨g, g1, g2⟩ := r.eventually_exists_algebraic_model (A := ⊤) (Ψ := Set.univ) (exists_bounded_projective_scaling H · x₀) (ε * y ·) (fun o => exists_bounded_projective_scaling H o x₀ * √(1 + ε ^ 2 * w o)) fun o v =>
    have := Real.sqrt_pos.2 (p o)
    ⟨trivial, trivial, mul_ne_zero (n₀ o v) (ofReal_ne_zero.2 this.ne'), by
      rw [← mul_add_one]; exact mul_ne_zero (n₀ o v) (by exact_mod_cast (add_pos this one_pos).ne'),
      ((k ε p).1 o v).trans (by ring), trivial, trivial⟩
  have weighted_projectors_mul_inverse := (exists_uniform_factorial_threshold d.σ).1.product_automorphism_of_fixed_vectors (period_subspace_le_growth (Λ := ⊤) g1)
  have lm := (d.period_embedding_of_projective_criterion.mul (local_bounds_iff_integral_multiple.2 weighted_projectors_mul_inverse.2)).mul (d.period_embedding_of_projective_criterion.exi_104 d.r)
  refine ⟨Matrix.map_injective ofReal_injective (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ from ?_), q⟩
  rw [map_pow, map_neg, show ofRealHom.mapMatrix (ad D.L ℝ (f ε)) = _ from (ad_complexification _).symm, (k ε p).2,
    ← g2 _ (d.coeff_add_2 (M.block_mem_of_residue d.exi_138.1.2.2)), mulVec_mulVec, mulVec_mulVec]
  refine ext_iff_mulVec.2 fun v => ?_
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((d.un.mul weighted_projectors_mul_inverse.1).mul (IsUnit.of_mul_eq_one _ d.affine_lie_morphism_of_torsion_fixed)) v
  simp only [pow_three, ← mulVec_mulVec _ (ad _ _ _), neg_mulVec, ← bracket_eq_ad_mul_vec_1, ← lm _ _, M.curve_point_vanishing_of_fiber_hypotheses, mulVec_neg]
end PadicComplexRealization
theorem exists_intermediate_field_with_indep_generators {s op m ν h} (r : WeightedAutomorphyData H s op m ν h) {P' : transform_compatible D.n ℂ} (a : SeparatingLevelCoordinates H.L D.L P) (e : P * P' = 1) (ζ : Fin D.n → ℂˣ)
    (k : ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ, S σ (P *ᵥ h o) = ((ε : ℤ) : ℂ) • P *ᵥ h o' ∧ σ (ζ o) = (ζ o' ^ (ε : ℤ)).1) :
    (P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P').map σ =
      P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P' := by
  choose! f f1 ε f2 map_ring_bifiltration_exp_mul_exp using k
  have t : ∀ o ∈ s, ∀ i j, (P' * P.map σ) i j ≠ 0 → H.wt j ⬝ᵥ ν o = ε o * H.wt i ⬝ᵥ ν (f o) := fun o u i j z => Int.cast_injective (α := ℂ) (by
    have := local_bounds_iff_integral_multiple.1 ((a.exi_104 e).mul (a.map σ)) (h o)
    rw [← mulVec_mulVec, ← standard_action_fixes_weight (σ := σ) r.σ (r.co o), ← apply_mul_vec, f2 o u, standard_action_fixes_weight r.σ (r.co o), mulVec_smul, mulVec_mulVec, mul_eq_one_comm.1 e,
      one_mulVec, ad_smul_of_comm_ring, adjoint_eq_diagonal (r.co _).1, adjoint_eq_diagonal (r.co _).1, ← diagonal_smul] at this
    simpa only [(r.co _).2, Pi.smul_apply, smul_eq_mul, Int.cast_mul] using kernel_bracket_entry.1 this i j z)
  have e' : P.map σ * P'.map σ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have inj : ∀ o ∈ s, ∀ o' ∈ s, f o = f o' → o = o' := fun o u o' u' z => by_contra fun ne => by
    obtain ⟨i, b⟩ := binary_lie_comparison_property.exists_ne_zero_in_column (g := P' * P.map σ) (g' := P'.map σ * P) (by
      rw [mul_assoc, ← mul_assoc (P.map σ), e', one_mul, mul_eq_one_comm.1 e]) o
    have t1 := t o u i o b
    have t2 := t o' u' i o b
    rw [r.dot_singleton_coordinate u u' ne, ← z] at t2
    rw [(r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o u)).two, (mul_eq_zero.1 t2.symm).resolve_left (ε o').ne_zero] at t1
    omega
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (P.map σ), ← e, mul_assoc P, mul_assoc P, kernel_bracket_entry.2 fun i j z => ?_,
    mul_assoc, mul_assoc, mul_assoc, e', mul_one, mul_assoc]
  simp only [Units.coe_prod, map_prod]
  refine Finset.prod_bij (fun o _ => f o) f1 inj (fun b u => ?_) fun o u => ?_
  · obtain ⟨o, v, z⟩ := Finset.surj_on_of_inj_on_of_card_le (fun o _ => f o) f1 (fun o o' u u' => inj o u o' u') le_rfl b u
    exact ⟨o, v, z.symm⟩
  · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_ring_bifiltration_exp_mul_exp o u, ← Units.val_zpow_eq_zpow_val, ← _root_.zpow_mul, t o u i j z, ← mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end finite_scale_index.period_coordinate_list.MatrixModules
