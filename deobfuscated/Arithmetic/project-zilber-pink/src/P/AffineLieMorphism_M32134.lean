import P.ExistsAlgEquivOfFixedValues_M32383
import P.ExistsRightInverseMinorBound_M80079
import P.TendstoOfFlatValuationTransfer_M83568
import P.NormalizedCoeffAutomorphism_M49642

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
open finite_scale_index.bounded_affine_hypersurface_realization (HermitianLieRepresentation InvolutionPreservingRepresentation complex_matrix_condition_9 coefficient_bound_of_algebraic_independence weighted_derivative_sequence valuation_bound_weighted_family RationalBoxApproximation FilteredCoefficientConditions WeightedIrreducibilityBounds valuation_subring_encard_bound)
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)
variable {D : IsHypersurfacePresentation} {J : complex_coordinate_condition D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : InvariantTensorStabilizer → ι → ℤ}
  {𝔪 : Submodule ℂ (InvolutionPreservingRepresentation ι)} {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι} {σ τ : InvariantTensorStabilizer} {x y : complex_coordinate_condition D.n ℂ} {X Y : InvolutionPreservingRepresentation ι}

section
variable {n m : ℕ} (t : Matrix (Fin m) (Fin n) ℚ)
theorem coordinate_matrix_action_1 (v : complex_coordinate_condition n ℚ) : intermediate_field_of_polynomial_hypotheses (t *ᵥ v) = com_124 t *ᵥ intermediate_field_of_polynomial_hypotheses v := funext fun i => by simp [intermediate_field_of_polynomial_hypotheses, com_124, mulVec, dotProduct]
theorem complex_coordinates_mul_vec (v : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff (aeval_eq_zero_iff_of_prime_relation t v) = com_124 t *ᵥ block_mem_lie_algebra_iff v := funext fun i => by simp [block_mem_lie_algebra_iff, aeval_eq_zero_iff_of_prime_relation, com_124, mulVec, dotProduct]
theorem stabilizer_commutes_quadratic_mul_vec (σ : InvariantTensorStabilizer) (v : complex_coordinate_condition n ℂ) : S σ (com_124 t *ᵥ v) = com_124 t *ᵥ S σ v :=
  (apply_mul_vec σ v _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _))
theorem rational_vector_mem_algebra (v : complex_coordinate_condition n ℚ) : GeneratedFunctionAlgebra E (intermediate_field_of_polynomial_hypotheses v) := fun _ => SubfieldClass.ratCast_mem E _
theorem linear_maps_eq_of_agree {V : Type} [AddCommGroup V] [Module ℂ V] {f g : complex_coordinate_condition n ℂ →ₗ[ℂ] V} (a : ∀ v, f (intermediate_field_of_polynomial_hypotheses v) = g (intermediate_field_of_polynomial_hypotheses v)) (v : complex_coordinate_condition n ℂ) :
    f v = g v := LinearMap.congr_fun ((Pi.basisFun ℂ _).ext fun j => by rw [Pi.basisFun_apply, ← transform_single_one, a]) v
theorem bracket_complexify_right {ω : transform_compatible D.n ℚ} (a : ω ∈ matrix_sequence_congruence D) (x y : complex_coordinate_condition D.n ℂ) : com_124 ω *ᵥ B D.L x y = B D.L x (com_124 ω *ᵥ y) :=
  linear_maps_eq_of_agree (f := (com_124 ω).mulVecLin ∘ₗ (B D.L).flip y) (g := (B D.L).flip (com_124 ω *ᵥ y)) (fun u =>
    linear_maps_eq_of_agree (f := (com_124 ω).mulVecLin ∘ₗ B D.L (intermediate_field_of_polynomial_hypotheses u)) (g := B D.L (intermediate_field_of_polynomial_hypotheses u) ∘ₗ (com_124 ω).mulVecLin) (fun v => by
      simp only [LinearMap.comp_apply, mulVecLin_apply, ← coordinate_matrix_action_1, ← bilinear_form_transform, mulVec_mulVec, a u]) y) x
theorem weighted_trace_comparison (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (cm : complex_matrix_function_condition E) {c : ℂ} (a : ∀ σ : InvariantTensorStabilizer, (∀ y ∈ E, σ y = y) → σ c = c) : c ∈ E :=
  have := cm.1
  SiegelGeometry.CompatibleRealComplexCoordinates.nor_100 a2 (K := E.toSubfield) (Module.finBasis ℚ E).equivFun.injective.countable a
end
theorem ad_annihilates_of_nilpotent_projection (s : WeightedIrreducibilityBounds 𝔪) (a : X ∈ 𝔪) (c : FilteredCoefficientConditions 𝔪 X) : X = 0 := by
  refine Submodule.span_singleton_eq_bot.1 ((s.min (ℂ ∙ X) ((Submodule.span_singleton_le_iff_mem _ _).2 a) fun Y b Z d => ?_).resolve_right
    fun e => s.ne.elim fun Y b => b.2 fun Z d => ?_)
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 d
    rw [mul_smul_comm, smul_mul_assoc, c Y b, sub_self]; exact zero_mem _
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 (e.ge b.1)
    rw [mul_smul_comm, smul_mul_assoc, c Z d]
variable (E ρ) in
def AffineLieMorphism : Submodule ℂ (complex_coordinate_condition D.n ℂ) := ⨅ (σ : InvariantTensorStabilizer) (_ : ¬ PadicComplexValuation E σ (.refl ℂ)), (LinearMap.ker ρ).comap (S σ)
theorem mem_affine_lie_morphism_iff : x ∈ AffineLieMorphism E ρ ↔ ∀ σ, PadicComplexValuation E σ (.refl ℂ) ∨ ρ (S σ x) = 0 := by
  simp only [AffineLieMorphism, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]
theorem action_mem_affine_lie (p : PadicComplexValuation E τ (.refl ℂ)) (a : x ∈ AffineLieMorphism E ρ) : S τ x ∈ AffineLieMorphism E ρ := mem_affine_lie_morphism_iff.2 fun σ =>
  (mem_affine_lie_morphism_iff.1 a (τ.trans σ)).imp_left fun q u v w => (congrArg σ (p u v w)).symm.trans (q u v w)
theorem valuation_refl : PadicComplexValuation E exists_alg_equiv_of_fixed_values (.refl ℂ) := fun _ _ => id

variable (R : HermitianLieRepresentation D J E h ν 𝔪 ρ)
include R
theorem representation_bracket (x y : complex_coordinate_condition D.n ℂ) : ρ (B D.L x y) = ρ x * ρ y - ρ y * ρ x := R.lie x y
theorem exists_polynomial_lift_2 (a : ∀ σ, ρ (S σ x) = ρ (S σ y)) : x = y :=
  sub_eq_zero.1 (R.inj _ fun σ => show ρ (S σ (x - y)) = 0 by rw [map_sub, map_sub, a, sub_self])
theorem weight_intertwine_neg (x : complex_coordinate_condition D.n ℂ) : (ρ x)ᴴ * diagonal h + diagonal h * ρ (S exists_alg_equiv_of_fixed_values x) = 0 := R.ad_kernel_stable x
theorem diagonal_mul_cancel_left (a : diagonal h * X = diagonal h * Y) : X = Y := Matrix.ext fun p q =>
  mul_left_cancel₀ (R.mem.2.2.2 p).2.2 (by rw [← diagonal_mul, a, diagonal_mul])
theorem representation_twist_eq (a : (ρ x)ᴴ * diagonal h + diagonal h * Y = 0) : ρ (S exists_alg_equiv_of_fixed_values x) = Y :=
  diagonal_mul_cancel_left R (add_left_cancel ((weight_intertwine_neg R x).trans a.symm))
theorem conjugate_representation_formula (σ : InvariantTensorStabilizer) (x : complex_coordinate_condition D.n ℂ) : ρ (S σ.symm (B D.L (block_mem_lie_algebra_iff J) x)) =
    σ.symm I • (ρ (S σ.symm x) * coefficient_bound_of_algebraic_independence (ν σ) - coefficient_bound_of_algebraic_independence (ν σ) * ρ (S σ.symm x)) := by rw [action_map_binary_operation]; exact R.con_105 σ _
omit R in
theorem representation_entry_eq_sum (x : complex_coordinate_condition D.n ℂ) (p q : ι) : ρ x p q = ∑ k, x k * ρ (Pi.single k 1) p q := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
theorem mem_ring_iff_uniform_scaling (a : GeneratedFunctionAlgebra E x) : complex_matrix_condition_9 E (ρ x) := fun p q => by
  rw [representation_entry_eq_sum]; exact sum_mem fun k _ => mul_mem (a k) (R.exists_uniform_residue_bound k p q)
theorem representation_action_eq_map (a : ∀ y ∈ E, σ y = y) (x : complex_coordinate_condition D.n ℂ) : ρ (S σ x) = (ρ x).map σ := Matrix.ext fun p q => by
  rw [map_apply, representation_entry_eq_sum, representation_entry_eq_sum x, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, a _ (R.exists_uniform_residue_bound k p q)]; rfl
theorem representation_twist_eq_zero (p : PadicComplexValuation E σ (.refl ℂ)) (a : ρ x = 0) : ρ (S σ x) = 0 := by
  rcases p.symm.exists_rescaled_parameter_bounds R.mem.2.1 with k | k
  · rw [representation_action_eq_map R k, a, Matrix.map_zero _ (map_zero σ)]
  · rw [← subspace_image_involution (S σ x)]
    refine representation_twist_eq R ?_
    rw [reindex_reindex_1, representation_action_eq_map R (σ := σ.trans exists_alg_equiv_of_fixed_values) fun y b => (congrArg star (k y b)).trans (star_star y), a, Matrix.map_zero _ (map_zero _)]
    simp
theorem affine_lie_injective (a : x ∈ AffineLieMorphism E ρ) (b : y ∈ AffineLieMorphism E ρ) (e : ρ x = ρ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ =>
  (mem_affine_lie_morphism_iff.1 (sub_mem a b) σ).elim (fun p => representation_twist_eq_zero R p (by rw [map_sub, e, sub_self])) id)
theorem bracket_mem_affine_lie_morphism (x : complex_coordinate_condition D.n ℂ) (a : y ∈ AffineLieMorphism E ρ) : B D.L x y ∈ AffineLieMorphism E ρ := mem_affine_lie_morphism_iff.2 fun σ => (mem_affine_lie_morphism_iff.1 a σ).imp_right fun z => by
  rw [action_map_binary_operation, representation_bracket R, z]; simp
theorem exists_affine_lie_preimage (a : X ∈ 𝔪) : ∃ x ∈ AffineLieMorphism E ρ, ρ x = X := (R.lift X a).imp fun _ b => ⟨mem_affine_lie_morphism_iff.2 b.2, b.1⟩
theorem exists_image_ne_zero : ∃ v, ρ (intermediate_field_of_polynomial_hypotheses v) ≠ 0 := not_forall.1 fun z => R.mem.2.2.1.ne.elim fun X a => a.2 fun Y _ => by
  obtain ⟨x, -, rfl⟩ := exists_affine_lie_preimage R a.1
  rw [linear_maps_eq_of_agree (g := 0) z]; simp
theorem representation_action_sum : ∃ T : Finset InvariantTensorStabilizer, ∀ τ, ∃ σ ∈ T, PadicComplexValuation E (σ.trans τ) (.refl ℂ) ∧ ∀ u : InvariantTensorStabilizer → complex_coordinate_condition D.n ℂ, (∀ σ, u σ ∈ AffineLieMorphism E ρ) →
    ρ (S τ (∑ σ ∈ T, S σ (u σ))) = ρ (S (σ.trans τ) (u σ)) := by
  obtain ⟨θ, h_le_4518, -, h_loc_18791, h_loc_8123, T, T1, adjoint_translation_formula⟩ := height_data_reindex R.mem.2.1
  refine ⟨T, fun τ => (T1 τ.symm).imp fun σ a => ⟨a.1, h_loc_8123 _ _ (τ.eq_symm_apply.1 a.2), fun u b => ?_⟩⟩
  simp only [map_sum, reindex_reindex_1]
  exact Finset.sum_eq_single_of_mem σ a.1 fun σ' c d => (mem_affine_lie_morphism_iff.1 (b σ') (σ'.trans τ)).resolve_left fun p =>
    d (adjoint_translation_formula σ' c σ a.1 ((τ.eq_symm_apply.2 (p θ h_le_4518 h_loc_18791)).trans a.2.symm))
theorem exists_self_adjoint_scalar_action {ω : transform_compatible D.n ℚ} (a : ω ∈ matrix_sequence_congruence D) : ∃ f ∈ E, star f = f ∧ ∀ x, ρ (com_124 ω *ᵥ x) = f • ρ x := by
  obtain ⟨v, wed_100⟩ := exists_image_ne_zero R
  obtain ⟨f, y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ (f : ℂ) (y : _), ρ y ≠ 0 ∧ ρ (com_124 ω *ᵥ y - f • y) = 0 := by
    by_contra! c
    refine wed_100 (((Module.End.iSup_maxGenEigenspace_eq_top (com_124 ω).mulVecLin).ge.trans (iSup_le (a := LinearMap.ker ρ) fun f y b => ?_))
      (Submodule.mem_top (x := intermediate_field_of_polynomial_hypotheses v)))
    replace b := (Module.End.mem_maxGenEigenspace _ _ _).1 b
    obtain ⟨k, b⟩ := b
    induction k generalizing y with
    | zero => rw [show y = 0 from b]; exact zero_mem _
    | succ k ih => exact by_contra fun z => c f y z (ih (com_124 ω *ᵥ y - f • y) (by rw [pow_succ] at b; exact b))
  let g := ρ ∘ₗ ((com_124 ω).mulVecLin - f • .id)
  have hg : ∀ x, g x = ρ (com_124 ω *ᵥ x - f • x) := fun _ => rfl
  have chart_repr_eventually_eq_comp : ∀ x y, g (B D.L x y) = ρ x * g y - g y * ρ x := fun x y => by rw [hg, hg, bracket_complexify_right a, ← map_smul, ← map_sub, representation_bracket R]
  have e := (R.mem.2.2.1.min ((LinearMap.ker g).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X b => by
    obtain ⟨x, -, rfl⟩ := exists_affine_lie_preimage R b
    rintro _ ⟨y, c, rfl⟩
    exact ⟨_, (chart_repr_eventually_eq_comp x y).trans (by rw [show g y = 0 from c]; simp), representation_bracket R x y⟩).resolve_left fun z => mixed_anticommutator_eq_scaled_delta (z.le ⟨y, y2, rfl⟩)
  have k : ∀ x, ρ (com_124 ω *ᵥ x) = f • ρ x := fun x => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, ← hg]
    refine ad_annihilates_of_nilpotent_projection R.mem.2.2.1 (R.ran _) fun Y b => ?_
    obtain ⟨y, c, rfl⟩ := e.ge b
    rw [eq_comm, ← sub_eq_zero, ← chart_repr_eventually_eq_comp, prod_linear_combinations_eq_det_smul, map_neg, chart_repr_eventually_eq_comp, show g y = 0 from c]; simp
  obtain ⟨p, q, d⟩ : ∃ p q, ρ (intermediate_field_of_polynomial_hypotheses v) p q ≠ 0 := by_contra fun z => wed_100 (Matrix.ext fun p q => by_contra fun d => z ⟨p, q, d⟩)
  refine ⟨f, ?_, smul_left_injective ℂ wed_100 ?_, k⟩
  · rw [(eq_div_iff d).2 (congrFun (congrFun (k (intermediate_field_of_polynomial_hypotheses v)) p) q).symm, ← coordinate_matrix_action_1]
    exact div_mem (mem_ring_iff_uniform_scaling R (rational_vector_mem_algebra _) p q) (mem_ring_iff_uniform_scaling R (rational_vector_mem_algebra _) p q)
  · have := representation_twist_eq_zero R valuation_refl (x := com_124 ω *ᵥ intermediate_field_of_polynomial_hypotheses v - f • intermediate_field_of_polynomial_hypotheses v) (by rw [map_sub, map_smul, k, sub_self])
    rw [map_sub, stabilizer_commutes_quadratic_mul_vec, map_smul_semilinear, matrix_action_invariant, map_sub, map_smul, k, sub_eq_zero] at this
    exact this.symm
variable (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws)
include a2
theorem generated_function_of_affine_lie (a : x ∈ AffineLieMorphism E ρ) (b : complex_matrix_condition_9 E (ρ x)) : GeneratedFunctionAlgebra E x := fun k => weighted_trace_comparison a2 R.mem.2.1 fun σ c => congrFun
  (affine_lie_injective R (action_mem_affine_lie (fun u v _ => c u v) a) a ((representation_action_eq_map R c x).trans (Matrix.ext fun p q => c _ (b p q)))) k
theorem exists_preimage_of_skew_relation (a : X ∈ 𝔪) (b : complex_matrix_condition_9 E X) (c : Xᴴ * diagonal h + diagonal h * X = 0) : ∃ v, ρ (intermediate_field_of_polynomial_hypotheses v) = X := by
  obtain ⟨x, x1, rfl⟩ := exists_affine_lie_preimage R a
  obtain ⟨T, hT⟩ := representation_action_sum R
  have k : ∀ τ, ρ (S τ (∑ σ ∈ T, S σ x)) = ρ x := fun τ => by
    obtain ⟨σ, -, p, e⟩ := hT τ
    rw [e _ fun _ => x1]
    rcases p.symm.exists_rescaled_parameter_bounds R.mem.2.1 with k | k
    exacts [congrArg ρ ((generated_function_of_affine_lie R a2 x1 b).congr k), (congrArg ρ ((generated_function_of_affine_lie R a2 x1 b).conj k)).trans (representation_twist_eq R c)]
  choose q hq using fun i => fixed_of_rational_approximation a2 (c := (∑ σ ∈ T, S σ x) i) fun τ => congrFun
    (exists_polynomial_lift_2 R (x := S τ _) fun σ => (k (τ.trans σ)).trans (k σ).symm) i
  exact ⟨q, (congrArg ρ (funext hq)).trans (k (.refl ℂ))⟩
theorem exists_rational_matrix_realization (Φ : InvolutionPreservingRepresentation ι →ₗ[ℂ] InvolutionPreservingRepresentation ι) (a : ∀ v, Φ (ρ (intermediate_field_of_polynomial_hypotheses v)) ∈ 𝔪 ∧ complex_matrix_condition_9 E (Φ (ρ (intermediate_field_of_polynomial_hypotheses v))) ∧
    (Φ (ρ (intermediate_field_of_polynomial_hypotheses v)))ᴴ * diagonal h + diagonal h * Φ (ρ (intermediate_field_of_polynomial_hypotheses v)) = 0) : ∃ t : transform_compatible D.n ℚ, ∀ x, ρ (com_124 t *ᵥ x) = Φ (ρ x) := by
  choose w hw using fun j => exists_preimage_of_skew_relation R a2 (a (Pi.single j 1)).1 (a _).2.1 (a _).2.2
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := ρ ∘ₗ (com_124 _).mulVecLin) (g := Φ ∘ₗ ρ) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one, ← transform_single_one, ← hw]; rfl
theorem smul_mem_sum_bound {f : ℂ} (a : f ∈ E) (b : star f = f) : ∃ ω ∈ matrix_sequence_congruence D, ∀ x, ρ (com_124 ω *ᵥ x) = f • ρ x := by
  obtain ⟨ω, e⟩ := exists_rational_matrix_realization R a2 (f • .id) fun v => by
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    refine ⟨𝔪.smul_mem _ (R.ran _), fun p q => mul_mem a (mem_ring_iff_uniform_scaling R (rational_vector_mem_algebra v) p q), ?_⟩
    have := weight_intertwine_neg R (intermediate_field_of_polynomial_hypotheses v)
    rw [matrix_action_invariant] at this
    rw [conjTranspose_smul, b, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_zero]
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at e
  exact ⟨ω, fun z => ext_iff_mulVec.2 fun v => rat_matrix_map_injective (exists_polynomial_lift_2 R fun σ => by
    simp only [← mulVec_mulVec, bilinear_form_transform, coordinate_matrix_action_1 ω, stabilizer_commutes_quadratic_mul_vec, action_map_binary_operation, e, representation_bracket R, smul_sub, mul_smul_comm, smul_mul_assoc]), e⟩
omit R
theorem exists_common_valuation_denominator : valuation_subring_encard_bound := fun _ _ _ _ _ _ _ _ _ _ R => ⟨fun _ a b => ⟨let ⟨x, c, d⟩ := exists_affine_lie_preimage R a; ⟨x, d, generated_function_of_affine_lie R a2 c (by rwa [d]),
  mem_affine_lie_morphism_iff.1 c⟩, exists_preimage_of_skew_relation R a2 a b⟩, fun _ => exists_self_adjoint_scalar_action R, fun _ => smul_mem_sum_bound R a2⟩

end finite_scale_index.LT.A
