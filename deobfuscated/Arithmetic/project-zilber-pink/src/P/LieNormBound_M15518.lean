import P.FixedIffComplexEigenvector_M37063

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : IsHypersurfacePresentation} {y b : complex_coordinate_condition D.n ℝ} {w : complex_coordinate_condition D.n ℂ}

theorem exists_lie_automorphism_inverse (h : y ∈ homogeneous_system_of_integral_extension D.L) (e : D.complex_structure_intertwine y *ᵥ w = -I • w) : SurjectiveParabolicLieEndomorphism D.L (D.e2 w) ∧ D.e2 w * scaled_matrix_intertwining (-ad D.L ℂ w) = 1 := by
  have k := ad_corrected_block_eq_commutator (L := D.L) (block_mem_lie_algebra_iff y) w
  rw [show corrected_block_apply D.L (block_mem_lie_algebra_iff y) *ᵥ w = w by rw [corrected_block_apply, smul_mulVec, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ w = _ from e, smul_smul]; simp] at k
  have c := coordinate_condition_of_mem h
  unfold valuation_two_family_condition at c
  have := (eventually_plane_integral_estimate (H := -corrected_block_apply D.L (block_mem_lie_algebra_iff y)) (W := ad D.L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  exact ⟨parabolic_automorphism_of_ad this, scaled_matrix_mul_neg_eq_one this⟩
theorem normalized_sub_mem_iff (h : y ∈ homogeneous_system_of_integral_extension D.L) (m : b ∈ block_diagonal_adjoint D.L y) {U : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (s : Lie.Sub D.L U)
    (t : ∀ x ∈ U, ad D.L ℝ y *ᵥ x ∈ U) : normalized_coordinate_ratio D.L y b - y ∈ U ↔ b ∈ U := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · let V := Submodule.span ℂ (block_mem_lie_algebra_iff '' (U : Set (complex_coordinate_condition D.n ℝ)))
    have k : ∀ z, (∀ x ∈ U, ad D.L ℝ z *ᵥ x ∈ U) → ∀ v ∈ V, D.pm z *ᵥ v ∈ V := fun z a v q => by
      have : ∀ v ∈ V, D.complex_structure_intertwine z *ᵥ v ∈ V := (Submodule.span_le (p := V.comap (D.complex_structure_intertwine z).mulVecLin)).2
        (Set.image_subset_iff.2 fun x c => Submodule.subset_span ⟨_, a x c, (complex_structure_intertwines_adjoint z x).symm⟩)
      rw [IsHypersurfacePresentation.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact V.smul_mem _ (sub_mem (V.smul_mem _ (this v q)) (this _ (this v q)))
    have shifted_commutator_sandwich_eq_zero := k y t
    have mul_106 := k (normalized_coordinate_ratio D.L y b) fun x c => by
      rw [← sub_add_cancel (normalized_coordinate_ratio D.L y b) y, ad_add_3, add_mulVec]; exact add_mem (s _ d x c) (t x c)
    have u := (projection_transition_det_ne_zero h m).isUnit
    obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (D.pm (normalized_coordinate_ratio D.L y b) * D.pm y +
      (1 - D.pm (normalized_coordinate_ratio D.L y b)) * (1 - D.pm y)).mulVecLin.restrict (p := V) (q := V) fun v q => by
        rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
        exact add_mem (mul_106 _ (shifted_commutator_sandwich_eq_zero v q)) (sub_mem (sub_mem q (shifted_commutator_sandwich_eq_zero v q)) (mul_106 _ (sub_mem q (shifted_commutator_sandwich_eq_zero v q)))))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (congrArg Subtype.val e)))
      ⟨_, mul_106 _ (Submodule.subset_span ⟨_, neg_mem d, rfl⟩)⟩
    replace q : _ *ᵥ v.1 = D.pm (normalized_coordinate_ratio D.L y b) *ᵥ block_mem_lie_algebra_iff (-(normalized_coordinate_ratio D.L y b - y)) := congrArg Subtype.val q
    rw [neg_sub, block_coordinates_eq_real, map_sub, mulVec_sub, ← block_coordinates_eq_real, ← block_coordinates_eq_real, (matrix_eigenvector_identity (D := D) (y := normalized_coordinate_ratio D.L y b)
      ((ad_mul_vec_self_1 _).trans (zero_smul ℂ _).symm)).1, mul_zero, mul_zero, sub_zero, mul_zero, zero_smul, sub_zero] at q
    rw [← real_part_pairing_eq_1 y b, ← normalized_pairing_eq h m, IsHypersurfacePresentation.co, ← q, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]
    refine Submodule.span_induction (p := fun v _ => ∀ c : ℂ, (fun i => ((c • v) i).re) ∈ U) ?_ (fun c => ?_) (fun v v' _ _ a a' c => ?_)
      (fun c' v _ a c => ?_) v.2 I
    · rintro _ ⟨x, a, rfl⟩ c
      exact Set.mem_of_eq_of_mem (funext fun i => by simp [block_mem_lie_algebra_iff]) (U.smul_mem c.re a)
    · exact Set.mem_of_eq_of_mem (funext fun i => by simp) U.zero_mem
    · rw [smul_add]; exact add_mem (a c) (a' c)
    · rw [smul_smul]; exact a _
  · obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (1 - ad D.L ℝ b).mulVecLin.restrict (p := U) (q := U) fun v q => by
        rw [mulVecLin_apply, sub_mulVec, one_mulVec]; exact sub_mem q (s b d v q))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (is_unit_det_one_sub_ad m)) (congrArg Subtype.val e)))
      ⟨_, U.smul_mem (-2) (t b d)⟩
    replace q : (1 - ad D.L ℝ b) *ᵥ v.1 = (-2 : ℝ) • ad D.L ℝ y *ᵥ b := congrArg Subtype.val q
    rw [← (cayley_transform_eq_iff (y' := v.1 + y) m).2 (by rw [mulVec_add, q, sub_mulVec, add_mulVec, ad_mul_vec_eq_neg_swap b]; module), add_sub_cancel_right]
    exact v.2

theorem lie_norm_bound : Lie.bounded_convex_lie_chart_laws := fun n L J h => by
  let D : IsHypersurfacePresentation := ⟨n, L, J, h⟩
  have x : J ∈ D.X := mem_connectedComponentIn h
  rw [chart_eq_block_adjoint (D := D) h]
  refine ⟨⟨fun b m => (map_mem_valuation_subring_iff h).1.ge ⟨b, m, rfl⟩, fun b m b' m' e => ?_, (map_mem_valuation_subring_iff h).1.le⟩, convex_adjoint_domain,
    (adjoint_positive_locus_eq h).isBounded.subset fun b m => ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, (map_mem_valuation_subring_iff h).2, ?_, fun y m => ?_,
    fun b m => ?_⟩
  · rw [← real_part_pairing_eq_1 (D := D) J b, ← normalized_pairing_eq h m, show normalized_coordinate_ratio D.L J b = normalized_coordinate_ratio D.L J b' from e, normalized_pairing_eq h m', real_part_pairing_eq_1]
  · have := finrank_residue_inf_plane (D := D) (U := ⊤) ⟨x, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
    rw [IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, show derivation_residue_set ⊤ = ⊤ from eq_top_iff.2 fun _ _ => mem_derivation_residue_set_top, top_inf_eq] at this
    exact (lie_matrix_norm_bound D J x).2.1 ▸ this
  · obtain ⟨b, q, rfl⟩ := (map_mem_valuation_subring_iff h).1.le m
    obtain ⟨Y, p, e, -⟩ := exists_normalized_orbit_representative h q
    exact ⟨Y, (mem_positive_part_iff (D := D)).2 p, ⟨IsUnit.of_mul_eq_one _ (exp_neg_mul_exp _), map_exp_ad_eq_conj Y⟩, e⟩
  obtain ⟨a, i⟩ := exists_lie_automorphism_inverse (D := D) h (pairing_eigenvector_neg_imaginary m.1)
  obtain ⟨t1, t2⟩ := period_uniformization_of_block_mem x m
  refine ⟨⟨IsUnit.of_mul_eq_one _ i, a⟩, fun B f => ⟨t1, ?_, (rank_mul_eq_right_of_isUnit_det _ (of B)
    (isUnit_det_of_right_inverse i)).trans f.2.2⟩, fun U => normalized_sub_mem_iff (D := D) h m⟩
  ext k j
  have u : bounded_lattice_pairs_of_mem L (block_mem_lie_algebra_iff J) fun k => B k j := (hypersurface_evaluation_eq D J ▸ (fixed_iff_complex_eigenvector (D := D) h).2 (funext fun k => by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification]; exact congrFun₂ f.2.1 k j) :)
  have := (fixed_iff_complex_eigenvector (mem_homogeneous_system_1 t1)).1 ((congrArg (· *ᵥ _) (hypersurface_evaluation_eq D _)).trans
    ((bounded_lattice_pairs_of_mem.sta_101 (coordinate_condition_of_mem (mem_homogeneous_system_1 t1)) (a.valuation_det_le_of_span i (coordinate_condition_of_mem h)) (hypersurface_evaluation_eq D _ ▸ t2 :) _).2 (a.up i u)))
  rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification] at this
  exact congrFun this k


end finite_scale_index.L
