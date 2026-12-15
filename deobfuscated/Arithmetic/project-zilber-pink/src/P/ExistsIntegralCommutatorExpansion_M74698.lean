import P.MRingComplexityFiltration_M25505
import P.MulEqOfComplexStructureCommutator_M79028
import P.ExistsGeometricBoundOfGenerators_M57893
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.cross_ratios_in_subfield.NatBoundIndex
open Matrix Finset finite_scale_index.L Module
open scoped ComplexOrder

variable {n : ℕ} {L : IntegralLieBracket n}
theorem optional_place_transition (z u : complex_coordinate_condition n ℂ) : star (ad L ℂ z *ᵥ u) = ad L ℂ (star z) *ᵥ star u := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem star_complexification_real (y : complex_coordinate_condition n ℝ) : star (block_mem_lie_algebra_iff y) = block_mem_lie_algebra_iff y := funext fun i => Complex.conj_ofReal (y i)
theorem exists_rational_intertwiner_of_weight_vanishing (y : complex_coordinate_condition n ℂ) (w : complex_coordinate_condition n ℂ) : affine_map_intertwines L y *ᵥ w = w + (2 : ℂ) • ad L ℂ y *ᵥ ad L ℂ y *ᵥ w := by
  rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem star_mul_vec_intertwine (y : complex_coordinate_condition n ℝ) (w : complex_coordinate_condition n ℂ) : star (affine_map_intertwines L (block_mem_lie_algebra_iff y) *ᵥ w) = affine_map_intertwines L (block_mem_lie_algebra_iff y) *ᵥ star w := by
  rw [exists_rational_intertwiner_of_weight_vanishing, exists_rational_intertwiner_of_weight_vanishing, star_add, star_smul, optional_place_transition, optional_place_transition, star_complexification_real, star_ofNat]
variable (L) in
def monodromy_comparison_condition : complex_coordinate_condition n ℂ →ₗ[ℂ] End ℂ (complex_coordinate_condition n ℂ) := toLin'.toLinearMap ∘ₗ matrix_to_derivation_polynomial L ℂ
theorem exists_integral_commutator_expansion (x v : complex_coordinate_condition n ℂ) : monodromy_comparison_condition L x v = ad L ℂ x *ᵥ v := rfl
theorem linear_map_mem_of_span {U : RootCorootAxioms n} {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ x ∈ U, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ W) : exists_uniform_bound_of_small_sq_integral U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem exists_common_valuation_denominator {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {c : complex_coordinate_condition D.n ℂ} : has_scaled_derivative_denominators (monodromy_comparison_condition D.L) (exists_uniform_bound_of_small_sq_integral U) c ↔ c ∈ exists_uniform_bound_of_small_sq_integral (D.exists_common_valuation_denominator U) := by
  refine ⟨fun h => mem_cell_iff_scaled_bounds.2 fun φ => mem_matrix_centralizer_iff.2 fun x a => funext fun i => ?_, fun h => linear_map_mem_of_span (W := LinearMap.ker ((monodromy_comparison_condition D.L).flip c))
    fun x a => linear_map_mem_of_span (W := LinearMap.ker (monodromy_comparison_condition D.L (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)))) (fun z b => ?_) h⟩
  · have := congrArg φ (congrFun (h _ (Submodule.subset_span ⟨x, a, rfl⟩)) i)
    rw [exists_integral_commutator_expansion, ad_complexification, ad_rat_cast_2] at this
    simpa [exists_positive_trace_ratio, mulVec, dotProduct, ← Rat.smul_def] using this
  · rw [LinearMap.mem_ker, exists_integral_commutator_expansion, ad_complexification, ← complexify_mul_vec_1, real_ad_rat, mem_matrix_centralizer_iff.1 b x a]
    exact funext fun _ => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]

theorem addition_formula_derivatives (o : even_theta_compatibility) {𝔥 : Set (transform_compatible n ℂ)} {U : RootCorootAxioms n} {V : Submodule ℂ (complex_coordinate_condition n ℂ)} (i : ∀ x ∈ 𝔥, ∃ a ∈ V, x = ad L ℂ a)
    (H : ∀ T P, MonodromySubspaceConditions L T P → (∀ x ∈ 𝔥, Mri_100 P x) → AlgebraicCoordinateData P U) (h : complex_coordinate_condition n ℂ) (sum_vanishes_iff_on_uniqueness_sets : ⨆ t : ℝ, End.eigenspace (monodromy_comparison_condition L h) t = ⊤)
    (v : V ≤ bounded_range_condition (monodromy_comparison_condition L h)) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, a ∈ bounded_range_condition (monodromy_comparison_condition L h) ∧ (a ∈ bounded_range_condition (monodromy_comparison_condition L (-h)) → monodromy_comparison_condition L h a = 0) := by
  obtain ⟨T, P, t, g, m, t0, e⟩ := o n L (ad L ℂ h) (fun x => (ad_mul_vec_eq_commutator h x).symm) sum_vanishes_iff_on_uniqueness_sets
  have cont_diff_at_smul_fderiv_apply : ∀ a, ∑ k ∈ T, P k *ᵥ a = a := fun a => by rw [← sum_mulVec, g.sum, one_mulVec]
  have ev : ∀ k a, ad L ℂ h *ᵥ P k *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by rw [mulVec_mulVec, e, smul_mulVec]
  have subset_polynomial : ∀ k a, P k *ᵥ ad L ℂ h *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by
    rw [← cont_diff_at_smul_fderiv_apply a, mulVec_sum, mulVec_sum, mulVec_sum, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [ev, mulVec_smul]
    by_cases q : k = l
    · rw [q]
    · rw [mulVec_mulVec, g.mul_vec_eq_zero_iff_of_intertwining k l q, zero_mulVec, smul_zero, smul_zero]
  have kl : ∀ k (s : ℝ) a, ad L ℂ h *ᵥ a = (s : ℂ) • a → (k ∈ T → t k ≠ s) → P k *ᵥ a = 0 := fun k s a q z => by
    by_cases c : k ∈ T
    · have := subset_polynomial k a
      rw [q, mulVec_smul, ← sub_eq_zero, ← sub_smul] at this
      exact (smul_eq_zero.1 this).resolve_left fun w => z c (Complex.ofReal_injective (sub_eq_zero.1 w)).symm
    · rw [g.off k c, zero_mulVec]
  have polynomial_family_relation_of_det_bound : ∀ k < 0, bounded_range_condition (monodromy_comparison_condition L h) ≤ LinearMap.ker (P k).mulVecLin := fun k com_109 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k s a q fun c => ((m (Or.inr c) (Or.inl rfl) com_109).trans_le (t0.trans_le s0)).ne
  have zero_free_polydisc_iff_ring_bifiltration : ∀ k > 0, bounded_range_condition (monodromy_comparison_condition L (-h)) ≤ LinearMap.ker (P k).mulVecLin := fun k com_109 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k (-s) a (by rw [Complex.ofReal_neg, neg_smul, ← q, exists_integral_commutator_expansion, ad_neg_2, neg_mulVec, neg_neg])
      fun c => (((neg_nonpos.2 s0).trans t0.ge).trans_lt (m (Or.inl rfl) (Or.inr c) com_109)).ne'
  have chart_linear_comp_eq_transition := H T P g fun x hx k l kl => by
    obtain ⟨a, b, rfl⟩ := i x hx
    rw [← cont_diff_at_smul_fderiv_apply a, ad_sum_1, mul_sum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    by_cases q : l = j + k
    · rw [show P j *ᵥ a = 0 from polynomial_family_relation_of_det_bound j (by omega) (v b), ad_zero_2, mul_zero, zero_mul]
    · exact g.exists_integral_commutator_expansion j k l a q
  intro a ha
  have z : ∀ k < 0, P k *ᵥ a = 0 := fun k com_109 => linear_map_mem_of_span (W := LinearMap.ker (P k).mulVecLin) (fun x b =>
    (congrArg (P k *ᵥ ·) (funext fun i => Complex.ofReal_ratCast (x i))).trans (chart_linear_comp_eq_transition x b k com_109)) ha
  refine ⟨cont_diff_at_smul_fderiv_apply a ▸ Submodule.sum_mem _ fun k c => ?_, fun w => ?_⟩
  · rcases lt_or_ge k 0 with q | q
    · rw [z k q]; exact zero_mem _
    · exact Submodule.subset_span ⟨t k, t0.ge.trans (m.monotoneOn (Or.inl rfl) (Or.inr c) q), ev k a⟩
  · rw [exists_integral_commutator_expansion, ← cont_diff_at_smul_fderiv_apply a, mulVec_sum]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_trichotomy k 0 with q | rfl | q
    · rw [z k q, mulVec_zero]
    · rw [ev, t0, Complex.ofReal_zero, zero_smul]
    · rw [show P k *ᵥ a = 0 from zero_free_polydisc_iff_ring_bifiltration k q w, mulVec_zero]

theorem polynomial_prime_criterion_6 : prime_polynomial_of_even_theta := fun o D y hy 𝔥 h1 h2 => by
  have h := mem_homogeneous_system_1 hy
  have i : ∀ x ∈ 𝔥, ∃ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, x = ad D.L ℂ a := fun x m => by
    obtain ⟨a, rfl⟩ := exists_ad_eq_of_derivation h fun a => ((h1 x m).1 a).symm
    exact ⟨a, Submodule.subset_span m, rfl⟩
  have sp : ∀ (W : Submodule ℂ (complex_coordinate_condition D.n ℂ)) w, (∀ x ∈ 𝔥, x *ᵥ w ∈ W) → ∀ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, monodromy_comparison_condition D.L a w ∈ W :=
    fun W w k => Submodule.span_le (p := W.comap ((monodromy_comparison_condition D.L).flip w)) |>.2 fun a m => k _ m
  obtain ⟨Q, q, e⟩ : ∃ Q : transform_compatible D.n ℂ, Q.PosDef ∧ Q = -(scaled_mul_mem_filtration D.L ℂ * affine_map_intertwines D.L (block_mem_lie_algebra_iff y)) := ⟨_, constant_coeff_pos_of_quadratic h.2, by
    rw [affine_map_intertwines, complex_filtration_equals_real_image, ad_complexification]
    ext a b
    simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite]⟩
  have ay : ∀ a ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y), ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) :=
    linear_map_mem_of_span (W := (exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y)).comap (monodromy_comparison_condition D.L (block_mem_lie_algebra_iff y))) fun x b => by
      rw [Submodule.mem_comap, exists_integral_commutator_expansion, ad_complexification, ← complexify_mul_vec_1]
      exact mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 ((lie_compatible_of_small_range (small_range_sequence_of_det hy)).2.2 x b) (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)
  obtain ⟨σ, hσ⟩ : ∃ σ : complex_coordinate_condition D.n ℂ →ₛₗ[starRingEnd ℂ] complex_coordinate_condition D.n ℂ, ∀ a, σ a = -(affine_map_intertwines D.L (block_mem_lie_algebra_iff y) *ᵥ star a) :=
    ⟨⟨⟨fun a => -(affine_map_intertwines D.L (block_mem_lie_algebra_iff y) *ᵥ star a), fun a b => by rw [star_add, mulVec_add, neg_add]⟩, fun c a => by
      simp only [star_smul, mulVec_smul, smul_neg, starRingEnd_apply]⟩, fun _ => rfl⟩
  obtain ⟨A, B⟩ := iterate_monomial_independence (σ := σ)
    { inner := fun u v => star u ⬝ᵥ Q *ᵥ v
      conj_inner_symm := fun u v => by
        rw [star_dotProduct v, starRingEnd_apply, star_star, star_mulVec, q.1.eq, ← dotProduct_mulVec]
      re_inner_nonneg := fun u => q.posSemidef.re_dotProduct_nonneg u
      add_left := fun u v w => by rw [star_add, add_dotProduct]
      smul_left := fun u v c => by rw [star_smul, smul_dotProduct]; rfl
      definite := fun u z => by_contra fun k => (q.dotProduct_mulVec_pos k).ne' z }
    ⟨ad_mul_vec_eq_neg_swap, fun a b => LinearMap.ext fun v => by
      simp only [exists_integral_commutator_expansion, ad_mul_vec_eq_commutator, LinearMap.sub_apply, End.mul_apply, sub_mulVec, mulVec_mulVec], toLin'.injective.comp (ad_injective_1 h), fun d k => by
        obtain ⟨δ, rfl⟩ := toLin'.surjective d
        obtain ⟨a, rfl⟩ := exists_ad_eq_of_derivation (δ := δ) h fun x => toLin'.injective (by rw [map_sub, toLin'_mul, toLin'_mul]; exact k x)
        exact ⟨a, rfl⟩, fun a m c k => sp ⊥ c (fun x b => (h1 x b).2 c (exists_common_valuation_denominator.1 k)) a m, addition_formula_derivatives o i h2⟩
    (fun a u v => by
      show star (ad D.L ℂ (σ a) *ᵥ u) ⬝ᵥ Q *ᵥ v = star u ⬝ᵥ Q *ᵥ ad D.L ℂ a *ᵥ v
      rw [optional_place_transition, hσ, star_neg, star_mul_vec_intertwine, star_star, e, ad_neg_2, neg_mulVec, neg_mulVec, neg_mulVec, neg_dotProduct_neg, ← mulVec_mulVec,
        ← mulVec_mulVec, ad_skew_adjoint, (parabolic_lie_automorphism_affine (ad_cube_eq_neg h)).exists_integral_commutator_expansion, dotProduct_neg])
    (linear_map_mem_of_span (W := (exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y)).comap σ) fun x b => by
      have m : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) := Submodule.subset_span ⟨x, b, rfl⟩
      rw [Submodule.mem_comap, hσ, star_complexification_real, exists_rational_intertwiner_of_weight_vanishing]
      exact neg_mem (add_mem m (Submodule.smul_mem _ _ (ay _ (ay _ m)))))
  refine ⟨fun a k => exists_common_valuation_denominator.1 (A a (sp ⊥ a k)), fun W k => (B W fun a m w b => sp W w (fun x c => k x c w b) a m).imp fun W' c =>
    ⟨c.1, fun x m w b => ?_⟩⟩
  obtain ⟨a, d, rfl⟩ := i x m
  exact c.2 a d w b

end finite_scale_index.cross_ratios_in_subfield.NatBoundIndex
