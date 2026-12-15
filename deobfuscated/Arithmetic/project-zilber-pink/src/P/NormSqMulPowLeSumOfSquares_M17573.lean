import P.ExistsMonicDivisionDegreeBound_M57049
import P.MapMatrixAd_M13270
import P.MapPowAndAevalOfMapMulRight_M29272
import P.HomIntertwinesAd_M13423
import P.OneMatrixAction_M12715
import P.MemHomogeneousSystem_M78420
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.MatrixNorms_1
open Matrix Complex finite_scale_index.L NormedSpace
open analytic_on_complex_ball (local_parameter)
open analytic_on_complex_ball.G (map_matrix_ad has_deriv_at_matrix_exp_pairing)
def compact_domain_coordinate_bound : Prop := ∀ (D : IsHypersurfacePresentation) M, 0 < M → 3 ∣ M → ∃ U, D.ultrafilter_bounded U D.y₀ ∧ D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X ∧
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ ((fun γ => inv_height_bound_iff_mul_mem γ - 1) '' (D.norm_kronecker_eq_mul M : Set (matrix_transformation_group D.n)))
theorem norm_sq_mul_pow_le_sum_of_squares (bs : absolute_value_hypothesis) (sum_range_mul_projector : local_approximation_bound) (al : alg_of_size_of_invariant_siegel_quot) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : compact_domain_coordinate_bound := fun D M M0 lie_word_functional_list => by
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D M M0 lie_word_functional_list
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have n0 : D.lie_subspace_compatible ⊤ D.y₀ := ⟨ho, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩
  have hW := (al D M _ θ 𝒯 M0 lie_word_functional_list hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, h4⟩ := sum_range_mul_projector D M _ θ 𝒯 M0 lie_word_functional_list hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 lie_word_functional_list hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, abv_100⟩ := (coordinate_bound_of_growth D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m,
    ((congrArg (· *ᵥ x) matrix_lift_one).trans (one_mulVec x)).symm⟩
  have h7 : D.X ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y := by
    have := Set.image_mono (f := arithmeticAction_1 γ⁻¹) (show D.X ⊆ _ from fun x m => abv_100 ⟨m, mem_derivation_residue_set_top⟩)
    rwa [(((canonical_heights D M).1 _).1 (inv_mem hγ)).1.2, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action] at this
  refine ⟨U, ((lie_normalizer_reduction_1 D U y).2 t).1 _ (h7 ho), Set.ext fun x => ⟨And.left, fun m => ⟨m, ?_⟩⟩, fun x m => ?_⟩
  · exact sub_sub_sub_cancel_right x D.y₀ y ▸ sub_mem (h7 m).2 (h7 ho).2
  · obtain ⟨_, c, γ, a, e⟩ := h4 x m
    exact e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, (a i).1, rfl⟩)

variable {D : IsHypersurfacePresentation} {e : transform_compatible D.n ℝ} {w : complex_coordinate_condition D.n ℝ}
theorem mem_common_denominator_of_commute (h : ∀ y ∈ D.X, w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (y - D.y₀) = 0) : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0 := fun y hy =>
  analytic_on_complex_ball.G.paired_representation_bounds_transport (mem_homogeneous_system_1 hy) (by
    generalize affine_map_intertwines D.L y *ᵥ _ = v
    have := has_deriv_at_matrix_exp_pairing (ad D.L ℝ v) (w ᵥ* scaled_mul_mem_filtration D.L ℝ) y 0
    rw [show (fun s : ℝ => _) = fun _ => w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ D.y₀ from funext fun s => by
      have := h _ (exp_ad_mem (s • v) hy)
      rwa [mulVec_sub, dotProduct_sub, sub_eq_zero, ad_smul_of_comm_ring, dotProduct_mulVec] at this] at this
    have := this.unique (hasDerivAt_const _ _)
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [ad_skew_adjoint, ad_mul_vec_eq_neg_swap y v, mulVec_neg, dotProduct_neg, this, neg_zero, neg_zero])
theorem ad_mul_intertwiner (f670928 : analytic_continuity_condition_6) (h : admissible_transform D e) (v : complex_coordinate_condition D.n ℝ) : ad D.L ℝ v * e = ad D.L ℝ (e *ᵥ v) :=
  Matrix.map_injective ofReal_injective (by
    have := ((f670928 D e h).2.1 (block_mem_lie_algebra_iff v)).2
    rw [← complexify_mul_vec_1, ad_complexification, ad_complexification] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this)
theorem aeval_sum_eq_zero_iff_coeff (f670928 : analytic_continuity_condition_6) (h : admissible_transform D e) (k : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0) : e *ᵥ w = 0 :=
  eq_zero_of_ad_eq_zero D.mem (mulVec_injective (funext fun v => by
    rw [← ad_mul_intertwiner f670928 h, ← mulVec_mulVec, zero_mulVec]
    exact Submodule.span_le (p := LinearMap.ker (ad D.L ℝ w).mulVecLin) |>.2 (fun y hy =>
      (ad_mul_vec_eq_neg_swap w y).trans (neg_eq_zero.2 (k y hy))) (h.2 v).1))
theorem admissible_transform_unique (f670928 : analytic_continuity_condition_6) (h : admissible_transform D e) {e'} (h' : admissible_transform D e') : e = e' := mulVec_injective (funext fun v => by
  have := aeval_sum_eq_zero_iff_coeff f670928 h (h'.2 v).2
  rw [mulVec_sub, sub_eq_zero] at this
  exact this.trans (Submodule.span_le (p := LinearMap.eqLocus e.mulVecLin LinearMap.id) |>.2 h.1 (h'.2 v).1))
abbrev ι {n : ℕ} : transform_compatible n ℚ →+* transform_compatible n ℂ := (Rat.castHom ℂ).mapMatrix
theorem map_positive_trace_ratio {n : ℕ} (B : transform_compatible n ℚ) : (exists_positive_trace_ratio B).map ofReal = ι B := Matrix.ext fun _ _ => ofReal_ratCast _
theorem complex_rat_cast_mul_vec {n : ℕ} (B : transform_compatible n ℚ) (v : complex_coordinate_condition n ℚ) : ι B *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (B *ᵥ v)) := by rw [← map_positive_trace_ratio, ← complexify_mul_vec_1, lifted_matrix_mul_vec]
theorem complex_embedding_ad (v : complex_coordinate_condition D.n ℚ) : ι (ad D.L ℚ v) = ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v)) := by rw [ad_complexification, ad_rat_cast_2, map_positive_trace_ratio]
theorem matrix_ext_on_blocks {n : ℕ} {A B : transform_compatible n ℂ} (h : ∀ j, A *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (Pi.single j 1)) = B *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (Pi.single j 1))) : A = B :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (Pi.single j 1)) = Pi.single j 1 from funext fun k => by
      by_cases e : k = j <;> simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, e]]
    exact h j
theorem proj_comp_smul_add (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (h : admissible_transform D e) {U : RootCorootAxioms D.n} (t : D.ultrafilter_bounded U D.y₀) (s : D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X) :
    ∃ π : transform_compatible D.n ℚ, (∀ v, π *ᵥ v ∈ U) ∧ e.map ofReal * ι π = e.map ofReal ∧ (∀ v, e *ᵥ cartier_operator_of_perfect_field v = 0 → π *ᵥ v = 0) ∧
      (∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B') ∧
      ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π ∧ ad D.L ℚ (π *ᵥ v) = π * ad D.L ℚ v := by
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := (count_le_succ_height_mul_pi D U _ t.1).1
  have h0 : ∀ j, ∃ u ∈ U, ∀ x ∈ U, (Pi.single j 1 - u) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0 := fun j => by
    obtain ⟨b, m, k⟩ := hN (Pi.single j 1)
    refine ⟨_, U.smul_mem (N : ℚ)⁻¹ m, fun x i => ?_⟩
    rw [← smul_zero (N : ℚ)⁻¹, ← k x i, ← smul_dotProduct, smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'),
      show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) = Pi.single j 1 from funext fun k => by by_cases e : k = j <;> simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, e]]
  choose u u1 mem_subfield_of_algebraic_sequence using h0
  obtain ⟨π, hπ⟩ : ∃ π : transform_compatible D.n ℚ, ∀ j, π *ᵥ Pi.single j 1 = u j := ⟨(of u)ᵀ, fun j => mulVec_single_one _ j⟩
  have p1 : ∀ v, π *ᵥ v ∈ U := fun v => by
    rw [pi_eq_sum_univ' v, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul, hπ]; exact U.smul_mem _ (u1 j)
  have p2 : e.map ofReal * ι π = e.map ofReal := matrix_ext_on_blocks fun j => by
    have := aeval_sum_eq_zero_iff_coeff real_matrix_estimate_1 h (w := cartier_operator_of_perfect_field (Pi.single j 1 - u j)) (mem_common_denominator_of_commute fun y hy => mul_vec_mem_of_generators (W := LinearMap.ker
      (dotProductBilin ℝ ℝ (cartier_operator_of_perfect_field (Pi.single j 1 - u j)) ∘ₗ (scaled_mul_mem_filtration D.L ℝ).mulVecLin)) |>.2 (fun x m => by
        simpa [cartier_operator_of_perfect_field, dotProduct, mulVec, scaled_mul_mem_filtration] using congrArg (Rat.cast : ℚ → ℝ) (mem_subfield_of_algebraic_sequence j x m)) (s.ge hy).2)
    rw [show cartier_operator_of_perfect_field (Pi.single j 1 - u j) = cartier_operator_of_perfect_field _ - cartier_operator_of_perfect_field _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, complex_rat_cast_mul_vec, hπ, ← complexify_mul_vec_1, ← complexify_mul_vec_1, this]
  have projection_eq_of_bracket_eq_zero : ∀ v v', e.map ofReal *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v) = e.map ofReal *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v') → π *ᵥ v = π *ᵥ v' := fun v v' k => by
    obtain ⟨e', a, -, -, b⟩ := f670928 D
    refine sub_eq_zero.1 ((b U t s).1 _ (sub_mem (p1 v) (p1 v')) ?_)
    rw [← p2, ← mulVec_mulVec, ← mulVec_mulVec, complex_rat_cast_mul_vec, complex_rat_cast_mul_vec, ← complexify_mul_vec_1, ← complexify_mul_vec_1] at k
    rw [← admissible_transform_unique real_matrix_estimate_1 h a, show cartier_operator_of_perfect_field (π *ᵥ v - π *ᵥ v') = cartier_operator_of_perfect_field _ - cartier_operator_of_perfect_field _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub,
      sub_eq_zero]
    exact funext fun i => ofReal_injective (congrFun k i)
  have transpose_mul_form_eq_form_mul : ∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B' := fun B B' k =>
    mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact projection_eq_of_bracket_eq_zero _ _ (by rw [← complex_rat_cast_mul_vec, ← complex_rat_cast_mul_vec, mulVec_mulVec, mulVec_mulVec, k]))
  have closed_pair_orbit_bound : scaled_mul_mem_filtration D.L ℚ * π = πᵀ * scaled_mul_mem_filtration D.L ℚ * π := Matrix.ext fun i j => by
    have := mem_subfield_of_algebraic_sequence i _ (u1 j)
    rw [sub_dotProduct, sub_eq_zero, ← hπ, ← hπ, ← vecMul_transpose π (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← mul_assoc] at this
    simp only [single_one_dotProduct, mulVec_single_one] at this
    exact this
  have mul_vec_mem : πᵀ * scaled_mul_mem_filtration D.L ℚ = scaled_mul_mem_filtration D.L ℚ * π := by
    have := congrArg transpose closed_pair_orbit_bound
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, scaled_mul_mem_filtration_transpose, ← mul_assoc, ← closed_pair_orbit_bound] at this
  have meromorphic_data : ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π := fun v => by
    have a := transpose_mul_form_eq_form_mul (ad D.L ℚ v * π) (ad D.L ℚ v) (by
      rw [map_mul, complex_embedding_ad, ← mul_assoc, ((real_matrix_estimate_1 D e h).2.1 _).1, ← ((real_matrix_estimate_1 D e h).2.1 _).2, mul_assoc, p2])
    have b := congrArg (·ᵀ * scaled_mul_mem_filtration D.L ℚ) a
    simp only [transpose_mul, mul_assoc, mul_vec_mem] at b
    simp only [← mul_assoc _ (scaled_mul_mem_filtration D.L ℚ), transpose_ad_mul_eq_neg_mul_ad, neg_mul, mul_neg, neg_inj, mul_assoc (scaled_mul_mem_filtration D.L ℚ), mul_vec_mem, a] at b
    exact ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero D.mem).isUnit).mul_left_cancel b
  exact ⟨π, p1, p2, fun v k => (projection_eq_of_bracket_eq_zero v 0 (by
    rw [← complexify_mul_vec_1, ← complexify_mul_vec_1, k, show cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero])).trans
    (mulVec_zero _), transpose_mul_form_eq_form_mul, fun v => ⟨meromorphic_data v, mulVec_injective (funext fun z => by
      rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← meromorphic_data, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap z, mulVec_neg, neg_neg])⟩⟩

theorem commute_local_parameter_pow (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (norm_sq_mul_pow_le_sum_of_squares : compact_domain_coordinate_bound) (exists_uniform_valuation_bound_of_is_algebraic : differential_span_height_comparison) (f670928 : idempotent_component_hom) (real_matrix_estimate_1 : analytic_continuity_condition_6) (ch : monic_division_continuity_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) : graded_fraction_analytic_extension_condition := by
  intro D e c Γ h σ1 hc group_action_of_lie_data hΓ
  obtain ⟨U, t, s, sp⟩ := norm_sq_mul_pow_le_sum_of_squares D 3 three_pos dvd_rfl
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := proj_comp_smul_add count_le_succ_height_mul_pi f670928 real_matrix_estimate_1 h t s
  obtain ⟨K⟩ := ch D
  have tr := ((jacobian_matrix_identity D K c).2.2.2.2.2.2.2.2.1 σ1).1
  obtain ⟨e1, e2, -⟩ := real_matrix_estimate_1 D e h
  have spe_100 : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ι (inv_height_bound_iff_mul_mem γ) = local_parameter D γ ∧ e.map ofReal * local_parameter D γ = local_parameter D γ * e.map ofReal := fun γ m => by
    obtain ⟨e', a, -, b, -⟩ := f670928 D
    have := congrArg (·.map ofRealHom) (b _ ((cn D).2.2.1 γ (((canonical_heights D 3).1 γ).1 m).1))
    simp only [Matrix.map_mul, ← admissible_transform_unique real_matrix_estimate_1 h a] at this
    refine ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, ?_⟩
    rw [show local_parameter D γ = (γ.1.map (Int.cast : ℤ → ℝ)).map ofRealHom from Matrix.ext fun _ _ => (ofReal_intCast _).symm]
    exact this.symm
  replace e1 : e.map ofReal * e.map ofReal = e.map ofReal :=
    (Matrix.map_mul (f := ofRealHom)).symm.trans (congrArg (·.map ofReal) e1)
  have specialize_coefficients : e.map ofReal *ᵥ block_mem_lie_algebra_iff c.y = block_mem_lie_algebra_iff c.y := by rw [← complexify_mul_vec_1, h.1 _ c.ok.1]
  have e0 : ∀ v, e.map ofReal *ᵥ block_mem_lie_algebra_iff v = 0 → e *ᵥ v = 0 := fun v k =>
    funext fun i => ofReal_injective (congrFun ((complexify_mul_vec_1 e v).trans k) i)
  have em : ∀ a, (e * exists_positive_trace_ratio a).map ofReal = e.map ofReal * ι a := fun a =>
    (Matrix.map_mul (f := ofRealHom)).trans (congrArg _ (map_positive_trace_ratio a))
  simp only [em]
  generalize e.map ofReal = E at *
  have finite_prime_condition_of_max_valuation_diff := fun x => (e2 x).1.trans (e2 x).2.symm
  obtain ⟨g, u⟩ := ((isUnit_iff_isUnit_det _).2 c.ok.2.2.1.1).exists_right_inv
  have u' := mul_eq_one_comm.1 u
  have hg := SurjectiveParabolicLieEndomorphism.exi_104 c.ok.2.2.1.2 u
  have pow_mul_pow_mem : g * E = E * g := by rw [← mul_one (g * E), ← u, ← mul_assoc, mul_assoc g, ← hc, ← mul_assoc, u', one_mul]
  have am : ∀ q : ℚ, ι (algebraMap ℚ (transform_compatible D.n ℚ) q) = q • 1 := fun q => by
    rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, map_one]
  let 𝒜 : Subalgebra ℚ (transform_compatible D.n ℚ) :=
    { carrier := {A | E * ι A = ι A * E ∧ ∃ B : transform_compatible D.n ℚ, E * ι A * c.h = E * c.h * ι B}
      mul_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_mul, ← mul_assoc, a, mul_assoc, a', mul_assoc], B * B', by
        rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← b, a, mul_assoc _ E, mul_assoc, b', ← mul_assoc, ← mul_assoc]⟩
      add_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_add, mul_add, add_mul, a, a'], B + B', by
        rw [map_add, map_add, mul_add, add_mul, mul_add, b, b']⟩
      algebraMap_mem' := fun q => ⟨by simp only [am, mul_smul_comm, smul_mul_assoc, mul_one, one_mul], algebraMap _ _ q, by
        simp only [am, mul_smul_comm, smul_mul_assoc, mul_one]⟩ }
  have a1 : ∀ γ ∈ D.norm_kronecker_eq_mul 3, inv_height_bound_iff_mul_mem γ ∈ 𝒜 := fun γ m => by
    obtain ⟨d, d0, -, k⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero group_action_of_lie_data m
    obtain ⟨β, b, q⟩ := hΓ _ k
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) (exists_uniform_valuation_bound_of_is_algebraic _ γ d d0 (((canonical_heights D 3).1 γ).1 m).2)
    rw [show inv_height_bound_iff_mul_mem γ ^ d = inv_height_bound_iff_mul_mem (γ ^ d) from (map_pow (Int.castRingHom ℚ).mapMatrix γ.1 d).symm.trans
      (congrArg _ (Units.val_pow_eq_pow_val γ d).symm)]
    exact ⟨(spe_100 _ k.2).1.symm ▸ (spe_100 _ k.2).2, inv_height_bound_iff_mul_mem β, by rw [(spe_100 _ k.2).1, (spe_100 _ b).1, q]⟩
  have a2 : ∀ x, ∃ x', E *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x') = (E * g) *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) := fun x => by
    obtain ⟨-, B, b⟩ := Submodule.span_le (p := 𝒜.toSubmodule) |>.2 (by
      rintro _ ⟨γ, m, rfl⟩
      exact 𝒜.sub_mem (a1 γ m) 𝒜.one_mem) (sp _ (p1 x))
    have evr_100 : E * ι B = E * ad D.L ℂ (g *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) := by
      rw [(closed_pair_orbit_bound x).2, map_mul, ← mul_assoc, p2, complex_embedding_ad, ← hc] at b
      rw [hg.adjoint_matrix_eq u', ← mul_assoc, ← mul_assoc, ← pow_mul_pow_mem, mul_assoc g, mul_assoc g, b, ← mul_assoc, ← mul_assoc, u', one_mul]
    rw [← mulVec_mulVec]
    generalize g *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) = z at evr_100
    obtain ⟨x', k⟩ := exists_ad_eq_of_derivation D.mem (δ := π * B) fun v => by
      rw [← mulVec_mulVec, (closed_pair_orbit_bound _).2, ← mul_assoc, ← (closed_pair_orbit_bound v).1, mul_assoc, mul_assoc, ← mul_sub]
      refine transpose_mul_form_eq_form_mul _ _ ?_
      rw [map_sub, map_mul, map_mul, complex_embedding_ad, complex_embedding_ad, (e2 _).1, ← complex_rat_cast_mul_vec, mulVec_mulVec, evr_100, ← mulVec_mulVec, ← (e2 _).1, ad_mul_vec_eq_commutator,
        mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, evr_100, finite_prime_condition_of_max_valuation_diff (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v)), mul_assoc _ E, mul_assoc _ E, evr_100]
    exact ⟨x', ad_injective_1 D.mem (by rw [← (e2 _).1, ← (e2 _).1, ← complex_embedding_ad, ← k, map_mul, ← mul_assoc, p2, evr_100])⟩
  obtain ⟨b, evr_100, blm_100, def_100⟩ : ∃ b : transform_compatible D.n ℚ, E * ι b = E * g ∧ (1 - π) * b = 1 - π ∧ b * (1 - π) = 1 - π := by
    choose f hf using a2
    have k : E * ι (of fun j => f (Pi.single j 1))ᵀ = E * g := matrix_ext_on_blocks fun j => by
      rw [← hf, ← mulVec_mulVec, complex_rat_cast_mul_vec, mulVec_single_one]
      rfl
    generalize (of fun j => f (Pi.single j 1))ᵀ = b at k
    have i := transpose_mul_form_eq_form_mul π 1 (by rw [p2, map_one, mul_one])
    have j := transpose_mul_form_eq_form_mul (b * π) b (by rw [map_mul, ← mul_assoc, k, ← pow_mul_pow_mem, mul_assoc, p2])
    refine ⟨π * b + (1 - π), by rw [map_add, map_mul, map_sub, mul_add, mul_sub, ← mul_assoc, p2, k, map_one, mul_one,
      sub_self, add_zero], ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) i - i * b
    · linear_combination (norm := noncomm_ring) i - j
  have par_102 : SurjectiveParabolicLieEndomorphism D.L b := fun v => by
    have i := transpose_mul_form_eq_form_mul (b * ad D.L ℚ v) (ad D.L ℚ (b *ᵥ v) * b) (by
      rw [map_mul, map_mul, complex_embedding_ad, complex_embedding_ad, ← mul_assoc, ← mul_assoc, evr_100, mul_assoc, hg, (e2 _).1, ← complex_rat_cast_mul_vec, mulVec_mulVec, evr_100,
        ← mulVec_mulVec, ← (e2 _).2, mul_assoc, evr_100, ← mul_assoc, finite_prime_condition_of_max_valuation_diff, mul_assoc])
    have j := congrArg (fun M => ad D.L ℚ (M *ᵥ v)) blm_100
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, ad_sub_1, (closed_pair_orbit_bound _).2] at j
    linear_combination (norm := noncomm_ring) i + blm_100 * ad D.L ℚ v - j - ad D.L ℚ (b *ᵥ v) * blm_100 + (closed_pair_orbit_bound (b *ᵥ v)).1 * b -
      (closed_pair_orbit_bound (b *ᵥ v)).1
  obtain ⟨a, v⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero b.mulVecLin).2 fun v (k : b *ᵥ v = 0) => by
    have i := congrArg (· *ᵥ v) blm_100
    simp only [← mulVec_mulVec, k, mulVec_zero, sub_mulVec, one_mulVec] at i
    rwa [projection_eq_of_bracket_eq_zero v (e0 _ (by
      rw [← one_mul E, ← u, mul_assoc, pow_mul_pow_mem, ← evr_100, ← mulVec_mulVec, ← mulVec_mulVec, complex_rat_cast_mul_vec, k,
        show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ)) = 0 from funext fun _ => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field], mulVec_zero, mulVec_zero])), sub_zero,
      eq_comm] at i)).exists_right_inv
  have v' := mul_eq_one_comm.1 v
  have c1 : E * ι a = E * c.h := by
    rw [← hc, ← mul_one (c.h * E), ← map_one ι, ← v, map_mul, mul_assoc, ← mul_assoc E, evr_100, ← pow_mul_pow_mem, ← mul_assoc, ← mul_assoc, u,
      one_mul]
  have c2 : SurjectiveParabolicLieEndomorphism D.L (exists_positive_trace_ratio a) := fun x => by
    rw [pi_eq_sum_univ' x, mulVec_sum, ad_sum_1, ad_sum_1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (1 : ℝ) = cartier_operator_of_perfect_field (Pi.single j 1) from funext fun k => by by_cases e : k = j <;> simp [cartier_operator_of_perfect_field, e],
      mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, mul_smul_comm, smul_mul_assoc, ← matrix_transform_mul_1, ← matrix_transform_mul_1, par_102.exi_104 v]
  have curve_point_vanishing_of_fiber_hypotheses : c.y' = exists_positive_trace_ratio a *ᵥ c.y := analytic_on_complex_ball.Y.eq_mul_vec_of_real_pair (by
    have i : ι a *ᵥ block_mem_lie_algebra_iff c.y = c.h *ᵥ block_mem_lie_algebra_iff c.y := ad_injective_1 D.mem (by
      have j : SurjectiveParabolicLieEndomorphism D.L (ι a) := map_positive_trace_ratio a ▸ analytic_on_complex_ball.G.parabolic_lie_automorphism_transform c2
      conv_rhs => rw [← specialize_coefficients, mulVec_mulVec, hc, ← c1, ← mulVec_mulVec, ← (e2 _).2]
      rw [j.adjoint_matrix_eq (g' := ι b) (by rw [← map_mul, v', map_one]), ← specialize_coefficients, ← (e2 _).2]
      simp only [mul_assoc, evr_100]
      rw [pow_mul_pow_mem, ← mul_assoc E, e1])
    rw [N.real_pair_transform_condition, map_positive_trace_ratio, i]
    exact tr)
  refine ⟨a, ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ v')).trans (Fintype.card_fin _), rfl, par_102.exi_104 v, fun x m => ?_⟩,
    fun x k => ?_⟩, c1, curve_point_vanishing_of_fiber_hypotheses.symm⟩
  · exact (connectedComponentIn_eq c.ok.2.1).ge ((isPreconnected_connectedComponentIn.image (exists_positive_trace_ratio a *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := homogeneous_system_of_integral_extension D.L)
      ⟨_, c.ok.1, curve_point_vanishing_of_fiber_hypotheses.symm⟩ (Set.image_subset_iff.2 fun z m => c2.homogeneous_system_of_integral_extension (g' := exists_positive_trace_ratio b) (by rw [← matrix_transform_mul_1, v', trace_ratio_one])
        (mem_homogeneous_system_1 m)) ⟨x, m, rfl⟩)
  · have i := congrArg (fun M => a *ᵥ M *ᵥ x) def_100
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, projection_eq_of_bracket_eq_zero x (aeval_sum_eq_zero_iff_coeff real_matrix_estimate_1 h k), sub_zero] at i
    rw [← i, mulVec_mulVec, v', one_mulVec]
end finite_scale_index.analytic_matrix_data.MatrixNorms_1
