import P.IntermediateFieldOfPolynomialHypothese_M13989
import P.ExistsBoundedAnnihilatorOfAeval_M17415
import P.CommutantOfRepeatedBlocks_M11423
import P.ExistsSimpleLieAlgebraRealization_M66587

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.M
open Matrix Complex finite_scale_index.Lie finite_scale_index.L finite_scale_index.Top finite_scale_index.Top.U finite_scale_index.LT.M.SubmoduleLimitModel
open scoped ComplexOrder
variable {n r : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} {E : BoundedLieFiltration} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem exists_independent_span_expansion (P : ComplexVectorPairData L J E A ⊤) (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (cm : complex_matrix_function_condition E) (norm_bound_operator_action : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ R : SubmoduleLimitModel L J E s,
      (∀ x, R.ρ x = 0 ↔ ∀ i, exists_integral_commutator_expansion L ℂ x (P.e i) = 0 ∧ exists_integral_commutator_expansion L ℂ x (P.f i) = 0) ∧
        ∀ M, (∀ x, M * R.ρ x = R.ρ x * M) → ∃ w : ℂ, M = w • 1 := by
  have : LieAlgebra.IsKilling ℂ (G L) := integral_system_member_spec L ℂ blo_104
  obtain ⟨ϖ, ⟨wei_121, w⟩, exists_ring_maps_with_nilpotent_images⟩ := norm_bound_operator_action
  have d := det_ne_zero_of_anticommutation P.operator_relations_of_anticommutation.1
  have t := P.operator_relations_of_anticommutation.1.two
  obtain ⟨s, a, cusp_norm_bounds, norm_sq_mul_pow_le_sum_of_squares⟩ := exists_stable_bounded_residue_set d w
  have r' := affine_embedding_transpose_correspondence t P.operator_relations_of_anticommutation.1.neg cusp_norm_bounds norm_sq_mul_pow_le_sum_of_squares
  have top := ModularBranchData.top P blo_104 cm
  obtain ⟨sf, partial_derivative_relations⟩ : _ ∧ Bou_100 (L := G L) A P.e P.f := ModularBranchData.partial_derivative_relations P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := partial_derivative_relations.correspondence_of_adjoint_family d t ne r' affine_embedding_adjoint_eq_transpose top
  have o := (a 0).2 .z
  have ne' : ∀ i, AffineLieEmbedding s i ≠ 0 := fun i => (P.operator_relations_of_anticommutation.1.con {i | AffineLieEmbedding s i ≠ 0} ((Function.ne_iff.1 wei_121).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (lie_bracket_transpose_eq_diagonal t cusp_norm_bounds norm_sq_mul_pow_le_sum_of_squares i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have analytic_condition_on_extension : ∀ i p q, AffineLieEmbedding s i p q ∈ E := fun i p q => by rw [AffineLieEmbedding, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have exists_scalar_matrix : ∀ M, (∀ x, M * ρ x = ρ x * M) → ∃ w : ℂ, M = w • 1 := fun M u => by
    obtain ⟨e, k⟩ := matrix_bound_of_stable_weight_set d t cusp_norm_bounds norm_sq_mul_pow_le_sum_of_squares (M := M) fun i => ⟨by rw [← (val i).1]; exact u _, by rw [← (val i).2]; exact u _⟩
    have y : ∀ m (b : WeightReflectionOrbit A ϖ m), M.diag ⟨m, (a m).2 b⟩ = M.diag ⟨0, o⟩ := fun m b => by
      induction b with
      | z => rfl
      | s m i b ih => exact (k ⟨m, (a m).2 b⟩ i).trans ih
    exact ⟨M.diag ⟨0, o⟩, e.trans ((congrArg diagonal (funext fun m : s => y m ((a m).1 m.2))).trans (smul_one_eq_diagonal _).symm)⟩
  refine ⟨s, ⟨0, o⟩, ⟨ρ, _, lie, separable_extension_valuation_aux (L := G L) top lie val z, representation_entries_mem_subfield ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (analytic_condition_on_extension i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (analytic_condition_on_extension i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (ModularBranchData.block_matrix_complexity_bound P cm i))) _, ?_⟩, ad_kernel_stable (conjugate_linear_map L) iterated_ratio_analytic_criterion ring_map_involutive (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => eq_zero_of_ad_eq_zero blo_104 (ext_of_mulVec_single fun l => (ModularBranchData.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, fun x => ⟨local_bound_matrix_image (L := G L) top lie val partial_derivative_relations r' d t ne ne', z x⟩, exists_scalar_matrix⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [exists_integral_commutator_expansion, exists_section_derivative_matrix, u, v, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : complex_coordinate_condition n ℂ) := congrArg (fun w : complex_coordinate_condition n ℂ => σ ∘ w)
      (local_bound_matrix_image (L := G L) top lie val partial_derivative_relations r' d t ne ne' (b σ.symm) i).1
    rwa [map_ad_mul_vec, comp_symm_comp, dependent_of_analytic_membership] at this
  obtain ⟨q, hq⟩ := exists_rational_shift_diagonal (L := G L) (x := σ.symm ∘ block_mem_lie_algebra_iff J) lie val z partial_derivative_relations d (lie_bracket_transpose_eq_diagonal t cusp_norm_bounds norm_sq_mul_pow_le_sum_of_squares) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(ad_eigenvector_aut_symm (P.con_105 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (ad_eigenvector_aut_symm (ModularBranchData.weighted_product_bound P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := exists_two_consecutive_values (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (exists_ring_maps_with_nilpotent_images _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (ModularBranchData.exists_combined_theta_data P blo_104 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((ModularBranchData.partial_derivative_relations P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prod_neg_one_zpow, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem SubmoduleLimitModel.exists_reindexed_block_representation (R : SubmoduleLimitModel L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ R' : SubmoduleLimitModel L J E τ, ∀ x, R'.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o ∧ (R'.ρ x = 0 ↔ R.ρ x = 0) := by
  obtain ⟨Φ, d, a, b, c⟩ := exists_block_diagonal_embedding (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.exists_uniform_residue_bound k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, fun x => ⟨d _, a _, fun u => (congrArg Φ u).trans (map_zero Φ)⟩⟩
  · have := congrArg Φ (R.ad_kernel_stable x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.con_105 σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem exists_preimage_of_trace_zero (R : SubmoduleLimitModel L J E (Fin (r + 1))) {e : Fin r → complex_coordinate_condition n ℂ} (h : ∀ i, R.ρ (e i) = single i.castSucc i.succ 1 ∧ e i ∈ R.power_series_evaluation_condition)
    {B} (t : trace B = 0) : ∃ x ∈ R.power_series_evaluation_condition, R.ρ x = B := trace_zero_mem_of_generators (R.power_series_evaluation_condition.map R.ρ) (by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
  exact ⟨_, ad_mul_vec_mem_evaluation v x, R.lie x y⟩) (fun i => ⟨⟨_, (h i).2, (h i).1⟩, _, R.power_series_evaluation_condition.smul_mem (-R.h i.succ / R.h i.castSucc)
    (star_mem_evaluation_ring (h i).2), Matrix.ext fun p q => mul_left_cancel₀ (R.lie_residual_commutes p) (by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_left_comm, R.is_term_fintype_sum, (h i).1, single_apply, single_apply,
        if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, star_one, neg_one_mul, mul_neg, div_mul_cancel₀ _ (R.lie_residual_commutes _), neg_neg, mul_one]
      · simp)⟩) t
theorem finite_count_bound_holds : monomial_parameter_count_condition.integral_polynomial_condition_77 := fun D E _ _ P cm z norm_bound_operator_action => by
  obtain ⟨s, a, R₀, exists_bounded_integer_kernel_generators, exists_scalar_matrix⟩ := exists_independent_span_expansion P D.mem cm norm_bound_operator_action
  have := a.card_pos
  have := a.to_subtype
  obtain ⟨R, c⟩ := R₀.exists_reindexed_block_representation (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, evr_100, -, blm_100, P', def_100, R', -, k, -, e⟩ := R.exists_injective_matrix_extension cm (by omega) z
  have q : ∀ b, ad D'.L ℂ b * monomial_parameter_count_condition.intermediate_field_of_polynomial_hypotheses α = 0 ↔ ∀ x, ad D'.L ℂ b *ᵥ minpoly_eq_of_monic_irreducible ℂ α *ᵥ x = 0 := fun b => ext_iff_mulVec.trans
    (forall_congr' fun x => by rw [zero_mulVec, ← mulVec_mulVec]; rfl)
  have q' : ∀ (σ : ℂ ≃+* ℂ) b, ad D'.L ℂ b * monomial_parameter_count_condition.intermediate_field_of_polynomial_hypotheses α = 0 → ad D'.L ℂ (σ ∘ b) * monomial_parameter_count_condition.intermediate_field_of_polynomial_hypotheses α = 0 := fun σ b u => (q _).2 fun x => by
    rw [← comp_symm_comp σ x, ← exists_combined_theta_data, ← map_ad_mul_vec, (q b).1 u, dependent_of_analytic_membership]
  refine ⟨D', α, evr_100, blm_100, ⟨⟨1, fun _ => _, fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨def_100.1, cartan_matrix_a_pos_def.1, by omega, def_100.2⟩⟩⟩, coordinate_system_nonsingular P' D'.mem, fun σ =>
    ⟨LinearMap.ker (R'.exi_101 σ), fun x y u => (R'.representation_lie_bracket σ x y).trans (by rw [LinearMap.mem_ker.1 u, mul_zero, zero_mul, sub_zero]),
    fun x => ?_⟩, fun x u v => R'.inj x fun σ => commutant_of_repeated_blocks _ (fun x => (c x).1) exists_scalar_matrix (fun y => sub_eq_zero.1 ?_) (fun B t w => ?_) (R'.tr _)⟩
  · have y : ∀ w, exists_integral_commutator_expansion D.L ℂ (σ.symm ∘ x) w = 0 ↔ exists_integral_commutator_expansion D.L ℂ x (σ ∘ w) = 0 := fun w => ⟨fun u => by
      rw [exists_integral_commutator_expansion, ← comp_symm_comp σ x, ← map_ad_mul_vec, show _ *ᵥ w = 0 from u, dependent_of_analytic_membership], fun u => by rw [exists_integral_commutator_expansion, ← symm_comp_cancel σ w, ← map_ad_mul_vec, show _ *ᵥ σ ∘ w = 0 from u, dependent_of_analytic_membership]⟩
    rw [LinearMap.mem_ker, residue_entry_eq_scaled_transpose, show σ.symm ∘ (monomial_parameter_count_condition.intermediate_field_of_polynomial_hypotheses α *ᵥ x) = _ from exists_combined_theta_data σ.symm x, k]
    exact (σ.mapMatrix.map_eq_zero_iff.trans ((c _).2.trans (exists_bounded_integer_kernel_generators _))).trans (forall_congr' fun i => and_congr (y _) (y _))
  · rw [← k, ← R'.lie, (q _).1 (q' σ x u), map_zero]
  · obtain ⟨b, m, rfl⟩ := exists_preimage_of_trace_zero R' e t
    rw [← sub_eq_zero, ← R'.lie, ← comp_symm_comp σ b, ← map_ad_mul_vec, show _ *ᵥ σ.symm ∘ b = 0 from v _ (q' _ b ((q b).2 fun y => ?_)), dependent_of_analytic_membership, map_zero]
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
    exact injective_on_series_domain cm (ad_mul_vec_mem_evaluation m _) (zero_mem _) (by rw [R'.lie, k, w, sub_self, map_zero])
end finite_scale_index.LT.M
