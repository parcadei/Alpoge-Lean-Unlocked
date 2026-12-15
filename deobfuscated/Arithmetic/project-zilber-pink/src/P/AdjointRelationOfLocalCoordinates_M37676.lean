import P.PeriodUniformization_M16471

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.S
open Matrix Complex finite_scale_index finite_scale_index.L Set Filter Topology
open is_admissible_matrix (exists_nonzero_twisted_power_sum)
variable {n m : ℕ} {D : ApproximateRootTranslations n} {y y₀ : complex_coordinate_condition n ℝ} {ξ δ : complex_coordinate_condition n ℂ}

def bounded_hypersurface_condition_2 : Prop := ∀ n (D : ApproximateRootTranslations n) y₀, PrincipalPartBasis D y₀ → ∃ (O : Set (complex_coordinate_condition n ℂ)) (Ψ : complex_coordinate_condition n ℂ → complex_coordinate_condition n ℂ), Convex ℝ O ∧ 0 ∈ O ∧ Ψ 0 = m₀ D y₀ ∧
  (∀ ξ ∈ O, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ (∀ᶠ ζ in 𝓝 ξ, ad D.L ℂ (m₀ D y₀) *ᵥ ζ = -ζ → ζ ∈ O) ∧ AnalyticAt ℝ Ψ ξ ∧ PeriodUniformization D (m₀ D y₀) ξ (Ψ ξ)) ∧
  Ψ '' O = {μ | ∃ y ∈ val_166 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = twisted_mul_iterate D y v s}
section
variable {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {w : E}
theorem complex_linear_map_regularity (T : F →ₗ[ℝ] F') {f : E → F} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => T (f x)) w :=
  ((LinearMap.toContinuousLinearMap T).analyticAt _).comp h
theorem analytic_at_const_smul (c : ℂ) {f : E → complex_coordinate_condition n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => c • f x) w :=
  complex_linear_map_regularity ((LinearMap.lsmul ℂ _ c).restrictScalars ℝ) h
theorem analytic_at_const_mul_vec (A : Matrix (Fin m) (Fin n) ℂ) {f : E → complex_coordinate_condition n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => A *ᵥ f x) w :=
  complex_linear_map_regularity (A.mulVecLin.restrictScalars ℝ) h
theorem analytic_at_ad_mul_vec {f g : E → complex_coordinate_condition n ℂ} (h : AnalyticAt ℝ f w) (h' : AnalyticAt ℝ g w) : AnalyticAt ℝ (fun x => ad D.L ℂ (f x) *ᵥ g x) w :=
  analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ =>
    (complex_linear_map_regularity ((entryLinearMap ℂ ℂ i j ∘ₗ matrix_to_derivation_polynomial D.L ℂ).restrictScalars ℝ) h).fun_mul (analyticAt_pi_iff.1 h' j)
theorem analytic_at_matrix_inverse_entry {k : E → transform_compatible n ℝ} (h : ∀ p q, AnalyticAt ℝ (fun y => k y p q) w) (h0 : (k w).det ≠ 0) (p q) :
    AnalyticAt ℝ (fun y => (k y)⁻¹ p q) w := by
  let R : Subring (E → ℝ) :=
    { carrier := {f | AnalyticAt ℝ f w}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      neg_mem' := AnalyticAt.neg
      one_mem' := analyticAt_const
      zero_mem' := analyticAt_const }
  let H : transform_compatible n R := Matrix.of fun p q => ⟨_, h p q⟩
  let e : E → R →+* ℝ := fun y => (Pi.evalRingHom (fun _ => ℝ) y).comp R.subtype
  have h1 : AnalyticAt ℝ (fun y => (k y).det) w := AnalyticAt.congr H.det.2 (Eventually.of_forall fun y => (e y).map_det H)
  refine ((h1.fun_inv h0).fun_mul (H.adjugate p q).2).congr (Eventually.of_forall fun y => ?_)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e y).map_adjugate H) p) q)
end
theorem analytic_at_coordinate_ratio {L : IntegralLieBracket n} {b : complex_coordinate_condition n ℝ} (h : b ∈ block_diagonal_adjoint L y) : AnalyticAt ℝ (normalized_coordinate_ratio L y) b := by
  have a : ∀ p q, AnalyticAt ℝ (fun x => ad L ℝ x p q) b := fun p q => complex_linear_map_regularity (entryLinearMap ℝ ℝ p q ∘ₗ matrix_to_derivation_polynomial L ℝ) analyticAt_id
  exact analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ => (Finset.univ.analyticAt_fun_sum fun k _ =>
    (analytic_at_matrix_inverse_entry (k := fun x => 1 - ad L ℝ x) (fun p q => analyticAt_const.fun_sub (a p q)) (is_unit_det_one_sub_ad h).ne_zero i k).fun_mul
      ((analyticAt_const (v := (1 : transform_compatible n ℝ) k j)).fun_add (a k j))).fun_mul (analyticAt_const (v := y j))
theorem real_part_pairing_recovers_functional {L : IntegralLieBracket n} (e : ad L ℂ (block_mem_lie_algebra_iff y) *ᵥ ξ = -I • ξ) : subset_polynomial L y (reLm ∘ ξ) ∧ Lie.hermitian_pairing_eq_twice_norm_sq L y (reLm ∘ ξ) = ξ := by
  rw [ad_complexification] at e
  have a : ad L ℝ y *ᵥ (reLm ∘ ξ) = imLm ∘ ξ := (map_lift_mul_vec_1 reLm _ ξ).symm.trans ((congrArg (reLm ∘ ·) e).trans (funext fun i => by simp))
  have b : ad L ℝ y *ᵥ (imLm ∘ ξ) = -(reLm ∘ ξ) := (map_lift_mul_vec_1 imLm _ ξ).symm.trans ((congrArg (imLm ∘ ·) e).trans (funext fun i => by simp))
  exact ⟨adjoint_condition_iff.2 (by rw [a, b]), by rw [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, a, ← complex_block_decomposition]⟩
theorem block_condition_mul_vec_invariant (α : Matrix (Fin m) (Fin n) ℚ) (y : complex_coordinate_condition n ℝ) : minpoly_eq_of_monic_irreducible ℂ α *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y) := by
  rw [← block_mul_vec, ← map_rational_transform ofRealHom]; rfl
namespace SplitLieQuotient
variable {L' : IntegralLieBracket m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : SplitLieQuotient D L' α β) (h : PrincipalPartBasis D y₀)
include A
theorem valuation_matrix_aeval (y : complex_coordinate_condition n ℝ) : minpoly_eq_of_monic_irreducible ℂ α *ᵥ m₀ D y = -I • block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y) := by
  rw [m₀, mulVec_sub, mulVec_smul, mulVec_smul, A.localize_at_element, block_condition_mul_vec_invariant, smul_zero, sub_zero]
theorem isolate_weight_component (e : ad D.L ℂ (m₀ D y) *ᵥ ξ = -ξ) : ad L' ℂ (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y)) *ᵥ minpoly_eq_of_monic_irreducible ℂ α *ᵥ ξ = -I • minpoly_eq_of_monic_irreducible ℂ α *ᵥ ξ := by
  have := congrArg (fun x => I • minpoly_eq_of_monic_irreducible ℂ α *ᵥ x) e
  simpa [A.fixed_vector_theta_identity, A.valuation_matrix_aeval, ad_smul_of_comm_ring, ad_neg_2, neg_mulVec, smul_mulVec, smul_smul, mulVec_neg, -mulVec_mulVec] using this
include h
theorem eq_zero_of_pairing (d0 : δ ∈ G D ℂ 0) (q : minpoly_eq_of_monic_irreducible ℂ α *ᵥ δ = 0) (p : ∀ z ∈ G D ℝ 0, minpoly_eq_of_monic_irreducible ℝ α *ᵥ z = 0 → block_mem_lie_algebra_iff z ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ δ = 0) : δ = 0 :=
  linear_map_of_spanning_kernel fun f => by
    have a : minpoly_eq_of_monic_irreducible ℝ α *ᵥ (f ∘ δ) = 0 := by
      rw [← map_lift_mul_vec_1, show exists_nonzero_twisted_power_sum (minpoly_eq_of_monic_irreducible ℝ α) = minpoly_eq_of_monic_irreducible ℂ α from map_rational_transform ofRealHom α, q]; exact funext fun _ => f.map_zero
    have b : ∀ z ∈ G D ℝ 0, minpoly_eq_of_monic_irreducible ℝ α *ᵥ z = 0 → z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (f ∘ δ) = 0 := fun z u v => by
      rw [← map_lift_mul_vec_1, ← f.map_zero, ← p z u v, complex_filtration_equals_real_image]
      simp [dotProduct, block_mem_lie_algebra_iff, exists_nonzero_twisted_power_sum, ← real_smul]
    exact A.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h (comp_real_linear_mem f d0) a (b _ wei_121 A.localize_at_element) (b _ (comp_real_linear_mem f d0) a)
theorem adjoint_relation_of_local_coordinates (hy : y ∈ val_166 D y₀) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (b : reLm ∘ (minpoly_eq_of_monic_irreducible ℂ α *ᵥ ξ) ∈ block_diagonal_adjoint L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀))
    (q : minpoly_eq_of_monic_irreducible ℝ α *ᵥ y = normalized_coordinate_ratio L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) (reLm ∘ (minpoly_eq_of_monic_irreducible ℂ α *ᵥ ξ))) : PeriodUniformization D (m₀ D y₀) ξ (m₀ D y) := by
  have a := base_matrix_mem_group (val_166.integral_factor_of_commuting_transform hy)
  have k := sub_mem a (add_mem (base_matrix_mem_group h) x0)
  refine sub_eq_zero.1 (A.eq_zero_of_pairing h (sub_mem (ad_mul_vec_mem a k) k) ?_ fun z z0 map_zeta_ratio_inv_action => ?_)
  · have := complex_block_pairing_difference (D := ⟨m, L', _, A.homogeneous_system_of_integral_extension h⟩) (A.homogeneous_system_of_integral_extension h) b
    rw [← q, (real_part_pairing_recovers_functional (A.isolate_weight_component e)).2, IsHypersurfacePresentation.complex_structure_intertwine] at this
    rw [mulVec_sub, A.fixed_vector_theta_identity, show minpoly_eq_of_monic_irreducible ℂ α *ᵥ (m₀ D y - (m₀ D y₀ + ξ)) = -I • (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y) - (block_mem_lie_algebra_iff (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) + I • minpoly_eq_of_monic_irreducible ℂ α *ᵥ ξ)) by
      rw [mulVec_sub, mulVec_add, A.valuation_matrix_aeval, A.valuation_matrix_aeval, smul_sub, smul_add, smul_smul]; simp, A.valuation_matrix_aeval, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, this,
      smul_smul (-I) I]
    simp
  · have c : ∀ a ∈ G D ℂ 0, ∀ b, block_mem_lie_algebra_iff z ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ ad D.L ℂ a *ᵥ b = 0 := fun a u b => by
      rw [← neg_eq_zero, ← ad_skew_adjoint, ad_mul_vec_eq_neg_swap, (A.exists_finite_level_transforms (phase_coefficient_condition z0)).1 (by rw [block_condition_mul_vec_invariant, map_zeta_ratio_inv_action, complexification_zero]) a u]; simp
    rw [mulVec_sub, dotProduct_sub, c _ a, show m₀ D y - (m₀ D y₀ + ξ) = -I • block_mem_lie_algebra_iff (y - y₀) + ad D.L ℂ (m₀ D y₀) *ᵥ ξ by
      rw [e, m₀, m₀, show block_mem_lie_algebra_iff (y - y₀) = block_mem_lie_algebra_iff y - block_mem_lie_algebra_iff y₀ from map_sub (complexify_coordinates n) _ _]; module, mulVec_add, dotProduct_add, c _ (base_matrix_mem_group h),
      mulVec_smul, dotProduct_smul, ← LT.A.block_pairing_formula, (A.transcendence_basis_specialization_step h hy).2 z z0 map_zeta_ratio_inv_action]
    simp
theorem exists_etale_factorization_1 : ∃ γ : complex_coordinate_condition m ℝ →ₗ[ℝ] complex_coordinate_condition n ℝ, ∀ y ∈ val_166 D y₀, y₀ + γ (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y - minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) = y := by
  let S : Submodule ℝ (complex_coordinate_condition n ℝ) := G D ℝ 0 ⊓
    { carrier := {d | ∀ z ∈ G D ℝ 0, minpoly_eq_of_monic_irreducible ℝ α *ᵥ z = 0 → z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ d = 0}
      add_mem' := fun a b z u v => by rw [mulVec_add, dotProduct_add, a z u v, b z u v, add_zero]
      zero_mem' := fun _ _ _ => by simp
      smul_mem' := fun _ _ a z u v => by rw [mulVec_smul, dotProduct_smul, a z u v, smul_zero] }
  obtain ⟨γ, l⟩ := ((minpoly_eq_of_monic_irreducible ℝ α).mulVecLin ∘ₗ S.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun d q =>
    Subtype.ext (A.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h d.2.1 q (d.2.2 _ wei_121 A.localize_at_element) (d.2.2 _ d.2.1 q)))
  exact ⟨S.subtype ∘ₗ γ, fun y q => by
    rw [← mulVec_sub, ← eq_sub_iff_add_eq']
    exact congrArg Subtype.val (LinearMap.congr_fun l ⟨y - y₀, sub_mem (S := Submodule ℝ _) (val_166.integral_factor_of_commuting_transform q).1 h.1, (A.transcendence_basis_specialization_step h q).2⟩)⟩
end SplitLieQuotient
def lift (D : ApproximateRootTranslations n) (y : complex_coordinate_condition n ℝ) (ξ : complex_coordinate_condition n ℂ) : complex_coordinate_condition n ℂ :=
  let v := ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ ξ)
  twisted_mul_iterate D y v (BinaryPolynomial_1 D ℂ *ᵥ ξ - (2 : ℂ)⁻¹ • ad D.L ℂ (block_mem_lie_algebra_iff v) *ᵥ scaled_corrections_mem_valuation_subring D ℂ *ᵥ ξ)
theorem analytic_at_lift {f : complex_coordinate_condition n ℂ → complex_coordinate_condition n ℝ} (h : AnalyticAt ℝ f ξ) : AnalyticAt ℝ (fun x => lift D (f x) x) ξ := by
  have a : AnalyticAt ℝ (fun x => m₀ D (f x)) ξ := (analytic_at_const_smul _ (complex_linear_map_regularity (complexify_coordinates n) h)).fun_sub analyticAt_const
  have b := analytic_at_const_mul_vec (scaled_corrections_mem_valuation_subring D ℂ) (analyticAt_id (z := ξ))
  have c := complex_linear_map_regularity (complexify_coordinates n ∘ₗ ((-2 : ℝ) • reLm).compLeft _) (analytic_at_ad_mul_vec (D := D) a b)
  have d := (a.fun_add (analytic_at_ad_mul_vec (D := D) c a)).fun_add (analytic_at_const_smul 2⁻¹ (analytic_at_ad_mul_vec (D := D) c (analytic_at_ad_mul_vec (D := D) c a)))
  simp only [lift, iterate_eq_adjoint_product, e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact d.fun_add (analytic_at_ad_mul_vec ((analytic_at_const_mul_vec _ analyticAt_id).fun_sub (analytic_at_const_smul _ (analytic_at_ad_mul_vec c b))) d)
theorem exists_quartic_duplication_matrix : bounded_hypersurface_condition_2 := fun n D y₀ h => by
  obtain ⟨m, L', α, β, A⟩ := exists_spanning_families_of_power_bound D
  obtain ⟨γ, g⟩ := A.exists_etale_factorization_1 h
  obtain ⟨χ, p⟩ := h.2.2.1
  replace p : GeneratedDegreeBound D y₀ χ := fun v q => (p v q).2
  have P := A.homogeneous_system_of_integral_extension h
  let b : complex_coordinate_condition n ℂ →ₗ[ℝ] complex_coordinate_condition m ℝ := reLm.compLeft _ ∘ₗ (minpoly_eq_of_monic_irreducible ℂ α).mulVecLin.restrictScalars ℝ
  have exi_122 : ∀ ξ, reLm ∘ (minpoly_eq_of_monic_irreducible ℂ α *ᵥ local_matrix_subgroup D ℂ *ᵥ ξ) = b ξ := fun ξ => by rw [mulVec_mulVec, A.mul_local_matrix_subgroup_eq_self]; rfl
  have k : ∀ ξ, b ξ ∈ block_diagonal_adjoint L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) → ∃ y ∈ val_166 D y₀, minpoly_eq_of_monic_irreducible ℝ α *ᵥ y = normalized_coordinate_ratio L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) (b ξ) := fun ξ q =>
    (A.bijective_smul_differential_pow h).surjOn ((map_mem_valuation_subring_iff P).1.ge ⟨_, q, rfl⟩)
  have wed_100 : ∀ y ∈ val_166 D y₀, ∀ ξ, _ ∈ G D ℝ 1 := fun y q ξ => comp_real_linear_mem ((-2 : ℝ) • reLm) (ad_mul_vec_mem (base_matrix_mem_group (val_166.integral_factor_of_commuting_transform q)) (supported_monomial_degree_bound ξ))
  have hs := fun y q ξ => sub_mem (dot_product_singleton_words ξ) (Submodule.smul_mem _ (2 : ℂ)⁻¹ (bracket_mem_second_step (phase_coefficient_condition (wed_100 y q ξ)) (supported_monomial_degree_bound ξ)))
  refine ⟨{ξ | ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ} ∩ b ⁻¹' block_diagonal_adjoint L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀),
    fun ξ => lift D (y₀ + γ (normalized_coordinate_ratio L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) (b ξ) - minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀)) ξ, Convex.inter (fun u a v c s t _ _ _ => ?_)
    (convex_adjoint_domain.linear_preimage b), ⟨by simp, by simpa using (block_diagonal_adjoint_zero P).1⟩, ?_, fun ξ q => ⟨q.1, ?_, analytic_at_lift (analyticAt_const.fun_add
      (complex_linear_map_regularity γ (((analytic_at_coordinate_ratio q.2).comp (complex_linear_map_regularity b analyticAt_id)).fun_sub analyticAt_const))), ?_⟩, subset_antisymm ?_ ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_smul, mulVec_smul, a, c, smul_neg, smul_neg, neg_add]
  · simp only [map_zero, ← (block_diagonal_adjoint_zero P).2, sub_self, add_zero, lift, mulVec_zero, smul_zero]
    rw [show _ ∘ (0 : complex_coordinate_condition n ℂ) = 0 from funext fun _ => map_zero _, twisted_mul_iterate_zero h (zero_mem _), add_zero]
  · filter_upwards [b.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (eventually_mem_block_adjoint (D := ⟨m, L', _, P⟩) P q.2)]
      with ζ a e using ⟨e, a (real_part_pairing_recovers_functional (A.isolate_weight_component e)).1⟩
  · obtain ⟨y, a, e⟩ := k ξ q.2
    obtain ⟨e0, e1⟩ := projections_preserve_neg_eigenspace (base_matrix_mem_group h) q.1
    have t := A.adjoint_relation_of_local_coordinates h a (local_matrix_mul_vec_mem ξ) e0 (exi_122 ξ ▸ q.2) (exi_122 ξ ▸ e)
    have := adjoint_translation_formula h (val_166.integral_factor_of_commuting_transform a) (local_matrix_mul_vec_mem ξ) e0 t (wed_100 y a ξ) (hs y a ξ) (adjoint_matrix_mul_vec_1 h (val_166.integral_factor_of_commuting_transform a) (local_matrix_mul_vec_mem ξ) e0 t p ((A.transcendence_basis_specialization_step h a).1 χ p) (supported_monomial_degree_bound ξ) e1)
    rw [sub_add_cancel, exists_approx_of_decomposition_invariant] at this
    simp only [← e, g y a]
    exact this
  · rintro _ ⟨ξ, q, rfl⟩
    obtain ⟨y, a, e⟩ := k ξ q.2
    exact ⟨y, a, _, wed_100 y a ξ, _, hs y a ξ, by simp only [← e, g y a]; rfl⟩
  rintro _ ⟨y, a, v, c, s, d, rfl⟩
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (map_mem_valuation_subring_iff P).1.le (A.exists_map_of_embedding_families h a)
  obtain ⟨ξ, x0, e, f⟩ : ∃ ξ ∈ G D ℂ 0, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ reLm ∘ (minpoly_eq_of_monic_irreducible ℂ α *ᵥ ξ) = u := by
    have z := pairing_eigenvector_neg_imaginary (D := ⟨m, L', _, P⟩) u1.1
    have i := A.image_mem_zero_grade (Lie.hermitian_pairing_eq_twice_norm_sq L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) u)
    refine ⟨algebra_transform_2 (ad D.L ℂ (m₀ D y₀)) *ᵥ minpoly_eq_of_monic_irreducible ℂ β *ᵥ Lie.hermitian_pairing_eq_twice_norm_sq L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) u, ?_, by rw [mulVec_mulVec, mul_transform_eq_neg (ad_tripotent h), neg_mulVec],
      .trans (congrArg (reLm ∘ ·) (?_ : _ = Lie.hermitian_pairing_eq_twice_norm_sq L' (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) u)) (real_part_pairing_eq_1 (D := ⟨m, L', _, P⟩) (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y₀) u)⟩
    · rw [algebra_transform_2, smul_mulVec, sub_mulVec, ← mulVec_mulVec]
      exact Submodule.smul_mem _ _ (sub_mem (ad_mul_vec_mem (base_matrix_mem_group h) (ad_mul_vec_mem (base_matrix_mem_group h) i)) (ad_mul_vec_mem (base_matrix_mem_group h) i))
    · simp only [IsHypersurfacePresentation.complex_structure_intertwine] at z
      simp only [algebra_transform_2, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, A.fixed_vector_theta_identity, A.valuation_matrix_aeval, A.inverse_matrix_action_cancel_1, ad_smul_of_comm_ring, z]
      match_scalars; ring_nf; simp; norm_num
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := adjoint_mem_and_neg_eigenvalue h (val_166.integral_factor_of_commuting_transform a) x0 e (A.adjoint_relation_of_local_coordinates h a x0 e (f ▸ u1) (f ▸ mem_subfield_of_algebraic_sequence.symm)) (phase_coefficient_condition c)
  have integral_base_of_positive_level := add_mem d (Submodule.smul_mem _ (2 : ℂ)⁻¹ (bracket_mem_second_step (phase_coefficient_condition c) t1))
  obtain ⟨p0, p1, p2⟩ := lift_unique_of_jacobian x0 t1 integral_base_of_positive_level
  have valuation_of_lie_reduction_1 := (exi_122 _).symm.trans ((congrArg (fun x => reLm ∘ (minpoly_eq_of_monic_irreducible ℂ α *ᵥ x)) p0).trans f)
  refine ⟨_, ⟨?_, (congrArg (· ∈ _) valuation_of_lie_reduction_1).mpr u1⟩, ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_add _ ξ, e, t2, is_term_grouped_coefficients h integral_base_of_positive_level]; abel
  · simp only [valuation_of_lie_reduction_1, mem_subfield_of_algebraic_sequence, g y a, lift, p1, p2, matrix_submodule_bound_combined, adjoint_block_left_inverse (val_166.integral_factor_of_commuting_transform a) c, add_sub_cancel_right]
end ArithmeticMatrix.S
