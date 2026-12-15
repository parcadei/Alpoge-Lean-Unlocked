import P.PadicComplexRealization_M34963
import P.ComplexStructureFactorIdentities_M90045

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.LT.A integral_matrix_polynomial_bound.AbsoluteValueExtension Complex Submodule
open Top (FermionicVacuumRelations)
variable {D : IsHypersurfacePresentation} {E : Top.BoundedLieFiltration} {p : FermionicVacuumRelations D E} (a : p.box_parametrization_principle) (j : Fin p.m)
include a

theorem exists_reflected_weight (σ l) : ∃ ρ, (p.P j).μ ρ = (p.P j).μ σ - p.A j *ᵥ Pi.single l ((p.P j).μ σ l) :=
  a j σ _ ⟨_, .s 0 l .z, by simp⟩
theorem exists_nonzero_weight_of_nonzero_ideal (l) : ∃ σ, (p.P j).μ σ l ≠ 0 := by
  obtain ⟨-, auxiliary_polynomial_substitution_1, -, σ, h⟩ := p.prime_power_move_estimate j
  refine Set.eq_univ_iff_forall.1 ((p.P j).operator_relations_of_anticommutation.1.con {l | ∃ σ, (p.P j).μ σ l ≠ 0} ((Function.ne_iff.1 h).imp fun _ u => ⟨σ, u⟩) ?_) l
  rintro i ⟨σ, u⟩ k d
  obtain ⟨ρ, e⟩ := exists_reflected_weight a j σ i
  by_contra! z
  simp only [Set.mem_setOf_eq, not_exists, not_not] at z
  simpa [z, u, d, show p.A j k i = p.A j i k from congrFun₂ auxiliary_polynomial_substitution_1 i k] using congrFun e k
theorem exists_weight_pairing_ne_zero {v} (h : v ≠ 0) : ∃ σ, v ⬝ᵥ (p.P j).μ σ ≠ 0 := by
  by_contra! z
  obtain ⟨l, u⟩ := exists_vec_mul_ne_zero (p.P j) h
  obtain ⟨σ, w⟩ := exists_nonzero_weight_of_nonzero_ideal a j l
  obtain ⟨ρ, e⟩ := exists_reflected_weight a j σ l
  have := z ρ
  rw [e, dotProduct_sub, z, dotProduct_mulVec, dotProduct_single, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim (Int.cast_ne_zero.1 u) w
theorem mem_of_pairing_eq_zero {x} (h : ∀ σ, B D.L (S σ (block_mem_lie_algebra_iff D.y₀)) x = 0) : x ∈ T p := (mem_coordinate_space_iff p).2 fun j τ i => by
  obtain ⟨q, R⟩ := polynomial_relation_of_integral D.mem (bilinear_map_preserves_weight_space p j)
  have t := exi_200 (p.P j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S τ.symm x) ((p.P j).e i)) (by simp) (matrix_pair_basis _ i) (t.e0 i) ⟨bilinear_map_preserves_weight_space p j _ _ (basis_vector_mem i), fun l => by
    obtain ⟨σ, w⟩ := exists_nonzero_weight_of_nonzero_ideal a j l
    obtain ⟨ρ, e⟩ := exists_reflected_weight a j σ l
    replace e : ∀ i, ((p.P j).μ ρ i : ℂ) = (p.P j).μ σ i - p.A j i l * (p.P j).μ σ l := fun i => by
      rw [e, Pi.sub_apply, mulVec, dotProduct_single, Int.cast_sub, Int.cast_mul]
    have y : ∀ (σ : InvariantTensorStabilizer) v (m : ℤ), B D.L (block_mem_lie_algebra_iff D.y₀) (S σ v) = (I * m) • S σ v → B D.L (S σ.symm (-I • block_mem_lie_algebra_iff D.y₀)) v = (m : ℂ) • v :=
      fun σ v m u => by
        rw [← symm_action_action σ v, ← action_map_binary_operation, map_smul, LinearMap.smul_apply, u, smul_smul, map_smul_semilinear, neg_mul, ← mul_assoc, I_mul_I]; simp
    have ye := fun σ i => y σ _ _ (con_105 (p.P j) σ i)
    have adic_matrix_lifting_of_estimates := fun σ i => y σ _ (-(p.P j).μ σ i) ((transformed_vector_eigenvalue (p.P j) p.cm σ i).trans (by simp))
    have k : ∀ v ∈ W (p.P j), B D.L (S σ.symm (-I • block_mem_lie_algebra_iff D.y₀) - S ρ.symm (-I • block_mem_lie_algebra_iff D.y₀) - ((p.P j).μ σ l : ℂ) • specialize_at_vanishing_parameter (p.P j) l) v = 0 :=
      mem_bilinear_preimage_iff.1 (mem_comap_height_bound bracket_mem_bot_right fun i => by
        simp only [mem_bot, map_sub, map_smul (B D.L), LinearMap.sub_apply, LinearMap.smul_apply, ye, adic_matrix_lifting_of_estimates, t.he, t.weighted_product_bound, smul_smul, ← sub_smul,
          Int.cast_neg, e]
        exact ⟨smul_eq_zero_of_left (by ring) _, smul_eq_zero_of_left (by ring) _⟩)
    have z : ∀ σ : InvariantTensorStabilizer, B D.L (S σ (-I • block_mem_lie_algebra_iff D.y₀)) (S τ.symm x) = 0 := fun σ => by
      rw [bracket_semilinear_equivariance, reindex_reindex_1, map_smul_semilinear, map_smul, LinearMap.smul_apply, h, smul_zero, map_zero]
    have shifted_commutator_sandwich_eq_zero := k _ (bilinear_map_preserves_weight_space p j (S τ.symm x) _ (basis_vector_mem i))
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, eval_complexity_bound (S _ (-I • block_mem_lie_algebra_iff D.y₀)), z, ye, map_zero, LinearMap.zero_apply,
      zero_add, ← sub_smul, sub_eq_zero, e] at shifted_commutator_sandwich_eq_zero
    rw [sub_sub_cancel, mul_comm, mul_smul] at shifted_commutator_sandwich_eq_zero
    rw [single_one_vecMul]
    exact smul_right_injective _ (Int.cast_ne_zero.2 w : ((p.P j).μ σ l : ℂ) ≠ 0) shifted_commutator_sandwich_eq_zero.symm⟩
  exact ⟨τ c, by rw [← map_smul_semilinear, e, action_map_binary_operation, action_symm_cancel]⟩
omit a
variable {𝔱 : RootCorootAxioms D.n} {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis D.n l} {P : transform_compatible D.n ℂ} (m : PadicComplexRealization D 𝔱 H P) {o : Fin D.n}
include m
theorem PadicComplexRealization.ist_101 (z) : P *ᵥ P⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 m.un), one_mulVec]
theorem PadicComplexRealization.weighted_polynomial_degree {x y} (h : P *ᵥ x = P *ᵥ y) : x = y := mulVec_injective_iff_isUnit.2 m.un h
theorem PadicComplexRealization.exists_simple_lie_algebra_realization (x y) : P *ᵥ B H.L x y = B D.L (P *ᵥ x) (P *ᵥ y) := by rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec, m.hm, ← mulVec_mulVec]
theorem PadicComplexRealization.degree_sum_le_cubic_bound (i) : P *ᵥ antilinear_part_eq i ≠ 0 := fun u => antilinear_part_ne_zero (m.weighted_polynomial_degree (u.trans (mulVec_zero P).symm))
theorem PadicComplexRealization.conjugate_fixed_of_intertwining (zero_dependent_over_transport : H.wt o ≠ 0) (σ) : ∃ i, ∃ c : ℂ, c ≠ 0 ∧ S σ (P *ᵥ antilinear_part_eq o) = c • P *ᵥ antilinear_part_eq i := by
  have u : P *ᵥ (P⁻¹ * P.map σ) *ᵥ antilinear_part_eq o = S σ (P *ᵥ antilinear_part_eq o) := by
    rw [← mulVec_mulVec, m.ist_101, apply_mul_vec, show S σ (antilinear_part_eq o) = antilinear_part_eq o from funext fun i => show σ (antilinear_part_eq o i) = _ by simp [Pi.single_apply, apply_ite σ]]
  obtain ⟨i, v⟩ : ∃ i, (P⁻¹ * P.map σ) i o ≠ 0 := by
    by_contra! z
    rw [mulVec_single_one, show col _ o = 0 from funext z, mulVec_zero] at u
    exact stabilizer_map_ne_zero (m.degree_sum_le_cubic_bound o) u.symm
  exact ⟨i, _, v, by rw [← u, (m.sj σ).homogeneous_gradient_estimate v ((m.sj σ).weight_ne_zero_of_entry_ne_zero v zero_dependent_over_transport), mulVec_smul]⟩
include a
theorem projection_mem_torus {h} (u : h ∈ hypersurface_complexity_bound_1 H) : P *ᵥ h ∈ T p := mem_of_pairing_eq_zero a fun σ => by
  have : S σ (block_mem_lie_algebra_iff D.y₀) ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := linear_map_mem_of_span (V := (exists_uniform_bound_of_small_sq_integral 𝔱).comap (S σ)).2 (fun v w => show S σ (LT.A.intermediate_field_of_polynomial_hypotheses v) ∈ exists_uniform_bound_of_small_sq_integral 𝔱 by
    rw [show S σ (LT.A.intermediate_field_of_polynomial_hypotheses v) = LT.A.intermediate_field_of_polynomial_hypotheses v from funext fun i => map_ratCast σ _]; exact mem_image_subspace_iff.2 w) (root_coordinate_mem.2 m.exi_138.1.2.2)
  rw [← m.ist_101 (S σ _)] at this ⊢
  rw [← m.exists_simple_lie_algebra_realization, pairing_eq_zero_of_mem m.σ ((m.operator_relations_of_anticommutation _).1 this) u, mulVec_zero]
theorem inverse_mul_vec_mem_hypersurface {t} (u : t ∈ T p) : P⁻¹ *ᵥ t ∈ hypersurface_complexity_bound_1 H :=
  mem_of_orthogonal_vanishing m.σ fun h v => m.weighted_polynomial_degree (by rw [m.exists_simple_lie_algebra_realization, m.ist_101, bilinear_vanishes_on_subspace (projection_mem_torus a m v) u, mulVec_zero])
theorem bracket_transform_eq_weight_smul (τ : InvariantTensorStabilizer) {h} (u : h ∈ hypersurface_complexity_bound_1 H) : ∃ c : _ → ℂ, ∀ w x, integral_matrix_polynomial_bound.AbsoluteValueExtension.matrix_pair_compatible_1 (p.P j) w x →
    B D.L (P *ᵥ h) (S τ x) = τ (∑ k, w k * c k) • S τ x :=
  (exists_linear_weight_action (matrix_transform_compatible_tensor p τ.symm _ (projection_mem_torus a m u)) j).imp fun c e w x v => by rw [bracket_semilinear_equivariance, e w x v, map_smul_semilinear]
theorem exp_coordinate_formula (zero_dependent_over_transport : H.wt o ≠ 0) : ∃ j τ w x, w ≠ 0 ∧ integral_matrix_polynomial_bound.AbsoluteValueExtension.matrix_pair_compatible_1 (p.P j) w x ∧ P *ᵥ antilinear_part_eq o = S τ x := by
  by_contra! z
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (complex_coordinate_condition D.n ℂ), ∀ y, y ∈ V ↔ (P⁻¹ *ᵥ y) o = 0 :=
    ⟨LinearMap.ker ((LinearMap.proj o).comp P⁻¹.mulVecLin), fun _ => Iff.rfl⟩
  have := (hV _).1 (all p (fun j τ y u => span_le (p := comap (S τ) V).2 (by
    rintro y (⟨i, rfl⟩ | ⟨-, w, wei_121, -, v⟩)
    · exact (hV _).2 (inverse_mul_vec_mem_hypersurface a m (matrix_transform_compatible_tensor p τ _ (specialized_coefficient_mem p j i)) o zero_dependent_over_transport)
    refine (hV (S τ y)).2 (by_contra fun d => ?_)
    obtain ⟨c, e⟩ := mem_span_singleton.1 (basis_mem_of_invariant_subspace m.σ (W := ℂ ∙ P⁻¹ *ᵥ S τ y) (fun h u _ s => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 s
      obtain ⟨b, e⟩ := bracket_transform_eq_weight_smul a j m τ u
      exact mem_span_singleton.2 ⟨c * τ (∑ k, w k * b k), m.weighted_polynomial_degree (by
        rw [m.exists_simple_lie_algebra_realization, mulVec_smul, mulVec_smul, m.ist_101, map_smul, e w _ v, smul_smul])⟩) (mem_span_singleton_self _) d zero_dependent_over_transport)
    exact z j τ w (τ.symm c • y) wei_121 ⟨smul_mem _ _ v.1, fun i => by rw [map_smul, v.2, smul_comm]⟩ (by
      rw [← e, mulVec_smul, m.ist_101, map_smul_semilinear, τ.apply_symm_apply])) ((polynomial_relation_of_integral D.mem (bilinear_map_preserves_weight_space p j)).choose_spec.span u)) (P *ᵥ antilinear_part_eq o))
  rw [m.weighted_polynomial_degree (m.ist_101 _)] at this
  simp at this
theorem paired_weights_add_eq_zero {τ w x y i} {c : ℂ} (differential_lie_comparison_sigma : integral_matrix_polynomial_bound.AbsoluteValueExtension.matrix_pair_compatible_1 (p.P j) w x) (coordinate_exponent_2 : integral_matrix_polynomial_bound.AbsoluteValueExtension.matrix_pair_compatible_1 (p.P j) (-w) y) (e : P *ᵥ antilinear_part_eq o = S τ x) (v : c ≠ 0)
    (u : S τ y = c • P *ᵥ antilinear_part_eq i) : H.wt o + H.wt i = 0 := funext fun r => Int.cast_injective (α := ℂ) (by
  obtain ⟨h, h1, h2⟩ := exists_weighted_automorphy_factor m.σ (Pi.single r 1)
  obtain ⟨c, b⟩ := bracket_transform_eq_weight_smul a j m τ h1
  have evr_100 := b _ _ differential_lie_comparison_sigma
  have blm_100 := b _ _ coordinate_exponent_2
  rw [← e, ← m.exists_simple_lie_algebra_realization, hypersurface_scaling_eq h1, mulVec_smul, h2] at evr_100
  rw [u, map_smul, ← m.exists_simple_lie_algebra_realization, hypersurface_scaling_eq h1, mulVec_smul, h2, smul_comm] at blm_100
  replace evr_100 := smul_left_injective ℂ (m.degree_sum_le_cubic_bound o) evr_100
  replace blm_100 := smul_left_injective ℂ (smul_ne_zero v (m.degree_sum_le_cubic_bound i)) blm_100
  simp only [dotProduct_single, mul_one, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, map_neg] at evr_100 blm_100
  rw [Pi.add_apply, Int.cast_add, evr_100, blm_100, add_neg_cancel, Pi.zero_apply, Int.cast_zero])
omit a m

theorem complexity_select_option : scale_valuation_restriction_condition := fun D 𝔱 l H P ⟨E, p, a⟩ m o zero_dependent_over_transport => by
  obtain ⟨j, τ, w, x, wei_121, differential_lie_comparison_sigma, e⟩ := exp_coordinate_formula a m zero_dependent_over_transport
  have x0 : x ≠ 0 := fun u => m.degree_sum_le_cubic_bound o (by rw [e, u, map_zero])
  obtain ⟨ρ, d⟩ := exists_weight_pairing_ne_zero a j wei_121
  refine ⟨⟨τ.symm.trans ρ, ?_⟩, (W (p.P j)).comap (S τ.symm), fun y z u => ?_, ?_, fun σ => ?_⟩
  · rw [e, ← reindex_reindex_1, symm_action_action, differential_lie_comparison_sigma.con_105 p.cm]
    exact smul_ne_zero (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)) (stabilizer_map_ne_zero x0)
  · rw [mem_comap, action_map_binary_operation]
    exact bilinear_map_preserves_weight_space p j _ _ u
  · rw [mem_comap, e, symm_action_action]
    exact differential_lie_comparison_sigma.1
  obtain ⟨χ, s⟩ : ∃ χ, S σ (P *ᵥ antilinear_part_eq o) = S τ (S χ x) := ⟨(τ.trans σ).trans τ.symm, by rw [e, ← reindex_reindex_1 τ.symm, action_symm_cancel, reindex_reindex_1]⟩
  by_cases q : PadicComplexValuation E χ (.refl ℂ)
  swap
  · refine .inr fun z u => ?_
    have := (exi_200 (p.P j)).adjoint_commutator_estimate (p.prime_power_move_estimate j).1 q differential_lie_comparison_sigma.1 (mem_comap.1 u)
    rw [s, ← action_symm_cancel τ z, ← action_map_binary_operation]
    exact (congrArg (S τ) this).trans (map_zero _)
  refine .inl ((preserves_or_negates_weights (P := p.P j) p.cm q).elim (fun k => ?_) fun k => ?_)
  · obtain ⟨c, u⟩ := (polynomial_relation_of_integral D.mem (bilinear_map_preserves_weight_space p j)).choose_spec.line w x _ wei_121 differential_lie_comparison_sigma x0 (k w x differential_lie_comparison_sigma)
    exact ⟨o, τ c, .inl rfl, by rw [s, ← u, map_smul_semilinear, e]⟩
  obtain ⟨i, c, v, u⟩ := m.conjugate_fixed_of_intertwining zero_dependent_over_transport σ
  exact ⟨i, c, .inr (paired_weights_add_eq_zero a j m differential_lie_comparison_sigma (k w x differential_lie_comparison_sigma) e v (s.symm.trans u)), u⟩

end finite_scale_index.period_coordinate_list.MatrixModules
