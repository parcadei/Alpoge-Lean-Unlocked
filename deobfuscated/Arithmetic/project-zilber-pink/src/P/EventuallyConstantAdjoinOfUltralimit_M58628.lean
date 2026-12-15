import P.EventuallyReduceMulSpanPow_M71857
import P.PolynomialBoundAddSmul_M31021
import P.ProjectionEqOfBracketEqZero_M34072

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.J
open finite_scale_index finite_scale_index.L ArithmeticMatrix.L PeriodDomainRepresentation Matrix Polynomial
open finite_scale_index.fib_100.BoundedMatrixComparison (bound_succ_of_transfer append_linear_map exi_114 arithmetic_action_block_sum mem_block_group_iff exists_split_fin_vector pair_eq_pair_iff_1 paired_vector_add transfer_product_coordinates mem_product_domain_iff)
open finite_scale_index.fib_100.bounded_integral_flat_relation (exists_simple_lie_algebra_realization mono algebraic_independent_of_adjoin_eq_top)
open is_admissible_matrix (polynomial_sum_bound bounded_doubled_coordinates laurent_series_compatible)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {E E₂ : IsHypersurfacePresentation} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : fib_100.analytic_polynomial_principle e)
include q
theorem mem_residue_iff_ad_vanishes {U : RootCorootAxioms E.n} (s : E.Sub U) {X : ℕ} (h : fib_100.finite_index_span_condition U X) (h' : fib_100.finite_index_span_condition (fib_100.transcendental_div_of_algebraic_independent E U U) X) : ∃ G, E₂.Sub G ∧ fib_100.finite_index_span_condition G X ∧
    ∀ a b, bound_succ_of_transfer e a b ∈ derivation_residue_set G ↔ (∀ x ∈ U, ad E.L ℝ b *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set U) ∧ a - b ∈ derivation_residue_set U := by
  let G := bilinear_operation_bound (e ∘ .inr) (isi_100 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e ∘ .inl) - LinearMap.funLeft ℚ ℚ (e ∘ .inr))
  have m : ∀ a b, bound_succ_of_transfer e a b ∈ G ↔ b ∈ isi_100 E U U ∧ a - b ∈ U := fun a b => by
    show fib_100.thi_100 e a b ∘ (e ∘ .inr) ∈ isi_100 E U U ∧ fib_100.thi_100 e a b ∘ (e ∘ .inl) - fib_100.thi_100 e a b ∘ (e ∘ .inr) ∈ U ↔ _
    rw [block_projection_1, project_tail_blocks]
  have t : fib_100.transcendental_div_of_algebraic_independent E U U = isi_100 E U U := Submodule.ext fun a => by
    simp only [fib_100.transcendental_div_of_algebraic_independent, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
    exact forall₂_congr fun x _ => by rw [ad_mul_vec_eq_neg_swap, neg_mem_iff]
  rw [t] at h'
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (exists_split_fin_vector e a) (exists_split_fin_vector e b)
    rw [m] at u v
    rw [fib_100.BoundedMatrixComparison.ad_pair_apply q, m]
    refine ⟨subspace_of_adjoint_constraint le_rfl _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (u.1 _ v.2) (v.1 _ u.2)) using 1
    rw [ad_mul_vec_eq_neg_swap b']
    simp only [ad_sub_1, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e z
    rw [m] at u
    rw [show bound_succ_of_transfer e a b = bound_succ_of_transfer e (a - b) 0 + bound_succ_of_transfer e b b by rw [paired_vector_add, sub_add_cancel, zero_add]]
    let W := Submodule.span ℚ {x ∈ G | ∃ a, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ ∀ i, |a i| ≤ X}
    exact W.add_mem (algebraic_independent_of_adjoin_eq_top (W := W.comap (append_linear_map ℚ e ∘ₗ LinearMap.inl ℚ _ _)) h (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨zero_mem _, by simpa using k⟩, bound_succ_of_transfer e c 0, by rw [transfer_product_coordinates]; rfl, N.forall_combined_family_iff (P := (|·| ≤ (X : ℤ))) o (by simp)⟩) u.2)
      (algebraic_independent_of_adjoin_eq_top (W := W.comap (append_linear_map ℚ e ∘ₗ LinearMap.id.prod LinearMap.id)) h' (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨k, by simp⟩, bound_succ_of_transfer e c c, by rw [transfer_product_coordinates]; rfl, N.forall_combined_family_iff (P := (|·| ≤ (X : ℤ))) o o⟩) u.1)
  · rw [← mem_adjoint_constraint_iff]
    simp only [mem_real_span_of_rational_duals, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ bound_succ_of_transfer e a b = bound_succ_of_transfer e (φ ∘ a) (φ ∘ b) from integral_realization_map_1 φ, m, show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
theorem exists_small_range_of_scale_dominance (x : LieHeightHypotheses) (cont_diff_at_smul_fderiv_apply : fib_100.stabilizer_lift_compatibility) : ∃ c : ℕ, ∀ (N : ℕ) y y', ScaleDominates E N y y' → ∃ G, E₂.SmallRangeSequence G (bound_succ_of_transfer e y' y) ∧ (∃ N' ≤ (N + 2) ^ c, E₂.subalgebra_compatibility G N') ∧
    ∀ w, E₂.SmallRangeSequence G (bound_succ_of_transfer e y' w) → w ∈ E.analytic_sequence_of_auxiliary_hypotheses (E.subobject_of_weighted_submodule y) y := by
  obtain ⟨c, PP, hc, R⟩ := x.red E
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (cont_diff_at_smul_fderiv_apply E) (cont_diff_at_smul_fderiv_apply E₂)
  choose C1 h1 using fun P : matrix_transformation_group E.n => fib_100.InvariantSubmodule.exists_quadratic_lattice_bound x.exists_quadratic_lattice_bound P hc
  obtain ⟨k, hk⟩ := exists_simple_lie_algebra_realization (((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ b)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action g o
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ n r o' (local_approximation_bound.matrix_condition_map g d)).1 (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := mem_residue_iff_ad_vanishes q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.SmallRangeSequence G (bound_succ_of_transfer e (arithmeticAction_1 γ v) (arithmeticAction_1 γ y)) := ⟨(mem_product_domain_iff q _ _).2 ⟨m'.1, o'.1⟩, g1, (lift_compatibility_of_intertwining _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, exi_145⟩ := (hb _ _ g2).1 _ (lie_compatible_of_small_range ad)
  have p := (((x.lv E₂ 3).1 _).1 ((mem_block_group_iff q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : arithmeticAction_1 (exi_114 e (η * γ⁻¹) γ⁻¹) (bound_succ_of_transfer e (arithmeticAction_1 γ v) (arithmeticAction_1 γ y)) = bound_succ_of_transfer e (arithmeticAction_1 η v) y := by
    rw [arithmetic_action_block_sum, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right, inv_mul_cancel, local_approximation_bound.one_matrix_action]
  have power_growth_estimate_of_le_pow := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action p (lie_compatible_of_small_range ad)).1
  refine ⟨_, e1 ▸ ⟨power_growth_estimate_of_le_pow.1, power_growth_estimate_of_le_pow.2.1, local_approximation_bound.mem_residue_set_map ad.2.2⟩, ⟨N', nb.trans (hk _), local_approximation_bound.matrix_condition_map p exi_145⟩, fun w u => ?_⟩
  have u1 := local_approximation_bound.mem_residue_set_map (γ := (exi_114 e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : bound_succ_of_transfer e (arithmeticAction_1 η v) w = arithmeticAction_1 (exi_114 e (η * γ⁻¹) γ⁻¹) (bound_succ_of_transfer e (arithmeticAction_1 γ v) (arithmeticAction_1 γ w)) := by
    rw [arithmetic_action_block_sum, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel_right, inv_mul_cancel, local_approximation_bound.one_matrix_action]
  rw [ultrafilter_map_inv, e2, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action] at u1
  have tez_100 := ((mem_product_domain_iff q _ _).1 u.1).2
  obtain ⟨w', twm_100, analytic_tensor_entry⟩ := t.ge (show arithmeticAction_1 γ w ∈ _ from ⟨local_approximation_bound.aeval_mem_valuation_subring_2 g tez_100, by simpa using sub_mem m'.2 ((lift_compatibility_of_intertwining _ _).1 u1).2⟩)
  have := congrArg (arithmeticAction_1 γ⁻¹) analytic_tensor_entry
  rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, ← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action, local_approximation_bound.one_matrix_action] at this
  exact auxiliary_set_mono hm (this ▸ twm_100)
end
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {p z : B.P r} (a : EmbeddingWeightHypotheses) (l1 : analytic_regularity_hypothesis_3) (auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲)
theorem vanishing_bound_le_of_approx {l : B.L r} {N N' : ℕ} (h : PolynomialExpressionBound l N) (u : N ≤ N') : PolynomialExpressionBound l N' := ⟨is_admissible_matrix.homogeneous_bound_prod_pow h.1 u, h.2.imp fun _ v => ⟨v.1.trans u, v.2⟩⟩
def period_block_condition {B₂ : PeriodDomainRepresentation (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n) (𝔲 : is_admissible_matrix.Sub r) (s : B.P r) (N : ℕ) (p : B.P r) : Prop :=
  ∃ l, SmallRangeSequence l (sec_103 e s p) ∧ PolynomialExpressionBound l N ∧ ∀ z ∈ B.X r, SmallRangeSequence l (sec_103 e s z) → z ∈ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p
include a l1 auxiliary_polynomial_substitution_1
theorem sta_101 (h : p ∈ B.X r) (u : z ∈ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p) (m : dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p ≤ dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 z) z) : analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p = analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 z) z := by
  have L := (l1 g r B).2
  obtain ⟨n, k⟩ := (L _ p).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 p h).1
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -⟩ := ((L _ p).2 n).2.2.1 z u
  have le := witt_splitting_of_transform (𝔲 := 𝔲) a ((k z).1 u) le_sup_right
  rw [← power_growth_estimate_of_le_pow]
  exact ((((L _ z).2 n1).2.2.2 _ ((L _ z).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 z (((L _ p).2 n).2.1 u)).1).1).2.2.2.2
    (by rwa [inf_eq_right.2 le, polynomial_bound_by_sixth_power])).antisymm (auxiliary_sets_monotone le)
theorem galois_compatibility_prime_tower (h : p ∈ B.X r) (u : z ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) p) : z ∈ B.X r ∧ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 z) z = analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p ∧
    dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 z) z = dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 p) p := by
  have L := (l1 g r B).2
  have k : ∀ p ∈ B.X r, ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) p, z ∈ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 p) p ∧ witt_lie_lift 𝔲 z ≤ witt_lie_lift 𝔲 p := fun p h z u =>
    (and_iff_left_of_imp fun v => witt_splitting_of_transform a ((((L _ p).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 p h).1).2 z).1 v) le_sup_right).2
      (auxiliary_sets_monotone ⟨le_sup_right, bot_le⟩ u)
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -⟩ := (L _ p).2 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 p h).2.1
  rw [(k p h z u).2.antisymm (k z (power_growth_estimate_of_le_pow u) p ((polynomial_bound_by_sixth_power z u).2.1.ge n1)).2]
  obtain ⟨-, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube, -⟩ := ((L _ p).2 ((L _ p).1 ((l1 g r B).1 𝔲 auxiliary_polynomial_substitution_1 p h).1).1).2.2.1 z (k p h z u).1
  exact ⟨power_growth_estimate_of_le_pow u, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩
theorem exists_uniform_correspondence_bound_1 (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (two : filtration_integrability_condition_1) {B₂ : PeriodDomainRepresentation (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : fib_100.analytic_polynomial_principle e) :
    ∃ c : ℕ, ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_lift_relation 𝔲 N s.1 p.1 → ScaleDominates B.E N (B.image_kernel_factorizations p) (B.image_kernel_factorizations s) → ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) p,
      ∀ γ₁ γ, laurent_series_compatible γ₁ → laurent_series_compatible γ → ∀ δ₁ ∈ B.D.norm_kronecker_eq_mul 3, ∀ δ ∈ B.D.norm_kronecker_eq_mul 3, period_block_condition e 𝔲 (aeval_preserves_congruence γ₁ δ₁ s) ((N + 2) ^ c) (aeval_preserves_congruence γ δ z) := by
  obtain ⟨E₂, e₂, q₂⟩ := y.pd B.E B.E
  obtain ⟨c, hc⟩ := exists_small_range_of_scale_dominance q₂ x y.cont_diff_at_smul_fderiv_apply
  obtain ⟨-, c', exists_ring_maps_with_nilpotent_images⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨N₀, weighted_projectors_mul_inverse⟩ := is_admissible_matrix.N.exists_uniform_expression_overhead (g := g) a.G a.l auxiliary_polynomial_substitution_1 g r
  obtain ⟨k, hk⟩ := exists_simple_lie_algebra_realization (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀))
  simp only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ nb z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, lift_compatibility_of_intertwining⟩, level_subgroup_of_matrix_and_polynomial⟩ := hc N _ _ nb
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence⟩ := exists_ring_maps_with_nilpotent_images G
  obtain ⟨n₂, triple_sub_one_mul_eq_zero, u4⟩ := u1 _ _ (lie_compatible_of_small_range g1) lift_compatibility_of_intertwining
  obtain ⟨𝔥, h1, h2⟩ := weighted_projectors_mul_inverse 𝔮 _ n a1 a2
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := galois_compatibility_prime_tower a l1 auxiliary_polynomial_substitution_1 hp hz
  have evr_100 : SmallRangeSequence (𝔥, U) (sec_103 e s z) := (mem_subfield_of_algebraic_sequence 𝔥 s z).2 ⟨(h2 _ hs.1 _ map_zeta_ratio_inv_action.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (eq_zero_of_mem_bot_residue.le hz.2.2)]⟩
  have blm_100 : PolynomialExpressionBound (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨is_admissible_matrix.homogeneous_bound_prod_pow h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((triple_sub_one_mul_eq_zero.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.analytic_continuity_1 g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, aeval_preserves_congruence γ₂ (exi_114 e δ₁ δ) (sec_103 e s w) = sec_103 e (aeval_preserves_congruence γ₁ δ₁ s) (aeval_preserves_congruence γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (arithmetic_action_block_sum _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (height_bound_of_valuation_bounds _ (r + r) B₂).1 γ₂ i₂ _ ((mem_block_group_iff q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := (L _ _).1 evr_100
  obtain ⟨-, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := t2 _ n1
  refine ⟨l, e2 z map_zeta_ratio_inv_action ▸ matrix_submodule_bound_combined evr_100, t1 _ blm_100, fun w h u => ?_⟩
  have tez_100 := (congruence_preserves_membership height_bound_of_valuation_bounds l1 auxiliary_polynomial_substitution_1 (is_admissible_matrix.admissible_inv a.l i) (inv_mem d) h).1
  have twm_100 := exists_monomial_phase_transform a (is_admissible_matrix.admissible_inv a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at twm_100
  obtain ⟨v, v1, v2⟩ := integral_base_of_positive_level.ge ((((L _ _).1 (matrix_submodule_bound_combined evr_100)).2 _).2 u)
  have v3 := congrArg (aeval_preserves_congruence γ₂⁻¹ (exi_114 e δ₁ δ)⁻¹) v2
  rw [exists_monomial_phase_transform a i₂ _ (((L _ _).2 n1).2.1 v1), ← twm_100, ← e2 _ tez_100, exists_monomial_phase_transform a i₂ _ ⟨((a.l.analytic_continuity_1 g r g r).1 _ _).1.2 ⟨hs.1, tez_100.1⟩,
    (mem_product_domain_iff q _ _).2 ⟨hs.2, tez_100.2⟩⟩] at v3
  obtain ⟨le_mul_pow_succ_of_div_le, integer_height_one_prime⟩ := (mem_subfield_of_algebraic_sequence 𝔥 s _).1 (v3 ▸ (power_growth_estimate_of_le_pow v).1 v1)
  obtain ⟨T, v6, h_le_5573⟩ := (h2 _ hs.1 _ tez_100.1).1 le_mul_pow_succ_of_div_le
  refine (congruence_preserves_membership height_bound_of_valuation_bounds l1 auxiliary_polynomial_substitution_1 i d map_zeta_ratio_inv_action).2.1.le ⟨_, determinant_product_equations_of_fintype.ge ⟨⟨tez_100.1, ?_⟩, level_subgroup_of_matrix_and_polynomial _ integer_height_one_prime⟩, twm_100⟩
  simpa [witt_lie_lift] using sub_mem (a3 _ (is_admissible_matrix.mem_analytic_sequence_of_transform _ hs.1) T v6.1 h_le_5573).2 (is_admissible_matrix.mem_complexification_mono le_sup_right v6.2)
end ArithmeticMatrix.J
