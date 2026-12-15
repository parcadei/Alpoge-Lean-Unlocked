import P.IntermediateFieldSpecializationPrincip_M36625
import P.StageBoundMono_M44305
import P.EventuallyConstantAdjoinOfUltralimit_M58628
import P.OrderedIsoMulInv_M34420
import P.ExistsUniformIntegralSpanBound_M83926
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.AnalyticFamily
open finite_scale_index finite_scale_index.L ArithmeticMatrix ArithmeticMatrix.L ArithmeticMatrix.PeriodDomainRepresentation Matrix
open finite_scale_index.fib_100.BoundedMatrixComparison (bound_succ_of_transfer append_linear_map exi_114 arithmetic_action_block_sum mem_block_group_iff exists_split_fin_vector paired_vector_add transfer_product_coordinates mem_product_domain_iff)
open finite_scale_index.fib_100.bounded_integral_flat_relation (mono algebraic_independent_of_adjoin_eq_top)
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators mem_succ_of_bounded_iteration HeightGrowthBounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {E LieDirectSumDecomposition E' E₂ : IsHypersurfacePresentation} {e' : Fin LieDirectSumDecomposition.n ⊕ Fin E.n ≃ Fin E'.n} {e₂ : Fin E.n ⊕ Fin E'.n ≃ Fin E₂.n} {U : RootCorootAxioms E.n} {t : complex_coordinate_condition E.n ℤ}
  {F : ℕ → ℕ} {R : ℕ}

theorem first_factor_relation_of_product (U V : RootCorootAxioms E.n) : fib_100.transcendental_div_of_algebraic_independent E U V = isi_100 E U V := Submodule.ext fun a => by
  simp only [fib_100.transcendental_div_of_algebraic_independent, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun x _ => by rw [ad_mul_vec_eq_neg_swap, neg_mem_iff]
theorem hypersurface_bound_of_jacobian (h : fib_100.analytic_polynomial_principle e') (q : fib_100.analytic_polynomial_principle e₂) (s : E.Sub U) {W : RootCorootAxioms E.n} (s' : E.Sub W) (l : W ≤ isi_100 E U U) {X : ℕ} (o : 1 ≤ X) (h1 : fib_100.finite_index_span_condition U X)
    (h2 : fib_100.finite_index_span_condition W X) : ∃ G, E₂.Sub G ∧ fib_100.finite_index_span_condition G X ∧ ∀ a c b, bound_succ_of_transfer e₂ a (bound_succ_of_transfer e' c b) ∈ derivation_residue_set G ↔ b ∈ derivation_residue_set W ∧ a - b ∈ derivation_residue_set U := by
  let G := bilinear_operation_bound ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) W ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e₂ ∘ .inl) - LinearMap.funLeft ℚ ℚ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)))
  have m : ∀ a c b, bound_succ_of_transfer e₂ a (bound_succ_of_transfer e' c b) ∈ G ↔ b ∈ W ∧ a - b ∈ U := fun a c b => by
    show (fib_100.thi_100 e₂ a (fib_100.thi_100 e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ W ∧
      fib_100.thi_100 e₂ a (fib_100.thi_100 e' c b) ∘ (e₂ ∘ .inl) - (fib_100.thi_100 e₂ a (fib_100.thi_100 e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ U ↔ _
    rw [block_projection_1, project_tail_blocks, project_tail_blocks]
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a c b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (exists_split_fin_vector e₂ a) (exists_split_fin_vector e₂ b)
    obtain ⟨⟨c, a', rfl⟩, c', b', rfl⟩ := And.intro (exists_split_fin_vector e' a') (exists_split_fin_vector e' b')
    rw [m] at u v
    rw [fib_100.BoundedMatrixComparison.ad_pair_apply q, fib_100.BoundedMatrixComparison.ad_pair_apply h, m]
    refine ⟨s' _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (l u.1 _ v.2) (l v.1 _ u.2)) using 1
    rw [ad_mul_vec_eq_neg_swap b']
    simp only [ad_sub_1, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e₂ z
    obtain ⟨c, b, rfl⟩ := exists_split_fin_vector e' b
    rw [m] at u
    let V := (Submodule.span ℚ {x ∈ G | ∃ a, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∧ ∀ i, |a i| ≤ X}).comap (append_linear_map ℚ e₂ ∘ₗ LinearMap.id.prodMap (append_linear_map ℚ e'))
    have k : ∀ (a : complex_coordinate_condition E.n ℤ) (c : complex_coordinate_condition LieDirectSumDecomposition.n ℤ) (b : complex_coordinate_condition E.n ℤ), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ W → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U → (∀ i, |a i| ≤ X) → (∀ i, |c i| ≤ X) → (∀ i, |b i| ≤ X) → (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ∈ V :=
      fun a c b shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison => Submodule.subset_span ⟨(m _ _ _).2 ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, bound_succ_of_transfer e₂ a (bound_succ_of_transfer e' c b), by rw [transfer_product_coordinates, transfer_product_coordinates]; rfl,
        N.forall_combined_family_iff (P := (|·| ≤ (X : ℤ))) ad_mul_vec_eq_inclusion_mul_ad_mul_projection (N.forall_combined_family_iff (P := (|·| ≤ (X : ℤ))) scaled_product_le_scaled_sq connected_invariant_open_comparison)⟩
    have z0 : ∀ n, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (0 : complex_coordinate_condition n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
    have shifted_commutator_sandwich_eq_zero : (a - b, 0, 0) ∈ V := algebraic_independent_of_adjoin_eq_top (W := V.comap (LinearMap.inl ℚ _ _)) h1 (fun a p r => by
      have := k a 0 0 (by simp [z0]) (by simpa [z0] using p) r (by simp) (by simp)
      rw [z0, z0] at this
      exact this) u.2
    have mul_106 : (b, 0, b) ∈ V := algebraic_independent_of_adjoin_eq_top (W := V.comap (LinearMap.id.prod (LinearMap.inr ℚ _ _))) h2 (fun a p r => by
      simpa [z0] using k a 0 a p (by simp) r (by simp) r) u.1
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (0, c, 0) ∈ V := (Submodule.span_le (p := V.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _))).2 (by
      rintro _ ⟨i, rfl⟩
      have := k 0 (Pi.single i 1) 0 (by simp [z0]) (by simp) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o]) (by simp)
      rw [z0, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply]] at this
      simpa using this) ((Pi.basisFun ℚ _).mem_span c)
    have := add_mem (add_mem shifted_commutator_sandwich_eq_zero mul_106) ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, zero_add] at this
    exact this
  · simp only [mem_real_span_of_rational_duals, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ bound_succ_of_transfer e₂ a (bound_succ_of_transfer e' c b) = bound_succ_of_transfer e₂ (φ ∘ a) (φ ∘ bound_succ_of_transfer e' c b) from integral_realization_map_1 φ, show φ ∘ bound_succ_of_transfer e' c b = bound_succ_of_transfer e' (φ ∘ c) (φ ∘ b) from integral_realization_map_1 φ, m,
      show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
def PeriodUniformization (U : RootCorootAxioms E.n) (t : complex_coordinate_condition E.n ℤ) (a b : complex_coordinate_condition E.n ℝ) : Prop := E.lie_subspace_compatible U a ∧ b ∈ E.analytic_sequence_of_auxiliary_hypotheses U a ∧ fib_100.ComplexVectorPairData E U t b
theorem definable_formula_forall_of_reindex {n : ℕ} (γ : matrix_transformation_group n) (y : complex_coordinate_condition n ℝ) : arithmeticAction_1 γ⁻¹ (arithmeticAction_1 γ y) = y := by rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action]
theorem height_growth_bounds_mono_1 (s : HeightGrowthBounds E R) {R' : ℕ} (l : R ≤ R') : HeightGrowthBounds E R' :=
  ⟨le_trans s.1 l, ⟨s.2.1.1.trans l, fun i j k => (s.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := s.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem optional_place_transition (g : GradedFractionGenerators F) (_ : ContainsSpecialLinear_1 R) {j k y : ℕ} (h : y ≤ A k (F^[j] R)) (l : k ≤ 9 := by decide) : y ≤ F^[j + 1] R :=
  ((h.trans (stage_bound_mono_1 l _)).trans (g.le _)).trans (map_le_succ_iterate g le_rfl)
theorem exists_bounded_lie_data_of_finite_index (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) (g : GradedFractionGenerators F) (s : HeightGrowthBounds E R) {j : ℕ} (l : 4 ≤ j) {U : RootCorootAxioms E.n} (h : fib_100.finite_index_span_condition U (F^[j] R)) :
    (∀ y, E.lie_subspace_compatible U y → ∃ N ≤ F^[j + 1] R, E.subalgebra_compatibility U N) ∧ ∀ V, fib_100.finite_index_span_condition V (F^[j] R) → fib_100.finite_index_span_condition (U ⊓ V) (F^[j + 1] R) ∧ fib_100.finite_index_span_condition (isi_100 E U V) (F^[j + 1] R) := by
  obtain ⟨c, c1, c2⟩ := cont_diff_at_smul_fderiv_apply E R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  have b : ContainsSpecialLinear_1 (F^[j] R) := le_trans s.1 (iterate_le_iterate_of_le_1 g j.zero_le R)
  have e : (F^[j] R + 2) ^ c ≤ F^[j + 1] R := optional_place_transition g s.1 (PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b (PolynomialMethods.NumberFieldPolynomials_5.ad (j := 0) b le_rfl (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)))
    (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (((c1.trans (stage_bound_mono_1 (by decide) R)).trans (iterate_mono_3 g 4 R)).trans (iterate_le_iterate_of_le_1 g l R))))
  obtain ⟨h1, h2⟩ := c2 U _ h
  exact ⟨fun y n => (h1 y n).imp fun _ p => ⟨p.1.trans e, p.2⟩, fun V v => ⟨mono (h2 V v).1 e, first_factor_relation_of_product U V ▸ mono (h2 V v).2 e⟩⟩
variable (x : LieHeightHypotheses)
include x
theorem PeriodUniformization.aeval_preserves_congruence {γ : matrix_transformation_group E.n} (g : γ ∈ E.norm_kronecker_eq_mul 3) {a b} (h : PeriodUniformization U t a b) : PeriodUniformization (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (γ.1 *ᵥ t) (arithmeticAction_1 γ a) (arithmeticAction_1 γ b) :=
  have g := (((x.lv E 3).1 γ).1 g).1
  ⟨(local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action g h.1).1, (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action g h.1).2.1.le ⟨b, h.2.1, rfl⟩, fib_100.InvariantSubmodule.vector_pair_action g h.2.2⟩
theorem small_range_sequence_image {γ : matrix_transformation_group E.n} (g : γ ∈ E.norm_kronecker_eq_mul 3) {a} (h : E.SmallRangeSequence U a) : E.SmallRangeSequence (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ a) :=
  have n := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action (((x.lv E 3).1 γ).1 g).1 (lie_compatible_of_small_range h)).1
  ⟨n.1, n.2.1, local_approximation_bound.mem_residue_set_map h.2.2⟩
theorem dist_le_of_rare_residue_error (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) (g : GradedFractionGenerators F) (h : fib_100.analytic_polynomial_principle e') (q : fib_100.analytic_polynomial_principle e₂) (s : HeightGrowthBounds E R) (u : E.Sub U) (m : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ U) (h1 : fib_100.finite_index_span_condition U (F^[4] R))
    (h2 : ∀ i, |t i| ≤ F^[4] R) : ∃ G, fib_100.finite_index_span_condition G (F^[8] R) ∧ ∀ a c b, E₂.SmallRangeSequence G (bound_succ_of_transfer e₂ a (bound_succ_of_transfer e' c b)) ↔ c ∈ LieDirectSumDecomposition.X ∧ PeriodUniformization U t a b := by
  have exi_122 : ∀ X, fib_100.finite_index_span_condition (⊥ : RootCorootAxioms E.n) X := fun _ => show (⊥ : RootCorootAxioms E.n) ≤ _ from bot_le
  have s1 := ((exists_bounded_lie_data_of_finite_index cont_diff_at_smul_fderiv_apply g s le_rfl (U := Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t}) (Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, t, rfl, h2⟩))).2 _ (exi_122 _)).2
  have s2 := ((exists_bounded_lie_data_of_finite_index cont_diff_at_smul_fderiv_apply g s (j := 5) (by decide) (mono h1 (iterate_le_iterate_of_le_1 g (by decide) R))).2 _ s1).1
  have mul_vec_eq_zero_of_det_ne_zero := ((exists_bounded_lie_data_of_finite_index cont_diff_at_smul_fderiv_apply g s (j := 6) (by decide) s2).2 _ (exi_122 _)).2
  have determinant_product_equations_of_pos := ((exists_bounded_lie_data_of_finite_index cont_diff_at_smul_fderiv_apply g s (j := 7) (by decide) (mono ((exists_bounded_lie_data_of_finite_index cont_diff_at_smul_fderiv_apply g s le_rfl h1).2 _ h1).2 (iterate_le_iterate_of_le_1 g (by decide) R))).2 _ mul_vec_eq_zero_of_det_ne_zero).1
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := hypersurface_bound_of_jacobian h q u (W := _ ⊓ _) (fun a p b r => ⟨subspace_of_adjoint_constraint le_rfl a p.1 b r.1, subspace_of_adjoint_constraint bot_le a p.2 b r.2⟩) inf_le_left
    (le_trans (by decide) (le_trans s.1 (iterate_le_iterate_of_le_1 g (Nat.zero_le 8) R))) (mono h1 (iterate_le_iterate_of_le_1 g (by decide) R)) determinant_product_equations_of_pos
  have hC : ∀ a, a ∈ U ⊓ isi_100 E (Submodule.span ℚ {prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t}) ⊥ ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨G, g2, fun a c b => ?_⟩
  have := lift_compatibility_of_intertwining a c b
  rw [derivation_residue_inf, Submodule.mem_inf, mem_adjoint_constraint_iff, mem_adjoint_constraint_iff, eq_zero_of_mem_bot_residue] at this
  refine ⟨fun ⟨p1, _, p2⟩ => ?_, fun ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ => ⟨(mem_product_domain_iff q _ _).2 ⟨p2.1, (mem_product_domain_iff h _ _).2 ⟨p1, projection_eq_of_bracket_eq_zero.1⟩⟩, g1, this.2
    ⟨⟨((x.polynomial_continuity_2 E U a p2).1 b projection_eq_of_bracket_eq_zero).1.2.2, fun a v => transpose_mul_form_eq_form_mul.2 a ((hC a).1 v).1 ((hC a).1 v).2⟩, by simpa using neg_mem projection_eq_of_bracket_eq_zero.2⟩⟩⟩
  obtain ⟨r1, r2⟩ := (mem_product_domain_iff q _ _).1 p1
  obtain ⟨r2, add_le_mul_add_div⟩ := (mem_product_domain_iff h _ _).1 r2
  obtain ⟨⟨mul_pow_add_sq_le, polynomial_comparison⟩, diff_integral_of_matrix_bounds⟩ := this.1 p2
  exact ⟨r2, ((x.polynomial_continuity_2 E U b ⟨add_le_mul_add_div, u, mul_pow_add_sq_le⟩).1 a ⟨r1, diff_integral_of_matrix_bounds⟩).1, ⟨add_le_mul_add_div, by simpa using neg_mem diff_integral_of_matrix_bounds⟩, m, fun a v w => polynomial_comparison a ((hC a).2 ⟨v, w⟩)⟩
theorem integral_factor_of_commuting_transform (t1 : fib_100.adjoint_mem_and_neg_eigenvalue) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) (g : GradedFractionGenerators F) (re : PolynomialMethods.valuation_reduction_principle F) (pt : PolynomialMethods.ArithmeticLinearRelations.prime_matrix_data F) (h : fib_100.analytic_polynomial_principle e') (q : fib_100.analytic_polynomial_principle e₂) (s : HeightGrowthBounds E R)
    (s₂ : HeightGrowthBounds E₂ R) {y c₀} (n : E.lie_subspace_compatible U y) (c0 : c₀ ∈ LieDirectSumDecomposition.X) {N : ℕ} (l : N ≤ R) (d : E.subalgebra_compatibility U N) : ∃ t G, (∀ y, E.lie_subspace_compatible U y → ∃ y', PeriodUniformization U t y y') ∧
      (∃ n ≤ F^[9] R, E₂.subalgebra_compatibility G n) ∧ ∀ a c b, E₂.SmallRangeSequence G (bound_succ_of_transfer e₂ a (bound_succ_of_transfer e' c b)) ↔ c ∈ LieDirectSumDecomposition.X ∧ PeriodUniformization U t a b := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have weighted_projectors_mul_inverse := (((x.lv E 3).1 γ).1 hγ).1
  have n' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action weighted_projectors_mul_inverse n).1
  obtain ⟨v, wed_100⟩ := ((x.count_le_succ_height_mul_pi E _ _ n').2.1 N).1 (local_approximation_bound.matrix_condition_map weighted_projectors_mul_inverse d)
  obtain ⟨t₀, t2, matrix_submodule_bound_combined⟩ := pt E R _ s le_rfl
  have b : ∀ j, ContainsSpecialLinear_1 (F^[j] R) := fun j => le_trans s.1 (iterate_le_iterate_of_le_1 g j.zero_le R)
  have v0 : F (F R) * N ^ 2 ≤ F^[3] R := optional_place_transition g s.1 (j := 2) (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (b 2) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl) (PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) (b 2)
    (l.trans (iterate_le_iterate_of_le_1 g (Nat.zero_le 2) R)) (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations (b 2) (by decide))))
  have v1 : ∀ i j, |v i j| ≤ F^[3] R := fun i j => ((re E _ (height_growth_bounds_mono_1 s (lt_growth_function g R).le)).2.1 _ _ N v r n' wed_100 i j).trans (by exact_mod_cast v0)
  have v2 : E.n * (F^[3] R * F R) ≤ F^[4] R := optional_place_transition g s.1 (j := 3) (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (b 3) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound (s.2.1.1.trans (iterate_le_iterate_of_le_1 g (Nat.zero_le 3) R)))
    (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) (b 3) le_rfl (iterate_le_iterate_of_le_1 g (m := 1) (by decide) R)))
  obtain ⟨G, g1, g2⟩ := dist_le_of_rare_residue_error x cont_diff_at_smul_fderiv_apply g h q s n'.2.1 (wed_100.2 t₀).1 (fib_100.InvariantSubmodule.pow_le_restrict_scalars wed_100 n' fun i => Submodule.subset_span ⟨(wed_100.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact (v1 j i).trans (Int.ofNat_le.2 (iterate_le_iterate_of_le_1 g (by decide) R))⟩) fun i => (fib_100.bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (v1 i) t2).trans (Int.ofNat_le.2 v2)
  have p := (mem_block_group_iff q x.lv dvd_rfl _).2 ⟨_, hγ, _, (mem_block_group_iff h x.lv dvd_rfl _).2 ⟨_, one_mem _, _, hγ, rfl⟩, rfl⟩
  have e1 : ∀ a c b, arithmeticAction_1 (exi_114 e₂ γ (exi_114 e' 1 γ)) (bound_succ_of_transfer e₂ a (bound_succ_of_transfer e' c b)) = bound_succ_of_transfer e₂ (arithmeticAction_1 γ a) (bound_succ_of_transfer e' c (arithmeticAction_1 γ b)) := fun a c b => by
    rw [arithmetic_action_block_sum, arithmetic_action_block_sum, local_approximation_bound.one_matrix_action]
  have bilinear_operation_bound : ∀ a b, PeriodUniformization _ (v *ᵥ t₀) (arithmeticAction_1 γ a) b → PeriodUniformization U (γ⁻¹.1 *ᵥ v *ᵥ t₀) a (arithmeticAction_1 γ⁻¹ b) := fun a b w => by
    have := PeriodUniformization.aeval_preserves_congruence x (U := U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (inv_mem hγ) w
    rwa [ultrafilter_map_inv, definable_formula_forall_of_reindex] at this
  have ex : ∀ y, E.lie_subspace_compatible U y → ∃ y', PeriodUniformization _ (v *ᵥ t₀) (arithmeticAction_1 γ y) y' := fun y n =>
    have n' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action weighted_projectors_mul_inverse n).1
    (t1 E t₀ _ _ N v matrix_submodule_bound_combined n' wed_100).imp fun _ w => ⟨n', w⟩
  obtain ⟨y', w⟩ := ex y n
  obtain ⟨N', d1, d2⟩ := (exists_bounded_lie_data_of_finite_index cont_diff_at_smul_fderiv_apply g s₂ (by decide) g1).1 _ (lie_compatible_of_small_range ((g2 _ _ _).2 ⟨c0, w⟩))
  refine ⟨_, _, fun y n => (ex y n).elim fun y' w => ⟨_, bilinear_operation_bound y y' w⟩, ⟨N', d1, local_approximation_bound.matrix_condition_map (((x.lv E₂ 3).1 _).1 (inv_mem p)).1 d2⟩,
    fun a c b => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have := small_range_sequence_image x (inv_mem (inv_mem p)) w
    rw [ultrafilter_map_inv, inv_inv, e1, g2] at this
    exact ⟨this.1, definable_formula_forall_of_reindex γ b ▸ bilinear_operation_bound a _ this.2⟩
  · have := PeriodUniformization.aeval_preserves_congruence x hγ w.2
    rw [mulVec_mulVec, γ.mul_inv, one_mulVec] at this
    have := small_range_sequence_image x (inv_mem p) ((g2 _ _ _).2 ⟨w.1, this⟩)
    rwa [← e1, definable_formula_forall_of_reindex] at this

theorem matrix_property_of_prime_relations (a : EmbeddingWeightHypotheses) (t1 : fib_100.adjoint_mem_and_neg_eigenvalue) (sl : differentiable_function_integral_estimate.rational_local_matrix_span_bound) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2) (S : DerivationEmbeddingInvariance) (g : GradedFractionGenerators F) (re : PolynomialMethods.valuation_reduction_principle F) (pt : PolynomialMethods.ArithmeticLinearRelations.prime_matrix_data F) :
    matrix_ring_closure_condition (mem_succ_of_bounded_iteration F) S := by
  intro g₀ M lv b _ R exists_common_period_mod_ideal E' E₂ e' h e₂ q _ s₂ l z n u ⟨map_zeta_ratio_inv_action, N, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩
  obtain ⟨𝔮, 𝔟, h_arg_4013, admissible_subobject, 𝒟, γ, a1, a2, a3, s, group_action_of_lie_data, hγ, hs⟩ := sl g₀ M lv b.r R exists_common_period_mod_ideal.1.1 b.𝔲 l.1 z.1 n.1 u map_zeta_ratio_inv_action
  obtain ⟨t, G, p1, ⟨N', p2, projection_eq_of_bracket_eq_zero⟩, transpose_mul_form_eq_form_mul⟩ := integral_factor_of_commuting_transform x t1 cont_diff_at_smul_fderiv_apply g re pt h q exists_common_period_mod_ideal.2.2.2.1 s₂ n.2 ((b.B.prod_map_permuted_ratio.2.1 _ _).1 n.2.1).1 determinant_product_equations_of_fintype unit_equation_ratio_height_le
  obtain ⟨𝔥, h_arg_11129, h_mem_1809⟩ := is_admissible_matrix.small_range_lie_subspace_laws.exists_block_lie_description a.l.analytic_matrix_condition_20 𝔮 𝔟 h_arg_4013 a1.2.1 s.le.2.1 s.le.2.2.1
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs h_arg_4013 (.inr (.inr rfl))
  have e1 : PolynomialMatrix_4.E 20 R ≤ F^[1] R := special_linear_of_iterate g (m := 0) s₂.1 le_rfl
  have evr_100 : ContainsSpecialLinear_1 (F^[1] R) := le_trans s₂.1 (lt_growth_function g R).le
  have e2 := PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) evr_100 e1 e1
  have spe_100 := (optional_place_transition g s₂.1 (PolynomialMethods.NumberFieldPolynomials_5.ad evr_100 e2 e2)).trans (iterate_le_iterate_of_le_1 g (n := 99) (by decide) R)
  replace e1 := e1.trans (iterate_le_iterate_of_le_1 g (n := 99) (by decide) R)
  have nb : ∀ T, is_admissible_matrix.SmallRangeSequence 𝔮 T → is_admissible_matrix.lie_subspace_compatible 𝔟 T := fun T k =>
    (((a.l.module_condition_1 g₀ b.r).2.2 T k.1).2.2.2.1 𝔟 fun A m => k.2.1 A (s.le.1 m)).2 ((k.transform_subobject_le_lie a.l).trans s.le.2.1)
  refine ⟨𝔟, 𝔮, h_arg_4013, admissible_subobject, 𝒟, t, a1, a2, a3, ⟨⟨group_action_of_lie_data.1.1.trans e1, group_action_of_lie_data.1.2.trans e1⟩, group_action_of_lie_data.2.1.trans e1, fun i => (group_action_of_lie_data.2.2.1 i).trans e1,
    le_trans group_action_of_lie_data.2.2.2 (Submodule.span_mono fun _ ⟨m, B, c, d⟩ => ⟨m, B, fun i j => (c i j).trans (Int.ofNat_le.2 e1), d⟩)⟩, s, fun y k => (p1 y k).imp fun _ w => w.2,
    ⟨is_admissible_matrix.homogeneous_bound_prod_pow ⟨γ, hγ, is_admissible_matrix.small_range_lie_subspace_laws.differential_system_matrix_bound c1 s1⟩ e1, N, determinant_product_equations_of_fintype.trans (iterate_le_iterate_of_le_1 g (Nat.zero_le 99) R), unit_equation_ratio_height_le⟩, 𝔥, G,
    is_admissible_matrix.small_range_lie_subspace_laws.block_lie_subspace_of_description a.l hγ a1.2.1 s.le.1 s.le.2.2.1 h_arg_11129 e1 spe_100 (is_admissible_matrix.small_range_lie_subspace_laws.differential_system_matrix_bound c1 s1) (is_admissible_matrix.small_range_lie_subspace_laws.differential_system_matrix_bound c2 s2),
    ⟨N', p2.trans (iterate_le_iterate_of_le_1 g (by decide) R), projection_eq_of_bracket_eq_zero⟩, h_mem_1809, fun w w' => ⟨fun ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ => ?_, fun ⟨k, r⟩ => ⟨(h_mem_1809 _).2 ⟨_, _, rfl, k, r.2.2.1, r.2.1⟩,
      (transpose_mul_form_eq_form_mul _ _ _).2 ⟨((h.2.1 _ _).1 (image_mem_iff_of_transform (B := b.B.up h) ⟨r.2.1.1, r.2.2.2.1.1⟩)).1, r.1.2, r.2.2.2⟩⟩⟩⟩
  obtain ⟨T, T', e, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := (h_mem_1809 _).1 shifted_commutator_sandwich_eq_zero
  obtain ⟨rfl, rfl⟩ := polynomial_sum_injective e
  obtain ⟨-, card_orthogonal_set_le, differential_generating_system_seven⟩ := (transpose_mul_form_eq_form_mul _ _ _).1 mul_106
  exact ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ⟨nb _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection, card_orthogonal_set_le⟩, connected_invariant_open_comparison, scaled_product_le_scaled_sq, differential_generating_system_seven⟩
end ArithmeticAlgebra.AnalyticFamily
