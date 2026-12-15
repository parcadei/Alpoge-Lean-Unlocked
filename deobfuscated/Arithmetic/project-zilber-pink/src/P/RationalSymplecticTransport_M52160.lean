import P.PolynomialEliminationCondition_M33731
import P.ExistsFiniteFiberOffExceptionalSet_M59628
import P.LevelLeOfParameterSubset_M04030
import P.MatrixReductionOfHeightBounds_M90645
import P.ExistsPolynomialRelationOfFinrankLt_M75036
import P.PadicComplexValuation_M67588
import P.CoordinateEqZeroOfSingleMemSpan_M10160
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.J
section
open finite_scale_index finite_scale_index.L ArithmeticMatrix.L PeriodDomainRepresentation Matrix Polynomial
open finite_scale_index.fib_100.BoundedMatrixComparison (bound_succ_of_transfer append_linear_map exi_114 arithmetic_action_block_sum mem_block_group_iff exists_split_fin_vector pair_eq_pair_iff_1 paired_vector_add transfer_product_coordinates mem_product_domain_iff)
open finite_scale_index.fib_100.bounded_integral_flat_relation (mono algebraic_independent_of_adjoin_eq_top)
open is_admissible_matrix (polynomial_sum_bound bounded_doubled_coordinates laurent_series_compatible)
open PolynomialMethods.K (Sc o097893)
open PolynomialMethods.NumberFieldPolynomials_5 (finite_family_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def RationalSymplecticTransport (D : IsHypersurfacePresentation) (C : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ U N, D.lie_subspace_compatible U (arithmeticAction_1 γ y) → D.subalgebra_compatibility U N → fib_100.finite_index_span_condition U (C * N ^ 2)
theorem uniform_points_of_chart_data {D : IsHypersurfacePresentation} {b c : ℕ} (h : PolynomialMethods.finite_transformation_bound D b) (k : PolynomialMethods.matrix_transform_bounds D b c) : RationalSymplecticTransport D c := fun y m => (h y m).imp fun _ u =>
  ⟨u.1, fun U N o d => by
    obtain ⟨v, p⟩ := fib_100.exists_homogeneous_metric_data_1 d
    refine fib_100.InvariantSubmodule.pow_le_restrict_scalars p o fun i => Submodule.subset_span ⟨(p.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast k U _ N v u.2 o p j i⟩
def is_double_indexing {E E₂ : IsHypersurfacePresentation} (e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ (N : ℕ) y y', ScaleDominates E N y y' → ∃ G, E₂.SmallRangeSequence G (bound_succ_of_transfer e y' y) ∧
  (∃ N' ≤ (N + 2) ^ c, E₂.subalgebra_compatibility G N') ∧ ∀ w, E₂.SmallRangeSequence G (bound_succ_of_transfer e y' w) → w ∈ E.analytic_sequence_of_auxiliary_hypotheses (E.subobject_of_weighted_submodule y) y
theorem product_chart_scale_estimate (𝔰 : Sc) {E E₂ : IsHypersurfacePresentation} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : fib_100.analytic_polynomial_principle e) (x : LieHeightHypotheses) {c a b : ℕ} (R : RationalSymplecticTransport E c) (ha : finite_family_2 E a)
    (hb : finite_family_2 E₂ b) (ist_101 : PolynomialMethods.K.ScaleDominates 𝔰 c 5) (ite_101 : PolynomialMethods.K.ScaleDominates 𝔰 a 5) (ite_102 : PolynomialMethods.K.ScaleDominates 𝔰 b 5) : ∃ k, PolynomialMethods.K.ScaleDominates 𝔰 k 12 ∧ is_double_indexing e k := by
  obtain ⟨k, fou_104, hk⟩ : ∃ k, PolynomialMethods.K.ScaleDominates 𝔰 k 12 ∧ ∀ N : ℕ, ((c * N ^ 2 + 2) ^ a + c * N ^ 2 + 2) ^ b ≤ (N + 2) ^ k :=
    ⟨((c * 2 ^ 2 + 2) ^ a + c * 2 ^ 2 + 2) ^ b, ⟨o097893 𝔰 _ _⟩, fun N => by
      have := (PolynomialMethods.prime_measure_bound_condition_1.nat_abs_eval_le_1 (((C c * .X ^ 2 + 2) ^ a + C c * .X ^ 2 + 2) ^ b) N).le
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at this
      exact this⟩
  refine ⟨k, fou_104, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := local_approximation_bound.trdeg_of_independent_coordinate_polynomials x.lv x.lie_compatible_arithmetic_action g o
  have s1 := mono (Y := c * N ^ 2) (r _ n o' (local_approximation_bound.matrix_condition_map g d)) (by gcongr; exact_mod_cast nN)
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
variable {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}
theorem hypersurface_substitution_comparison (𝔰 : Sc) (a : EmbeddingWeightHypotheses) (l1 : analytic_regularity_hypothesis_3) (auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) (x : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) {B₂ : PeriodDomainRepresentation (g + g)}
    {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : fib_100.analytic_polynomial_principle e) {E₂ : IsHypersurfacePresentation} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n} {c c' N₀ : ℕ} (hc : is_double_indexing e₂ c)
    (exists_ring_maps_with_nilpotent_images : ArithmeticAlgebra.period_direct_sum_compatibility r B B B₂ e e₂ c') (exists_unit_intertwiner_2 : is_admissible_matrix.finite_index_span_condition 𝔲 N₀) (ist_101 : PolynomialMethods.K.ScaleDominates 𝔰 c 12) (ite_101 : PolynomialMethods.K.ScaleDominates 𝔰 c' 3) (ite_102 : PolynomialMethods.K.ScaleDominates 𝔰 N₀ 0) :
    ∃ k : ℕ, PolynomialMethods.K.ScaleDominates 𝔰 k 17 ∧ ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, is_admissible_matrix.galois_equivariant_correspondence_growth.bounded_lift_relation 𝔲 N s.1 p.1 → ScaleDominates B.E N (B.image_kernel_factorizations p) (B.image_kernel_factorizations s) →
      ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲, ⊥) p, ∀ γ₁ γ, laurent_series_compatible γ₁ → laurent_series_compatible γ → ∀ δ₁ ∈ B.D.norm_kronecker_eq_mul 3, ∀ δ ∈ B.D.norm_kronecker_eq_mul 3,
        period_block_condition e 𝔲 (aeval_preserves_congruence γ₁ δ₁ s) ((N + 2) ^ k) (aeval_preserves_congruence γ δ z) := by
  have weighted_projectors_mul_inverse := is_admissible_matrix.MultivariatePolynomialRelations.exists_bounded_polynomial_translate (g := g) a.G a.l auxiliary_polynomial_substitution_1 exists_unit_intertwiner_2 g r
  obtain ⟨k, fou_104, hk⟩ : ∃ k, PolynomialMethods.K.ScaleDominates 𝔰 k 17 ∧ ∀ N : ℕ, ((N + 2) ^ c + 2) ^ c' + (N + N₀) ≤ (N + 2) ^ k :=
    ⟨((2 + 2) ^ c + 2) ^ c' + (2 + N₀), ⟨o097893 𝔰 _ _⟩, fun N => by
      simpa only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] using (PolynomialMethods.prime_measure_bound_condition_1.nat_abs_eval_le_1 (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀)) N).le⟩
  refine ⟨k, fou_104, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ h_ne_zero_16 z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, lift_compatibility_of_intertwining⟩, level_subgroup_of_matrix_and_polynomial⟩ := hc N _ _ h_ne_zero_16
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
end

open finite_scale_index ArithmeticMatrix.L PeriodDomainRepresentation MvPolynomial
open SiegelGeometry (HomogeneousEliminationData)
open is_admissible_matrix (laurent_series_compatible homogeneous_ideal_vanishes_smul)
open is_admissible_matrix.N (monomial_formula_reindex)
open PolynomialMatrix_4 (CommonFormallyEtaleHypersurfaceChart is_relative_polynomial_zero_locus)
theorem exists_reindexing_of_homogeneous {α κ α' κ' : Type} {u : α' → MvPolynomial α ℂ} {w : κ' → MvPolynomial κ ℂ} {n k : ℕ} (hu : ∀ i, (u i).IsHomogeneous n)
    (hw : ∀ j, (w j).IsHomogeneous 1) {P : MvPolynomial (α' × κ') ℂ} (hP : P.IsHomogeneous k) : ∃ f : α × κ → MvPolynomial (α × κ) ℂ,
      (∀ c, (f c).IsHomogeneous ((n + 1) * k)) ∧ ∀ x y x' y', x ≠ 0 → y ≠ 0 → HomogeneousEliminationData (fun i => eval x (u i)) x' → HomogeneousEliminationData (fun j => eval y (w j)) y' →
        ((∀ c, eval (fun i => x i.1 * y i.2) (f c) = 0) ↔ eval (fun i => x' i.1 * y' i.2) P = 0) := by
  refine ⟨fun c => aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P,
    fun c => hP.aeval _ fun i => (hu _).rename_isHomogeneous.mul (hw _).rename_isHomogeneous, ?_⟩
  rintro x y _ _ x0 frame_residual ⟨s, s0, rfl⟩ ⟨t, t0, rfl⟩
  have e1 : ∀ c : α × κ, eval (fun i : α × κ => x i.1 * y i.2) (aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P) =
      (y c.2 ^ n * x c.1) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := fun c => by
    rw [← homogeneous_ideal_vanishes_smul hP]
    refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun i => ?_))
    change eval (fun i : α × κ => x i.1 * y i.2) _ = _
    rw [map_mul, eval_rename, eval_rename, show (fun i : α × κ => x i.1 * y i.2) ∘ (·, c.2) = y c.2 • x from funext fun _ => mul_comm _ _,
      show (fun i : α × κ => x i.1 * y i.2) ∘ Prod.mk c.1 = x c.1 • y from rfl, homogeneous_ideal_vanishes_smul (hu _), homogeneous_ideal_vanishes_smul (hw _), Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : eval (fun i : α' × κ' => (s • fun i => eval x (u i)) i.1 * (t • fun j => eval y (w j)) i.2) P =
      (s * t) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := by
    rw [← homogeneous_ideal_vanishes_smul hP]
    exact congrArg (eval · P) (funext fun i => mul_mul_mul_comm s (eval x (u i.1)) t (eval y (w i.2)))
  obtain ⟨⟨i, hermitian_pairing_eq_twice_norm_sq⟩, j, yj⟩ := And.intro (Function.ne_iff.1 x0) (Function.ne_iff.1 frame_residual)
  rw [e2]
  simp only [e1]
  exact ⟨fun h => by rw [(mul_eq_zero.1 (h (i, j))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ yj) hermitian_pairing_eq_twice_norm_sq)), mul_zero],
    fun h c => by rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (mul_ne_zero s0 t0)), mul_zero]⟩
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}
theorem exists_polynomial_coordinate_family (Y : is_admissible_matrix.B.BlockMatrixModel) (hM : 0 < M) (h2 : 2 ∣ M) (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) {n : ℕ} (d : ∀ i, (D.α i).degree = n) {γ : SiegelGeometry.GermExpressionBound (g + r)}
    (h : laurent_series_compatible γ) : ∃ u : Fin D.n → MvPolynomial (is_admissible_matrix.is_admissible_complex_matrix g r M) ℂ, (∀ i, (u i).IsHomogeneous n) ∧
      ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (fun i => eval (is_admissible_matrix.co M T) (u i)) (D.θ (SiegelGeometry.arithmeticAction_1 γ.1 T)) := by
  obtain ⟨π, m, H⟩ := Y.exists_scalar_theta_transform hM h2 h
  refine ⟨fun i => aeval (fun k => C (SiegelGeometry.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) (monomial (D.α i) (1 : ℂ)),
    fun i => by simpa only [one_mul] using (isHomogeneous_monomial (1 : ℂ) (d i)).aeval _ fun k => isHomogeneous_C_mul_X _ _, fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  refine ⟨s ^ n, pow_ne_zero _ s0, funext fun i => ?_⟩
  have e' : is_admissible_matrix.co M (SiegelGeometry.arithmeticAction_1 γ.1 T) = s • fun k => eval (is_admissible_matrix.co M T) (C (SiegelGeometry.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) :=
    funext fun k => by
      have := e (k.1, π.symm k.2)
      simp only [Equiv.apply_symm_apply] at this
      refine this.trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
  rw [← is_admissible_matrix.MultivariatePolynomialRelations.theta_translate_eq_exp_mul, e']
  exact (homogeneous_ideal_vanishes_smul (isHomogeneous_monomial (1 : ℂ) (d i)) _ _).trans (congrArg (s ^ n * ·) (eval₂Hom_bind₁ _ _ _ _).symm)
theorem exists_polynomial_family_of_real_matrix (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) {D : IsHypersurfacePresentation} {k m : ℕ} {θ : complex_coordinate_condition D.n ℝ → Fin m → ℂ} (bs : analytic_matrix_data.AnalyticParametrization M k θ) {δ : matrix_transformation_group D.n}
    (h : finite_scale_index.real_matrix_condition D.L D.y₀ δ) : ∃ w : Fin m → MvPolynomial (Fin m) ℂ, (∀ j, (w j).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, HomogeneousEliminationData (fun j => eval (θ y) (w j)) (θ (arithmeticAction_1 δ y)) := by
  choose w tez_100 twm_100 using fun j => bs.2.2.2.2 1 (analytic_on_complex_ball.height_estimate_of_quartic_duplication D δ k (θ · j)) (by rw [mul_one]; exact ((h_loc_2298 D).2.2 δ k _ h).2.1 M (bs.2.2.1 j))
  refine ⟨w, tez_100, fun y m => ⟨_, pow_ne_zero k (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn h m).1, funext fun j => ?_⟩⟩
  rw [Pi.smul_apply, smul_eq_mul, ← twm_100 j y m, analytic_on_complex_ball.height_estimate_of_quartic_duplication, mul_div_cancel₀ _ (pow_ne_zero k (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn h m).1)]
theorem valuation_growth_matrix_bound (a : EmbeddingWeightHypotheses) (x₀ : LieHeightHypotheses) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (h_loc_2298 : analytic_on_complex_ball.analytic_matrix_hypothesis) (hM : 0 < M) (h2 : 2 ∣ M) {𝒯} (combine_algebra_blocks : is_admissible_matrix.ThetaMonodromyCriterion g r M 𝒯)
    (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) {k₀ m R d : ℕ} {θ : complex_coordinate_condition B.D.n ℝ → Fin m → ℂ} (bs : analytic_matrix_data.AnalyticParametrization M k₀ θ) (d1 : ∀ i, (D.α i).degree ≤ R) {V}
    (hV : is_relative_polynomial_zero_locus (B.X r) (exists_generators_with_coordinate_ratios D.θ θ) Set.univ R V) (d2 : 4 * M ≤ d) (d3 : (R + 1) * R ≤ d) (γ) (i : laurent_series_compatible γ) (δ) (j : δ ∈ B.D.norm_kronecker_eq_mul 3)
    (Z : is_admissible_matrix.FilteredRationalSection g r M 𝔲) (analytic_complexity_bound : ∀ i, (Z.β' i).degree = 4 * M) : ∃ (β : Type) (f : β → MvPolynomial (is_admissible_matrix.is_admissible_complex_matrix g r M × Fin m) ℂ),
      (∀ k, CommonFormallyEtaleHypersurfaceChart Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z) (f k) = 0) ↔ z ∈ aeval_preserves_congruence γ δ '' V ∧ z.1 ∈ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, power_growth_estimate_of_le_pow⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k shifted_commutator_sandwich_eq_zero mul_106 using fun P : 𝒢 => (h1 P.1 P.2).1
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_polynomial_coordinate_family (is_admissible_matrix.MultivariatePolynomialRelations.exists_block_matrix_of_scale_conditions a.G a.l a.b) hM h2 D power_growth_estimate_of_le_pow (is_admissible_matrix.admissible_inv a.l i)
  obtain ⟨w, tez_100, twm_100⟩ := exists_polynomial_family_of_real_matrix x₀.cone h_loc_2298 bs (((x₀.lv B.D 3).1 _).1 (inv_mem j)).1
  choose f f1 f2 using fun P : 𝒢 => exists_reindexing_of_homogeneous u1 tez_100 (mul_106 P)
  have distinguished_value_2 := fun n => (isHomogeneous_monomial (1 : ℂ) (Z.deg n)).sub (isHomogeneous_monomial 1 rfl)
  refine ⟨_, Sum.elim (fun c : 𝒢 × _ => f c.1 c.2) fun c : _ × Fin m => rename (·, c.2) (monomial (Z.β c.1) 1 - monomial (Z.β' c.1) 1),
    ?_, fun z h => ?_⟩
  · rintro (c | c)
    exacts [⟨⟨_, (Nat.mul_le_mul (Nat.succ_le_succ n1) (shifted_commutator_sandwich_eq_zero c.1)).trans d3, f1 _ _⟩, fun _ => trivial⟩,
      ⟨⟨_, (analytic_complexity_bound c.1).trans_le d2, (distinguished_value_2 c.1).rename_isHomogeneous⟩, fun _ => trivial⟩]
  obtain ⟨h_arg_14064, hb, -⟩ := bs.1
  have e := exists_monomial_phase_transform a (is_admissible_matrix.admissible_inv a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at e
  have map_ring_bifiltration_exp_mul_exp : ∀ P, (∀ c, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z) (f P c) = 0) ↔ eval (exists_generators_with_coordinate_ratios D.θ θ (aeval_preserves_congruence γ⁻¹ δ⁻¹ z)) P.1 = 0 := fun P => f2 P _ _ _ _
    (let ⟨_, v⟩ := (combine_algebra_blocks.off _ h.1).2 none; Function.ne_iff.2 ⟨_, v⟩) (hb.model.ne _ h.2) (mem_subfield_of_algebraic_sequence _ h.1) (twm_100 _ h.2)
  have h_loc_9460 : ∀ j, exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z ∘ (·, j) = θ z.2 j • is_admissible_matrix.co M z.1 := fun j => funext fun _ => mul_comm _ _
  obtain ⟨j₀, h_le_4472⟩ := Function.ne_iff.1 (hb.model.ne _ h.2)
  refine Sum.forall.trans (and_congr (Prod.forall.trans ((forall_congr' map_ring_bifiltration_exp_mul_exp).trans ⟨fun v => ⟨_, ⟨(congruence_preserves_membership height_bound_of_valuation_bounds l1 D.symm (is_admissible_matrix.admissible_inv a.l i)
    (inv_mem j) h).1, fun P c => v ⟨P, c⟩⟩, e⟩, ?_⟩)) ⟨fun v => ⟨h.1, funext fun n => ?_⟩, fun v c => ?_⟩)
  · rintro ⟨z', v, rfl⟩ P
    rw [exists_monomial_phase_transform a i δ v.1]
    exact v.2 P.1 P.2
  · have := v (n, j₀)
    rw [Sum.elim_inr, eval_rename, h_loc_9460, homogeneous_ideal_vanishes_smul (distinguished_value_2 _), map_sub, ← monomial_formula_reindex, ← monomial_formula_reindex] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h_le_4472))
  · rw [Sum.elim_inr, eval_rename, h_loc_9460, homogeneous_ideal_vanishes_smul (distinguished_value_2 _), map_sub, ← monomial_formula_reindex, ← monomial_formula_reindex, v.2, sub_self, mul_zero]
end ArithmeticMatrix.J
