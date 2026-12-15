import P.FilteredRationalSection_M42829
import P.StageBoundMono_M44305
import P.EmbeddingWeightHypotheses_M35156
import P.ExistsGeometricBoundOfGenerators_M57893
import P.FiniteOfSeparatingValuations_M72322
import P.NormKroneckerEqMul_M18682
import P.ExistsNearbyValueWithBoundedFinset_M50068
import P.NormTorusMapApply_M99163

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition.AnalyticContinuity_8
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial Filter Topology Set is_admissible_matrix.subfield_descent
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform is_admissible_complex_matrix)
open PolynomialMatrix_4 (CommonFormallyEtaleHypersurfaceChart E is_relative_polynomial_zero_locus Le)
open PolynomialMethods.B (EquivariantFiltrationFamily)
open differentiable_function_integral_estimate.A (transfer_of_algebraic_independent_images)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A A' κ κ' : Type} [Fintype κ] [Fintype κ'] {Y S W : Set A} {W' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {δ ω k : ℕ}
  (L : (κ → ℂ) →ₗ[ℂ] (κ' → ℂ))
omit [Fintype κ'] in
theorem pull {P : MvPolynomial κ' ℂ} (h : CommonFormallyEtaleHypersurfaceChart univ δ P) : ∃ P', CommonFormallyEtaleHypersurfaceChart univ δ P' ∧ ∀ x, eval x P' = eval (L x) P := by
  classical
  obtain ⟨⟨k, a, b⟩, -⟩ := h
  refine ⟨eval₂Hom C (fun i => ∑ j, C (L (Pi.single j 1) i) * X j) P, ⟨⟨k, a, one_mul k ▸ b.eval₂ _ _ (isHomogeneous_C κ) fun _ =>
    .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, fun x => RingHom.congr_fun (f := (eval x).comp _)
      (ringHom_ext (fun _ => by simp) fun i => ?_) P⟩
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [mul_comm]
omit [Fintype κ] in
theorem normalized_lie_matrix_bound (s : W ⊆ Y) (h : ∀ p ∈ Y, p ∉ W → ∃ P, CommonFormallyEtaleHypersurfaceChart univ δ P ∧ eval (θ p) P ≠ 0 ∧ ∀ q ∈ W, eval (θ q) P = 0) : is_relative_polynomial_zero_locus Y θ univ δ W :=
  ⟨{P | CommonFormallyEtaleHypersurfaceChart univ δ P ∧ ∀ q ∈ W, eval (θ q) P = 0}, fun _ => And.left, Subset.antisymm (fun p m => ⟨s m, fun _ u => u.2 p m⟩)
    fun p m => by_contra fun n => let ⟨P, a, b, c⟩ := h p m.1 n; b (m.2 P ⟨a, c⟩)⟩
theorem dependent_pair_germ_bound {P : MvPolynomial κ ℂ} (h : CommonFormallyEtaleHypersurfaceChart univ δ P) {x y} (p : HomogeneousEliminationData x y) : eval y P = 0 ↔ eval x P = 0 :=
  let ⟨⟨k, _, a⟩, b⟩ := h; vanishes_iff_of_homogeneous_elimination (θ := id) (f := fun x => eval x P) ⟨k, P, a, b, rfl⟩ p
theorem restriction_of_analytic_family {𝒯} (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (local_congruence_of_intertwining : SiegelGeometry.F.ProjectiveImageCriterion Y θ 𝒯) (hS : SiegelGeometry.F.matrix_domain_condition Y (exists_valuation_comparison_family θ) S) (hω : Fintype.card κ + 2 ≤ ω)
    (hd : differentiable_function_integral_estimate.theta_family_bound θ (SiegelGeometry.F.dim Y (exists_valuation_comparison_family θ) S) ω S) (l : W ⊆ S) (on : ∀ p ∈ S, ∃ z ∈ W, HomogeneousEliminationData (θ z) (θ p)) :
    EquivariantFiltrationFamily W θ ((ω ^ transfer_of_algebraic_independent_images (Fintype.card κ) + 1) ^ transfer_of_algebraic_independent_images (Fintype.card κ)) := fun U F P hF hP => by
  have sY := combine_coordinate_families hS.1
  have n0 := (fx.symplectic_shift _ _ _ (fx.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1).1
  have cl : ∀ Z, SiegelGeometry.F.Closed_1 S (exists_valuation_comparison_family θ) Z ↔ SiegelGeometry.F.Closed_1 Y (exists_valuation_comparison_family θ) Z ∧ Z ⊆ S := fun Z => ⟨fun h => ⟨closed_of_separating_functions ((combine_coordinate_families h).trans sY) fun p m n =>
    (em (p ∈ S)).elim (fun s => exists_vanishing_ne_zero h s n) fun s => (exists_vanishing_ne_zero hS.1 m s).imp fun _ z => ⟨z.1, fun q u => z.2.1 q (combine_coordinate_families h u), z.2.2⟩,
      combine_coordinate_families h⟩, fun h => closed_of_separating_functions h.2 fun p m n => exists_vanishing_ne_zero h.1 (sY m) n⟩
  have sum_mul_map_sub_sum : ∀ Z ⊆ S, SiegelGeometry.F.matrix_domain_condition S (exists_valuation_comparison_family θ) Z ↔ SiegelGeometry.F.matrix_domain_condition Y (exists_valuation_comparison_family θ) Z := fun Z s => ⟨fun h => ⟨((cl Z).1 h.1).1, h.2.1,
    fun A B a b u => (h.2.2 (A ∩ S) (B ∩ S) ((cl _).2 ⟨n0 _ _ a hS.1, inter_subset_right⟩) ((cl _).2 ⟨n0 _ _ b hS.1, inter_subset_right⟩)
      fun p m => (u m).imp (⟨·, s m⟩) (⟨·, s m⟩)).imp (·.trans inter_subset_left) (·.trans inter_subset_left)⟩,
    fun h => ⟨(cl Z).2 ⟨h.1, s⟩, h.2.1, fun A B a b => h.2.2 A B ((cl A).1 a).1 ((cl B).1 b).1⟩⟩
  have power_series_ideal_1 : SiegelGeometry.F.ProjectiveImageCriterion S θ 𝒯 := ⟨fun p m => local_congruence_of_intertwining.ne p (sY m), fun p m => local_congruence_of_intertwining.exists_bounded_eliminant_of_invariant_family p (sY m), fun x x0 c h => by
    obtain ⟨p, m, q⟩ := local_congruence_of_intertwining.image x x0 c fun k P a b => h k P a fun τ t => b τ (sY t)
    refine ⟨p, by_contra fun n => ?_, q⟩
    obtain ⟨_, ⟨k, P, a, e, rfl⟩, b, d⟩ := exists_vanishing_ne_zero hS.1 m n
    exact d ((dependent_pair_germ_bound ⟨⟨k, le_rfl, a⟩, e⟩ q).1 (h k P a b))⟩
  rw [← show SiegelGeometry.F.dim S (exists_valuation_comparison_family θ) S = SiegelGeometry.F.dim Y (exists_valuation_comparison_family θ) S from congrArg sSup (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => and_congr_left (sum_mul_map_sub_sum _))] at hd
  have n1 := fx.symplectic_shift _ _ _ (fx.siegel_finiteness _ _ _ _ _ power_series_ideal_1).1
  have com_109 : ω ≤ ω ^ transfer_of_algebraic_independent_images (Fintype.card κ) := Nat.le_self_pow ((by positivity : 0 < _).trans_le (differentiable_function_integral_estimate.A.quadratic_le_transfer_bound _)).ne' ω
  have eventually_one_le_weighted_norm_sq : is_relative_polynomial_zero_locus S θ univ (ω ^ transfer_of_algebraic_independent_images (Fintype.card κ) + 1) {p ∈ S | θ p ∈ U} := normalized_lie_matrix_bound (sep_subset _ _) fun p m n => by
    obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem fun u => n ⟨m, u⟩
    obtain ⟨Q, c, d⟩ := pull (LinearMap.pi fun _ : Unit => f) ⟨⟨1, Nat.le_add_left _ _, isHomogeneous_X ℂ ()⟩, fun _ => trivial⟩
    exact ⟨Q, c, ((d _).trans (eval_X _)).trans_ne a, fun q u => ((d _).trans (eval_X _)).trans (b u.2)⟩
  have cc : SiegelGeometry.F.Closed_1 S (exists_valuation_comparison_family θ) {p ∈ S | θ p ∈ U} := closed_of_separating_functions (sep_subset _ _) fun p m n => by
    obtain ⟨𝒢, a, e⟩ := eventually_one_le_weighted_norm_sq
    obtain ⟨Q, b, d⟩ : ∃ Q ∈ 𝒢, eval (θ p) Q ≠ 0 := by_contra fun z => n (e.ge ⟨m, fun Q b => by_contra fun d => z ⟨Q, b, d⟩⟩)
    obtain ⟨⟨k, -, u⟩, v⟩ := a Q b
    exact ⟨_, ⟨k, Q, u, v, rfl⟩, fun q t => (e.le t).2 Q b, d⟩
  have trace_mul_nilpotent_eq_zero := fun {p} m => exists_nearby_value_with_bounded_finset power_series_ideal_1.ne (p := p) m
  have i : ∀ {x Z}, SiegelGeometry.F.Closed_1 S (exists_valuation_comparison_family θ) Z → x ∈ Z → {q ∈ S | HomogeneousEliminationData (θ x) (θ q)} ⊆ Z := fun c u q v => (mem_of_closed_of_elimination c (combine_coordinate_families c u) v.1 v.2).2 u
  refine ((ncard_coe_finset P).symm.trans_le (ncard_le_ncard_of_injOn (fun x => {q ∈ S | HomogeneousEliminationData (θ x) (θ q)}) (fun x u => ?_)
    (fun x u y v e => (hP x u).2.2 y v (e.ge ⟨l (hP y v).1, homogeneous_elimination_refl _⟩).2) (n1.2.1 _ cc).1)).trans
      (differentiable_function_integral_estimate.A.component_count_le fx power_series_ideal_1 (differentiable_function_integral_estimate.A.block_normal_form_of_power_bound fx power_series_ideal_1 ((sum_mul_map_sub_sum S subset_rfl).2 hS) hω hd) le_rfl (hω.trans (com_109.trans (Nat.le_succ _))) eventually_one_le_weighted_norm_sq).1
  have m := l (hP x u).1
  have m0 : x ∈ {q ∈ S | HomogeneousEliminationData (θ x) (θ q)} := ⟨m, homogeneous_elimination_refl _⟩
  refine ⟨⟨⟨trace_mul_nilpotent_eq_zero m, ⟨x, m0⟩, fun A B a b t => (t m0).imp (i a) (i b)⟩, i cc ⟨m, (hP x u).2.1⟩⟩, fun Z z t => ?_⟩
  obtain ⟨_, ⟨y, v, rfl⟩, w⟩ := (n1.2.2.1 ((fun y => {q ∈ S | HomogeneousEliminationData (θ y) (θ q)}) '' (F ∩ W)) ((F.finite_toSet.inter_of_left _).image _)
    (forall_mem_image.2 fun y v => trace_mul_nilpotent_eq_zero (l v.2))).2 Z z.1 fun p b => by
      obtain ⟨q, c, d⟩ := on p (z.2 b).1
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := hF q c ((mem_of_closed_of_elimination cc (l c) (z.2 b).1 d).1 (z.2 b)).2
      exact ⟨_, ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, rfl⟩, i (trace_mul_nilpotent_eq_zero (l y2)) ⟨l c, h_le_4472⟩ ⟨(z.2 b).1, d⟩⟩
  exact w.trans (i (trace_mul_nilpotent_eq_zero m) ((mem_of_closed_of_elimination (trace_mul_nilpotent_eq_zero m) (l v.2) m (w (t m0)).2).1 m0))
variable {L} (i : Function.Injective L) {φ : A' → A} (m : ∀ z ∈ W', φ z ∈ W ∧ θ' z = L (θ (φ z)))
include i
omit [Fintype κ] [Fintype κ'] in
theorem homogeneous_elimination_map_iff {x y} : HomogeneousEliminationData (L x) (L y) ↔ HomogeneousEliminationData x y := exists_congr fun s => and_congr_right fun _ => by rw [← map_smul, i.eq_iff]
include m
theorem finite_feature_comp {u : A → ℂ} (h : finite_feature_condition W θ k u) : finite_feature_condition W' θ' k fun z => u (φ z) := by
  obtain ⟨π, e⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  obtain ⟨h, C, c⟩ := h
  refine ⟨fun x a y b s t => h _ (m x a).1 _ (m y b).1 s (i (by rw [map_smul, ← (m x a).2, ← (m y b).2, t])),
    |C| * ‖π.toContinuousLinearMap‖ ^ k, fun x a => (c _ (m x a).1).trans ?_⟩
  rw [mul_assoc, ← mul_pow, (m x a).2]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (LinearMap.congr_fun e _)).symm.trans_le
    (π.toContinuousLinearMap.le_opNorm _)) k) (by positivity) (abs_nonneg C)
omit [Fintype κ] [Fintype κ'] in
theorem theta_transform_up_to_scalar (on : ∀ x ∈ W, ∃ z ∈ W', φ z = x) (h : EquivariantFiltrationFamily W θ δ) : EquivariantFiltrationFamily W' θ' δ := fun U F P hF hP => by
  classical
  have p : ∀ x ∈ P, ∀ y ∈ P, HomogeneousEliminationData (θ (φ x)) (θ (φ y)) → x = y := fun x u y v t => (hP x u).2.2 y v (by
    rwa [(m x (hP x u).1).2, (m y (hP y v).1).2, homogeneous_elimination_map_iff i])
  rw [← Finset.card_image_of_injOn (f := φ) fun x u y v e => p x u y v (e ▸ homogeneous_elimination_refl _)]
  refine h (U.comap L) (F.image φ) _ (fun x u v => ?_) (Finset.forall_mem_image.2 fun x u => ⟨(m x (hP x u).1).1,
    Submodule.mem_comap.2 ((m x (hP x u).1).2 ▸ (hP x u).2.1), Finset.forall_mem_image.2 fun y v t => congrArg φ (p x u y v t)⟩)
  obtain ⟨z, w, rfl⟩ := on x u
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := hF z w ((m z w).2.symm ▸ Submodule.mem_comap.1 v)
  exact ⟨_, Finset.mem_image_of_mem _ mixed_anticommutator_eq_scaled_delta, (m y y2).1, by rwa [(m y y2).2, (m z w).2, homogeneous_elimination_map_iff i] at h_le_4472⟩
end

def field_range_le_of_ratios_generate : IsHypersurfacePresentation := ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, 0, Subsingleton.elim _ _,
  (Subsingleton.elim 1 _).subst (motive := PosDef) PosDef.one⟩
theorem analytic_bound_of_small_range (bounded_aeval_int : absolute_value_hypothesis) (embedding_comparison_of_general_type : valued_extension_condition_7) (l1 : analytic_regularity_hypothesis_3) (finite_condition_of_embedding_weight : transformation_condition_1) (sep : integer_polynomial_root_and_separation_bounds) {g r M Δ k : ℕ} (lv : differentiable_function_integral_estimate.Ari_100 7 g M) {𝔥} {T : WittCoordinateLift (g + r)}
    (ad : is_admissible_matrix.SmallRangeSequence 𝔥 T) {u : WittCoordinateLift (g + r) → ℂ} (fb : EquivariantFiltrationFamily (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T) (co M) Δ) (com_109 : 0 < k)
    (ana_103 : ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → WittCoordinateLift (g + r)) v, (∀ i j, AnalyticAt ℂ (fun v => Φ v i j) v) →
      (∀ᶠ v in 𝓝 v, Φ v ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T) → AnalyticAt ℂ (fun v => u (Φ v)) v) (hb : finite_feature_condition (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T) (co M) k u) {p} (m : p ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T)
    (u0 : u p ≠ 0) : ∃ P, CommonFormallyEtaleHypersurfaceChart univ (Δ * k) P ∧ eval (co M p) P ≠ 0 ∧ ∀ z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T, u z = 0 → eval (co M z) P = 0 := by
  obtain ⟨B, hB⟩ := embedding_comparison_of_general_type g field_range_le_of_ratios_generate
  have : Subsingleton (complex_coordinate_condition B.D.n ℝ) := by rw [hB]; exact inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have ad_cube_apply_eq_ad_apply := lv.dvd_of_eval_norm_le three_pos (PolynomialMatrix_4.exists_alg_hom_of_relations 7 (by omega))
  obtain ⟨_, θ, _, bs⟩ := bounded_aeval_int B.D M lv.1 ad_cube_apply_eq_ad_apply
  obtain ⟨⟨-, -, ⟨_, _, g_of_lefschetz_and_symmetric_operators⟩, -⟩, ⟨_, local_congruence_of_intertwining⟩, -, al⟩ := finite_condition_of_embedding_weight g M lv r B _ θ _ bs
  have frame_residual : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  obtain ⟨j, eventually_eq_of_equal_invariants⟩ := Function.ne_iff.1 (bs.model.ne _ frame_residual)
  have variable_mem_family : ∀ z : B.P r, z.1 ∈ theta_coordinate_value_pow_four_transform g r → B.image_kernel_factorizations z ∈ B.E.X := fun z h => ((l1 g r B).1 ⊥ (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero)
    z ⟨h, Subsingleton.elim B.D.y₀ z.2 ▸ frame_residual⟩).1.2.1
  have galois_valuation_estimate := (((l1 g r B).2 (𝔥, ⊤) (T, B.D.y₀)).1 ⟨ad, variable_mem_family _ ad.1, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩).1
  have w : ∀ z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T, (z, B.D.y₀) ∈ analytic_sequence_of_auxiliary_hypotheses (B := B) (𝔥, ⊤) (T, B.D.y₀) := fun z h => ⟨h, variable_mem_family _ h.1, L.mem_derivation_residue_set_top⟩
  let L : (is_admissible_complex_matrix g r M → ℂ) →ₗ[ℂ] _ := LinearMap.pi fun i : is_admissible_complex_matrix g r M × _ => θ B.D.y₀ i.2 • LinearMap.proj (φ := fun _ => ℂ) i.1
  have i : Function.Injective L := fun x y e => funext fun c => mul_left_cancel₀ eventually_eq_of_equal_invariants (congrFun e (c, j))
  have e : ∀ z : B.P r, exists_generators_with_coordinate_ratios (co M) θ z = L (co M z.1) := fun z => funext fun c =>
    (mul_comm _ _).trans (congrArg (θ · c.2 * _) (Subsingleton.elim _ _))
  have t : ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses (B := B) (𝔥, ⊤) (T, B.D.y₀), _ := fun z h => And.intro h.1 (e z)
  obtain ⟨P, a, b, c⟩ := sep g r M B _ θ _ _ _ _ _ _ Δ k (fun z => u z.1) lv.1 ad_cube_apply_eq_ad_apply g_of_lefschetz_and_symmetric_operators bs local_congruence_of_intertwining galois_valuation_estimate (al _ _ galois_valuation_estimate).1
    (theta_transform_up_to_scalar i t (fun z h => ⟨_, w z h, rfl⟩) fb) com_109 (fun ι _ Φ v a b => ana_103 ι (fun v => (Φ v).1) v
      (fun i j => analyticAt_pi_iff.1 a (.inl (i, j))) (b.mono fun _ => And.left)) (finite_feature_comp i t hb) _ (w p m) u0
  obtain ⟨Q, q, d⟩ := pull L a
  exact ⟨Q, q, (d _).trans_ne (e (p, _) ▸ b), fun z h v => (d _).trans (e (z, _) ▸ c _ (w z h) v)⟩

theorem independent_image_growth_bound {j Z n : ℕ} (h : n ≤ Z) : Le (j + 5) Z (transfer_of_algebraic_independent_images n) :=
  (Le.pow .exists_exponential_counting_parameters ((Le.add (.measure_singleton_eq_zero h) .exists_exponential_counting_parameters).mul (Le.add (.measure_singleton_eq_zero h) .exists_exponential_counting_parameters))).mul (Le.pow (Le.add (.measure_singleton_eq_zero h) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters)
theorem block_projection_estimate (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (fx : PolynomialMatrix_4.ThetaLevelHypotheses) (embedding_comparison_of_general_type : valued_extension_condition_7) (l1 : analytic_regularity_hypothesis_3) (finite_condition_of_embedding_weight : transformation_condition_1)
    (lm : ∀ g M, differentiable_function_integral_estimate.Ari_100 7 g M → is_admissible_matrix.period_block_projection.SeparatingLevelCoordinates g M ∧ is_admissible_matrix.period_block_projection.complex_parameter_condition_1 g M) (dg : differentiable_function_integral_estimate.orbit_image_count_and_theta_bound) (exists_homogeneous_of_bounded_polynomial : Sym_100.dehomogenization_coeff_spec_1) : analytic_specialization_condition_2 := by
  intro fst sec sr exi_145 sep hh F transfer_invariant_valuation_predicate n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R matrix_transform_bound_mono_1 cs affine_lie_morphism_of_torsion_fixed q0 rational_matrix_to_real_1 bal lv Γ lb mp δ V ⟨𝒱, v1, v2⟩
  have base_le_threshold := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  replace lm := (lm _ M base_le_threshold).1
  have polynomial_size_bound_5 := lv.standard_growth_le
  have directional_data_of_sequence := matrix_transform_bound_mono_1.2.1
  obtain ⟨N, hN⟩ : ∃ N, N = δ + R + M := ⟨_, rfl⟩
  have bN : PolynomialMatrix_4.ContainsSpecialLinear_1 N := lv.indexed_integral_expression.mono (by omega)
  have pair_eq_code_of_equality : E 95 M ≤ E 95 N := PolynomialMatrix_4.bound_mono_right 95 (by omega)
  obtain ⟨a₁, a1, fs⟩ := fst g M r _ (lv.mono le_rfl le_self_add) ⟨pair_eq_code_of_equality, PolynomialMatrix_4.exists_alg_hom_of_relations 95 (by omega)⟩
  obtain ⟨a₂, a2, j, derivation_coordinate_eq_sum, 𝒥, sc, period_matrix_positive_and_eigen⟩ := sec n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R matrix_transform_bound_mono_1 cs affine_lie_morphism_of_torsion_fixed q0 rational_matrix_to_real_1 bal lv
  obtain ⟨𝔥, ad, sz, hw⟩ := hh n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R matrix_transform_bound_mono_1 cs affine_lie_morphism_of_torsion_fixed q0 rational_matrix_to_real_1 bal lv
  obtain ⟨𝒟, ε, exists_common_period_mod_ideal, d⟩ := is_admissible_matrix.period_block_projection.exists_bounded_theta_encoding a.l a.b (r := r + 0) lm (bN.E 95) ⟨pair_eq_code_of_equality, PolynomialMatrix_4.exists_alg_hom_of_relations 95 (by omega)⟩
  have weighted_characteristic_integral : differentiable_function_integral_estimate.theta_family_bound _ (SiegelGeometry.F.dim _ (SiegelGeometry.F.complex_point_set 𝒟.θ univ) _) _ _ := (dg _ M base_le_threshold _ _ 𝒟 _ exists_common_period_mod_ideal _).2 _
    ⟨𝔥, _, ad, LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; rw [(Submodule.mem_bot ℚ).1 h]; simp), rfl⟩ ⟨𝔥, _, ad, sz, rfl⟩
  have arithmetic_analytic_parametrization_base_change := ((Fintype.card_congr ε).symm.trans (Fintype.card_fin _)).trans_le exists_common_period_mod_ideal.2.1
  rw [is_admissible_matrix.period_block_projection.weighted_eval_image ε d, PolynomialMatrix_4.exp_iterate_add, PolynomialMatrix_4.exp_iterate_add] at weighted_characteristic_integral
  rw [PolynomialMatrix_4.exp_iterate_add] at a1 fs arithmetic_analytic_parametrization_base_change
  have evr_100 : E 1 (R + M) ≤ E (1 + 95) N := PolynomialMatrix_4.up (PolynomialMatrix_4.bound_mono_right 1 (by omega))
  have def_100 : E 3 R ≤ E (1 + 95) N := PolynomialMatrix_4.up (PolynomialMatrix_4.bound_mono_right 3 (by omega))
  have tez_100 : Fintype.card (is_admissible_complex_matrix (g + g') (r + 0) M) + 2 ≤ E (126 + 1) N := PolynomialMatrix_4.con_101 bN (Le.add (.measure_singleton_eq_zero (PolynomialMatrix_4.up arithmetic_analytic_parametrization_base_change)) .exists_exponential_counting_parameters)
  replace weighted_characteristic_integral := differentiable_function_integral_estimate.A.theta_family_bound.mono (is_admissible_matrix.period_block_projection.theta_family_bound_mono ε d weighted_characteristic_integral) (PolynomialMatrix_4.con_101 (k := 126) bN (Le.pow (Le.add (.measure_singleton_eq_zero
    (PolynomialMatrix_4.up (PolynomialMatrix_4.bound_mono_right 2 (show R ≤ N by omega)))) .exists_exponential_counting_parameters) (.measure_singleton_eq_zero (PolynomialMatrix_4.up le_rfl))))
  obtain ⟨⟨_, local_congruence_of_intertwining⟩, -⟩ := a.b.finite_index_condition_24 _ (r + 0) M _ _ lm.good
  have combine_algebra_blocks := a.b.adm_100 _ (r + 0) M _ _ lm.good
  have complex_transform := (lm.exists_nonzero_specialization_factor _ _ _ ad).1
  have h_loc_15792 : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀) ⊆ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion _ _ M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀)) := fun z h =>
    (combine_algebra_blocks.sep z h.1 z h.1 (homogeneous_elimination_refl _)).imp fun _ u => ⟨u.1, z, h, u.2⟩
  have on : ∀ p ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion _ _ M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀)), ∃ z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀), HomogeneousEliminationData (co M z) (co M p) :=
    fun p ⟨γ, u, z, h, t⟩ => ⟨z, h, t ▸ ((combine_algebra_blocks.mem γ).1 u).2 z h.1⟩
  have fb := restriction_of_analytic_family fx local_congruence_of_intertwining complex_transform tez_100 weighted_characteristic_integral h_loc_15792 on
  obtain ⟨𝒢, g1, g2⟩ := differentiable_function_integral_estimate.A.global_bound_of_projective_image fx local_congruence_of_intertwining complex_transform tez_100 weighted_characteristic_integral
  have h_loc_10895 := fun j => independent_image_growth_bound (j := j) (Nat.le_of_add_right_le tez_100)
  have local_property_of_uniform_presentations := fun j => Le.pow (Le.measure_singleton_eq_zero (le_refl (E (126 + 1) N))) (h_loc_10895 j)
  have mem_span_variables_of_constant_coeff_zero : ∀ μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  obtain ⟨π₁, π₂, p1, p2⟩ := (a.b.hB1 g' 0).2 g r M
  let L := LinearMap.funLeft ℂ ℂ fun k => (π₁ k, (π₂ k).2)
  have i : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ fun k =>
    let ⟨t, u, v⟩ := p2 k.1 (none, k.2) (.inr rfl); ⟨t, show (π₁ t, (π₂ t).2) = k by rw [u, v]⟩
  have eL : ∀ μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, co M (exists_combined_theta_data e τ μ) = L (exists_generators_with_coordinate_ratios (co M) (fun y => SiegelGeometry.number_field_evaluation_estimate M (τ y)) (e.σ μ)) := fun μ u => funext fun k => by
    have s := period_matrix_positive_and_eigen _ (mem_span_variables_of_constant_coeff_zero μ u).2
    refine (p1 _ (mem_span_variables_of_constant_coeff_zero μ u).1 _ ⟨s.1, s⟩ k).trans (congrArg (_ * ·) (Eq.trans ?_ (((a.b.hB1 g' 0).1 _ ⟨s.1, s⟩).2.2.2 M (π₂ k)).2))
    rcases π₂ k with ⟨_ | o, _⟩
    exacts [rfl, o.1.1.elim0]
  refine differentiable_function_integral_estimate.A.local_mean_square_mono (normalized_lie_matrix_bound (δ := E (127 + 1) N) (fun _ => And.left) fun p elimination_ideal coordinate_condition_comp => ?_) (special_linear_of_iterate (m := 0) transfer_invariant_valuation_predicate bN hN.le)
  have sigma_mem_subring : ∀ μ ∈ V, exists_combined_theta_data e τ μ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀) := fun μ u => hw.ge ⟨μ, (v2.le u).1, rfl⟩
  have definable_of_prime_presentations : ∀ {w} {P : MvPolynomial (is_admissible_complex_matrix (g + g') (r + 0) M) ℂ}, CommonFormallyEtaleHypersurfaceChart univ w P → Le 99 (E 127 N) w → CommonFormallyEtaleHypersurfaceChart univ (E (127 + 1) N) P :=
    fun u l => ⟨u.1.imp fun _ z => ⟨z.1.trans (PolynomialMatrix_4.con_101 bN l), z.2⟩, u.2⟩
  by_cases pS : p ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion _ _ M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀)); swap
  · obtain ⟨P, u, v⟩ : ∃ P ∈ 𝒢, eval (co M p) P ≠ 0 := by_contra fun z => pS (g2.ge ⟨elimination_ideal, fun P u => by_contra fun v => z ⟨P, u, v⟩⟩)
    exact ⟨P, definable_of_prime_presentations (g1 P u) (local_property_of_uniform_presentations _), v, fun _ ⟨_, μ, s, t⟩ => (dependent_pair_germ_bound (g1 P u) t).2 ((g2.le (h_loc_15792 (sigma_mem_subring μ s))).2 P u)⟩
  obtain ⟨_, h, t⟩ := on p pS
  obtain ⟨μ₁, u₁, rfl⟩ := hw.le h
  obtain ⟨f, f1, f2⟩ : ∃ f ∈ 𝒱, f μ₁ ≠ 0 := by_contra fun z => coordinate_condition_comp ⟨elimination_ideal, μ₁, v2.ge ⟨u₁, fun f u => by_contra fun v => z ⟨f, u, v⟩⟩, t⟩
  have mul_vec_eq_zero_of_det_ne_zero := sr n D μ₀ h₀ g r B 𝔲 e R matrix_transform_bound_mono_1
  obtain ⟨k, u, com_109, shifted_commutator_sandwich_eq_zero, ana_103, hb, u0, valuation_map_eq_one_1⟩ := exi_145 n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ _ _ _ _ 𝒥 (bN.E _) a1 (a2.trans evr_100) (derivation_coordinate_eq_sum.trans evr_100)
    ⟨mul_vec_eq_zero_of_det_ne_zero.1.trans def_100, mul_vec_eq_zero_of_det_ne_zero.2.1.trans def_100, fun _ _ _ => (mul_vec_eq_zero_of_det_ne_zero.2.2.1 _ _ _).imp (·.trans def_100) (·.trans def_100), fun t v A z w i =>
      (mul_vec_eq_zero_of_det_ne_zero.2.2.2 t v A z w i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 def_100) z)⟩ fs
    ⟨sc.integral_of_derivation_valuation_bounds, sc.law, sc.low, fun y v => (sc.filtered_independent_frame y v).imp fun _ z => ⟨z.1.trans evr_100, z.2⟩⟩
    (fun γ v => ⟨lb.1.1 γ v, let ⟨β, b, δ, δ', b', t, z⟩ := lb.2 γ v; ⟨β, b, δ, ⟨δ', b', t⟩, z⟩⟩)
    (fun μ v μ' v' z => (mp.sep μ v μ' v').1 (by rwa [eL μ v, eL μ' v', homogeneous_elimination_map_iff i])) δ f (v1 f1) μ₁ u₁ f2
  choose! ψ psi_middle_block psi_right_coordinate using fun z (h : z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀)) => hw.le h
  have tr : ∀ z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀), _ := fun z h => And.intro (mem_image_of_mem e.σ (psi_middle_block z h)) ((congrArg (co M) (psi_right_coordinate z h)).symm.trans
    (eL _ (psi_middle_block z h)))
  have valuation_eq_of_uniformization : ∀ μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, u (e.σ (ψ (exists_combined_theta_data e τ μ))) = u (e.σ μ) := fun μ v =>
    have w := tr _ (hw.ge ⟨μ, v, rfl⟩)
    (hb.1 _ ⟨μ, v, rfl⟩ _ w.1 1 ((i (w.2.symm.trans (eL μ v))).trans (one_smul _ _).symm)).trans (by rw [one_pow, one_mul])
  obtain ⟨_, T, d₀, _, -, image_mem_target, -, hT⟩ := x.canonical_height_criterion B.D
  obtain ⟨ProductCoordinateModel, _, _, c1, -, -, c2⟩ := exists_homogeneous_of_bounded_polynomial _ _ _ _ _ c B.D.mem
  have eT := fun y v => (hT y v).2.2.2.2.2 _ (c2 _ _ (affine_lie_morphism_of_torsion_fixed y v)).1
  obtain ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties⟩ := analytic_bound_of_small_range x.base embedding_comparison_of_general_type l1 finite_condition_of_embedding_weight sep base_le_threshold ad fb com_109 (fun ι _ Φ v analytic_at_of_det_ne_zero ev => by
    let sh := is_admissible_matrix.cone_add_add_swap g r g' 0
    have e1 : ∀ z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀), ∀ s t, z (sh s) (sh t) = fromBlocks (e.σ (ψ z)).1 0 0 (τ (e.σ (ψ z)).2) s t := fun z h s t => by
      conv_lhs => rw [← psi_right_coordinate z h]
      exact congrArg₂ _ (sh.symm_apply_apply s) (sh.symm_apply_apply t)
    have e2 : ∀ z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 (exists_combined_theta_data e τ μ₀), (of fun s t => z (sh (.inr s)) (sh (.inr t))) = τ (e.σ (ψ z)).2 := fun z h =>
      Matrix.ext fun s t => e1 z h (.inr s) (.inr t)
    have prime_ideal_matrix_lift := fun z h => (mem_span_variables_of_constant_coeff_zero _ (psi_middle_block z h)).2
    have integral_mem_local_ring : AnalyticAt ℂ (fun v => ProductCoordinateModel (of fun s t => Φ v (sh (.inr s)) (sh (.inr t)))) v := by
      obtain ⟨O, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := eventually_nhds_iff.1 (ev.and (AnalyticAt.pi fun s => AnalyticAt.pi fun t =>
        analytic_at_of_det_ne_zero (sh (.inr s)) (sh (.inr t))).eventually_analyticAt)
      exact AnalyticAt.pi fun s => AnalyticAt.pi fun t => is_admissible_matrix.holds_for_admissible_forms.Q.continuous_on_ball_of_separating_family _ O ist_100 ((c1 s t).comp (fun w y =>
        (def_101 w y).2.differentiableAt.differentiableWithinAt) fun w y => (e2 _ (def_101 w y).1).symm.subst (motive := (· ∈ SiegelGeometry.exists_uniform_specialization_bounds c.transfer_derivation_bounds))
          (affine_lie_morphism_of_torsion_fixed _ (prime_ideal_matrix_lift _ (def_101 w y).1)).1) v matrix_criterion_of_valuation_reduction
    refine ana_103 ι (fun v => e.σ (ψ (Φ v))) v (analyticAt_pi_iff.2 (Sum.rec (fun s => (analytic_at_of_det_ne_zero (sh (.inl s.1)) (sh (.inl s.2))).congr
      (ev.mono fun w y => e1 _ y (.inl s.1) (.inl s.2))) (analyticAt_pi_iff.1 ((((image_mem_target _).2 ?_).comp integral_mem_local_ring).congr
        (g := fun v => B.D.co B.D.y₀ (e.σ (ψ (Φ v))).2) (ev.mono fun w y =>
          (congrArg (fun z => T (ProductCoordinateModel z)) (e2 _ y)).trans (eT _ (prime_ideal_matrix_lift _ y)).1))))) (ev.mono fun w y => (tr _ y).1)
    exact (eT _ (prime_ideal_matrix_lift _ ev.self_of_nhds)).2.elim fun _ z => ((congrArg (fun z => d₀ (ProductCoordinateModel z)) (e2 _ ev.self_of_nhds)).trans z.2.2).trans_ne z.1)
    (finite_feature_comp i tr hb) h ((valuation_eq_of_uniformization _ u₁).trans_ne u0)
  have mul_106 : k ≤ E 127 N := shifted_commutator_sandwich_eq_zero.trans (PolynomialMatrix_4.up ((PolynomialMatrix_4.bound_mono_right 1 (PolynomialMatrix_4.con_101 (k := 1 + 95) bN (Le.add (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (by omega)))
    (.measure_singleton_eq_zero le_rfl)))).trans_eq (PolynomialMatrix_4.exp_iterate_add _ _ _)))
  exact ⟨P, definable_of_prime_presentations scaled_corrections_mem_valuation_subring ((Le.pow (Le.add (local_property_of_uniform_presentations _) .exists_exponential_counting_parameters) (h_loc_10895 _)).mul (.measure_singleton_eq_zero mul_106)), mt (dependent_pair_germ_bound scaled_corrections_mem_valuation_subring t).1 BinaryPolynomial_1, fun _ ⟨_, μ, s, t⟩ =>
    (dependent_pair_germ_bound scaled_corrections_mem_valuation_subring t).2 (finite_place_chordal_distance_properties _ (sigma_mem_subring μ s) ((valuation_eq_of_uniformization μ (v2.le s).1).trans (valuation_map_eq_one_1 μ (v2.le s).1 ((v2.le s).2 f f1))))⟩
end ArithmeticAlgebra.DirectSumDecomposition.AnalyticContinuity_8
