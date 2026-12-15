import P.ValuationExtensionOfLocal_M75002
import P.ValuedFieldTransferCondition_M87165
import P.StageBoundMono_M44305
import P.DotProductSingletonWords_M25802
import P.FinrankAdjoinLeCardOfGaloisLabels_M56490
import P.PolynomialArithmeticOfAuxiliaryConditi_M42248
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.C.PolynomialDifferentiation_4
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial Metric finite_scale_index.fib_100.BoundedMatrixComparison
open PolynomialMethods (A ContainsSpecialLinear_1 HeightGrowthBounds ReductionCompatible GradedFractionGenerators mem_succ_of_bounded_iteration)
open PolynomialMethods.NumberFieldPolynomials_5 (exists_bounded_conjugate_cocharacter algebraic_relation_of_cofinite_specializations polynomial_sum_range_bound up)
open ArithmeticMatrix.N (ModularDivisibilityData CanonicalAnticommutationRelations weight_transform_theta exists_annihilating_coefficient_matrix analytic_germ_growth_estimate)
open ArithmeticMatrix.J (sec_103 blm_100 block_projection_glue)
open finite_scale_index.N.AnalyticPolynomialMaps (frame_residual)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r g' r' M k e N R R' : ℕ} {B : PeriodDomainRepresentation g} {B' : PeriodDomainRepresentation g'} {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation}

theorem fg_adjoin_and_is_transcendence_basis {σ τ : Type} (s : σ → τ ⊕ ℂ) (P : MvPolynomial σ ℂ) : ∃ P' : MvPolynomial τ ℂ, P'.totalDegree ≤ P.totalDegree ∧
    ∀ w w', (∀ i, (s i).elim w id = w' i) → eval w P' = eval w' P := by
  refine ⟨bind₁ (fun i => (s i).elim MvPolynomial.X C) P, (is_admissible_matrix.MultivariatePolynomialRelations.total_degree_bind_le_mul_1 (b := 1) le_rfl fun i => ?_).trans_eq (mul_one _), fun w w' h =>
    (eval₂Hom_bind₁ (RingHom.id ℂ) w _ P).trans (congrArg (eval · P) (funext fun i => .trans ?_ (h i)))⟩
  · cases s i
    exacts [(totalDegree_X _).le, (totalDegree_C _).trans_le zero_le_one]
  · cases s i
    exacts [eval_X _, eval_C _]
theorem height_growth_bounds_mono_1 (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem valuative_approximation_mono (h : valuative_approximation B R) (l : R ≤ R') : valuative_approximation B R' :=
  ⟨height_growth_bounds_mono_1 h.1 l, height_growth_bounds_mono_1 h.2.1 l, height_growth_bounds_mono_1 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem reduction_compatible_mono_1 (a : EmbeddingWeightHypotheses) {y} (h : ReductionCompatible D R y) (b : ContainsSpecialLinear_1 R) (l : R ≤ R') : ReductionCompatible D R' y := by
  obtain ⟨P, s, m, χ, w⟩ := h
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) b)
  have q : (R : ℝ) ≤ R' := Nat.cast_le.2 l
  exact ⟨P, fun i j => ⟨(s i j).1.trans (Int.ofNat_le.2 l), (s i j).2.trans (Int.ofNat_le.2 l)⟩, m, χ,
    (a.G.f.type_a_root_relations _ Unit _ _ χ (one_div_pos.2 p) w).1 _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q)⟩
theorem period_bound_of_witt_lift (a : EmbeddingWeightHypotheses) (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (l : g + r ≤ R) {T : SiegelGeometry.WittCoordinateLift (g + r)} (h : differentiable_function_integral_estimate.witt_coordinate_lift_condition T) : is_admissible_matrix.period_matrix_bound_3 (1 / F R) T := by
  have p : (0 : ℝ) < SiegelGeometry.N.dist_le_of_rare_residue_error g := by unfold SiegelGeometry.N.dist_le_of_rare_residue_error; positivity
  have q : (SiegelGeometry.N.dist_le_of_rare_residue_error g : ℝ) ≤ F R := Nat.cast_le.2 ((differentiable_function_integral_estimate.S.reduced_period_matrix_mono b (le_self_add.trans l)).trans (special_linear_of_iterate (m := 0) transfer_invariant_valuation_predicate b le_rfl))
  exact ⟨h.1, (a.G.f.siegel_integral_data _).2.1 _ _ _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q) ((weighted_product_pos_and_bound g).2 _ h.2.1), h.2.2⟩
theorem scale_separation_estimates_1 (transfer_invariant_valuation_predicate : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 k) (h1 : g + r ≤ k) (h2 : B.E.n ≤ k) : ∃ m, (∀ U (T : SiegelGeometry.WittCoordinateLift (g + r)), is_admissible_matrix.finite_evaluation_comparison U T < m ∧ is_admissible_matrix.matrix_comparison_of_valuative_condition U T < m) ∧
    (m + m + 2) * 3 ≤ F k ∧ Fintype.card (ArithmeticMatrix.N.FiniteRelationWitnesses B r) ≤ F k ∧ m * m * (F (F k) * k) ≤ F (F (F k)) := by
  have m1 : 4 * ((g + r) * (g + r)) + 1 ≤ A 3 k := PolynomialMethods.NumberFieldPolynomials_5.ad b (exists_bounded_conjugate_cocharacter b (algebraic_relation_of_cofinite_specializations b (by norm_num)) (exists_bounded_conjugate_cocharacter b (j := 0) h1 h1)) (algebraic_relation_of_cofinite_specializations b (by norm_num))
  have dot_product_singleton_words := exists_bounded_conjugate_cocharacter b (PolynomialMethods.NumberFieldPolynomials_5.ad b (j := 0) h1 h1) (PolynomialMethods.NumberFieldPolynomials_5.ad b (j := 0) h1 h1)
  have l1 := (lt_growth_function transfer_invariant_valuation_predicate k).le
  have exists_square_decomposition_of_quartic := (lt_growth_function transfer_invariant_valuation_predicate (F k)).le
  have blm_100 : ContainsSpecialLinear_1 (F (F k)) := b.trans (l1.trans exists_square_decomposition_of_quartic)
  have ad_cube_apply_eq_ad_apply := ((up m1).trans (transfer_invariant_valuation_predicate.le k)).trans exists_square_decomposition_of_quartic
  refine ⟨4 * ((g + r) * (g + r)) + 1, fun U T => ?_, (up (exists_bounded_conjugate_cocharacter b (PolynomialMethods.NumberFieldPolynomials_5.ad b (PolynomialMethods.NumberFieldPolynomials_5.ad b m1 m1) (algebraic_relation_of_cofinite_specializations b (a := 2) (by norm_num)))
    (algebraic_relation_of_cofinite_specializations b (a := 3) (by norm_num)))).trans (transfer_invariant_valuation_predicate.le k), le_trans ?_
    ((up (PolynomialMethods.NumberFieldPolynomials_5.ad b (exists_bounded_conjugate_cocharacter b dot_product_singleton_words dot_product_singleton_words) (exists_bounded_conjugate_cocharacter b (polynomial_sum_range_bound h2) (polynomial_sum_range_bound h2)))).trans (transfer_invariant_valuation_predicate.le k)),
    (up (exists_bounded_conjugate_cocharacter blm_100 (exists_bounded_conjugate_cocharacter blm_100 (j := 0) ad_cube_apply_eq_ad_apply ad_cube_apply_eq_ad_apply) (exists_bounded_conjugate_cocharacter blm_100 (j := 0) le_rfl (l1.trans exists_square_decomposition_of_quartic)))).trans (transfer_invariant_valuation_predicate.le _)⟩
  · have tendsto_inv_pow_at_top_zero : is_admissible_matrix.finite_evaluation_comparison U T ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
    have r1 : is_admissible_matrix.matrix_comparison_of_valuative_condition U T ≤ 4 * ((g + r) * (g + r)) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, le_refl]

structure ThetaOrbitSeparation (j : B.P r → B'.P r') : Prop where
  mem : ∀ x ∈ B.X r, j x ∈ B'.X r'
  inj : Function.Injective j
  co : ∀ i', ∃ o : _ ⊕ ℂ, ∀ x ∈ B.X r, smooth_transition_chain_rule (j x) i' = o.elim (smooth_transition_chain_rule x) id
  back : ∀ i, ∃ i', ∀ x ∈ B.X r, smooth_transition_chain_rule (j x) i' = smooth_transition_chain_rule x i
theorem power_series_maps_unit_ball {x : ℂ → B.P r} (h : PowerSeriesIntegralModel x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem ThetaOrbitSeparation.analytic_at_orbit_coordinates {j : B.P r → B'.P r'} (h : ThetaOrbitSeparation j) {x : ℂ → B.P r} (u : PowerSeriesIntegralModel x) : PowerSeriesIntegralModel fun t => j (x t) := by
  have o : SiegelGeometry.DifferentiablePointGerm fun t => smooth_transition_chain_rule (j (x t)) := fun i => by
    obtain ⟨(c | c) | c, w⟩ := h.co i
    exacts [(u.1.1 c).congr fun t m => w _ (power_series_maps_unit_ball u t m), (u.2.1 c).congr fun t m => w _ (power_series_maps_unit_ball u t m),
      (differentiableOn_const c).congr fun t m => w _ (power_series_maps_unit_ball u t m)]
  exact ⟨⟨fun i => o (.inl i), fun t m => (h.mem _ (power_series_maps_unit_ball u t m)).1⟩, fun i => o (.inr i), fun t m => (h.mem _ (power_series_maps_unit_ball u t m)).2,
    u.2.2.2.imp fun t m => ⟨m.1, h.inj.ne m.2⟩⟩
theorem comp_eq_id_of_mul_eq_one : ThetaOrbitSeparation fun x : B.P r => x := ⟨fun _ => id, fun _ _ => id, fun i => ⟨.inl i, fun _ _ => rfl⟩, fun i => ⟨i, fun _ _ => rfl⟩⟩
variable (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses)
include a b
theorem theta_orbit_separation_of_section {B₂ : PeriodDomainRepresentation (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : fib_100.analytic_polynomial_principle e) {s : B.P r} (hs : s ∈ B.X r) : ThetaOrbitSeparation (sec_103 e s) := by
  have k : ∀ i, ∀ x ∈ B.X r, smooth_transition_chain_rule (sec_103 e s x) (.inr (e i)) = Sum.elim (B.D.co B.D.y₀ s.2) (B.D.co B.D.y₀ x.2) i := fun i x m => by
    change B₂.D.co B₂.D.y₀ (bound_succ_of_transfer e s.2 x.2) (e i) = _
    rw [product_chart_basepoint q, product_chart_coordinate_action q b.ch frame_residual hs.2 frame_residual m.2, transfer_eval_product_index]
  have k' : ∀ i j, ∀ x ∈ B.X r, smooth_transition_chain_rule (sec_103 e s x) (.inl (is_admissible_matrix.cone_add_add_swap g r g r i, is_admissible_matrix.cone_add_add_swap g r g r j)) = Matrix.fromBlocks s.1 0 0 x.1 i j :=
    fun i j x _ => by simp [smooth_transition_chain_rule, is_admissible_matrix.zpow_mul_mem_padic_int_iff, sec_103, is_admissible_matrix.polynomial_sum_bound]
  refine ⟨fun x m => ⟨((a.l.analytic_continuity_1 g r g r).1 _ _).1.2 ⟨hs.1, m.1⟩, (q.2.1 _ _).2 ⟨hs.2, m.2⟩⟩, fun x y h => Prod.ext
    ((block_projection_glue s.1 x.1).symm.trans ((congrArg (fun z => blm_100 z.1) h).trans (block_projection_glue _ _))) ((transfer_inr (e := e) s.2 x.2).symm.trans
      ((congrArg (fun z i => z.2 (e (.inr i))) h).trans (transfer_inr (e := e) s.2 y.2))), ?_, ?_⟩
  · rintro (⟨i, j⟩ | i)
    · obtain ⟨i | i, rfl⟩ := (is_admissible_matrix.cone_add_add_swap g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (is_admissible_matrix.cone_add_add_swap g r g r).surjective j
      exacts [⟨.inr _, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inl (.inl (i, j)), k' _ _⟩]
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      exacts [⟨.inr (B.D.co B.D.y₀ s.2 i), k _⟩, ⟨.inl (.inr i), k _⟩]
  · rintro (⟨i, j⟩ | i)
    exacts [⟨_, k' (.inr i) (.inr j)⟩, ⟨_, k (.inr i)⟩]

variable (l1 : analytic_regularity_hypothesis_3) (rel : siegel_family_number_field_valuation_condition) (transfer_invariant_valuation_predicate : GradedFractionGenerators F) {κ β : Type} {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {𝔉 : complex_coordinate_condition B.D.n ℝ → Prop}
include l1 rel transfer_invariant_valuation_predicate
theorem exists_quartic_duplication_matrix (exists_square_decomposition_of_quartic : analytic_hypothesis_2) {j : B.P r → B'.P r'} (wei_130 : ThetaOrbitSeparation j) (bilinear_operation_bound : ContainsSpecialLinear_1 k) (raw : theta_coordinate_bound r M B θ 𝔉 (F k) (F (F k))) (h1 : g' + r' ≤ k)
    (h2 : B'.E.n ≤ k) {T : Finset (B.P r)} {l : B.P r → B'.L r'} {f : β → MvPolynomial (is_admissible_matrix.is_admissible_complex_matrix g r M × κ) ℂ} (e0 : 0 < e) (e1 : e ≤ k)
    (n1 : 1 ≤ N) (hf : ∀ i, PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ (F k) (f i)) (hT : ∀ p ∈ T, differentiable_function_integral_estimate.witt_coordinate_lift_condition p.1 ∧ 𝔉 p.2 ∧ p ∈ B.X r ∧ SmallRangeSequence (l p) (j p) ∧
      (∀ i, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ p) (f i) = 0) ∧ ∃ v, ModularDivisibilityData (l p) (k * N ^ k) v) (hc : F (F (F k)) * (N : ℝ) ^ (1 / (e : ℝ)) < T.card) :
    ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → B.P r, PowerSeriesIntegralModel x ∧ x 0 = p ∧ j p ∈ analytic_sequence_of_auxiliary_hypotheses (l p') (j p') ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (x t)) (f i) = 0) ∧ ∀ 𝔨, lie_subspace_compatible 𝔨 (j p) → (∀ t ∈ ball (0 : ℂ) 1, j (x t) ∈ analytic_sequence_of_auxiliary_hypotheses 𝔨 (j p)) →
        SiegelGeometry.complex_family_growth (1 + dyadic_quadratic_valuation_bound (𝔨 ⊓ l p') (j p)) fun t => smooth_transition_chain_rule (x t) := by
  obtain ⟨m, hm, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := scale_separation_estimates_1 transfer_invariant_valuation_predicate bilinear_operation_bound h1 h2
  obtain ⟨μ, T', s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := is_admissible_matrix.N.exists_fiber_sum_ge_div (fun _ : Fin m × Fin m => ((F (F k) * k : ℕ) : ℝ)) (fun μ p => weight_transform_theta (l p) (j p) = (μ.1.1, μ.2.1))
    (fun p _ => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), rfl⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast ad_cube_apply_eq_ad_apply) (by positivity)) hc)
  obtain ⟨L, Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := rel g' r' B' (μ.1.1, μ.2.1)
  choose o ho using wei_130.co
  choose w hw using wei_130.back
  choose Q' u1 mem_subfield_of_algebraic_sequence using fun i => fg_adjoin_and_is_transcendence_basis (τ := ArithmeticMatrix.N.FiniteRelationWitnesses B' r' ⊕ is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n)
    (Sum.elim (fun i => .inl (.inl i)) fun i => (o i).map .inr id) (Q i)
  have triple_sub_one_mul_eq_zero : ∀ d, ∀ x ∈ B.X r, (∀ i, eval (Sum.elim d (smooth_transition_chain_rule x)) (Q' i) = 0) ↔ CanonicalAnticommutationRelations (μ.1.1, μ.2.1) d (j x) := fun d x m =>
    (forall_congr' fun i => by
      rw [mem_subfield_of_algebraic_sequence i _ (Sum.elim d (smooth_transition_chain_rule (j x))) (Sum.rec (fun _ => rfl) fun c => by
        rw [Sum.elim_inr, Sum.elim_inr, ho c x m]; cases o c <;> rfl)]).trans (definable_formula_exists_arrays d _ (wei_130.mem x m))
  choose! v wed_100 using fun p m => (hT p m).2.2.2.2.2
  have com_109 : 0 < k := lt_of_lt_of_le (by norm_num) bilinear_operation_bound
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k := Nat.one_le_cast.2 com_109
  have mul_106 : (1 : ℝ) ≤ (k * e : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos com_109 e0)
  obtain ⟨_, hp, p', hp', x, d, r1, r2, rfl, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison⟩ := raw (k * e) _ L β (k * N ^ k) T' v f Q' (Nat.mul_pos com_109 e0)
    ((up (exists_bounded_conjugate_cocharacter bilinear_operation_bound (j := 0) le_rfl e1)).trans (transfer_invariant_valuation_predicate.le k)) dot_product_singleton_words (one_le_mul_of_one_le_of_one_le shifted_commutator_sandwich_eq_zero (one_le_pow₀ (Nat.one_le_cast.2 n1))) hf
    (fun i => (u1 i).trans ((bracket_quadratic_form_le i).trans (le_trans (by have := μ.1.2; have := μ.2.2; dsimp only; omega) m1))) (fun p m =>
      let ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, _⟩ := hT p (s1 m)
      ⟨t1, t2, valuation_of_lie_reduction_1, (triple_sub_one_mul_eq_zero _ p matrix_submodule_bound_combined).2 (s2 p m ▸ (exists_annihilating_coefficient_matrix a b (wed_100 p (s1 m)) integral_base_of_positive_level (wei_130.mem p matrix_submodule_bound_combined)).2 integral_base_of_positive_level), (wed_100 p (s1 m)).norm_sq_mul_pow_le_sum_of_squares⟩) (lt_of_le_of_lt (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        show (k : ℝ) * (1 / (k * e : ℕ)) = 1 / e by push_cast; field_simp, Nat.cast_mul (F _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le shifted_commutator_sandwich_eq_zero
        ((div_le_one (by linarith)).2 mul_106)).trans_eq (Real.rpow_one _)) (by positivity)) (Nat.cast_nonneg _)) mul_vec_eq_zero_of_det_ne_zero)
  obtain ⟨t1, t2⟩ := analytic_germ_growth_estimate a b l1 exists_square_decomposition_of_quartic (wed_100 p' (s1 hp')) (hT p' (s1 hp')).2.2.2.1 (wei_130.analytic_at_orbit_coordinates r1) r2 add_le_mul_add_div mul_pow_add_sq_le fun t m =>
    (s2 p' hp').symm ▸ (triple_sub_one_mul_eq_zero _ _ (power_series_maps_unit_ball r1 t m)).1 (polynomial_comparison t m).2
  exact ⟨_, s1 hp, p', s1 hp', x, r1, rfl, t1, fun t m => (polynomial_comparison t m).1, fun 𝔨 n s i => (t2 𝔨 n s (w ∘ i)).imp fun P h => ⟨h.1, fun t m =>
    (congrArg (eval · P) (funext fun c => (hw (i c) _ (power_series_maps_unit_ball r1 t m)).symm)).trans (h.2 t m)⟩⟩
omit a b l1 rel in
theorem optional_place_transition (rw : theta_coordinate_bound_of_height_growth F S) (lv : differentiable_function_integral_estimate.Ari_100 6 g M) {i : FiniteRelationWitnesses g M} (exists_common_period_mod_ideal : rep_top_eq_smul i R) : R + R ≤ F R ∧ F R ≤ F (F R) ∧ R ≤ F (F (F R)) ∧
    (F (F (F (F (F R)))) : ℝ) ≤ mem_succ_of_bounded_iteration F R ∧ theta_coordinate_bound i.r M i.B ((S.C i.B.D).θ M) (ReductionCompatible i.B.D (F (F (F R)))) (F (F (F R))) (F (F (F (F R)))) := by
  have l : R ≤ F (F (F R)) := iterate_le_iterate_of_le_1 (m := 0) (n := 3) transfer_invariant_valuation_predicate (by norm_num) R
  exact ⟨(up (PolynomialMethods.NumberFieldPolynomials_5.ad exists_common_period_mod_ideal.2.1.1 (j := 0) le_rfl le_rfl)).trans (transfer_invariant_valuation_predicate.le R), (lt_growth_function transfer_invariant_valuation_predicate _).le, l, Nat.cast_le.2 (iterate_le_iterate_of_le_1 (m := 5) (n := 99) transfer_invariant_valuation_predicate (by norm_num) R),
    rw g M lv _ _ _ ⟨exists_common_period_mod_ideal.1.1.1.trans l, exists_common_period_mod_ideal.1.1.2.trans l⟩ (height_growth_bounds_mono_1 exists_common_period_mod_ideal.2.1 l)⟩
variable (weighted_product_pos_and_bound : SiegelGeometry.N.reduced_period_matrix_criterion) (rw : theta_coordinate_bound_of_height_growth F S) (dt : exists_witness_with_power_bound F)
include weighted_product_pos_and_bound rw dt
theorem field_extension_of_analytic_hypothesis (exists_square_decomposition_of_quartic : analytic_hypothesis_2) : intermediate_field_condition_18 (mem_succ_of_bounded_iteration F) S := fun g M lv i _ R exists_common_period_mod_ideal e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102⟩ := optional_place_transition transfer_invariant_valuation_predicate rw lv exists_common_period_mod_ideal
  have definable_vector_combination := exists_common_period_mod_ideal.2.1.1
  have h1 := exists_common_period_mod_ideal.1.1.2
  have h2 := exists_common_period_mod_ideal.2.2.2.1.2.1.1
  exact exists_quartic_duplication_matrix a b l1 rel transfer_invariant_valuation_predicate exists_square_decomposition_of_quartic comp_eq_id_of_mul_eq_one (definable_vector_combination.trans (by omega)) det_102 (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans mul_vec_eq_zero_of_det_ne_zero, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := hT p m
      ⟨t1, reduction_compatible_mono_1 a t2 definable_vector_combination mul_vec_eq_zero_of_det_ne_zero, ⟨t1.1, t2.choose_spec.2.1⟩, matrix_submodule_bound_combined, valuation_of_lie_reduction_1, dt g _ _ _ (by omega) (valuative_approximation_mono exists_common_period_mod_ideal.2 (by omega)) N _ p n1 (period_bound_of_witt_lift a weighted_product_pos_and_bound transfer_invariant_valuation_predicate definable_vector_combination h1 t1)
        (reduction_compatible_mono_1 a t2 definable_vector_combination (by omega)) matrix_submodule_bound_combined integral_base_of_positive_level⟩) ((mul_le_mul_of_nonneg_right determinant_product_equations_of_pos (by positivity)).trans_lt hc)
theorem modular_divisibility_of_parabolic_product (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (pow_100 : C.polynomial_specialization_condition_6 F) : polynomial_extension_condition_19 (mem_succ_of_bounded_iteration F) S := fun g M lv i _ R exists_common_period_mod_ideal B₂ e₂ s q uniform_bound_self_adjoint_integral_matrix derivation_coordinate_eq_sum deriv_eq_sub_base_value e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102⟩ := optional_place_transition transfer_invariant_valuation_predicate rw lv exists_common_period_mod_ideal
  have definable_vector_combination := exists_common_period_mod_ideal.2.1.1
  have h1 := exists_common_period_mod_ideal.1.1.2
  have h2 := uniform_bound_self_adjoint_integral_matrix.2.2.1.2.1.1
  exact exists_quartic_duplication_matrix a b l1 rel transfer_invariant_valuation_predicate exists_square_decomposition_of_quartic (theta_orbit_separation_of_section a b q ⟨derivation_coordinate_eq_sum.1, deriv_eq_sub_base_value.choose_spec.2.1⟩) (definable_vector_combination.trans (by omega)) det_102 (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans mul_vec_eq_zero_of_det_ne_zero, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := hT p m
      ⟨t1, reduction_compatible_mono_1 a t2 definable_vector_combination mul_vec_eq_zero_of_det_ne_zero, ⟨t1.1, t2.choose_spec.2.1⟩, matrix_submodule_bound_combined, valuation_of_lie_reduction_1, dt _ _ _ _ (by omega) (valuative_approximation_mono uniform_bound_self_adjoint_integral_matrix (by omega)) N _ (sec_103 e₂ s p) n1
        (((a.l.analytic_continuity_1 g _ g _).1 _ _).2.1 _ (period_bound_of_witt_lift a weighted_product_pos_and_bound transfer_invariant_valuation_predicate definable_vector_combination h1 derivation_coordinate_eq_sum) (period_bound_of_witt_lift a weighted_product_pos_and_bound transfer_invariant_valuation_predicate definable_vector_combination h1 t1)) (pow_100.1 _ _ _ e₂ R _ _ q exists_common_period_mod_ideal.2.1 exists_common_period_mod_ideal.2.1 deriv_eq_sub_base_value t2) matrix_submodule_bound_combined integral_base_of_positive_level⟩)
    ((mul_le_mul_of_nonneg_right determinant_product_equations_of_pos (by positivity)).trans_lt hc)
theorem midpoint_distance_sq_le (fx : polynomial_analytic_regularity) : valued_field_transfer_condition (mem_succ_of_bounded_iteration F) S := fun g M lv i _ R exists_common_period_mod_ideal l V T ⟨𝒢, hf, hV⟩ hT hc => by
  subst hV
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102⟩ := optional_place_transition transfer_invariant_valuation_predicate rw lv exists_common_period_mod_ideal
  have definable_vector_combination := exists_common_period_mod_ideal.2.1.1
  have h1 := exists_common_period_mod_ideal.1.1.2
  have h2 := exists_common_period_mod_ideal.2.2.2.1.2.1.1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hc)
  obtain ⟨t1, t2, matrix_submodule_bound_combined, -⟩ := hT p hp
  obtain ⟨N, sz⟩ := (fx g _ _).1 l p (((l1 g _ _).2 _ _).1 matrix_submodule_bound_combined).1
  obtain ⟨v, wed_100⟩ := dt g _ _ _ (by omega) (valuative_approximation_mono exists_common_period_mod_ideal.2 (by omega)) N l p (sz.2.elim fun _ h => h.2.1.trans_le h.1) (period_bound_of_witt_lift a weighted_product_pos_and_bound transfer_invariant_valuation_predicate definable_vector_combination h1 t1)
    (reduction_compatible_mono_1 a t2 definable_vector_combination (by omega)) matrix_submodule_bound_combined sz
  obtain ⟨m, hm, m1, -⟩ := scale_separation_estimates_1 (B := i.B) (r := i.r) (k := F (F R)) transfer_invariant_valuation_predicate (definable_vector_combination.trans (by omega)) (by omega) (by omega)
  obtain ⟨L, Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := rel g i.r i.B (weight_transform_theta l p)
  choose Q' u1 mem_subfield_of_algebraic_sequence using fun c => fg_adjoin_and_is_transcendence_basis (τ := Empty ⊕ is_admissible_matrix.double_block_equiv (g + i.r) ⊕ Fin i.B.D.n)
    (Sum.elim (fun c => .inr (v c : ℂ)) fun c => .inl (.inr c)) (Q c)
  have triple_sub_one_mul_eq_zero : ∀ d, ∀ x ∈ i.B.X i.r, (∀ c, eval (Sum.elim d (smooth_transition_chain_rule x)) (Q' c) = 0) ↔ SmallRangeSequence l x := fun d x m =>
    ((forall_congr' fun c => by rw [mem_subfield_of_algebraic_sequence c _ (Sum.elim (fun c => (v c : ℂ)) (smooth_transition_chain_rule x)) (Sum.rec (fun _ => rfl) fun _ => rfl)]).trans
      (definable_formula_exists_arrays _ x m)).trans (exists_annihilating_coefficient_matrix a b wed_100 matrix_submodule_bound_combined m)
  obtain ⟨_, hp, -, -, x, d, r1, -, rfl, -, -, polynomial_comparison⟩ := det_102 1 Empty L 𝒢 1 T (fun _ => Empty.elim) Subtype.val Q' one_pos
    (le_trans (le_trans (by norm_num) definable_vector_combination) mul_vec_eq_zero_of_det_ne_zero) (by simp) le_rfl (fun k => ⟨(hf _ k.2).1.imp fun _ h => ⟨h.1.trans mul_vec_eq_zero_of_det_ne_zero, h.2⟩, (hf _ k.2).2⟩)
    (fun c => (u1 c).trans ((bracket_quadratic_form_le c).trans (le_trans (Nat.mul_le_mul_right 3 (Nat.add_le_add_right
      (Nat.add_le_add (hm _ _).1.le (hm _ _).2.le) 2)) m1))) (fun p m =>
      let ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := hT p m
      ⟨t1, reduction_compatible_mono_1 a t2 definable_vector_combination mul_vec_eq_zero_of_det_ne_zero, fun k => integral_base_of_positive_level.2 _ k.2, (triple_sub_one_mul_eq_zero _ p integral_base_of_positive_level.1).2 matrix_submodule_bound_combined, fun c => c.elim⟩) (by
      rw [Real.one_rpow, mul_one]
      exact ((Nat.cast_le.2 (lt_growth_function transfer_invariant_valuation_predicate _).le).trans determinant_product_equations_of_pos).trans_lt (Nat.cast_lt.2 hc))
  exact ⟨x, r1, hp, fun t m => ⟨⟨power_series_maps_unit_ball r1 t m, fun P k => (polynomial_comparison t m).1 ⟨P, k⟩⟩, (triple_sub_one_mul_eq_zero _ _ (power_series_maps_unit_ball r1 t m)).1 (polynomial_comparison t m).2⟩⟩
omit rel transfer_invariant_valuation_predicate rw dt in
theorem valuation_extension_of_derivative_bound (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance) : valuation_extension_of_local F S := fun rel transfer_invariant_valuation_predicate rw pow_100 dt =>
  ⟨field_extension_of_analytic_hypothesis a b l1 rel transfer_invariant_valuation_predicate weighted_product_pos_and_bound rw dt exists_square_decomposition_of_quartic, modular_divisibility_of_parabolic_product a b l1 rel transfer_invariant_valuation_predicate weighted_product_pos_and_bound rw dt exists_square_decomposition_of_quartic pow_100⟩
end ArithmeticAlgebra.C.PolynomialDifferentiation_4
