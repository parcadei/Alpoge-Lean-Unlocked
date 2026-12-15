import P.NaturalScalarFamilyCondition_M31695

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem polarization_symm {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x :=
  let ⟨s, a, b⟩ := h
  ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem closed_subset {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.Closed_1 X 𝓕 W) : W ⊆ X :=
  let ⟨_, _, e⟩ := h
  e ▸ Set.sep_subset _ _
theorem mem_of_closed_of_elimination {A κ : Type} {X W : Set A} {θ : A → κ → ℂ} {K : Set ℂ} (h : F.Closed_1 X (F.complex_point_set θ K) W) {a b : A}
    (ha : a ∈ W) (hb : b ∈ X) (e : HomogeneousEliminationData (θ a) (θ b)) : b ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨hb, fun f hf => (vanishes_iff_of_homogeneous_elimination (hT hf) e).2 (ha.2 f hf)⟩

theorem analytic_at_cone_coordinates {κ : Type} {f : ℂ → κ → ℂ} (h : DifferentiablePointGerm f) (i : κ) : AnalyticOnNhd ℂ (f · i) (ball 0 1) :=
  (h i).analyticOnNhd isOpen_ball
theorem differentiable_germ_eval {κ : Type} {f : ℂ → κ → ℂ} (h : DifferentiablePointGerm f) (P : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun t => eval (f t) P) (ball 0 1) := fun t ht => AnalyticAt.aeval_mvPolynomial (analytic_at_cone_coordinates h · t ht) P
theorem exi_100 {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ ρ : ℂ, (∀ t ∈ ball (0 : ℂ) 1, P (ρ * t) ∧ ρ * t ∈ ball (0 : ℂ) 1) ∧
    ∀ Q : ℂ → Prop, (∀ t ∈ ball (0 : ℂ) 1, Q (ρ * t)) → ∀ᶠ t in 𝓝 0, Q t := by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (ball_mem_nhds 0 one_pos))
  refine ⟨ε, fun t ht => he _ (by simpa [abs_of_pos e0, e0] using ht), fun Q hQ => Metric.eventually_nhds_iff_ball.2
    ⟨ε, e0, fun t ht => ?_⟩⟩
  rw [← mul_div_cancel₀ t (ofReal_ne_zero.2 e0.ne')]
  exact hQ _ (by simpa [abs_of_pos e0, div_lt_one e0] using ht)
theorem differentiable_point_germ_restrict {κ : Type} {f : ℂ → κ → ℂ} (h : DifferentiablePointGerm f) {ρ : ℂ} (hρ : ∀ t ∈ ball (0 : ℂ) 1, ρ * t ∈ ball (0 : ℂ) 1) :
    DifferentiablePointGerm fun t => f (ρ * t) := fun i => (h i).comp (by fun_prop) hρ
theorem analytic_on_unit_ball {T : ℂ → WittCoordinateLift (g + r)} (h : witt_curve_condition_1 T) :
    AnalyticOnNhd ℂ (fun t i j => T t i j) (ball 0 1) := fun t ht =>
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analytic_at_cone_coordinates h.1 (i, j) t ht
theorem differentiable_coordinate_germ (b : ComplexMatrixHypotheses) {T : ℂ → WittCoordinateLift (g + r)} (h : witt_curve_condition_1 T) (M : ℕ) : DifferentiablePointGerm fun t => co M (T t) := fun _ t ht =>
  ((((b.hB1 g r).1 _ (h.2 t ht)).2.2.1 _).comp_of_eq (analytic_on_unit_ball h t ht) rfl).differentiableAt.differentiableWithinAt
theorem differentiable_germ_monomial_map {κ κ' : Type} {f : ℂ → κ → ℂ} (h : DifferentiablePointGerm f) (α : κ' → κ →₀ ℕ) : DifferentiablePointGerm fun t => compare_compatible_matrix_images α (f t) := fun i => by
  simpa [eval_monomial, compare_compatible_matrix_images] using (differentiable_germ_eval h (monomial (α i) 1)).differentiableOn
theorem mem_unit_ball_iff {w : Unit → ℂ} : w ∈ ball (0 : Unit → ℂ) 1 ↔ w () ∈ ball (0 : ℂ) 1 := by
  simp [pi_norm_lt_iff, Unique.forall_iff]
theorem analytic_on_nhd_unit_eval {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (ball 0 1)) : AnalyticOnNhd ℂ (fun w : Unit → ℂ => f (w ())) (ball 0 1) :=
  fun _ hw => (h _ (mem_unit_ball_iff.1 hw)).comp_of_eq (analyticAt_pi_iff.1 analyticAt_id ()) rfl
theorem exists_single_analytic_branch (l : ComplexMatrixIdentities) {T : ℂ → WittCoordinateLift (g + r)} (h : witt_curve_condition_1 T) {𝒳 : Set (Set (WittCoordinateLift (g + r)))} (h1 : 𝒳.Countable)
    (h2 : ∀ X ∈ 𝒳, ∃ 𝔩 T, lie_subspace_compatible 𝔩 T ∧ X = analytic_sequence_of_auxiliary_hypotheses 𝔩 T) (h3 : ∀ᶠ t in 𝓝 0, T t ∈ ⋃₀ 𝒳) : ∃ X ∈ 𝒳, ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X :=
  (l.finite_analytic_condition_6 g r Unit (ball 0 1) (fun w => T (w ())) 𝒳 isOpen_ball ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos))
    (fun i j => analytic_on_nhd_unit_eval (analytic_at_cone_coordinates h.1 (i, j))) h1 h2 (Set.image_subset_iff.2 fun _ hw => h.2 _ (mem_unit_ball_iff.1 hw))
    ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually h3⟩).imp fun _ a =>
      ⟨a.1, fun t ht => a.2 ⟨fun _ => t, mem_unit_ball_iff.2 ht, rfl⟩⟩
theorem analytic_curve_mem_locus (l : ComplexMatrixIdentities) {T : ℂ → WittCoordinateLift (g + r)} (h : witt_curve_condition_1 T) {𝔩 : Lie (g + r)} {p : WittCoordinateLift (g + r)} (h2 : lie_subspace_compatible 𝔩 p)
    (h3 : ∀ᶠ t in 𝓝 0, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 p) : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 p := by
  obtain ⟨_, rfl, a⟩ := exists_single_analytic_branch l h (Set.countable_singleton _) (fun _ e => ⟨𝔩, p, h2, e⟩) (by simpa using h3)
  exact a

def polynomial_coordinate_transform {κ : Type} {n : ℕ} (w : ℂ → κ → ℂ) (T : ℂ → WittCoordinateLift n) (Δ : WittCoordinateLift n) : Prop := ∀ P : MvPolynomial (κ ⊕ double_block_equiv n) ℂ,
  (∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (zpow_mul_mem_padic_int_iff (T t))) P = 0) →
    deriv (fun e : ℂ => eval (Sum.elim (w 0) (zpow_mul_mem_padic_int_iff (T 0 + e • Δ))) P) 0 = 0
theorem family_growth_of_difference_mem (G : ValuationGrowthHypotheses) {κ : Type} [Fintype κ] {n a : ℕ} {w : ℂ → κ → ℂ} {T : ℂ → WittCoordinateLift n} (h1 : DifferentiablePointGerm w) (h2 : DifferentiablePointGerm (exists_uniform_residue_bound T))
    (h3 : complex_family_growth a w) {U : Submodule ℂ (WittCoordinateLift n)} (h4 : ∀ Δ, polynomial_coordinate_transform w T Δ → Δ ∈ U) : complex_family_growth (a + Module.finrank ℂ U) (exists_uniform_residue_bound T) := by
  let e := Fintype.equivFin (double_block_equiv n)
  let φ : (Fin (Fintype.card (double_block_equiv n)) → ℂ) ≃ₗ[ℂ] WittCoordinateLift n :=
    ((LinearEquiv.funCongrLeft ℂ ℂ e).trans (LinearEquiv.curry ℂ ℂ _ _)).trans (Matrix.ofLinearEquiv ℂ)
  have := G.f.siegel_polynomial_condition_1 κ {P // ∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (zpow_mul_mem_padic_int_iff (T t))) P = 0} _ a w (fun t => zpow_mul_mem_padic_int_iff (T t) ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 t ht)
    fun y hy => ⟨φ y, h4 _ fun P hP => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, hP⟩)
      rw [eval_rename, Sum.elim_comp_map]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ, zpow_mul_mem_padic_int_iff]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa [zpow_mul_mem_padic_int_iff, exists_uniform_residue_bound] using a.2 t ht⟩
theorem difference_mem_degree_cover (l : ComplexMatrixIdentities) {κ : Type} {w : ℂ → κ → ℂ} {T : ℂ → WittCoordinateLift (g + r)} {Δ : WittCoordinateLift (g + r)} (h : polynomial_coordinate_transform w T Δ) {𝔩 : Lie (g + r)}
    (h1 : lie_subspace_compatible 𝔩 (T 0)) (h2 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (T 0)) : Δ ∈ eval_eq_sum_of_degree_cover 𝔩 (T 0) := by
  obtain ⟨𝒬, a, b⟩ := l.admissible_polynomial_condition g r 𝔩 _ h1
  exact b Δ fun P hP => by
    simpa [eval_rename] using h (rename .inr P) fun t ht => by simpa [eval_rename] using a P hP _ (h2 t ht)
theorem difference_mem_of_ball {n : ℕ} {T T' : ℂ → WittCoordinateLift n} {Δ : WittCoordinateLift n} (h : polynomial_coordinate_transform (exists_uniform_residue_bound T) T' Δ) {U : Submodule ℂ (WittCoordinateLift n)}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, T' t - T t ∈ U) : Δ ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U Δ).1 fun φ hφ => ?_
  have e : ∀ A B : WittCoordinateLift n, eval (Sum.elim (zpow_mul_mem_padic_int_iff A) (zpow_mul_mem_padic_int_iff B)) (∑ p : double_block_equiv n, (X (.inr p) - X (.inl p)) * C (φ (single p.1 p.2 1))) =
      φ (B - A) := fun A B => by
    conv_rhs => rw [matrix_eq_sum_single (B - A)]
    simp only [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one ((B - A) i j), ← smul_eq_mul _ (1 : ℂ), ← smul_single, map_smul]
    simp [zpow_mul_mem_padic_int_iff]
  have := h _ fun t ht => (e _ _).trans ((Submodule.mem_dualAnnihilator φ).1 hφ _ (h1 t ht))
  rw [show exists_uniform_residue_bound T 0 = zpow_mul_mem_padic_int_iff (T 0) from rfl] at this
  simpa [e, add_sub_right_comm] using this
theorem le_normalizer_of_rational_blocks (l : ComplexMatrixIdentities) (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, rational_block_condition A) : 𝔩 ≤ (bounded_doubled_coordinates g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.scalar_field_condition g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, evr_100, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', blm_100, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) blm_100, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 evr_100 (by simp [PlaceSpecialization])).trans (by simp [bilinear_operation_bound])⟩
theorem evaluation_bound_mono {n : ℕ} {𝔩 h_arg_6425 : Lie n} (h : 𝔩 ≤ h_arg_6425) (T : WittCoordinateLift n) : eval_eq_sum_of_degree_cover 𝔩 T ≤ eval_eq_sum_of_degree_cover h_arg_6425 T := Submodule.span_mono (Set.image_mono h)

theorem exists_polynomial_of_pointwise_algebraicity (k : AdmissibleMatrixHypotheses) {κ : Type} [Fintype κ] {s : ℂ → κ → ℂ} {f : ℂ → ℂ} (hs : DifferentiablePointGerm s) (hf : DifferentiablePointGerm fun t (_ : Unit) => f t)
    (h : ∀ t ∈ ball (0 : ℂ) 1, IsAlgebraic (Algebra.adjoin ℚ (Set.range (s t))) (f t)) : ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧ ∀ t ∈ ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t) = 0 := by
  have : Countable (MvPolynomial κ ℚ) := Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have : Countable (Polynomial (MvPolynomial κ ℚ)) :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  obtain ⟨w, tez_100, twm_100⟩ := k.admissible_index_condition Unit (ball 0 1) (Set.range fun (Q : Polynomial (MvPolynomial κ ℚ)) w =>
    ((Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ())))).eval (f (w ()))) isOpen_ball
    ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (Set.countable_range _) (Set.forall_mem_range.2 fun Q => by
      generalize Q.map (map (algebraMap ℚ ℂ)) = P
      simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact analytic_on_nhd_unit_eval (f := fun t => ∑ i ∈ Finset.range (P.natDegree + 1), eval (s t) (P.coeff i) * f t ^ i) fun t ht =>
        Finset.analyticAt_fun_sum _ fun i _ => (differentiable_germ_eval hs _ t ht).fun_mul ((analytic_at_cone_coordinates hf () t ht).fun_pow i))
  have := h _ (mem_unit_ball_iff.1 tez_100)
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨p, p0, p1⟩ := this
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _) p
  have e : (Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ()))) =
      (Q.map (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom).map (algebraMap _ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (RingHom.ext fun q => eval_map _ _ q)
  exact ⟨_, ⟨_, mem_unit_ball_iff.1 tez_100, e ▸ (Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0⟩, fun t ht => twm_100 _ ⟨Q, rfl⟩
    (by rwa [← Polynomial.eval_map_algebraMap, ← e] at p1) (fun _ => t) (mem_unit_ball_iff.2 ht)⟩
theorem algebraic_over_coordinate_ratios {κ : Type} {x : κ → ℂ} {c₀ : κ} (h0 : x c₀ ≠ 0) {y : ℂ} (h : IsAlgebraic (exists_bounded_conjugate_fields ⊥ x) y) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun c => x c / x c₀)) y := by
  have le : exists_bounded_conjugate_fields ⊥ x ≤ (IntermediateField.adjoin ℚ (Set.range fun c => x c / x c₀)).toSubfield :=
    sup_le bot_le (Subfield.closure_le.2 fun _ ⟨a, b, e⟩ => by
      rw [e, ← div_div_div_cancel_right₀ h0]
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩) (IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩))
  exact IntermediateField.isAlgebraic_adjoin_iff.1 (h.ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ)
    (RingHom.injective _) rfl)

theorem closed_of_laurent_compatible (G : ValuationGrowthHypotheses) (b : ComplexMatrixHypotheses) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hg : Num_100 g M c 𝒯) {𝔲 : Sub r}
    (D : dist_le_of_observable_family_close g r M 𝔲) {γ : GermExpressionBound (g + r)} (hγ : laurent_series_compatible γ) {W : Set (WittCoordinateLift (g + r))} (hW : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family W) :
    F.Closed_1 (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (arithmeticAction_1 γ.1 '' W) ∧ (F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family W →
      F.matrix_domain_condition (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (arithmeticAction_1 γ.1 '' W)) ∧ D.mollify_support_and_fderiv (arithmeticAction_1 γ.1 '' W) = D.mollify_support_and_fderiv W := by
  obtain ⟨a1, -, -, a2, a3⟩ := (G.f.finite_count_bound_1 _ _ _ _ ((b.group_admissibility g r M c 𝒯 hg 𝔲 D).2.2 γ hγ)).2 W hW
  rw [show F.prime_degree_bounds_map_cast_int_matrix (fun T T' => T ∈ theta_coordinate_value_pow_four_transform g r ∧ T' = arithmeticAction_1 γ.1 T) W = arithmeticAction_1 γ.1 '' W from Set.ext fun T' => exists_congr
    fun T => and_congr_right fun h => (and_iff_right (closed_subset hW h)).trans eq_comm] at a1 a2 a3
  exact ⟨a1, a2, congrArg sSup a3⟩
def homogeneous_triple_comparison (K : Type) [Field K] (g r : ℕ) : IteratedIdealBounds r K →ₗ[K] IteratedIdealBounds (g + r) K where
  toFun S := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)
  map_add' S S' := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.add_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
  map_smul' c S := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.smul_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
end N

end is_admissible_matrix
