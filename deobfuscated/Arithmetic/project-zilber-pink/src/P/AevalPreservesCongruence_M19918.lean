import P.LiftUniqueOfJacobian_M76406
import P.DefinableFormulaBlockMatrixData_M25579
import P.AlgebraicAdjoinOfDimensionGap_M05710

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PadicComplexValuation
open Matrix Complex MvPolynomial Filter Topology Metric finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.Z.Ari_100
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
variable {s : ℕ} {w : BoundedProjectionData s}

lemma exists_galois_rigid_equations {κ : Type} [Fintype κ] (η : κ → ℂ) : ∃ (s : ℕ) (I : Fin s → κ), GaloisRigidEquations η I := by
  classical
  let P := fun s => ∃ I : Fin s → κ, AlgebraicIndependent ℚ (η ∘ I)
  obtain ⟨I, h⟩ := Nat.findGreatest_spec (P := P) (Fintype.card κ).zero_le ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  refine ⟨_, I, h, fun j => not_not.1 fun c => ?_⟩
  have a : AlgebraicIndependent ℚ (η ∘ fun b => (_root_.finSuccEquiv _ b).elim j I) := by
    convert (AlgebraicIndependent.option_iff.2 ⟨h, c⟩).comp _ (_root_.finSuccEquiv _).injective using 1
    ext b
    simp only [Function.comp_apply]
    cases _root_.finSuccEquiv _ b <;> rfl
  exact (Nat.le_findGreatest (P := P) ((Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective _ a.injective.of_comp)) ⟨_, a⟩).not_gt (Nat.lt_succ_self _)
lemma analytic_at_tsum_of_norm_le {ι : Type} {f : ι → BoundedProjectionData s → ℂ} {u : ι → ℝ} {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 < r) (hu : Summable u)
    (d : ∀ i, DifferentiableOn ℂ (f i) (ball w r)) (b : ∀ i, ∀ z ∈ ball w r, ‖f i z‖ ≤ u i) :
    AnalyticAt ℂ (fun z => ∑' i, f i z) w :=
  Sym_100.AnalyticDerivatives_1.analytic_at_of_separately_differentiable tendsto_inv_pow_at_top_zero (continuousOn_tsum (fun i => (d i).continuousOn) hu b) fun _ hx j =>
    differentiableOn_tsum_of_summable_norm hu (fun i => Sym_100.AnalyticDerivatives_1.exists_branched_fibers_and_pullback (d i) hx j) isOpen_ball fun i _ ht => b i _ (Sym_100.AnalyticDerivatives_1.valuation_of_transcendence_basis hx ht)
lemma projection_growth_estimate {κ : Type} [Fintype κ] {β : BoundedProjectionData s → κ → ℂ} (a : AnalyticAt ℂ β w) (i : ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧ ∀ᶠ w' in 𝓝 w, ∀ j, projection_growth_bound (exists_uniformization_lattice s) i (fun w => β w j) w' x := by
  have : Finite {l : List (Fin s) // l.length ≤ i} := List.finite_length_le (Fin s) i
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : κ × {l : List (Fin s) // l.length ≤ i} => ‖iterated_directional_deriv (exists_uniformization_lattice s) q.2.1 (fun w => β w q.1) w‖
  exact ⟨1 + |B|, le_add_of_nonneg_right (abs_nonneg B), (eventually_all.2 fun q : κ × {l : List (Fin s) // l.length ≤ i} =>
    (analytic_derivative_pairing analyticAt_const (analyticAt_pi_iff.1 a q.1) q.2.1).continuousAt.norm.eventually_le_const
      (((hB q).trans (le_abs_self B)).trans_lt (lt_one_add _))).mono fun _ h j l hl => h (j, ⟨l, hl⟩)⟩

variable {D : IsHypersurfacePresentation} {M M' : ℕ} {γ δ : matrix_transformation_group D.n} {x p : complex_coordinate_condition D.n ℝ}
lemma generated_le_of_subset (h : M' ∣ M) (g : γ ∈ D.norm_kronecker_eq_mul M) : γ ∈ D.norm_kronecker_eq_mul M' := determinant_fiber_bound_1 g fun i j => (Int.natCast_dvd_natCast.2 h).trans (exists_entry_sub_one_eq_mul g i j)
lemma chart_comparison_of_graded_generators {a : matrix_transformation_group D.n → ℂ} (M0 : 0 < M') (h : Summable fun γ : D.norm_kronecker_eq_mul M' => a γ) (a1 : a 1 ≠ 0) :
    ∃ M, 0 < M ∧ M' ∣ M ∧ ∑' γ : D.norm_kronecker_eq_mul M, a γ ≠ 0 := by
  have b := (summable_subtype_iff_indicator (f := a) (s := (D.norm_kronecker_eq_mul M' : Set _))).1 h
  obtain ⟨t, ht⟩ := b.tsum_vanishing (ball_mem_nhds 0 (norm_pos_iff.2 a1))
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : t × Fin D.n × Fin D.n => ((q.1.1.1 - 1) q.2.1 q.2.2).natAbs
  refine ⟨M' * (B + 1), by positivity, dvd_mul_right _ _, fun e => ?_⟩
  have := ht (D.norm_kronecker_eq_mul (M' * (B + 1)) \ {1}) (Set.disjoint_left.2 fun γ g c => g.2 (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (exists_entry_sub_one_eq_mul g.1 i j) ((hB (⟨γ, c⟩, i, j)).trans_lt (by rw [Int.natAbs_natCast]; nlinarith))))))
  have e2 := Summable.tsum_union_disjoint (s := {1}) (t := D.norm_kronecker_eq_mul (M' * (B + 1)) \ {1}) Set.disjoint_sdiff_right (b.subtype _) (b.subtype _)
  rw [Set.union_diff_cancel (Set.singleton_subset_iff.2 (one_mem _)), tsum_singleton, Set.indicator_of_mem (one_mem _)] at e2
  have spe_100 : ∑' γ : D.norm_kronecker_eq_mul (M' * (B + 1)), (D.norm_kronecker_eq_mul M' : Set _).indicator a γ = 0 :=
    (tsum_congr fun γ => Set.indicator_of_mem (generated_le_of_subset (dvd_mul_right _ _) γ.2) a).trans e
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right (e2.symm.trans spe_100), norm_neg] at this
  exact this.false

variable (c : HomogeneousConePresentation D) {z z' : BoundedProjectionData s → BoundedProjectionData c.N}
def mul_vec_affine_eq (γ : matrix_transformation_group D.n) (z : BoundedProjectionData s → BoundedProjectionData c.N) (w : BoundedProjectionData s) : BoundedProjectionData c.N := c.cd (arithmeticAction_1 γ (c.pt (z w)))
open Classical in
def homogeneous_term_weight (W : Set (complex_coordinate_condition D.n ℝ)) (F : (BoundedProjectionData s → BoundedProjectionData c.N) → BoundedProjectionData s → ℂ) (z : BoundedProjectionData s → BoundedProjectionData c.N) (w : BoundedProjectionData s) : ℂ :=
  if ∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W then F z w else 0
variable {c}
lemma pt_mem_of_mem_chart {v : BoundedProjectionData c.N} (h : v ∈ c.Ω) : c.pt v ∈ D.X := (c.bij.1 v h).1
lemma affine_action_mem_and_point_eq (g : γ ∈ D.norm_kronecker_eq_mul M) (h : z w ∈ c.Ω) : mul_vec_affine_eq c γ z w ∈ c.Ω ∧ c.pt (mul_vec_affine_eq c γ z w) = arithmeticAction_1 γ (c.pt (z w)) :=
  ⟨(c.bij.2 _ (rescaled_vector_mem g (pt_mem_of_mem_chart h))).1, (c.bij.2 _ (rescaled_vector_mem g (pt_mem_of_mem_chart h))).2.1⟩
lemma analytic_at_affine_action (g : γ ∈ D.norm_kronecker_eq_mul M) (h : z w ∈ c.Ω) (a : AnalyticAt ℂ z w) : AnalyticAt ℂ (mul_vec_affine_eq c γ z) w :=
  (c.integral_of_derivation_valuation_bounds γ (Moc_103.algebraic_adjoin_of_dimension_gap g) _ h).comp a
lemma lift_unique_of_jacobian (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (b : D.Base M θ 𝒯) {c₀ : κ}
    (a : AnalyticAt ℂ z w) (a' : AnalyticAt ℂ z' w) (h : z w ∈ c.Ω) (n : θ (c.pt (z w)) c₀ ≠ 0) (e : z' w = z w)
    (r : ∀ᶠ w' in 𝓝 w, exists_intermediate_field_with_indep_generators θ c₀ (c.pt (z' w')) = exists_intermediate_field_with_indep_generators θ c₀ (c.pt (z w'))) : z' =ᶠ[𝓝 w] z := by
  obtain ⟨ψ, -, k, -⟩ := uniform_points_of_dehomogenization_2 D M κ θ 𝒯 M0 lie_word_functional_list b c c₀ _ h n
  filter_upwards [r, a.continuousAt.eventually k, a'.continuousAt.eventually (e.symm ▸ k)] with w' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  rw [← ad_mul_vec_eq_inclusion_mul_ad_mul_projection, shifted_commutator_sandwich_eq_zero, mul_106]
variable {W : Set (complex_coordinate_condition D.n ℝ)} {F : (BoundedProjectionData s → BoundedProjectionData c.N) → BoundedProjectionData s → ℂ}
lemma homogeneous_term_weight_congr (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (e : z =ᶠ[𝓝 w] z') : homogeneous_term_weight c W F z w = homogeneous_term_weight c W F z' w := by
  rw [homogeneous_term_weight, homogeneous_term_weight, hF _ _ _ e, eventually_congr (e.mono fun w' h => by rw [h])]
lemma series_eq_sum_homogeneous (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (g : δ ∈ D.norm_kronecker_eq_mul M) (h : ∀ᶠ w' in 𝓝 w, z w' ∈ c.Ω)
    (e : z' =ᶠ[𝓝 w] mul_vec_affine_eq c δ z) : ∑' γ : D.norm_kronecker_eq_mul M, homogeneous_term_weight c W F (mul_vec_affine_eq c γ z') w = ∑' γ : D.norm_kronecker_eq_mul M, homogeneous_term_weight c W F (mul_vec_affine_eq c γ z) w := by
  rw [← (Equiv.mulRight (⟨δ, g⟩ : D.norm_kronecker_eq_mul M)).tsum_eq fun γ => homogeneous_term_weight c W F (mul_vec_affine_eq c γ z) w]
  refine tsum_congr fun γ => homogeneous_term_weight_congr hF ((h.and e).mono fun w' k => congrArg c.cd ?_)
  rw [k.2, (affine_action_mem_and_point_eq g k.1).2, ← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply]; rfl
lemma homogeneous_term_ball_bound {U : RootCorootAxioms D.n} {r : ℝ} (hF : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w)
    (h : ∀ w' ∈ ball w r, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω) : DifferentiableOn ℂ (homogeneous_term_weight c (D.analytic_sequence_of_auxiliary_hypotheses U p) F z) (ball w r) := by
  by_cases k : ∃ w₁ ∈ ball w r, ∀ᶠ w' in 𝓝 w₁, c.pt (z w') ∈ D.analytic_sequence_of_auxiliary_hypotheses U p
  · obtain ⟨w₁, shifted_commutator_sandwich_eq_zero, mul_106⟩ := k
    have m : ∀ w' ∈ ball w r, c.pt (z w') ∈ D.analytic_sequence_of_auxiliary_hypotheses U p := fun w' hw => ⟨pt_mem_of_mem_chart (h w' hw).2,
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun w' => φ (c.pt (z w') - p))
          (fun w' hw => ((LinearMap.toContinuousLinearMap φ).analyticAt _).comp (((c.ana_103.1 _ (h w' hw).2).comp
            (h w' hw).1.restrictScalars).sub analyticAt_const)) (convex_ball w r).isPreconnected shifted_commutator_sandwich_eq_zero
          (mul_106.mono fun w' k => (Submodule.mem_dualAnnihilator φ).1 hφ _ k.2) hw⟩
    exact DifferentiableOn.congr (fun w' hw => (hF z w' (h w' hw).1 (h w' hw).2).differentiableAt.differentiableWithinAt)
      fun w' hw => if_pos (mem_of_superset (isOpen_ball.mem_nhds hw) m)
  · exact (differentiableOn_const 0).congr fun w' hw => if_neg fun q => k ⟨w', hw, q⟩

variable {C : D.LevelIndexedCoordinateFamily} {a : ℕ} {𝒜 : Fin a → transform_compatible D.n ℚ} {c₀ : Fin (C.r M)} {β : BoundedProjectionData s → Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ}
variable (c z 𝒜 c₀ β) in
def AffineLieMorphism (w : BoundedProjectionData s) : Prop := ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω ∧ C.θ M (c.pt (z w')) c₀ ≠ 0 ∧ weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (c.pt (z w')) = β w'
lemma theta_representative_formula {α : transform_compatible D.n ℚ} (h : D.OrderedFamilyIso D α) (g : δ ∈ D.norm_kronecker_eq_mul 3) (m : x ∈ D.X) (i j : Fin (C.r 3)) :
    exists_intermediate_field_with_indep_generators (C.θ 3) i (aeval_preserves_congruence D (inv_height_bound_iff_mul_mem δ * α) x) j = exists_intermediate_field_with_indep_generators (C.θ 3) i (aeval_preserves_congruence D α x) j := by
  rw [paired_matrix_action_mul, eval_mul_arithmetic_action]
  exact ratio_eq_of_homogeneous_elimination_1 (elimination_data_of_arithmetic_action (def_100 C) g (mul_vec_apply_mem_subring h m)) i j
variable (L : Sig_100 M 𝒜)
include L
lemma optional_basis_element (C : D.LevelIndexedCoordinateFamily) : D.Base M (C.θ M) (C.𝒯 M) := (C.base M L.1 (prime_power_modulus_comparison L)).1
lemma symplectic_similitude_product_transport (i : Fin a) : D.OrderedFamilyIso D (𝒜 i) := L.2.1.elim fun _ h => (h.2 i).1.1
lemma weight_pairing_action_invariant (g : γ ∈ D.norm_kronecker_eq_mul M) (m : x ∈ D.X) : weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (arithmeticAction_1 γ x) = weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x := by
  ext (j | ⟨i, j, j'⟩)
  · exact ratio_eq_of_homogeneous_elimination_1 (elimination_data_of_arithmetic_action (optional_basis_element L C) g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  rw [← eval_mul_arithmetic_action]
  exact (congrArg (exists_intermediate_field_with_indep_generators (C.θ 3) j · j') ((paired_matrix_action_mul _ _ x).symm.trans (congrArg (aeval_preserves_congruence D · x) e))).trans (theta_representative_formula (symplectic_similitude_product_transport L i) d m j j')
lemma AffineLieMorphism.aeval_preserves_congruence (h : AffineLieMorphism c z 𝒜 c₀ β w) (g : γ ∈ D.norm_kronecker_eq_mul M) : AffineLieMorphism c (mul_vec_affine_eq c γ z) 𝒜 c₀ β w := h.mono fun w' k => by
  rw [(affine_action_mem_and_point_eq g k.2.1).2, weight_pairing_action_invariant L g (pt_mem_of_mem_chart k.2.1)]
  exact ⟨analytic_at_affine_action g k.2.1 k.1, (affine_action_mem_and_point_eq g k.2.1).1, (right_coordinate_ne_zero (elimination_data_of_arithmetic_action (optional_basis_element L C) g (pt_mem_of_mem_chart k.2.1)) c₀).2 k.2.2.1, k.2.2.2⟩
lemma AffineLieMorphism.lift_unique_of_jacobian (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (h : AffineLieMorphism c z 𝒜 c₀ β w) (h' : AffineLieMorphism c z' 𝒜 c₀ β w) : ∃ γ ∈ D.norm_kronecker_eq_mul M, z' =ᶠ[𝓝 w] mul_vec_affine_eq c γ z := by
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := h.self_of_nhds
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := h'.self_of_nhds
  obtain ⟨γ, g, e⟩ := ((optional_basis_element L C).sep _ (pt_mem_of_mem_chart a2) _ (pt_mem_of_mem_chart blm_100)).1 (homogeneous_elimination_of_weighted_matrix a3 def_100 fun j => congrFun (par_102.trans le_one_sub_inv_mul.symm) (.inl j))
  obtain ⟨d1, d2, d3, -⟩ := (h.aeval_preserves_congruence L g).self_of_nhds
  exact ⟨γ, g, PadicComplexValuation.lift_unique_of_jacobian uniform_points_of_dehomogenization_2 L.1 (prime_power_modulus_comparison L) (optional_basis_element L C) d1 evr_100 d2 d3 ((c.bij.1 _ blm_100).2.symm.trans (congrArg c.cd e))
    ((h'.and (h.aeval_preserves_congruence L g)).mono fun w' k => funext fun j => congrFun (k.1.2.2.2.trans k.2.2.2.2.symm) (.inl j))⟩
lemma lift (uniform_points_of_dehomogenization_2 : algebraic_dependence_condition_2) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {T} (hT : T ∈ C.𝒯 M) {I} (h : FilteredRationalSection (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) I β w)
    (n : ∏ i ∈ T, β w (.inl i) ≠ 0) (m : x ∈ D.X) (x0 : C.θ M x c₀ ≠ 0) (e : weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x = β w) :
    ∃ z, AffineLieMorphism c z 𝒜 c₀ β w ∧ z w = c.cd x := by
  obtain ⟨v1, v2, -⟩ := c.bij.2 x m
  obtain ⟨ψ, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := uniform_points_of_dehomogenization_2 D M _ _ _ L.1 (prime_power_modulus_comparison L) (optional_basis_element L C) c c₀ _ v1 (by rwa [v2])
  have e' : β w ∘ .inl = exists_intermediate_field_with_indep_generators (C.θ M) c₀ (c.pt (c.cd x)) := by rw [v2, ← e]; rfl
  have a0 := fun j => analyticAt_pi_iff.1 h.1 (.inl j)
  have a1 : AnalyticAt ℂ (fun w' => β w' ∘ .inl) w := analyticAt_pi_iff.2 a0
  have a2 := shifted_commutator_sandwich_eq_zero.comp_of_eq a1 e'
  have z0 : ψ (β w ∘ .inl) = c.cd x := e' ▸ mul_106.self_of_nhds
  refine ⟨fun w' => ψ (β w' ∘ .inl), ?_, z0⟩
  filter_upwards [a2.eventually_analyticAt, a2.continuousAt.eventually (c.op.1.mem_nhds (z0.symm ▸ v1 :)), h.2,
    a1.continuousAt.eventually (e'.symm ▸ ad_mul_vec_eq_inclusion_mul_ad_mul_projection :), (Finset.analyticAt_fun_prod T fun j _ => a0 j).continuousAt.eventually_ne n]
    with w' evr_100 blm_100 def_100 par_102 auxiliary_height_bound
  obtain ⟨x', m', n', e⟩ := (norm_kronecker_eq_mul D C M a 𝒜 c₀ L p hp p0).1 _ def_100.1 ⟨T, hT, auxiliary_height_bound⟩
  have r := (par_102 ⟨x', m', n', by rw [← e]; rfl⟩).trans (congrArg (· ∘ Sum.inl) e.symm)
  have power_growth_estimate_of_le_pow : C.θ M (c.pt (ψ (β w' ∘ .inl))) c₀ ≠ 0 := (div_ne_zero_iff.1 ((congrFun r c₀).trans_ne (div_ne_zero n' n'))).1
  obtain ⟨γ, g, e2⟩ := ((optional_basis_element L C).sep _ m' _ (pt_mem_of_mem_chart blm_100)).1 (homogeneous_elimination_of_weighted_matrix n' power_growth_estimate_of_le_pow (congrFun r))
  exact ⟨evr_100, blm_100, power_growth_estimate_of_le_pow, ((congrArg _ e2).trans (weight_pairing_action_invariant L g m')).trans e⟩

end finite_scale_index.Z.PadicComplexValuation
