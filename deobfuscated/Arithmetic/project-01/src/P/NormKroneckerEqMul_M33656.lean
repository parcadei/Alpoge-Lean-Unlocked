import P.SmallRangeSequence_M91970
import P.ContDiffAtSmulFderivApply_M04368

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology w_arith.Hyperbolic_1
open scoped ContDiff

namespace ProjectiveVarieties_1

namespace DifferentiableMeasure_2
variable {n : ℕ}

theorem radical_certificate_nonneg_1 (v : Space_1 n) : 0 ≤ exists_bounded_radical_certificate v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_kronecker_eq_mul (L : matrix_analyticity_hypothesis) {l : ℝ} (hl : 1 ≤ l) (y : Space_1 n) (q v : Space_1 (n + 1)) : exists_bounded_radical_certificate (T n v) ≤
    (1 + exists_bounded_radical_certificate (T n q - y)) ^ 2 * mem_weight_subgroup_of_block_diagonal (fun q : Space_1 (n + 1) => l * Real.log (1 + exists_bounded_radical_certificate (T n q - y))) q v := by
  have c2 : ∀ z, ContDiffAt ℝ 2 (exists_bounded_radical_certificate : Space_1 n → ℝ) z := fun z => (cont_diff_sum_norm_sq.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  obtain ⟨d0, d1, d2⟩ := integral_log_derivative_matrix l (radical_certificate_nonneg_1 (T n q - y))
  have e := L.2.1 _ _ ((fun x => l * Real.log (1 + x)) ∘ (exists_bounded_radical_certificate : Space_1 n → ℝ)) (fun q => T n q - y) q v (d0.comp _ (c2 _))
    (((T n).analyticAt q).fun_sub analyticAt_const)
  have f : fderiv ℂ (fun q => T n q - y) q = T n := ((T n).hasFDerivAt.sub_const y).fderiv
  have e' := L.2.2.1 _ (fun x => l * Real.log (1 + x)) exists_bounded_radical_certificate (T n q - y) (T n v) (c2 _) d0
  rw [d1, d2, (L.2.2.2 n _ _).1, (L.2.2.2 n _ _).2] at e'
  rw [f] at e
  exact (exists_exponential_counting_parameters hl (radical_certificate_nonneg_1 _) (radical_certificate_nonneg_1 _) (norm_dot_product_sq_le _ _)).trans_eq (congrArg ((1 + exists_bounded_radical_certificate (T n q - y)) ^ 2 * ·) (e.trans e').symm)

theorem admissible_weight_of_local_factorization (P : analytic_derivative_condition_16) {Ω : Set (Space_1 (n + 1))} (o : IsOpen Ω) {W : Space_1 (n + 1) → ℝ}
    (h : ∀ q ∈ Ω, ∃ U w, IsOpen U ∧ T n q ∈ U ∧ analytic_weight_condition_2 U w ∧ admissible_weight_3 U w ∧ W =ᶠ[𝓝 q] w ∘ T n) : admissible_weight_1 Ω W := by
  have c := (T n).continuous
  have lift : ∀ U w, analytic_weight_condition_2 U w → analytic_weight_condition_2 (T n ⁻¹' U) (w ∘ T n) := fun U w k =>
    ⟨upper_semicontinuous_on_comp k.1 c, fun q m => (k.2 _ m).imp fun b e => c.continuousAt.eventually e⟩
  have wt : analytic_weight_condition_2 Ω W := by
    refine ⟨upper_semicontinuous_on_of_locally_eq fun q m => ?_, fun q m => ?_⟩ <;> obtain ⟨U, w, logarithmic_error_bound, mU, k, -, e⟩ := h q m
    · exact ⟨_, (logarithmic_error_bound.preimage c).mem_nhds mU, _, (lift U w k).1, e⟩
    · exact ((lift U w k).2 q mU).imp fun b p => (p.and e).mono fun _ u => u.1.trans_eq u.2.symm
  refine (P _ Ω W o wt).1 fun q m ψ s homogeneous_relation_matrix v => ?_
  obtain ⟨U, w, logarithmic_error_bound, mU, k, residue_approximation_of_discrete_norm, e⟩ := h q m
  have p' : admissible_weight_1 (T n ⁻¹' U) (w ∘ T n) := ⟨lift U w k, fun y v H => by
    have := ((P _ U w logarithmic_error_bound k).1 residue_approximation_of_discrete_norm).2 (T n y) (T n v) fun ζ m => by simpa only [mem_preimage, map_add, map_smul] using H ζ m
    simpa only [Function.comp_apply, map_add, map_smul] using this⟩
  exact (P _ _ _ (logarithmic_error_bound.preimage c) (lift U w k)).2 p' q mU ψ s (homogeneous_relation_matrix.congr (e.mono fun x u => congrArg (· - ψ x) u)) v

theorem mul_volume_ball_le_lintegral_of_circle_average (L : analytic_map_measure_condition) {f : ℂ → ℂ} {c : ℂ} {γ e : ℝ} (h_ne_zero_397 : 0 < γ) (e0 : 0 ≤ e) (d : DifferentiableOn ℂ f (ball c √γ)) :
    ENNReal.ofReal (γ * ‖f c‖ ^ 2 * e) ≤ ∫⁻ s in ball c √γ, ENNReal.ofReal (‖f s‖ ^ 2 * e) :=
  scaled_ball_mean_le_integral (u := fun s => ‖f s‖ ^ 2) h_ne_zero_397 e0 (((L 1 (ball (fun _ => c) √γ) isOpen_ball).1 (fun z => f (z 0))
    (d.comp (differentiable_apply 0).differentiableOn fun _ m => (pre c (Real.sqrt_pos.2 h_ne_zero_397)).ge m)).2 _ _ (Real.sqrt_pos.2 h_ne_zero_397) subset_rfl)

theorem prime_quotient_substitution_relations (L : matrix_analyticity_hypothesis) {Ω : Set (Space_1 (n + 1))} {G : Space_1 (n + 1) → ℂ} {F : Space_1 (n + 1) → ℝ} {g : Space_1 n → ℂ} {y : Space_1 n}
    {r l : ℝ} (hl : 1 ≤ l) (hg : ContDiff ℝ ∞ g) (h : ∀ q ∈ Ω, (T n q ∈ ball y r ∧ G =ᶠ[𝓝 q] g ∘ T n ∧
      F =ᶠ[𝓝 q] fun q => (1 + n * r ^ 2) ^ 2 * exists_bounded_radical_certificate fun j => directional_derivative g (T n q) (drop_nonpos_of_zero_direction j)) ∨
        (G =ᶠ[𝓝 q] fun _ => 0) ∧ F =ᶠ[𝓝 q] fun _ => 0) :
    valuation_compatible_subalgebra Ω G F fun q => l * Real.log (1 + exists_bounded_radical_certificate (T n q - y)) := by
  refine ⟨fun q m => ?_, (cont_diff_log_one_add_norm_sq l y).contDiffOn, fun q m => ?_, fun q m => ?_⟩
  · rcases h q m with ⟨-, e, -⟩ | ⟨e, -⟩
    · exact ((hg.comp cont_diff_transform).contDiffAt.congr_of_eventuallyEq e).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt
  · rcases h q m with ⟨-, -, e⟩ | ⟨-, e⟩
    · have c : Continuous fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j) := continuous_dbar_norm_sq_sum hg drop_nonpos_of_zero_direction
      exact ((continuous_const.mul (c.comp (T n).continuous)).continuousAt.congr e.symm).continuousWithinAt
    · exact (continuousAt_const.congr e.symm).continuousWithinAt
  have analytic_at_of_local_condition := fun v => (mul_nonneg_iff_of_pos_left (pow_pos (add_pos_of_pos_of_nonneg one_pos (radical_certificate_nonneg_1 _)) 2)).1
    ((radical_certificate_nonneg_1 _).trans (norm_kronecker_eq_mul L hl y q v))
  rcases h q m with ⟨b, e, f⟩ | ⟨e, f⟩ <;> rw [f.self_of_nhds]
  · refine ⟨mul_nonneg (sq_nonneg _) (radical_certificate_nonneg_1 _), fun v => ⟨analytic_at_of_local_condition v, ?_⟩⟩
    have d : directional_derivative G q v = directional_derivative g (T n q) (T n v) := by rw [directional_derivative, directional_derivative, e.fderiv_eq, fderiv_block_component hg, fderiv_block_component hg, map_smul]
    have a : ‖directional_derivative g (T n q) (T n v)‖ ^ 2 ≤ (exists_bounded_radical_certificate fun j => directional_derivative g (T n q) (drop_nonpos_of_zero_direction j)) * exists_bounded_radical_certificate (T n v) := dist_le_of_approximates_linear _ _
    rw [d]
    refine a.trans ((mul_le_mul_of_nonneg_left ((norm_kronecker_eq_mul L hl y q v).trans (mul_le_mul_of_nonneg_right (norm_sq_mul_pow_le_sum_of_squares b) (analytic_at_of_local_condition v))) (radical_certificate_nonneg_1 _)).trans_eq ?_)
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  · refine ⟨le_rfl, fun v => ⟨analytic_at_of_local_condition v, ?_⟩⟩
    rw [directional_derivative, e.fderiv_eq]
    simp

end DifferentiableMeasure_2
open DifferentiableMeasure_2

theorem real_bound_of_smooth_hypersurface_estimates : SmoothHypersurfaceEstimates → continuous_polynomial_condition := by
  classical
  intro z n Z
  obtain ⟨Ω, root, a, zero_free_polydisc_iff_ring_bifiltration, bounded_complexity_of_uniform_implication, h1, h2⟩ := z.exists_real_pair_transform_of_imaginary_part n Z
  have o := zero_free_polydisc_iff_ring_bifiltration.1
  have eq_zero_of_forall_lie_eq_zero := (T n).continuous
  replace h1 : ∀ q ∈ Ω, (T n q, root q) ∈ Z.homogeneous_system_of_integral_extension ∧ ‖q 0 - root q‖ ≤ 1 := h1
  have cr : ∀ q ∈ Ω, ContinuousAt root q := fun q m => bounded_complexity_of_uniform_implication.continuousOn.continuousAt (o.mem_nhds m)
  have sta_101 : ∀ U t, Z.evaluation_chart_condition U t → ∀ q ∈ Ω, T n q ∈ U → root q = t (T n q) → ∀ᶠ q' in 𝓝 q, root q' = t (T n q') :=
    fun U t s q m u e => by
      have k := (z.local_trivialization_of_constant_fibers n 0 0 Z Fin.elim0).2.1 _ (h1 q m).1 U t s u e.symm
      have : Tendsto (fun q' => (T n q', root q')) (𝓝 q) (𝓝[Z.homogeneous_system_of_integral_extension] (T n q, root q)) := tendsto_nhdsWithin_iff.2
        ⟨eq_zero_of_forall_lie_eq_zero.continuousAt.prodMk (cr q m), eventually_of_mem (o.mem_nhds m) fun q' m' => (h1 q' m').1⟩
      exact (this.eventually k).mono fun _ => Eq.symm
  have gp : ∀ p ∈ Z.homogeneous_system_of_integral_extension, 0 < Z.field_tower_derivation_property_of_uniformity a p.1 := fun p m =>
    pow_pos (div_pos (norm_pos_iff.2 m.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (radical_certificate_nonneg_1 _)) _)) _
  refine ⟨a, fun U t y r sh hU => ⟨2 * (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2)), fun w l g hw hl hg => ?_⟩⟩
  have exists_uniform_valuation_bound_of_is_algebraic : admissible_weight_1 Ω fun q => w (T n q, root q) := admissible_weight_of_local_factorization z.structural_condition_22 o fun q m => by
    have d : Differentiable ℂ fun ξ : Space_1 n => (Fin.cons (q 0) ξ : Space_1 (n + 1)) :=
      Differentiable.finCons (F' := fun _ => ℂ) (differentiable_const _) differentiable_id
    have e : (Fin.cons (q 0) (T n q) : Space_1 (n + 1)) = q := Fin.cons_self_tail q
    have s : Z.evaluation_chart_condition ((fun ξ : Space_1 n => (Fin.cons (q 0) ξ : Space_1 (n + 1))) ⁻¹' Ω) fun ξ => root (Fin.cons (q 0) ξ) :=
      ⟨o.preimage d.continuous, bounded_complexity_of_uniform_implication.comp d.differentiableOn (mapsTo_preimage _ _), fun ξ u => by
        have := (h1 _ u).1
        rwa [tail_cons_1] at this⟩
    have u : T n q ∈ (fun ξ : Space_1 n => (Fin.cons (q 0) ξ : Space_1 (n + 1))) ⁻¹' Ω := mem_preimage.2 (mem_of_eq_of_mem e m)
    exact ⟨_, _, s.1, u, (hw _ _ s).1, (hw _ _ s).2,
      (sta_101 _ _ s q m u (congrArg root e.symm)).mono fun q' p => congrArg (fun x => w (T n q', x)) p⟩
  obtain ⟨G, extend_with_witnesses, period_function_space⟩ : ∃ G : Space_1 (n + 1) → ℂ, (∀ q, root q = t (T n q) → G q = g (T n q)) ∧ ∀ q, root q ≠ t (T n q) → G q = 0 :=
    ⟨fun q => if root q = t (T n q) then g (T n q) else 0, fun _ e => if_pos e, fun _ e => if_neg e⟩
  obtain ⟨F, constraint_indicator_product, fixed_subfield⟩ : ∃ F : Space_1 (n + 1) → ℝ, (∀ q, root q = t (T n q) →
      F q = (1 + n * r ^ 2) ^ 2 * exists_bounded_radical_certificate fun j => directional_derivative g (T n q) (drop_nonpos_of_zero_direction j)) ∧ ∀ q, root q ≠ t (T n q) → F q = 0 :=
    ⟨fun q => if root q = t (T n q) then (1 + n * r ^ 2) ^ 2 * exists_bounded_radical_certificate fun j => directional_derivative g (T n q) (drop_nonpos_of_zero_direction j) else 0,
      fun _ e => if_pos e, fun _ e => if_neg e⟩
  have off : ∀ q, T n q ∉ tsupport g → G q = 0 ∧ F q = 0 := fun q s => by
    by_cases e : root q = t (T n q)
    · have : (exists_bounded_radical_certificate fun j => directional_derivative g (T n q) (drop_nonpos_of_zero_direction j)) = 0 := sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport drop_nonpos_of_zero_direction s
      rw [extend_with_witnesses q e, constraint_indicator_product q e, this, mul_zero]
      exact ⟨image_eq_zero_of_notMem_tsupport s, rfl⟩
    · exact ⟨period_function_space q e, fixed_subfield q e⟩
  have mollify_support_and_fderiv := prime_quotient_substitution_relations z.analytic_matrix_condition_11 (Ω := Ω) (G := G) (F := F) (y := y) (r := r) hl hg.1 fun q m => by
    by_cases s : T n q ∈ tsupport g
    · have b := hg.2.2 s
      have u := hU (ball_subset_closedBall b)
      by_cases e : root q = t (T n q)
      · exact Or.inl ⟨b, (sta_101 U t sh q m u e).mono extend_with_witnesses, (sta_101 U t sh q m u e).mono constraint_indicator_product⟩
      · have c0 : ContinuousAt (fun q => t (T n q)) q :=
          (sh.2.1.continuousOn.continuousAt (sh.1.mem_nhds u)).tendsto.comp eq_zero_of_forall_lie_eq_zero.continuousAt.tendsto
        have c : ContinuousAt (fun q => root q - t (T n q)) q := (cr q m).sub c0
        have k : ∀ᶠ q' in 𝓝 q, root q' ≠ t (T n q') := (c.eventually_ne (sub_ne_zero.2 e)).mono fun _ p => sub_ne_zero.1 p
        exact Or.inr ⟨k.mono period_function_space, k.mono fixed_subfield⟩
    · have k : ∀ᶠ q' in 𝓝 q, T n q' ∉ tsupport g := eq_zero_of_forall_lie_eq_zero.continuousAt.eventually ((isClosed_tsupport g).isOpen_compl.mem_nhds s)
      exact Or.inr ⟨k.mono fun q' p => (off q' p).1, k.mono fun q' p => (off q' p).2⟩
  obtain ⟨H, h_diff_67, pairing_bound_of_geometric_decay⟩ := z.auxiliary_condition_11 _ Ω G F _ _ zero_free_polydisc_iff_ring_bifiltration exists_uniform_valuation_bound_of_is_algebraic mollify_support_and_fderiv
  refine ⟨fun p => H (Fin.cons p.2 p.1), fun U' t' s' => ?_, fun U' t' s' => ?_⟩
  · exact h_diff_67.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) s'.2.1 differentiableOn_id) fun ξ m =>
      (h2 _ (s'.2.2 ξ m) (t' ξ) (by simpa using gp _ (s'.2.2 ξ m))).1
  refine le_trans ?_ (pairing_bound_of_geometric_decay.trans ?_)
  · refine low o (mea_102 o ((mollify_support_and_fderiv.1.continuousOn.sub h_diff_67.continuousOn).norm.pow 2) exists_uniform_valuation_bound_of_is_algebraic.1.1 mollify_support_and_fderiv.2.1.continuousOn) s'.1 fun ξ m => ?_
    have b : ∀ s ∈ ball (t' ξ) √(Z.field_tower_derivation_property_of_uniformity a ξ), (Fin.cons s ξ : Space_1 (n + 1)) ∈ Ω ∧ root (Fin.cons s ξ) = t' ξ := fun s u =>
      h2 (ξ, t' ξ) (s'.2.2 ξ m) s ((Real.lt_sqrt (norm_nonneg _)).1 (mem_ball_iff_norm.1 u))
    have d : DifferentiableOn ℂ (fun s => H (Fin.cons s ξ)) (ball (t' ξ) √(Z.field_tower_derivation_property_of_uniformity a ξ)) :=
      h_diff_67.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) differentiableOn_id (differentiableOn_const ξ)) fun s u => (b s u).1
    have key : ∀ c : ℂ, (t' ξ = t ξ → c = g ξ) → (t' ξ ≠ t ξ → c = 0) → ∃ (c' : ℂ) (ρ : ℝ) (u : ℂ → ENNReal),
        (∀ s ∈ ball c' ρ, (Fin.cons s ξ : Space_1 (n + 1)) ∈ Ω ∧ u s = ENNReal.ofReal (‖G (Fin.cons s ξ) - H (Fin.cons s ξ)‖ ^ 2 *
          Real.exp (-(w (T n (Fin.cons s ξ), root (Fin.cons s ξ)) + l * Real.log (1 + exists_bounded_radical_certificate (T n (Fin.cons s ξ) - y)))))) ∧
        ENNReal.ofReal (Z.field_tower_derivation_property_of_uniformity a ξ * ‖c - H (Fin.cons (t' ξ) ξ)‖ ^ 2 * Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + exists_bounded_radical_certificate (ξ - y))))) ≤
          ∫⁻ s in ball c' ρ, u s := fun c c1 c0 => by
      have k := mul_volume_ball_le_lintegral_of_circle_average z.analytic_measure_law (f := fun s => c - H (Fin.cons s ξ)) (c := t' ξ) (γ := Z.field_tower_derivation_property_of_uniformity a ξ) (gp (ξ, t' ξ) (s'.2.2 ξ m))
        (Real.exp_nonneg (-(w (ξ, t' ξ) + l * Real.log (1 + exists_bounded_radical_certificate (ξ - y))))) (d.const_sub c)
      refine ⟨_, _, _, fun s u => ⟨(b s u).1, ?_⟩, k⟩
      have g1 := extend_with_witnesses (Fin.cons s ξ)
      have symmetric_shear_conjugation := period_function_space (Fin.cons s ξ)
      rw [tail_cons_1, (b s u).2] at g1 symmetric_shear_conjugation
      have h_loc_16674 : G (Fin.cons s ξ) = c := (em (t' ξ = t ξ)).elim (fun e => (g1 e).trans (c1 e).symm) fun e => (symmetric_shear_conjugation e).trans (c0 e).symm
      simp only [tail_cons_1, (b s u).2, h_loc_16674]
    exact key _ (fun e => if_pos e) fun e => if_neg e
  · have k : paired_integrals_eq_diagonal Ω F ((fun q => w (T n q, root q)) + fun q => l * Real.log (1 + exists_bounded_radical_certificate (T n q - y))) ≤
        (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2) : NNReal) *
          paired_integrals_eq_diagonal (ball y r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j)) fun ξ => w (ξ, t ξ) + coordinate_pow_mem_of_homogeneous_system l y (ξ, t ξ) := by
      refine up o isOpen_ball (c := t) fun q m pair_eq_code_of_equality => ?_
      have f1 : F q ≠ 0 := fun e => pair_eq_code_of_equality (by simp only [e, zero_mul, ENNReal.ofReal_zero])
      have e : root q = t (T n q) := by_contra fun e => f1 (fixed_subfield q e)
      refine ⟨hg.2.2 (by_contra fun s => f1 (off q s).2), (congrArg (fun x => ‖q 0 - x‖) e).symm.trans_le (h1 q m).2, le_of_eq ?_⟩
      show ENNReal.ofReal (F q * Real.exp (-(w (T n q, root q) + l * Real.log (1 + exists_bounded_radical_certificate (T n q - y))))) =
        ENNReal.ofReal ((1 + n * r ^ 2) ^ 2) * ENNReal.ofReal ((exists_bounded_radical_certificate fun j => directional_derivative g (T n q) (drop_nonpos_of_zero_direction j)) *
          Real.exp (-(w (T n q, t (T n q)) + l * Real.log (1 + exists_bounded_radical_certificate (T n q - y)))))
      rw [constraint_indicator_product q e, e, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    refine (mul_le_mul' le_rfl k).trans_eq ?_
    rw [← mul_assoc]
    exact congrArg (· * _) (ENNReal.coe_mul 2 _).symm

end ProjectiveVarieties_1
