import P.AdjointOrbitApproximation_M31225
import P.NaturalScalarFamilyCondition_M31695
import P.AnalyticAtMatrixOf_M58825

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.ProjectiveVarieties_1
open Matrix Complex MvPolynomial Filter Topology
open SiegelGeometry is_admissible_matrix SiegelGeometry.finite_place_chordal_distance_properties.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}

def IsSymplecticLatticeComparison (M : ℕ) (P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ) : Set (W g r) := {w | ∃ T, Bou_100 w T ∧ eval (is_admissible_matrix.co M T) P = 0}

theorem Bou_100.eq (h1 : coefficientNorm_1) (exi_119 : exists_action_period_matrix_bound) {w : W g r} {ε : ℝ} (c : PeriodGrowthBounds ε w.1) {T T'} (h : Bou_100 w T) (h' : Bou_100 w T') : T' = T := by
  rw [← ((exi_119 g r).1 T h.1).1, ← ((exi_119 g r).1 T' h'.1).1, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2,
    eq_of_valuation_equality h1 h.2.1.1 h'.2.1.1 (exists_field_with_factorial_unit h1 c h.2.1 h'.2.1.2)]

theorem mab_100 {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : ∀ᶠ T' in 𝓝 T, T'ᵀ = T' → T' ∈ theta_coordinate_value_pow_four_transform g r :=
  ((((continuous_id.matrix_submatrix (Fin.castAdd r) (Fin.castAdd r)).matrix_map continuous_im).tendsto T).eventually
    (eventually_neg_scaled_affine_pos_def h.2.2)).mono fun _ k s => ⟨s, IsSymm.submatrix s _, k ((IsSymm.submatrix s _).map _)⟩

theorem analytic_at_matrix_transform (evr_100 : vector_submodule_of_matrix) (P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ) {α : Type} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {F : α → WittCoordinateLift (g + r)} {x : α} (hF : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x) (h : F x ∈ theta_coordinate_value_pow_four_transform g r) :
    AnalyticAt ℂ (fun y => eval (is_admissible_matrix.co M (F y)) P) x :=
  (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp (f := fun y => is_admissible_matrix.co M (F y)) (analyticAt_pi_iff.2 fun _ =>
    (((evr_100 g r).1 _ h).2.2.1 _).comp (f := fun y i j => F y i j) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hF i)))

theorem exists_homogeneous_transform {𝒯} (b : ThetaMonodromyCriterion g r M 𝒯) {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) {P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) : ∃ P' : MvPolynomial (is_admissible_complex_matrix g r M) ℂ, P'.IsHomogeneous e ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
      arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r → (eval (is_admissible_matrix.co M (arithmeticAction_1 γ.1 T)) P' = 0 ↔ eval (is_admissible_matrix.co M T) P = 0) := by
  obtain ⟨n, n0, H⟩ := b.mono
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  refine ⟨aeval (fun k => C (ζ k)⁻¹ * X (k.1, π k.1 k.2)) P, by
    simpa using hP.aeval _ fun k => (isHomogeneous_X ℂ _).C_mul _, fun T hT hT' => ?_⟩
  obtain ⟨s, -, hs⟩ := H T hT
  obtain ⟨c, hc⟩ := (b.off _ hT').2 none
  have s0 : s ≠ 0 := fun e => hc (by simpa [e] using hs (none, (π none).symm c))
  rw [← mul_eq_zero_iff_left (b := eval _ P) (pow_ne_zero e s0), ← exists_polynomial_of_unit_derivative hP, aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁,
    aeval_eq_eval]
  refine Eq.congr_left (congrArg (eval · P) (funext fun k => ?_))
  have : ζ k ≠ 0 := fun e => by simpa [e, n0.ne'] using z k
  simp only [map_mul, eval_C, eval_X, aeval_eq_eval, hs, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem bounded_along_line_of_two_points {w u : W g r} {T} {a b : ℝ} (n : a ≠ b) (h : Bou_100 (w + a • u) T) (h' : Bou_100 (w + b • u) T) (s : ℝ) :
    Bou_100 (w + s • u) T := by
  have k : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {x y : V}, x + a • y = x + b • y → y = 0 := fun e =>
    (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 (by rw [sub_smul, add_left_cancel e, sub_self])
  have shifted_commutator_sandwich_eq_zero := k (h.2.2.1.symm.trans h'.2.2.1)
  have mul_106 := k (Matrix.map_injective ofReal_injective (h.2.2.2.symm.trans h'.2.2.2))
  have e : ∀ c : ℝ, complex_of_rooted_direction_system (local_component_lifting T) * (w + c • u).1 = (w + c • u).1 * complex_of_rooted_direction_system (local_component_lifting T) ↔
      complex_of_rooted_direction_system (local_component_lifting T) * w.1 - w.1 * complex_of_rooted_direction_system (local_component_lifting T) + c • (complex_of_rooted_direction_system (local_component_lifting T) * u.1 - u.1 * complex_of_rooted_direction_system (local_component_lifting T)) = 0 := fun c => by
    rw [← sub_eq_zero]
    refine Eq.congr_left ?_
    simp only [Prod.fst_add, Prod.smul_fst, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := k (((e a).1 h.2.1.2).trans ((e b).1 h'.2.1.2).symm)
  exact ⟨h.1, ⟨h.1.2, (e s).2 (by simpa [ad_mul_vec_eq_inclusion_mul_ad_mul_projection] using (e a).1 h.2.1.2)⟩, by simpa [shifted_commutator_sandwich_eq_zero] using h.2.2.1, by
    simpa [mul_106] using h.2.2.2⟩

variable (f : finite_place_chordal_distance_properties.Frame) (exi_119 : exists_action_period_matrix_bound) (evr_100 : vector_submodule_of_matrix) (h_arg_3059 : PolynomialMatrix_4.analytic_number_field_principle)
include f exi_119 evr_100 h_arg_3059

theorem segment_mem_of_local {P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ} {w u : W g r} {ε : ℝ} (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, PeriodGrowthBounds ε (w + s • u).1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ s' in 𝓝 s, w + s' • u ∈ IsSymplecticLatticeComparison M P) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ IsSymplecticLatticeComparison M P := by
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image (f := fun s : ℝ =>
    ((Fintype.card (power_series_order_ideal g) : ℝ) - ((w.1 + s • u.1) * (w.1 + s • u.1)).trace) / (2 * ε))
    ((continuous_const.sub (Continuous.matrix_trace (by fun_prop))).div_const _).continuousOn
  let Φ : ℝ × WittCoordinateLift g → WittCoordinateLift (g + r) := fun p => field_range_le_of_ratios_generate p.2 (w + p.1 • u).2.1 (exists_nonzero_twisted_power_sum (w + p.1 • u).2.2)
  have h_loc_22668 : Continuous Φ := (exi_119 g r).2.2.2.2.2.1.comp (f := fun p : ℝ × WittCoordinateLift g => (p.2, (w + p.1 • u).2.1,
    exists_nonzero_twisted_power_sum (w + p.1 • u).2.2)) (continuous_snd.prodMk (Continuous.prodMk (by fun_prop)
      (Continuous.matrix_map (by fun_prop) continuous_ofReal)))
  have cm : Continuous (exists_invertible_matrix_of_embeddings (G := g + r)) := continuous_matrix fun i j => continuous_apply _
  have K := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (exists_finite_valuation_cover_2 f.coefficient_norm_4 b)).inter_right
    (isClosed_eq h_loc_22668.matrix_transpose h_loc_22668)).image (f := fun p => Sum.elim (fun _ : Unit => (p.1 : ℂ)) (zpow_mul_mem_padic_int_iff (Φ p)))
    (continuous_pi (by
      rintro (_ | q)
      exacts [continuous_ofReal.comp continuous_fst, h_loc_22668.matrix_elem _ _]))
  refine exists_generators_with_coordinate_ratios (Z := {s | w + s • u ∈ IsSymplecticLatticeComparison M P}) (fun s _ H => ?_) hs h
  refine (compact_analytic_limit h_arg_3059 (.inl ()) (U := {x | exists_invertible_matrix_of_embeddings x ∈ theta_coordinate_value_pow_four_transform g r}) (f := fun x => eval (is_admissible_matrix.co M (exists_invertible_matrix_of_embeddings x)) P) (symplectic_normal_form_condition w u) K ?_
    (H.mono ?_)).mono fun s' ⟨x, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ => ⟨_, (equations_iff_inverse_and_ad_intertwining f.coefficient_norm_4 exi_119 w u s' x1).1 (deformed_anticommutator ▸ cubic_parameter_bound), delta_le_initial_mul_pow_two⟩
  · rintro _ ⟨p, hp, rfl⟩
    have m : Φ p ∈ theta_coordinate_value_pow_four_transform g r := ⟨hp.2, by convert hp.1.2.1; ext; simp [Φ, field_range_le_of_ratios_generate]⟩
    exact ⟨analytic_at_matrix_transform evr_100 P (fun i j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Adj_101 (g + r) => ℂ)
      (.inr (i, j))).analyticAt _) m,
      ((cm.tendsto' _ (Φ p) rfl).eventually (mab_100 m)).mono fun y hy z => hy z.2.1⟩
  · rintro s' ⟨⟨T, h1, h2⟩, h3⟩
    have h4 := Set.Ioo_subset_Icc_self h3
    have e : Φ (s', local_component_lifting T) = T := by
      simp only [Φ, ← h1.2.2.1, ← h1.2.2.2]; exact ((exi_119 g r).1 T h1.1).1
    refine ⟨_, ⟨(s', local_component_lifting T), ⟨⟨h4, h1.1.2, le_trans ((le_div_iff₀' (by linarith [(c s' h4).1])).2
      (mul_assoc 2 ε _ ▸ (c s' h4).norm_sq_mul_pow_le_sum_of_squares f.coefficient_norm_4 h1.2.1)) (hb ⟨s', h4, rfl⟩)⟩, by
        show (Φ (s', local_component_lifting T))ᵀ = Φ (s', local_component_lifting T)
        rw [e]; exact h1.1.1⟩, rfl⟩, rfl, ?_⟩
    beta_reduce
    rw [e]
    exact ⟨(equations_iff_inverse_and_ad_intertwining f.coefficient_norm_4 exi_119 w u s' h1.1).2 h1, h2⟩

attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images

omit exi_119 in
theorem homogeneous_polynomial_window_estimate (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (cn : period_matrix_condition) {R : ℕ} (lv : Ari_100 6 g M) (exists_common_period_mod_ideal : rep_top_eq_smul g r M R) (A : PolynomialMatrix_4.Num_100 g M R) {𝒯}
    (b : ThetaMonodromyCriterion g r M 𝒯) {P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R) {w u : W g r}
    (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, PeriodGrowthBounds 1 (w + s • u).1 ∧ (∀ i j, |(w + s • u).1 i j| ≤ R) ∧
      (∀ i j, |(w + s • u).2.1 i j| ≤ R) ∧ ∀ i j, |(w + s • u).2.2 i j| ≤ R) {Q : ℕ} (hQ : PolynomialMatrix_4.E 14 R ≤ Q)
    (h : ∀ k : ℕ, k ≤ Q * Q → w + (k / (Q * Q : ℕ) : ℝ) • u ∈ IsSymplecticLatticeComparison M P) : ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ IsSymplecticLatticeComparison M P := by
  classical
  have exi_119 := l.continuous_group_condition
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds A
  obtain ⟨Γ, g1, g2⟩ := exists_ring_model_of_galois_rat_func f l.group_field_condition exi_119 (A.mono (PolynomialMatrix_4.le_expansion 1 R)) (PolynomialMatrix_4.exists_alg_hom_of_relations 1 ((Nat.le_add_left r g).trans exists_common_period_mod_ideal.2))
  rw [PolynomialMatrix_4.exp_iterate_add] at g1
  obtain ⟨C, hC, c1⟩ : ∃ C, C = PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images (Fintype.card Unit + 40) (R + 2 + Fintype.card Unit + PolynomialMatrix_4.E 9 R) ∧
      Γ.card * C ≤ Q := ⟨_, rfl, le_trans (PolynomialMatrix_4.con_101 (k := 13) hR ((PolynomialMatrix_4.Le.measure_singleton_eq_zero g1).mul fun h =>
    (PolynomialMatrix_4.refinement_mono_left (by simp) _).trans (PolynomialMatrix_4.matrix_diff_mono 98 (PolynomialMatrix_4.con_101 (k := 12) hR (by
      rw [Fintype.card_unit]; have := PolynomialMatrix_4.le_expansion 12 R; have := PolynomialMatrix_4.up (k := 12) (le_refl (PolynomialMatrix_4.E 9 R)); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))))) hQ⟩
  have has_maximal_galois_displacement : 0 < Q := lt_of_lt_of_le (show 0 < 65536 by norm_num) ((hR.E 14).mono hQ)
  have entry_condition : 0 < Q * Q := Nat.mul_pos has_maximal_galois_displacement has_maximal_galois_displacement
  obtain ⟨N, hN⟩ : ∃ N, N = Q * Q := ⟨_, rfl⟩
  rw [← hN] at h entry_condition
  have is_compatible_lie_extension : (0 : ℝ) < N := Nat.cast_pos.2 entry_condition
  have I : ∀ k : ℕ, k ≤ N → (k / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg k.cast_nonneg is_compatible_lie_extension.le, div_le_one_of_le₀ (Nat.cast_le.2 hk) is_compatible_lie_extension.le⟩
  choose! T t1 t2 using h
  choose! γ a1 a2 a3 using fun k (hk : k ≤ N) => g2 (T k) (t1 k hk).1 (by
    have shifted_commutator_sandwich_eq_zero := (c _ (I k hk)).1.norm_sq_mul_pow_le_sum_of_squares f.coefficient_norm_4 (t1 k hk).2.1
    have mul_106 := (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _
      fun i _ => finite_span_pow_mul_and_finrank_le (c _ (I k hk)).2.1 (c _ (I k hk)).2.1 i i))
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := ((f.coefficient_norm_4 g).1 _ (t1 k hk).1.2).2.2.1.posSemidef.trace_nonneg
    rw [nsmul_eq_mul, Finset.card_univ] at mul_106
    refine le_trans ?_ ((add_le_add_right mul_106 (Fintype.card (power_series_order_ideal g))).trans (PolynomialMatrix_4.le_of_iterate_bound hR (by
      simp only [Fintype.card_sum, Fintype.card_fin]; have := le_refl R; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)))
    exact le_trans (by linarith! [ad_mul_vec_eq_inclusion_mul_ad_mul_projection]) (shifted_commutator_sandwich_eq_zero.trans_eq (sub_eq_add_neg _ _)))
    (fun i j => (t1 k hk).2.2.1 ▸ PolynomialMatrix_4.le_iterated_bound 1 ((c _ (I k hk)).2.2.1 i j))
    fun i j => (t1 k hk).2.2.2 ▸ PolynomialMatrix_4.le_iterated_bound 1 ((c _ (I k hk)).2.2.2 i j)
  obtain ⟨δ, -, hδ⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.range (N + 1)) (t := Γ)
    (f := γ) (n := C * Q) (fun k hk => a1 k (Finset.mem_range_succ_iff.1 hk)) (by
      rw [Finset.card_range, hN, ← mul_assoc]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ c1))
  generalize hS : (Finset.range (N + 1)).filter (γ · = δ) = S at hδ
  replace hS : ∀ k ∈ S, k ≤ N ∧ laurent_series_compatible δ ∧ witt_coordinate_lift_condition (arithmeticAction_1 δ.1 (T k)) := fun k hk => by
    obtain ⟨x, rfl⟩ := Finset.mem_filter.1 (hS ▸ hk)
    have := Finset.mem_range_succ_iff.1 x
    exact ⟨this, a2 k this, a3 k this⟩
  obtain ⟨k₀, com_109⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hδ)
  have i := (hS _ com_109).2.1
  by_cases inj : Set.InjOn (fun k => arithmeticAction_1 δ.1 (T k)) S
  swap
  · simp only [Set.InjOn, not_forall] at inj
    obtain ⟨k, hk, k', hk', e, n⟩ := inj
    have := congrArg (arithmeticAction_1 δ⁻¹.1) e
    rw [inverse_action_action G l i (t1 k (hS k hk).1).1, inverse_action_action G l i (t1 k' (hS k' hk').1).1] at this
    exact fun s _ => ⟨_, bounded_along_line_of_two_points (by simpa [div_left_inj' is_compatible_lie_extension.ne'] using n) (t1 k (hS k hk).1)
      (this ▸ t1 k' (hS k' hk').1) s, t2 k (hS k hk).1⟩
  obtain ⟨w', u', mv⟩ := move f l.group_field_condition exi_119 i w ((N : ℝ)⁻¹ • u)
  simp only [smul_smul, ← div_eq_mul_inv] at mv
  obtain ⟨P', p1, p2⟩ := exists_homogeneous_transform b i hP
  have back : ∀ (s : ℝ), ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, BlockNormalFormConditions w' u' s T' → ∃ T₀, T' = arithmeticAction_1 δ.1 T₀ ∧ Bou_100 (w + (s / N) • u) T₀ :=
    fun s T' m q => by
      have m' := matrix_action_mem_of_maps_le G l (admissible_inv l i) m
      have e := inverse_action_action G l (admissible_inv l i) m
      rw [inv_inv] at e
      exact ⟨_, e.symm, (mv s _ m').1 (e.symm ▸ (equations_iff_inverse_and_ad_intertwining f.coefficient_norm_4 exi_119 _ _ s m).1 q)⟩
  choose! κ h_mem_1338 h_le_5430 using fun p (hp : p ∈ S.image fun k => arithmeticAction_1 δ.1 (T k)) => Finset.mem_image.1 hp
  obtain ⟨p, -, p', hp, T', d, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, -, ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, polynomial_comparison⟩ := cn g M lv r R exists_common_period_mod_ideal R 2 Unit
    {F : MvPolynomial (Adj_101 (g + r)) ℂ // F.totalDegree ≤ 3 ∧ ∀ y, BlockNormalFormConditions w' u' (y (.inl ())) (exists_invertible_matrix_of_embeddings y) → eval y F = 0} Unit N _
    (fun p _ => κ p) (fun _ => P') (·.1) two_pos (Nat.one_le_cast.2 entry_condition) (fun _ => ⟨⟨e, he, p1⟩, fun _ => trivial⟩)
    (fun F => F.2.1.trans (le_trans (by norm_num) hR)) (fun p hp => by
      obtain ⟨x, -, y⟩ := hS _ (h_mem_1338 p hp)
      have q := (equations_iff_inverse_and_ad_intertwining f.coefficient_norm_4 exi_119 _ _ _ y.1).2 ((mv _ _ (t1 _ x).1).2 (t1 _ x))
      have q' := (p2 _ (t1 _ x).1 y.1).2 (t2 _ x)
      rw [h_le_5430 p hp] at y q q'
      exact ⟨⟨y.1, p, y, fun i j => by simp⟩, fun _ => q', fun F => F.2.2 _ q, fun _ => by simpa using x⟩) (by
      rw [Finset.card_image_of_injOn inj, ← hC, hN, one_div, Nat.cast_mul, ← sq,
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) two_ne_zero]
      exact_mod_cast hδ)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, BlockNormalFormConditions w' u' (d t ()) (T' t) := fun t ht =>
    symplectic_normal_form_condition w' u' (Sum.elim (d t) (zpow_mul_mem_padic_int_iff (T' t))) fun F a b => (polynomial_comparison t ht).2 ⟨F, a, b⟩
  have d0 : d 0 () = ((κ p' : ℝ) : ℂ) := congrFun mul_pow_add_sq_le ()
  have x := I _ (hS _ (h_mem_1338 p' hp)).1
  have := analytic_at_orbit_coordinates (p := fun y => ∃ T₁ ∈ theta_coordinate_value_pow_four_transform g r, BlockNormalFormConditions w' u' y T₁ ∧ eval (is_admissible_matrix.co M T₁) P' = 0) ((r2 ()).analyticAt B) d0
    (eventually_of_mem B fun t ht => ⟨_, r1.2 t ht, q t ht, (polynomial_comparison t ht).1 ()⟩) fun H => determinant_product_equations_of_fintype (by
      have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
      have e := ((r2 ()).analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected o H map_zeta_ratio_inv_action
      obtain ⟨T₀, e0, frame_residual⟩ := back _ _ (r1.2 0 o) (d0 ▸ q 0 o)
      obtain ⟨T₁, e1, mixed_anticommutator_eq_scaled_delta⟩ := back _ _ (r1.2 z map_zeta_ratio_inv_action) ((show d z () = _ from e.trans d0) ▸ q z map_zeta_ratio_inv_action)
      rw [← add_le_mul_add_div, e0, e1, Bou_100.eq f.coefficient_norm_4 exi_119 (c _ x).1 frame_residual mixed_anticommutator_eq_scaled_delta])
  refine segment_mem_of_local f exi_119 evr_100 h_arg_3059 (fun s hs => (c s hs).1) x ((((continuous_mul_const (N : ℝ)).tendsto' _ _
    (div_mul_cancel₀ _ is_compatible_lie_extension.ne')).eventually this).mono fun s ⟨T₁, m, q, y⟩ => ?_)
  obtain ⟨T₀, rfl, frame_residual⟩ := back _ _ m q
  rw [mul_div_cancel_right₀ _ is_compatible_lie_extension.ne'] at frame_residual
  exact ⟨_, frame_residual, (p2 _ frame_residual.1 m).1 y⟩

end differentiable_function_integral_estimate.ProjectiveVarieties_1
