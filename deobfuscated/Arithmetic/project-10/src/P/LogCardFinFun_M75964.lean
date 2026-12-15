module

public import P.ExistsLargeParameterThreshold_M43134
public import P.WeightedFamilyApply_M29626
public import P.GeodesicFunctionalEstimate_M09981

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct_1
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : FiniteFamilyData B} {ε γ₀ G : ℝ} {R : Set double_block_equiv}
  (F : Flat) (hD : D.Num_100 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ R)

def siegel_transform_1 (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, indicator_difference_mem hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.kronecker_mul_vec_apply_1 j), indicator_difference_mem hR _⟩) fun j => ⟨D.tripotent_period_estimate j, coordinate_mem_1 hD hc hR j⟩))

theorem val_siegel_transform (y : V → R) : Subtype.val ∘ siegel_transform_1 hD hc hR y = D.extend_block_coordinates (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_edge_functional_bound (hG : 0 < G) (ψ : LabelledConfigurationFunctional (R ⊕ D.J) B G) {F' : MonotoneTensorFunctional (R ⊕ D.J)} (hF' : ψ.edge_embedding_compatible F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.exi_108 .inl).I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // ind_103 D h = b} => Sum.map (siegel_transform_1 hD hc hR y) id (to_homogeneous_elimination_data D h)) +
        ∑ j, F'.d (.inr j) (.inl (cube_term hD hc hR t (.inr j))) := by
  refine (sum_le_sum fun b _ => ψ.functional_le_add_sum_dist hG hF' b
    (fun h : {h // ind_103 D h = b} => Sum.map (siegel_transform_1 hD hc hR y) id (to_homogeneous_elimination_data D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, add_right_inj]
  refine (Fintype.sum_fiberwise (ind_103 D) fun h =>
    F'.d (Sum.map (siegel_transform_1 hD hc hR y) id (to_homogeneous_elimination_data D h)) (.inl (cube_term hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type, sum_eq_zero, zero_add]
  · rfl
  · exact fun a _ => F'.dist_self_1 _

include hD in
theorem tensor_bound_le_weighted_sum (t : D.J → Set.Icc (0 : ℝ) 1) : tensor_functional_bound_1 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [← sum_fiberwise univ D.indexed_value]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {ArithmeticCompatibility auxiliary_matrix_minor : Type} {Dc : D.J → Type} [Fintype ArithmeticCompatibility] [Nonempty ArithmeticCompatibility] [Fintype auxiliary_matrix_minor] [Nonempty auxiliary_matrix_minor]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem siegel_family_log_bound (hG : 0 < G) {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (homogeneous_pred : Real.log (Fintype.card ArithmeticCompatibility) = lam) (hM : Real.log (Fintype.card auxiliary_matrix_minor) = M) (hκ : κ ≤ lam) (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.sum_nat_abs_coeff_le j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (h_loc_3483 : ∀ j, ρ + lam * (D.sum_nat_abs_coeff_le j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : LabelledConfigurationFunctional (R ⊕ D.J) B G) (hψ : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val Sum.inl) : ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) + M * ∑ j, D.sum_nat_abs_coeff_le j +
        ((ψ.exi_108 .inl).val T y + lam * ∑ b, exists_large_parameter_threshold hD hc hR (ψ.exi_108 .inl) t b) - κ * tensor_functional_bound_1 D (fun j => t j) -
        ρ * ∑ j, (D.sum_nat_abs_coeff_le j + lam) ≤ ψ.val (extend_by_product D ArithmeticCompatibility auxiliary_matrix_minor Dc T) (Sum.map (siegel_transform_1 hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.exists_log_value_representation hG
  have h_le_6593 : 0 ≤ lam := homogeneous_pred ▸ Real.log_natCast_nonneg _
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : double_block_equiv) q := fun p q => by
    have com_102 : F'.exi_108 Sum.inl = F.toMonotoneTensorFunctional.exi_108 Subtype.val :=
      MonotoneTensorFunctional.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← MonotoneTensorFunctional.pullback_distance, com_102, MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist]
  have h_loc_7251 : ∀ j, ∃ t : Set.Icc (0 : ℝ) 1,
      M * D.sum_nat_abs_coeff_le j + t * ((lam - κ) * D.γ j) - (ρ * D.sum_nat_abs_coeff_le j + lam * ρ) +
        lam * F'.d (.inr j) (.inl (cube_term hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (siegel_transform_1 hD hc hR y (.inr (.inr (.inl j))))) (.inr j) * Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (siegel_transform_1 hD hc hR y (.inr (.inr (.inr j))))) * M := fun j => by
    refine geodesic_functional_estimate F' _ _ _ (fun t => .inl (cube_term hD hc hR (fun _ => t) (.inr j))) (hD.coefficient_list_length_pos j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg j)) hρ.le h_le_6593 (h_loc_3483 j)
    rw [hd, hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_, (dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using h_loc_7251
  refine ⟨t, le_trans ?_ (edge_compatible_siegel_bound D ArithmeticCompatibility auxiliary_matrix_minor Dc hG ψ hF' h0 _)⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have h2 := mul_le_mul_of_nonneg_left (sum_edge_functional_bound hD hc hR hG ψ hF' y t) h_le_6593
  have h3 := mul_le_mul_of_nonneg_left (tensor_bound_le_weighted_sum hD t) (sub_nonneg.2 hκ)
  have e1 : ∑ j, (M * D.sum_nat_abs_coeff_le j + t j * ((lam - κ) * D.γ j) - (ρ * D.sum_nat_abs_coeff_le j + lam * ρ) +
      lam * F'.d (.inr j) (.inl (cube_term hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j, D.sum_nat_abs_coeff_le j + (lam - κ) * ∑ j, t j * D.γ j - ρ * ∑ j, (D.sum_nat_abs_coeff_le j + lam) +
        lam * ∑ j, F'.d (.inr j) (.inl (cube_term hD hc hR t (.inr j))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show cube_term hD hc hR (fun _ => t j) (.inr j) = cube_term hD hc hR t (.inr j) from rfl]
    ring
  have e2 : (ψ.exi_108 .inl).val T y = ψ.val T fun v => Sum.map (siegel_transform_1 hD hc hR y) id (.inl (.inl v)) := rfl
  rw [e1] at h1
  simp only [exists_large_parameter_threshold, tensor_functional_bound_1, sum_sub_distrib] at h3 ⊢
  rw [homogeneous_pred, hM, e2]
  simp only [Sum.map_inl, Sum.map_inr, id] at h1 h2 ⊢
  linarith

theorem exists_window_dimensions (hD : D.Num_100 ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.sum_nat_abs_coeff_le j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧ ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.sum_nat_abs_coeff_le j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.sum_nat_abs_coeff_le j := by
  have exh_100 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := eventually_all.2 fun j => exh_100.eventually_ge_atTop (ρ + lam * (D.sum_nat_abs_coeff_le j / (4 * ρ) + 1 / 2))
  obtain ⟨m, hm0, hm1, par_101⟩ := ((eventually_gt_atTop 0).and (h1.and (eventually_exists_nat_log_in_interval hρ))).exists
  choose d hd using fun j => par_101 ((lam - κ) * D.γ j / D.sum_nat_abs_coeff_le j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg j)) (hD.coefficient_list_length_pos j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section finite_permutation_filtration_bound
variable {n : ℕ} (u : B → (Fin n → Z × ArithmeticCompatibility) → Fin n → W) (θ : B → (Fin n → Z × ArithmeticCompatibility) → ℚ)
  (φ : D.J → (∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) → ℚ) (x₀ : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p)

private theorem log_card_fin_fun (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem sum_scale_eq : ∑ b, (finite_index_data_of_minor u θ φ x₀).prime_measure_scale_estimate b =
    n * (Real.log (Fintype.card ArithmeticCompatibility) * ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) + Real.log (Fintype.card auxiliary_matrix_minor) * ∑ j, D.sum_nat_abs_coeff_le j) := by
  have h1 : Real.log (Fintype.card (finite_index_data_of_minor u θ φ x₀).ArithmeticCompatibility) = n * Real.log (Fintype.card ArithmeticCompatibility) := log_card_fin_fun ..
  have h2 : Real.log (Fintype.card (finite_index_data_of_minor u θ φ x₀).auxiliary_matrix_minor) = n * Real.log (Fintype.card auxiliary_matrix_minor) := log_card_fin_fun ..
  simp only [FiniteIndexData_1.prime_measure_scale_estimate, h1, h2, sum_add_distrib, ← mul_sum, sum_fiberwise]
  ring

theorem window_cardinality_estimate (hD : D.Num_100 ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card auxiliary_matrix_minor) + (Real.log (Fintype.card ArithmeticCompatibility) - κ) * D.γ j / D.sum_nat_abs_coeff_le j) (i : D.C) :
    κ * n * D.component_weight i ≤ (finite_index_data_of_minor u θ φ x₀).etale_solution_of_coarsening i := by
  have h1 : Real.log (Fintype.card (finite_index_data_of_minor u θ φ x₀).ArithmeticCompatibility) = n * Real.log (Fintype.card ArithmeticCompatibility) := log_card_fin_fun ..
  have h2 : Real.log (Fintype.card (finite_index_data_of_minor u θ φ x₀).auxiliary_matrix_minor) = n * Real.log (Fintype.card auxiliary_matrix_minor) := log_card_fin_fun ..
  have h3 : ∀ j, Real.log (Fintype.card ((finite_index_data_of_minor u θ φ x₀).Dc j)) = n * Real.log (Fintype.card (Dc j)) :=
    fun j => log_card_fin_fun ..
  simp only [FiniteIndexData_1.etale_solution_of_coarsening, h1, h2, h3, FiniteFamilyData.component_weight, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4 := mul_le_mul_of_nonneg_left (ha j) (hD.coefficient_list_length_pos j).le
  rw [mul_add, mul_div_cancel₀ _ (hD.coefficient_list_length_pos j).ne'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end finite_permutation_filtration_bound

theorem family_le_half_support_integral (y : V → double_block_equiv) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → exists_bounded_integer_arrays y) :
    F.g (Subtype.val ∘ y') ≤ Flat.half_support_integral y := by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => h.elim u, zero_div]
    exact half_support_integral_nonneg y
  · exact (F.functional_le_half_support_integral _).trans (half_support_integral_mono _ _ fun v => (y' v).2)

theorem uniform_valuation_estimate_1 {T : Inv_100 B Z W V X} {y : V → double_block_equiv} (h0 : T ≠ 0) (hy : 0 < Flat.half_support_integral y) (hD : D.Num_100 ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ exists_bounded_integer_arrays y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y)),
      SmallRangeSequence F (fun b => convexHull ℝ (D.block_position_set (fun j => t j) b)) ψ →
        e₀ + κ * tensor_functional_bound_1 D (fun j => t j) ≤ ψ.val T (block_index_1 y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : FiniteIndexData_1 D (Fin n → Z) (Fin n → W), t.partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic n) ≠ 0 ∧ (∀ i, κ * n * D.component_weight i ≤ t.etale_solution_of_coarsening i) ∧
      ∑ b, t.prime_measure_scale_estimate b + n * (e₀ - ε') ≤ F.val (is_term_eval_section (t.partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic n)) (D.extend_block_coordinates y)) := by
  have hc : Convex ℝ (exists_bounded_integer_arrays y) := convex_convexHull _ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    have := not_nonempty_iff.1 hV
    exact hy.ne' ((half_support_integral_eq_of_range y (fun _ : V => 0) (by simp only [Set.range_eq_empty])).trans (half_support_integral_const 0))
  obtain ⟨l₀, hl₀⟩ := small_range_convex_hull F hD hc hR hγ hy T (block_index_1 y) hκ (by positivity : 0 < ε' / 3) h
  have exh_100 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨l, hlo_200, level_ne_one, exc_100⟩ :=
    ((eventually_gt_atTop 0).and ((exh_100.eventually_ge_atTop κ).and (exh_100.eventually_ge_atTop l₀))).exists
  replace level_ne_one : κ ≤ Real.log l := level_ne_one
  replace exc_100 : l₀ ≤ Real.log l := exc_100
  have hsum : 0 ≤ ∑ j, (D.sum_nat_abs_coeff_le j + Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.coefficient_list_length_pos j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ, hρ, h_arg_9514⟩ : ∃ ρ > 0, ρ * ∑ j, (D.sum_nat_abs_coeff_le j + Real.log l) ≤ ε' / 3 := by
    refine ⟨ε' / 3 / (∑ j, (D.sum_nat_abs_coeff_le j + Real.log l) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm0, hm, d, hd⟩ := exists_window_dimensions hD level_ne_one hρ
  have : NeZero l := ⟨hlo_200.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : ∀ j, NeZero (d j) := fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hle⟩ := weighted_configuration_estimate F.toMonotoneTensorFunctional Subtype.val hy (family_le_half_support_integral F y) (block_index_1 y v₀)
    (extend_by_product_ne_zero D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (siegel_transform_1 hD hc hR (block_index_1 y)) id)
    (Real.log l * ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) + Real.log m * ∑ j, D.sum_nat_abs_coeff_le j + (e₀ - ε')) fun n u θ φ hn hφ eva_108 => by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 eva_108
      have heq := family_evaluation_comparison T (siegel_transform_1 hD hc hR (block_index_1 y)) u θ hφ x₀
      have hact : (finite_index_data_of_minor u θ φ x₀).partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic n) ≠ 0 := fun h => hx₀ (by rw [heq, h]; rfl)
      have h1 := hcon n hn _ hact (window_cardinality_estimate u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.toMonotoneTensorFunctional.weighted_pullback_factorization Sum.inl _ _ (fun _ _ => 1) (coordinate_elimination_family u θ φ x₀)
        (fun z => by rw [prod_const_one, one_mul, heq]) _).trans ?_
      rw [sum_scale_eq, Fintype.card_fin, Fintype.card_fin, ← mul_add] at h1
      have mat_106 := val_siegel_transform hD hc hR (block_index_1 y)
      exact (congrArg (fun p => F.val (is_term_eval_section _ p)) mat_106).trans_le h1.le
  obtain ⟨t, ht⟩ := siegel_family_log_bound F hD hc hR (ArithmeticCompatibility := Fin l) (auxiliary_matrix_minor := Fin m) (Dc := fun j => Fin (d j)) hy h0
    (block_index_1 y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) level_ne_one hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ' : (ψ.exi_108 Sum.inl).edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id := fun S y' => hψ S y'
  have h1 := hl₀ t _ hψ'
  have h2 := mul_le_mul_of_nonneg_right exc_100 (sum_nonneg fun b (_ : b ∈ univ) => parameter_threshold_nonneg F hD hc hR hγ hψ' t b)
  linarith

theorem span_power_reindex (T : Inv_100 B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.exists_uniform_valuation_bound_of_is_algebraic q).exists_uniform_valuation_bound_of_is_algebraic n z w x = T.exists_uniform_valuation_bound_of_is_algebraic (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [Inv_100.exists_uniform_valuation_bound_of_is_algebraic]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

theorem span_power_bound_ne_zero {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.exists_uniform_valuation_bound_of_is_algebraic n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => siegel_pow_ne_zero hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)

end Ari_102.FiniteConfigurations.FiniteProduct_1
