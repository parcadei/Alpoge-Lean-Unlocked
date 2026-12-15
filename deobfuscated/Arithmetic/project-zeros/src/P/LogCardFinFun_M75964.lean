module

public import P.ExistsLargeParameterThreshold_M43134
public import P.WeightedFamilyApply_M29626
public import P.GeodesicFunctionalEstimate_M09981

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteProduct_1
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : FiniteFamilyData B} {ε γ₀ G : ℝ} {R : Set double_block_equiv}
  (F : Flat) (hD : D.Num_100 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ R)

def siegel_transform_1 (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, indicator_difference_mem hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.kronecker_mul_vec_apply_1 j), indicator_difference_mem hR _⟩) fun j => ⟨D.tripotent_period_estimate j, coordinate_mem_1 hD hc hR j⟩))

theorem val_siegel_transform (y : V → R) : Subtype.val ∘ siegel_transform_1 hD hc hR y = D.extend_block_coordinates (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_edge_functional_bound (hG : 0 < G) (ψ : LabelledConfigurationFunctional (R ⊕ D.J) B G) {F' : MonotoneTensorFunctional (R ⊕ D.J)}
    (hF' : ψ.edge_embedding_compatible F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.exi_108 .inl).I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // ind_103 D h = b} => Sum.map (siegel_transform_1 hD hc hR y) id (to_homogeneous_elimination_data D h)) +
        ∑ j, F'.d (.inr j) (.inl (cube_term hD hc hR t (.inr j))) := by
  let f : finite_index_type_2 D → R ⊕ D.J := fun h => Sum.map (siegel_transform_1 hD hc hR y) id (to_homogeneous_elimination_data D h)
  let g : finite_index_type_2 D → R ⊕ D.J := fun h => .inl (cube_term hD hc hR t h)
  have key : ∀ b, ((ψ.exi_108 .inl).I b fun h : {h // ind_103 D h = b} => cube_term hD hc hR t h) ≤
      (ψ.I b fun h : {h // ind_103 D h = b} => f h) + ∑ h : {h // ind_103 D h = b}, F'.d (f h) (g h) :=
    fun b => le_of_eq_of_le rfl
      (ψ.functional_le_add_sum_dist hG hF' b (fun h : {h // ind_103 D h = b} => f h) fun h => g h)
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_add_distrib, Fintype.sum_fiberwise (ind_103 D) fun h => F'.d (f h) (g h),
    Fintype.sum_sum_type]
  simp [f, g, to_homogeneous_elimination_data, siegel_transform_1, cube_term, valuation_transfer_of_weights, MonotoneTensorFunctional.dist_self_1]

include hD in
theorem tensor_bound_le_weighted_sum (t : D.J → Set.Icc (0 : ℝ) 1) :
    tensor_functional_bound_1 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [tensor_functional_bound_1, ← Finset.sum_fiberwise univ D.indexed_value fun j => (t j : ℝ) * D.γ j]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {ArithmeticCompatibility auxiliary_matrix_minor : Type} {Dc : D.J → Type} [Fintype ArithmeticCompatibility] [Nonempty ArithmeticCompatibility] [Fintype auxiliary_matrix_minor] [Nonempty auxiliary_matrix_minor]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem siegel_family_log_bound (hG : 0 < G) {T : Inv_100 B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (homogeneous_pred : Real.log (Fintype.card ArithmeticCompatibility) = lam) (hM : Real.log (Fintype.card auxiliary_matrix_minor) = M) (hκ : κ ≤ lam)
    (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.sum_nat_abs_coeff_le j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (h_loc_3483 : ∀ j, ρ + lam * (D.sum_nat_abs_coeff_le j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : LabelledConfigurationFunctional (R ⊕ D.J) B G) (hψ : ψ.edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val Sum.inl) :
    ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) + M * ∑ j, D.sum_nat_abs_coeff_le j +
        ((ψ.exi_108 .inl).val T y + lam * ∑ b, exists_large_parameter_threshold hD hc hR (ψ.exi_108 .inl) t b) -
        κ * tensor_functional_bound_1 D (fun j => t j) -
        ρ * ∑ j, (D.sum_nat_abs_coeff_le j + lam) ≤ ψ.val (extend_by_product D ArithmeticCompatibility auxiliary_matrix_minor Dc T) (Sum.map (siegel_transform_1 hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.exists_log_value_representation hG
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : double_block_equiv) q := fun p q => by
    rw [← MonotoneTensorFunctional.pullback_distance F' Sum.inl p q, show F'.exi_108 Sum.inl = F.exi_108 Subtype.val from
      MonotoneTensorFunctional.ext (funext fun x => by
        rcases x with ⟨V', X', T', y'⟩
        exact (hF' T' (Sum.inl ∘ y')).symm.trans (hψ T' y')), MonotoneTensorFunctional.pullback_distance, F.distance_eq_dist]
  have hl : 0 ≤ lam := by rw [← homogeneous_pred]; exact Real.log_natCast_nonneg _
  choose t ht using fun j => geodesic_functional_estimate F' (.inl (siegel_transform_1 hD hc hR y (.inr (.inr (.inl j))))) (.inr j)
    (.inl (siegel_transform_1 hD hc hR y (.inr (.inr (.inr j)))))
    (fun s => .inl ⟨D.map_of_equiv_add_smul j s, hc.lineMap_mem (indicator_difference_mem hR _) (coordinate_mem_1 hD hc hR j) s.2⟩)
    (hD.coefficient_list_length_pos j) (hd _ _) (fun s => ⟨(hd _ _).trans ((dist_left_lineMap _ _ _).trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; rfl)), (hd _ _).trans
      ((dist_lineMap_right _ _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]; rfl))⟩)
    hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg j)) hρ.le hl (h_loc_3483 j)
  refine ⟨t, ?_⟩
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have hobj := edge_compatible_siegel_bound D ArithmeticCompatibility auxiliary_matrix_minor Dc hG ψ hF' h0 (Sum.map (siegel_transform_1 hD hc hR y) id)
  have homogeneous_component_mem_move := sum_edge_functional_bound hD hc hR hG ψ hF' y t
  have h_loc_20176 := mul_le_mul_of_nonneg_left (tensor_bound_le_weighted_sum hD t) (sub_nonneg.2 hκ)
  rw [homogeneous_pred, hM] at hobj
  simp only [exists_large_parameter_threshold, tensor_functional_bound_1, cube_term, valuation_transfer_of_weights, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm _ (lam - κ)]
    at hsum hobj homogeneous_component_mem_move h_loc_20176 ⊢
  have e : (ψ.exi_108 .inl).val T y = ψ.val T fun v => .inl (siegel_transform_1 hD hc hR y (.inl v)) := rfl
  linarith [mul_le_mul_of_nonneg_left homogeneous_component_mem_move hl]

theorem exists_window_dimensions (hD : D.Num_100 ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.sum_nat_abs_coeff_le j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧
      ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.sum_nat_abs_coeff_le j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.sum_nat_abs_coeff_le j := by
  have exh_100 : ∀ c : ℝ, ∀ᶠ m : ℕ in atTop, c ≤ Real.log m := fun c =>
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  obtain ⟨m, hm0, hm1, par_101⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun j =>
    exh_100 (ρ + lam * (D.sum_nat_abs_coeff_le j / (4 * ρ) + 1 / 2))).and (eventually_exists_nat_log_in_interval hρ))).exists
  choose d hd using fun j => par_101 ((lam - κ) * D.γ j / D.sum_nat_abs_coeff_le j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.gamma_nonneg j)) (hD.coefficient_list_length_pos j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section finite_permutation_filtration_bound
variable {n : ℕ} (u : B → (Fin n → Z × ArithmeticCompatibility) → Fin n → W) (θ : B → (Fin n → Z × ArithmeticCompatibility) → ℚ)
  (φ : D.J → (∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p) → ℚ) (x₀ : ∀ p, Fin n → elimination_data_family D ArithmeticCompatibility auxiliary_matrix_minor Dc X p)

private theorem log_card_fin_fun (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem sum_scale_eq : ∑ b, (finite_index_data_of_minor u θ φ x₀).prime_measure_scale_estimate b =
    n * (Real.log (Fintype.card ArithmeticCompatibility) * ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) +
      Real.log (Fintype.card auxiliary_matrix_minor) * ∑ j, D.sum_nat_abs_coeff_le j) := by
  have h : ∀ b, (finite_index_data_of_minor u θ φ x₀).prime_measure_scale_estimate b = n * (Real.log (Fintype.card ArithmeticCompatibility) * witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) +
      Real.log (Fintype.card auxiliary_matrix_minor) * ∑ j with D.indexed_value j = b, D.sum_nat_abs_coeff_le j) := fun b => by
    dsimp only [FiniteIndexData_1.prime_measure_scale_estimate, finite_index_data_of_minor]
    rw [log_card_fin_fun, log_card_fin_fun]; ring
  rw [sum_congr rfl fun b _ => h b, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    Finset.sum_fiberwise]

theorem window_cardinality_estimate (hD : D.Num_100 ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card auxiliary_matrix_minor) + (Real.log (Fintype.card ArithmeticCompatibility) - κ) * D.γ j / D.sum_nat_abs_coeff_le j) (i : D.C) :
    κ * n * D.component_weight i ≤ (finite_index_data_of_minor u θ φ x₀).etale_solution_of_coarsening i := by
  dsimp only [FiniteIndexData_1.etale_solution_of_coarsening, finite_index_data_of_minor]
  rw [log_card_fin_fun, log_card_fin_fun, FiniteFamilyData.component_weight, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [log_card_fin_fun]
  have hL := hD.coefficient_list_length_pos j
  have h1 : D.sum_nat_abs_coeff_le j * Real.log (Fintype.card (Dc j)) ≤
      D.sum_nat_abs_coeff_le j * Real.log (Fintype.card auxiliary_matrix_minor) + (Real.log (Fintype.card ArithmeticCompatibility) - κ) * D.γ j := by
    have := mul_le_mul_of_nonneg_left (ha j) hL.le
    rwa [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hL.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

end finite_permutation_filtration_bound

theorem family_le_half_support_integral (y : V → double_block_equiv) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → exists_bounded_integer_arrays y) :
    F.g (Subtype.val ∘ y') ≤ Flat.half_support_integral y := by
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => isEmptyElim u, zero_div]
    exact half_support_integral_nonneg y
  · refine (F.functional_le_half_support_integral _).trans ?_
    have hb := (Set.finite_range y).isBounded
    rw [half_support_integral_eq_range, half_support_integral_eq_range, ← width_convex_hull hb]
    exact bounded_set_bound_mono (by rintro _ ⟨v, rfl⟩; exact (y' v).2) (isBounded_convexHull.2 hb)

theorem uniform_valuation_estimate_1 {T : Inv_100 B Z W V X} {y : V → double_block_equiv} (h0 : T ≠ 0) (hy : 0 < Flat.half_support_integral y)
    (hD : D.Num_100 ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ exists_bounded_integer_arrays y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : LabelledConfigurationFunctional (exists_bounded_integer_arrays y) B (Flat.half_support_integral y)),
      SmallRangeSequence F (fun b => convexHull ℝ (D.block_position_set (fun j => t j) b)) ψ →
        e₀ + κ * tensor_functional_bound_1 D (fun j => t j) ≤ ψ.val T (block_index_1 y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : FiniteIndexData_1 D (Fin n → Z) (Fin n → W), t.partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic n) ≠ 0 ∧
      (∀ i, κ * n * D.component_weight i ≤ t.etale_solution_of_coarsening i) ∧
      ∑ b, t.prime_measure_scale_estimate b + n * (e₀ - ε') ≤ F.val (is_term_eval_section (t.partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic n)) (D.extend_block_coordinates y)) := by
  have hc : Convex ℝ (exists_bounded_integer_arrays y) := convex_convexHull ℝ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra eva_108
    rw [not_nonempty_iff] at eva_108
    have : Flat.half_support_integral y = 0 := by simp [Flat.half_support_integral]
    linarith
  obtain ⟨l₀, hl₀⟩ :=
    small_range_convex_hull F hD hc hR hγ hy T (block_index_1 y) hκ (by positivity : (0 : ℝ) < ε' / 3) h
  obtain ⟨l, hlo_200, hl⟩ := ((eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ (l₀ : ℝ)))).exists
  obtain ⟨h_le_598, h_arg_975⟩ : κ ≤ Real.log l ∧ (l₀ : ℝ) ≤ Real.log l := max_le_iff.1 hl
  obtain ⟨ρ, hρ, h_mem_1920⟩ :=
    exists_pos_mul_lt (by positivity : (0 : ℝ) < ε' / 3) (∑ j, (D.sum_nat_abs_coeff_le j + Real.log l))
  obtain ⟨m, hm0, hm, d, hd⟩ := exists_window_dimensions hD h_le_598 hρ
  have : Nonempty (Fin l) := ⟨⟨0, hlo_200⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have : ∀ j, Nonempty (Fin (d j)) := fun j => ⟨⟨0, (hd j).1⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, com_102⟩ := weighted_configuration_estimate F.toMonotoneTensorFunctional Subtype.val hy
    (fun V' _ _ y' => family_le_half_support_integral F y V' y') (block_index_1 y v₀)
    (extend_by_product_ne_zero D (Fin l) (Fin m) (fun j => Fin (d j)) h0)
    (Sum.map (siegel_transform_1 hD hc hR (block_index_1 y)) id)
    (Real.log l * ∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) + Real.log m * ∑ j, D.sum_nat_abs_coeff_le j + (e₀ - ε')) (by
      intro n u θ φ hn hφ eva_108
      obtain ⟨x₀, -⟩ := Function.ne_iff.1 eva_108
      rw [funext (family_evaluation_comparison T (siegel_transform_1 hD hc hR (block_index_1 y)) u θ hφ x₀)] at eva_108 ⊢
      refine ((F.weighted_pullback_factorization Sum.inl _ ((finite_index_data_of_minor u θ φ x₀).partial_assignment_value (T.exists_uniform_valuation_bound_of_is_algebraic n)) (fun _ _ => 1)
        (coordinate_elimination_family u θ φ x₀) (fun z => by simp) _).trans_eq (congrArg (fun p => F.val (is_term_eval_section _ p))
        (val_siegel_transform hD hc hR (block_index_1 y)))).trans ((hcon n hn (finite_index_data_of_minor u θ φ x₀)
        (fun h => eva_108 (by rw [h]; rfl)) fun i => window_cardinality_estimate u θ φ x₀ hD
        (fun j => by simpa only [Fintype.card_fin] using (hd j).2.2) i).le.trans_eq ?_)
      rw [sum_scale_eq]
      simp only [Fintype.card_fin]
      ring)
  have ring_hom_ext_of_surjective_mod : (ψ.exi_108 Sum.inl).edge_embedding_compatible F.toMonotoneTensorFunctional Subtype.val id := fun S z => hψ S z
  obtain ⟨t, ht⟩ := siegel_family_log_bound F hD hc hR hy h0 (block_index_1 y) (ArithmeticCompatibility := Fin l) (auxiliary_matrix_minor := Fin m)
    (Dc := fun j => Fin (d j)) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) h_le_598 hρ
    (fun j => by rw [Fintype.card_fin]; exact (hd j).2.1) hm ψ hψ
  linarith [hl₀ t (ψ.exi_108 Sum.inl) ring_hom_ext_of_surjective_mod, mul_le_mul_of_nonneg_right h_arg_975
    (sum_nonneg fun b (_ : b ∈ univ) => parameter_threshold_nonneg F hD hc hR hγ ring_hom_ext_of_surjective_mod t b)]

theorem span_power_reindex (T : Inv_100 B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.exists_uniform_valuation_bound_of_is_algebraic q).exists_uniform_valuation_bound_of_is_algebraic n z w x = T.exists_uniform_valuation_bound_of_is_algebraic (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [Inv_100.exists_uniform_valuation_bound_of_is_algebraic]
  rw [← (finProdFinEquiv (m := n) (n := q)).prod_comp, Fintype.prod_prod_type]
  simp

end Ari_102.FiniteConfigurations.FiniteProduct_1
