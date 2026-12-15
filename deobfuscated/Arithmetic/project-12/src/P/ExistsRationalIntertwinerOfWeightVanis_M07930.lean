import P.ValuationOfDirectionalDifference_M66214

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : RootedValuationFamily D B T}
local notation "ι" => algebraMap K F
def exists_rational_intertwiner_of_weight_vanishing (a b : K) : Fin 4 → K := ![a - b, a, b, 0]
def exists_unique_adic_variable_lift (δ : F → F) (r : K) (i : Fin 4) : F := exists_rational_intertwiner_of_weight_vanishing (δ (ι 1)) (δ (ι r)) i
variable (D u) in
def tendsto_padic_of_pow_dvd_sub (a b : K) (δ : F → F) : Set F :=
  (⋃ m, Set.image2 (· / ·) {x | x ∈ tendsto_coeff_sum_smul (a⁻¹ • D) (derivation_bound_of_galois m u) (derivation_bound_of_galois m fun i => ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i)) (derivation_bound_of_galois m (exists_unique_adic_variable_lift δ (b / a))) δ}
    {x | x ∈ tendsto_coeff_sum_smul (a⁻¹ • D) (derivation_bound_of_galois m u) (derivation_bound_of_galois m fun i => ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i)) (derivation_bound_of_galois m (exists_unique_adic_variable_lift δ (b / a))) δ}) ∪
  ⋃ q : Fin 4 × Fin 4, {zero_free_polydisc_iff_ring_bifiltration D u (fun i => ι (exists_rational_intertwiner_of_weight_vanishing a b i)) q.1 q.2, u q.1 / u q.2, ι 2, ι (exists_rational_intertwiner_of_weight_vanishing a b q.1 - exists_rational_intertwiner_of_weight_vanishing a b q.2)}
theorem finite_padic_exceptional_set (a b : K) (δ : F → F) : (tendsto_padic_of_pow_dvd_sub D u a b δ).Finite :=
  (Set.finite_iUnion fun _ => (List.finite_toSet _).image2 _ (List.finite_toSet _)).union
    (Set.finite_iUnion fun _ => Set.toFinite _)
theorem log_deriv_smul (c : K) (g : F) : exists_integral_adjoint_separator (c • D) g = ι c * exists_integral_adjoint_separator D g := by
  rw [exists_integral_adjoint_separator, exists_integral_adjoint_separator, Derivation.smul_apply, Algebra.smul_def, mul_div_assoc]
theorem gram_form_smul (c : K) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum (c • D) δ q g h = ι c ^ 2 * gram_form_eq_quadratic_of_sum D δ q g h := by
  simp only [gram_form_eq_quadratic_of_sum, log_deriv_smul, sec_103, symbol, Derivation.smul_apply, Algebra.smul_def]; ring
theorem map_rational_intertwiner (a b : K) : ∀ i, exists_rational_intertwiner_of_weight_vanishing (ι a) (ι b) i = ι (exists_rational_intertwiner_of_weight_vanishing a b i) :=
  exists_admissible_scale_index (map_sub _ _ _).symm rfl rfl (map_zero _).symm
theorem pair_eq_log_deriv_div (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : mul_vec_mem_valuation_ring D u i j = exists_integral_adjoint_separator D (u i / u j) := (adjoint_order_div (hu i) (hu j)).symm
theorem exists_edge_of_equal_weights (N : ∀ i, u i ≠ 0) (hB : ∀ i, u i ∈ B) (definable_coordinate_bounds : ∀ e i j, u i / u j ∈ IsTerm C e) (e : DualDerivationBasis C) {i j : Fin 4} (c : K)
    (hT : exists_integral_adjoint_separator D (u i / u j) - ι c ∈ IsTerm C e) (a : W C e (u i) = W C e (u j)) :
    (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (W C e (exists_integral_adjoint_separator D (u i / u j) - ι c)) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, evr_100, -, def_100, -, auxiliary_height_bound⟩
  · have : ∀ i, D (u i) / u i ∈ R := fun i => by
      rw [div_eq_mul_inv]; exact mul_mem (r2 _ (r1 _ (hB i)).1).1 (r1 _ (hB i)).2
    rw [adjoint_order_div (N i) (N j)]
    exact (r2 _ (sub_mem (sub_mem (this i) (this j)) (R.algebraMap_mem c))).2.2.2
  · have k : v (u i / u j) = 1 := valuation_linear_fraction_eq_one evr_100 (div_ne_zero (N i) (N j)) (by
      rw [← (auxiliary_height_bound _ (definable_coordinate_bounds e i j)).1, map_div₀, a, div_self (valuation_pos_of_ne_zero _ (N j)).ne', order_one_of_is_big_o])
    have := smul_derivation_mem_valuation_subring evr_100 def_100 1 _ k.le
    rw [one_smul] at this
    rw [(auxiliary_height_bound _ hT).1, exists_integral_adjoint_separator, div_eq_mul_inv (D _)]
    exact (valuation_le_one_iff_nonneg evr_100).1 (sub_mem (mul_mem this (exists_inverse_with_denominator_1 k)) (algebra_map_mem_valuation_subring evr_100 c))

theorem galois_padic_limit_estimate [IsAlgClosed K] [CharZero K] (s : LevelSeven_1.Com_101 D u) (f : four_integer_conditions K u fun _ e => e = 0 ∨ 7 ≤ e) {a b : K}
    (hB : ∀ m, u m ∈ B ∧ intertwining_condition (a⁻¹ • D) (derivation_bound_of_galois m u) ∈ B) (hT : ∀ δ q, tendsto_padic_of_pow_dvd_sub D u a b δ ⊆ T δ q) {l : K → K}
    (hl : ∀ x d c, (C.S x).δ d (ι c) = ι (l c)) (mv : ∃ e : DualDerivationBasis C, TranslatedFrame u (C.S e.1))
    (not_countable_image_ball : ∀ e m, WeightedIrreducibilityBounds u m (W C e) → AffineRelationSystem u m (W C e)) {L : Γ} (h_loc_19327 : L ≠ 0) (h_loc_18633 : sum_109 L = 0)
    (hL : ∀ x, PeriodIsogenyData u (C.S x).wei_121 → (∀ i j, i ≠ j → (C.S x).wei_121 (exists_integral_adjoint_separator D (u i / u j)) = L) ∧
      (C.S x).wei_121 (recursive_weight_bound D u) ≤ (C.S x).wei_121 2 * L ∧ ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
        (C.S x).wei_121 (gram_form_eq_quadratic_of_sum D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2)
    {e0 : DualDerivationBasis C} {v : Valuation F Γ} (wed_100 : directional_valuation_condition_1 (C.S e0.1) (C.q e0.1 e0.2) (IsTerm C e0) e0.2 v) (v0 : v (u 0) < n746359 v u)
    (va : v (u 1) = v (u 3) → v (exists_integral_adjoint_separator D (u 1 / u 3) - ι a) < 1) (vb : v (u 2) = v (u 3) → v (exists_integral_adjoint_separator D (u 2 / u 3) - ι b) < 1) :
    ∃ E θ η t, ScaledDerivationConditions E u θ η C t := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → Fin 4 → F, ∀ i j, p i j = exists_integral_adjoint_separator D (u i / u j) - ι (exists_rational_intertwiner_of_weight_vanishing a b i - exists_rational_intertwiner_of_weight_vanishing a b j) := ⟨_, fun _ _ => rfl⟩
  have hp' : ∀ i j, p i j = zero_free_polydisc_iff_ring_bifiltration D u (fun i => ι (exists_rational_intertwiner_of_weight_vanishing a b i)) i j := fun i j => by rw [hp, zero_free_polydisc_iff_ring_bifiltration, pair_eq_log_deriv_div s.ne, map_sub]
  have tm : ∀ e i j, p i j ∈ IsTerm C e ∧ u i / u j ∈ IsTerm C e ∧ ι 2 ∈ IsTerm C e ∧ ι (exists_rational_intertwiner_of_weight_vanishing a b i - exists_rational_intertwiner_of_weight_vanishing a b j) ∈ IsTerm C e :=
    fun e i j => ⟨hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inl (hp' i j)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inl rfl)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inl rfl))⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inr rfl))⟩))⟩
  have N : UnitRatioConditions u C := ⟨s.ne, fun e i j => (tm e i j).2.1, not_countable_image_ball, mv⟩
  have two : ∀ x, (C.S x).wei_121 2 = (C.S C.root).wei_121 2 := fun x => by
    simpa only [map_ofNat] using eq_of_valuation_sub_lt_one C 2 (fun e => (tm e 0 0).2.2.1) C.root x
  have t0 := (valuation_pos_of_ne_zero (C.S C.root).wei_121 (two_ne_zero (α := F))).ne'
  have option_elim_comp_1 := fun j => maximizer_of_ratio_comparison (j := j) s.ne fun i j => (wed_100.2.2.2.2 _ (N.definable_coordinate_bounds e0 i j)).2
  have s0 : WeightedIrreducibilityBounds u 0 (W C e0) := (valuation_le_coordinate_bound _ _ _).lt_of_ne fun z => v0.ne (option_elim_comp_1 0 z)
  have zero_dependent_over_transport : AffineRelationSystem u 0 v := fun i hi => option_elim_comp_1 i (not_countable_image_ball e0 0 s0 i hi)
  have co : ∀ i j k, p i k - p i j = p j k := fun i j k => by simp only [hp', zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring]; ring
  have pa : ∀ I J : Fin 4 → Fin 4, (∀ m, I m ≠ m ∧ J m ≠ m) → v (p (I 0) (J 0)) < 1 →
      (∀ m, p (I m) (J m) = p (I 0) (J 0) ∨ p (I 0) (J 0) - p (I m) (J m) = recursive_weight_bound D u) →
      ∀ x m, AffineRelationSystem u m (C.S x).wei_121 → (C.S x).wei_121 (p (I m) (J m)) ≤ (C.S C.root).wei_121 2 * L := fun I J h1 h2 h3 => by
    have r : ∀ e m, AffineRelationSystem u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (W C e (p (I m) (J m))) := fun e m o => by
      rw [hp]
      exact exists_edge_of_equal_weights s.ne (fun i => (hB i).1) N.definable_coordinate_bounds e _ (hp _ _ ▸ (tm e _ _).1) ((o _ (h1 m).1).trans (o _ (h1 m).2).symm)
    refine ((N.local_sq_error_cutoff_estimate (fun m => p (I m) (J m)) (p (I 0) (J 0)) (mul_ne_zero t0 h_loc_19327)
      (by rw [mul_103 t0 h_loc_19327, h_loc_18633, (C.S _).sum_compl_eq_zero_1, add_zero]) (fun e m => ⟨(tm e _ _).1, (tm e _ _).1⟩) (fun x m c k => ?_)
      (fun e m c => r e m (not_countable_image_ball e m c)) fun e c => r e 0 (c.projective_chart_valuation_estimate 0)).resolve_right fun k => ?_).2
    · rcases h3 m with z | z
      · simp only [z] at k ⊢; exact sta_101 (k.elim id id)
      · have g := (hL x c).2.1
        rw [two, ← z] at g
        rw [Valuation.map_sub_swap]
        exact g.trans_lt (k.elim (fun y => y.trans_eq ((C.S x).wei_121.map_eq_of_sub_lt (g.trans_lt y)).symm) id)
    · exact h2.ne (valuation_linear_fraction_eq_one wed_100.1 (k e0 0 s0).1 ((wed_100.2.2.2.2 _ (tm e0 _ _).1).1.symm.trans (k e0 0 s0).2))
  have v1 : v (p 1 3) < 1 := by
    rw [hp, show exists_rational_intertwiner_of_weight_vanishing a b 1 - exists_rational_intertwiner_of_weight_vanishing a b 3 = a from sub_zero a]; exact va ((zero_dependent_over_transport 1 (by decide)).trans (zero_dependent_over_transport 3 (by decide)).symm)
  have v2 : v (p 2 3) < 1 := by
    rw [hp, show exists_rational_intertwiner_of_weight_vanishing a b 2 - exists_rational_intertwiner_of_weight_vanishing a b 3 = b from sub_zero b]; exact vb ((zero_dependent_over_transport 2 (by decide)).trans (zero_dependent_over_transport 3 (by decide)).symm)
  have eg : p 2 3 - p 1 0 = recursive_weight_bound D u := by
    simp only [hp', zero_free_polydisc_iff_ring_bifiltration, recursive_weight_bound, ← pair_eq_log_deriv_div s.ne, mul_vec_mem_valuation_ring, map_sub, map_zero, exists_rational_intertwiner_of_weight_vanishing,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h_loc_561 : p 2 1 - p 3 0 = recursive_weight_bound D u := by linear_combination eg - co 2 1 3 + co 1 3 0
  have bracket_quadratic_form_le := pa ![2, 2, 1, 1] ![3, 3, 0, 0] (by decide) v2 (exists_admissible_scale_index (Or.inl rfl) (Or.inl rfl) (Or.inr eg) (Or.inr eg))
  have definable_formula_exists_arrays := pa ![2, 3, 3, 2] ![1, 0, 0, 1] (by decide) ((congrArg v (show p 2 1 = p 2 3 - p 1 3 by
    linear_combination -co 2 1 3)).trans_lt
    (v.map_sub_lt v2 v1)) (exists_admissible_scale_index (Or.inl rfl) (Or.inr h_loc_561) (Or.inr h_loc_561) (Or.inl rfl))
  have pp : ∀ x i j, (C.S x).wei_121 (u i) = n746359 (C.S x).wei_121 u → (C.S x).wei_121 (u j) = n746359 (C.S x).wei_121 u →
      (C.S x).wei_121 (p i j) ≤ (C.S C.root).wei_121 2 * L := fun x i j hi hj => by
    obtain ⟨m, o, m1, dot_product_singleton_words⟩ : ∃ m, AffineRelationSystem u m (C.S x).wei_121 ∧ i ≠ m ∧ j ≠ m := by
      rcases isogeny_or_irreducibility (C.S x).wei_121 u with c | ⟨m, c⟩
      · exact ((by decide : ∀ i j : Fin 4, ∃ m, i ≠ m ∧ j ≠ m) i j).imp fun m z => ⟨c.projective_chart_valuation_estimate m, z⟩
      · exact ⟨m, (not_countable_image_ball ⟨x, (N.differentiable_on_fderiv_apply x).some⟩ m (c.exi_145 _)).up, fun z => c.ne (z ▸ hi), fun z => c.ne (z ▸ hj)⟩
    have tendsto_inv_pow_at_top_zero : ∀ i, (C.S x).wei_121 (p i i) ≤ (C.S C.root).wei_121 2 * L := fun i => by rw [← co i i i, sub_self, map_zero]; exact zero_le'
    have tr : ∀ {i j k}, (C.S x).wei_121 (p i j) ≤ (C.S C.root).wei_121 2 * L → (C.S x).wei_121 (p i k) ≤ (C.S C.root).wei_121 2 * L →
        (C.S x).wei_121 (p j k) ≤ (C.S C.root).wei_121 2 * L := fun {i j k} c c' => by
      rw [← co i j k]; exact (C.S x).wei_121.map_sub_le c' c
    have key : ∀ m, AffineRelationSystem u m (C.S x).wei_121 → ∀ i, i ≠ m → (C.S x).wei_121 (p (derivation_bound_of_galois m id 2) i) ≤ (C.S C.root).wei_121 2 * L :=
      exists_admissible_scale_index (fun o => exists_admissible_scale_index (fun z => (z rfl).elim) (fun _ => definable_formula_exists_arrays x 0 o) (fun _ => tendsto_inv_pow_at_top_zero 2) fun _ => bracket_quadratic_form_le x 0 o)
        (fun o => exists_admissible_scale_index (fun _ => definable_formula_exists_arrays x 1 o) (fun z => (z rfl).elim) (fun _ => tr (bracket_quadratic_form_le x 1 o) (tendsto_inv_pow_at_top_zero 2)) fun _ => tendsto_inv_pow_at_top_zero 3)
        (fun o => exists_admissible_scale_index (fun _ => tendsto_inv_pow_at_top_zero 0) (fun _ => tr (bracket_quadratic_form_le x 2 o) (tendsto_inv_pow_at_top_zero 1)) (fun z => (z rfl).elim)
          fun _ => tr (definable_formula_exists_arrays x 2 o) (tendsto_inv_pow_at_top_zero 3))
        fun o => exists_admissible_scale_index (fun _ => bracket_quadratic_form_le x 3 o) (fun _ => tendsto_inv_pow_at_top_zero 1) (fun _ => tr (definable_formula_exists_arrays x 3 o) (tendsto_inv_pow_at_top_zero 2)) fun z => (z rfl).elim
    exact tr (key m o i m1) (key m o j dot_product_singleton_words)
  have sz : ∀ x i j, i ≠ j → (C.S x).wei_121 (ι (exists_rational_intertwiner_of_weight_vanishing a b i - exists_rational_intertwiner_of_weight_vanishing a b j)) = L := fun x i j c => by
    obtain ⟨e, m⟩ := mv
    have k := (hL _ (N.bounded_doubled_coordinates m)).1 i j c
    have k' := (pp _ i j (N.bounded_doubled_coordinates m i) (N.bounded_doubled_coordinates m j)).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 h_loc_19327) ValueGroupArithmetic.ae_smul_norm_le_of_kernel_ne_zero)
    rw [hp, Valuation.map_sub_swap, ← k] at k'
    rw [eq_of_valuation_sub_lt_one C _ (fun e => (tm e i j).2.2.2) e.1 x, (C.S e.1).wei_121.map_eq_of_sub_lt k', k]
  have uniform_bound_self_adjoint_integral_matrix : ∀ x, (C.S x).wei_121 (ι a⁻¹) = L⁻¹ := fun x => by
    rw [map_inv₀, map_inv₀, ← sz x 1 3 (by decide), show exists_rational_intertwiner_of_weight_vanishing a b 1 - exists_rational_intertwiner_of_weight_vanishing a b 3 = a from sub_zero a]
  have a0 : a ≠ 0 := fun z => inv_ne_zero h_loc_19327 (by rw [← uniform_bound_self_adjoint_integral_matrix C.root, z]; simp)
  have ta : ∀ i, ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i) = ι a⁻¹ * ι (exists_rational_intertwiner_of_weight_vanishing a b i) := fun i => by
    rw [← map_mul]
    exact congrArg ι (exists_admissible_scale_index (P := fun i => exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i = a⁻¹ * exists_rational_intertwiner_of_weight_vanishing a b i) (show 1 - b / a = a⁻¹ * (a - b) by field_simp)
      (inv_mul_cancel₀ a0).symm (div_eq_inv_mul b a) (mul_zero _).symm i)
  have un : ∀ x i j, i ≠ j → (C.S x).wei_121 (ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i) - ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) j)) = 1 := fun x i j c => by
    rw [ta, ta, ← mul_sub, ← map_sub, map_mul, uniform_bound_self_adjoint_integral_matrix, sz x i j c, inv_mul_cancel₀ h_loc_19327]
  have sum : ∀ x y : K, ι (exists_rational_intertwiner_of_weight_vanishing x y 0) + ι (exists_rational_intertwiner_of_weight_vanishing x y 2) = ι (exists_rational_intertwiner_of_weight_vanishing x y 1) + ι (exists_rational_intertwiner_of_weight_vanishing x y 3) := fun x y => by
    rw [← map_add, ← map_add]; exact congrArg ι (show x - y + y = x + 0 by ring)
  refine ⟨a⁻¹ • D, fun i => ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i), fun i => ι (exists_rational_intertwiner_of_weight_vanishing (l 1) (l (b / a)) i), _, N,
    ⟨(Fin.sum_univ_four u).symm.trans s.eq, s.ne, sum _ _, sum _ _, fun i => Derivation.map_algebraMap _ _⟩,
    ⟨_, inv_ne_zero a0, rfl⟩, f, hB, fun i => ⟨⟨_, rfl⟩, _, rfl⟩, fun e m x hx y hy => ?_, two, un, fun x i j hi hj => ?_,
    fun x i j => ?_, fun x c d i j k c1 c2 curve_point_vanishing_of_fiber_hypotheses => ?_⟩
  · rw [show (fun i => ι (exists_rational_intertwiner_of_weight_vanishing (l 1) (l (b / a)) i)) = exists_unique_adic_variable_lift (det_linear_evaluations_eq_det_mul_det C e) (b / a) from funext fun i => by
      rw [exists_unique_adic_variable_lift, det_linear_evaluations_eq_det_mul_det, hl, hl, map_rational_intertwiner]] at hx hy
    exact hT _ _ (Or.inl (Set.mem_iUnion.2 ⟨m, x, hx, y, hy, rfl⟩))
  · rw [show zero_free_polydisc_iff_ring_bifiltration (a⁻¹ • D) u (fun i => ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i)) i j = p i j * ι a⁻¹ by
      simp only [hp', zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring, log_deriv_smul, ta]; ring, map_mul, uniform_bound_self_adjoint_integral_matrix, mul_inv_le_iff₀ (zero_lt_iff.2 h_loc_19327), two]
    exact pp x i j hi hj
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i - exists_rational_intertwiner_of_weight_vanishing 1 (b / a) j)
    have e1 : ι r * ι r = ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i) - ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) j) := by rw [← map_mul, ← hr, map_sub]
    refine ⟨ι r, r * l r - (exists_rational_intertwiner_of_weight_vanishing (l 1) (l (b / a)) i - exists_rational_intertwiner_of_weight_vanishing (l 1) (l (b / a)) j) / 2, fun d => ⟨e1, ?_, ?_⟩⟩
    · rw [hl, map_sub, map_div₀, map_mul, map_sub, map_ofNat]; ring
    have ap := directional_weighted_fiber_estimate_1 (C.S x) d
    have o : ∀ i, (C.S x).wei_121 (ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i)) ≤ (C.S x).wei_121 1 := fun i => by
      rcases eq_or_ne i 3 with rfl | c
      · simp [exists_rational_intertwiner_of_weight_vanishing]
      · have := un x i 3 c
        rw [show exists_rational_intertwiner_of_weight_vanishing 1 (b / a) 3 = 0 from rfl, map_zero, sub_zero] at this
        rw [this, map_one]
    have k : ∀ i, ∃ y ∈ (C.S x).wei_121.valuationSubring,
        (C.S x).δ d (ι (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) i)) = ι (exists_rational_intertwiner_of_weight_vanishing (l 1) (l (b / a)) i) + 2 * 1 * y := by
      refine exists_admissible_scale_index ?_ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩
        ⟨0, zero_mem _, by simp [exists_rational_intertwiner_of_weight_vanishing, derivation_eq_on_transcendence_basis ap]⟩
      have := exists_integral_sub_error ap (o 1) (o 2)
      rwa [hl x d (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) 1), hl x d (exists_rational_intertwiner_of_weight_vanishing 1 (b / a) 2), ← map_sub, ← map_sub] at this
    obtain ⟨mixed_anticommutator_eq_scaled_delta, _, shifted_commutator_sandwich_eq_zero⟩ := k i
    obtain ⟨y2, _, mul_106⟩ := k j
    obtain ⟨h_le_4472, _, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_integral_sub_error ap (o i) (o j)
    obtain ⟨distinguished_value_2, _, scaled_product_le_scaled_sq⟩ := derivation_bound_of_indicator_decomposition ap (ι r) (ι r)
    have : ι r * ι r ∈ (C.S x).wei_121.valuationSubring :=
      (congrArg (C.S x).wei_121 e1).trans_le (((C.S x).wei_121.map_sub_le (o i) (o j)).trans_eq (map_one _))
    rw [← e1] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rw [hl x d r] at scaled_product_le_scaled_sq
    rw [show ι (r * l r - (exists_rational_intertwiner_of_weight_vanishing (l 1) (l (b / a)) i - exists_rational_intertwiner_of_weight_vanishing (l 1) (l (b / a)) j) / 2) = mixed_anticommutator_eq_scaled_delta - y2 + h_le_4472 - ι r * ι r * distinguished_value_2 by
      rw [map_sub, map_div₀, map_mul, map_sub, map_ofNat]; linear_combination (ad_mul_vec_eq_inclusion_mul_ad_mul_projection - scaled_product_le_scaled_sq + shifted_commutator_sandwich_eq_zero - mul_106) / 2]
    vr
  · rw [gram_form_smul, map_mul, map_pow, uniform_bound_self_adjoint_integral_matrix, inv_pow, inv_mul_lt_iff₀ (pow_pos (zero_lt_iff.2 h_loc_19327) 2), mul_one]
    exact (hL x c).2.2 d i j k c1 c2 curve_point_vanishing_of_fiber_hypotheses

end w_arith.distance_configuration_condition
