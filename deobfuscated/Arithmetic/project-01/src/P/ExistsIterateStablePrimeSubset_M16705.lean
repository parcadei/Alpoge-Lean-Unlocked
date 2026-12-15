import P.ExistsGluedResidueData_M63090
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector
namespace height_condition_finitely_generated_subfield
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem valuation_comparison_add_le (D D' : Module.End ℂ S) (u v : S) : valuation_nat_cast_eq_one_of_ne_zero D D' (u + v) ≤ valuation_nat_cast_eq_one_of_ne_zero D D' u + valuation_nat_cast_eq_one_of_ne_zero D D' v := by
  have h1 := norm_add_le u v
  have h2 := norm_add_le (D u) (D v)
  have h3 := norm_add_le (D' u) (D' v)
  simp only [valuation_nat_cast_eq_one_of_ne_zero, map_add]
  linarith

theorem operator_error_sub_le (D D' : Module.End ℂ S) (u v : S) : valuation_nat_cast_eq_one_of_ne_zero D D' (u - v) ≤ valuation_nat_cast_eq_one_of_ne_zero D D' u + valuation_nat_cast_eq_one_of_ne_zero D D' v := by
  have h1 := norm_sub_le u v
  have h2 := norm_sub_le (D u) (D v)
  have h3 := norm_sub_le (D' u) (D' v)
  simp only [valuation_nat_cast_eq_one_of_ne_zero, map_sub]
  linarith

theorem operator_quantity_nonneg (D D' : Module.End ℂ S) (u : S) : 0 ≤ valuation_nat_cast_eq_one_of_ne_zero D D' u := by
  unfold valuation_nat_cast_eq_one_of_ne_zero
  positivity

theorem norm_le_operator_bound (D D' : Module.End ℂ S) (u : S) : ‖u‖ ≤ valuation_nat_cast_eq_one_of_ne_zero D D' u := by
  have h2 := norm_nonneg (D u)
  have h3 := norm_nonneg (D' u)
  unfold valuation_nat_cast_eq_one_of_ne_zero
  linarith

theorem operator_error_comm (D D' : Module.End ℂ S) (u : S) : valuation_nat_cast_eq_one_of_ne_zero D' D u = valuation_nat_cast_eq_one_of_ne_zero D D' u := by
  unfold valuation_nat_cast_eq_one_of_ne_zero
  ring

theorem exists_ball_eventually_regular {X Y : Module.End ℂ S} (e : X * Y = 0) (u : S) : X (Y u) = 0 := LinearMap.congr_fun e u

theorem is_algebraic_of_mem_adjoin_1 {X Y : Module.End ℂ S} (a : SplitLieQuotient X Y) {f : ℕ → S} {w : S} (hf : Tendsto f atTop (𝓝 w)) (h0 : ∀ n, X (f n) = 0) : X w = 0 := by
  have h1 : Tendsto (fun n => ⟪f n, Y (X w)⟫_ℂ) atTop (𝓝 ⟪w, Y (X w)⟫_ℂ) := hf.inner tendsto_const_nhds
  have h2 : (fun n => ⟪f n, Y (X w)⟫_ℂ) = fun _ => 0 := funext fun n => by rw [← a (f n) (X w), h0, inner_zero_left]
  rw [h2] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  rwa [← a w (X w), inner_self_eq_zero] at this

theorem exists_iterate_stable_prime_subset (D D' : Module.End ℂ S) (u : ℕ → S) {δ b : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 4) (hb : 0 ≤ b) (hu : ∀ k, valuation_nat_cast_eq_one_of_ne_zero D D' (u k) ≤ δ ^ k * b) (m n : ℕ) :
    valuation_nat_cast_eq_one_of_ne_zero D D' (∑ j ∈ Finset.range n, u (m + j)) ≤ 2 * (δ ^ m * b) := by
  have : valuation_nat_cast_eq_one_of_ne_zero D D' (∑ j ∈ Finset.range n, u (m + j)) + 2 * (δ ^ (m + n) * b) ≤ 2 * (δ ^ m * b) := by
    induction n with
    | zero => simp [valuation_nat_cast_eq_one_of_ne_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have a1 := valuation_comparison_add_le D D' (∑ j ∈ Finset.range n, u (m + j)) (u (m + n))
      have a2 := hu (m + n)
      have a3 : 0 ≤ δ ^ (m + n) * b := by positivity
      have le_one_sub_inv_mul : δ ^ (m + (n + 1)) * b = δ * (δ ^ (m + n) * b) := by ring
      have iterate_two_pow_le_ack := mul_le_mul_of_nonneg_right h1 a3
      linarith
  have a3 : 0 ≤ δ ^ (m + n) * b := by positivity
  linarith

theorem pairing_bound_of_geometric_decay (D D' y : Module.End ℂ S) {c δ b b' T T' : ℝ} (hc : 0 ≤ c) (hy : ∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * valuation_nat_cast_eq_one_of_ne_zero D D' v * valuation_nat_cast_eq_one_of_ne_zero D D' u)
    (u v : ℕ → S) (t t' : S) (hu : ∀ k, valuation_nat_cast_eq_one_of_ne_zero D D' (u k) ≤ δ ^ k * b) (wed_100 : ∀ k, valuation_nat_cast_eq_one_of_ne_zero D D' (v k) ≤ δ ^ k * b') (ht : valuation_nat_cast_eq_one_of_ne_zero D D' t ≤ T) (ht' : valuation_nat_cast_eq_one_of_ne_zero D D' t' ≤ T') :
    ‖⟪v 0 + v 1 + v 2 + t', y (u 0 + u 1 + u 2 + t)⟫_ℂ -
      (⟪v 0, y (u 0)⟫_ℂ + ⟪v 0, y (u 1)⟫_ℂ + ⟪v 1, y (u 0)⟫_ℂ + ⟪v 0, y (u 2)⟫_ℂ + ⟪v 1, y (u 1)⟫_ℂ + ⟪v 2, y (u 0)⟫_ℂ)‖ ≤
      c * (δ ^ 0 * b' * T) + c * (δ ^ 1 * b' * (δ ^ 2 * b + T)) + c * (δ ^ 2 * b' * (δ ^ 1 * b + (δ ^ 2 * b + T))) +
        c * (T' * (δ ^ 0 * b + (δ ^ 1 * b + (δ ^ 2 * b + T)))) := by
  have hb : ∀ (p q : S) (a a' : ℝ), valuation_nat_cast_eq_one_of_ne_zero D D' p ≤ a → valuation_nat_cast_eq_one_of_ne_zero D D' q ≤ a' → ‖⟪q, y p⟫_ℂ‖ ≤ c * (a' * a) := fun p q a a' h h' =>
    (hy p q).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h' h (operator_quantity_nonneg _ _ _) ((operator_quantity_nonneg _ _ _).trans h')) hc)
  have s2 := (valuation_comparison_add_le D D' (u 2) t).trans (add_le_add (hu 2) ht)
  have s1 := (valuation_comparison_add_le D D' (u 1) _).trans (add_le_add (hu 1) s2)
  have s0 := (valuation_comparison_add_le D D' (u 0) _).trans (add_le_add (hu 0) s1)
  have e : ⟪v 0 + v 1 + v 2 + t', y (u 0 + u 1 + u 2 + t)⟫_ℂ -
      (⟪v 0, y (u 0)⟫_ℂ + ⟪v 0, y (u 1)⟫_ℂ + ⟪v 1, y (u 0)⟫_ℂ + ⟪v 0, y (u 2)⟫_ℂ + ⟪v 1, y (u 1)⟫_ℂ + ⟪v 2, y (u 0)⟫_ℂ) =
      ⟪v 0, y t⟫_ℂ + ⟪v 1, y (u 2 + t)⟫_ℂ + ⟪v 2, y (u 1 + (u 2 + t))⟫_ℂ + ⟪t', y (u 0 + (u 1 + (u 2 + t)))⟫_ℂ := by
    simp only [map_add, inner_add_left, inner_add_right]
    ring
  rw [e]
  exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (hb _ _ _ _ ht (wed_100 0)) (hb _ _ _ _ s2 (wed_100 1))) (hb _ _ _ _ s1 (wed_100 2))) (hb _ _ _ _ s0 ht')

variable {h h₁ : ConePolynomialSystem S} {P P' x x' A A' : Module.End ℂ S} {δ : ℝ}

theorem n746359 (N : KahlerPerturbation h h₁ P P' x x' A A' δ) (u : S) : ‖A u‖ ≤ δ * valuation_nat_cast_eq_one_of_ne_zero h.D h.D' u ∧ ‖A' u‖ ≤ δ * valuation_nat_cast_eq_one_of_ne_zero h.D h.D' u := by
  have a1 := N.bound u
  have a2 := N.bound' u
  have a3 := mul_nonneg h.gamma_nonneg (norm_nonneg (A u))
  have le_one_sub_inv_mul := mul_nonneg h.gamma_nonneg (norm_nonneg (A' u))
  constructor <;> linarith

theorem kahler_perturbation_comparison_1 (N : KahlerPerturbation h h₁ P P' x x' A A' δ) (u : S) : valuation_nat_cast_eq_one_of_ne_zero h.D h.D' u ≤ 2 * valuation_nat_cast_eq_one_of_ne_zero h₁.D h₁.D' u := by
  have h1 : ‖h.D u‖ ≤ ‖h₁.D u‖ + ‖A u‖ := by
    have : h.D u = h₁.D u - A u := by rw [N.analytic_fraction_derivation, LinearMap.add_apply, add_sub_cancel_right]
    rw [this]
    exact norm_sub_le _ _
  have h2 : ‖h.D' u‖ ≤ ‖h₁.D' u‖ + ‖A' u‖ := by
    have : h.D' u = h₁.D' u - A' u := by rw [N.divisor_update, LinearMap.add_apply, add_sub_cancel_right]
    rw [this]
    exact norm_sub_le _ _
  obtain ⟨h3, h4⟩ := n746359 N u
  have h5 := mul_le_mul_of_nonneg_right N.small (operator_quantity_nonneg h.D h.D' u)
  have e : valuation_nat_cast_eq_one_of_ne_zero h.D h.D' u = ‖u‖ + ‖h.D u‖ + ‖h.D' u‖ := rfl
  have e1 : valuation_nat_cast_eq_one_of_ne_zero h₁.D h₁.D' u = ‖u‖ + ‖h₁.D u‖ + ‖h₁.D' u‖ := rfl
  linarith

theorem addition_formula_derivatives (hS : BoundedPolynomialPresentation) (N : KahlerPerturbation h h₁ P P' x x' A A' δ) {β w : S} (hβ : h.H β = β) (hw : ScalarRetractionFamily h h₁ A β w) :
    h₁.D w = 0 ∧ ∃ r k : ℕ → S, (∀ n, ∑ j ∈ Finset.range (n + 1), h.term A j β - r n = w + h₁.D (k n)) ∧
      Tendsto (fun n => valuation_nat_cast_eq_one_of_ne_zero h.D h.D' (r n)) atTop (𝓝 0) := by
  obtain ⟨hs, -⟩ := hS S h h₁ P P' x x' A A' δ N β hβ
  have tez_100 : h₁.D w = 0 := is_algebraic_of_mem_adjoin_1 h₁.adj hw fun n => exists_ball_eventually_regular h₁.mul_eq_zero_1 _
  have twm_100 : h₁.D' w = 0 := is_algebraic_of_mem_adjoin_1 h₁.adj.symm hw fun n => exists_ball_eventually_regular h₁.mul_eq_zero_2 _
  have exists_derivative_valuation_step : ∀ n, h₁.D (∑ j ∈ Finset.range (n + 1), h.term A j β) = A (h.term A n β) := by
    intro n
    induction n with
    | zero =>
      have e0 : h.term A 0 β = β := rfl
      have e1 : h.D β = 0 := by
        rw [← hβ]
        exact exists_ball_eventually_regular h.mul_eq_zero_1 β
      rw [zero_add, Finset.sum_range_one, e0, N.analytic_fraction_derivation, LinearMap.add_apply, e1, zero_add]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, N.analytic_fraction_derivation, LinearMap.add_apply, (hs n).1]
      abel
  have hw' : Tendsto (fun n => ‖h₁.H (∑ j ∈ Finset.range (n + 1), h.term A j β) - w‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_add_atTop_iff_nat (f := fun n => h₁.H (∑ j ∈ Finset.range n, h.term A j β)) 1).2 hw)
  generalize hU : (fun n => ∑ j ∈ Finset.range (n + 1), h.term A j β) = U
  have hU' : ∀ n, ∑ j ∈ Finset.range (n + 1), h.term A j β = U n := congrFun hU
  simp only [hU'] at exists_derivative_valuation_step hw' ⊢
  have sp : ∀ u, h₁.H u + (h₁.D (h₁.D' (h₁.G u)) + h₁.D' (h₁.D (h₁.G u))) = u := fun u => LinearMap.congr_fun h₁.split u
  refine ⟨tez_100, fun n => h₁.D' (h₁.D (h₁.G (U n))) + (h₁.H (U n) - w), fun n => h₁.D' (h₁.G (U n)), fun n => ?_, ?_⟩
  · beta_reduce
    rw [sub_eq_iff_eq_add]
    refine (sp (U n)).symm.trans ?_
    abel
  · beta_reduce
    have lt : δ < 1 := N.small.trans_lt (by norm_num)
    have t0 := ((((tendsto_pow_atTop_nhds_zero_of_lt_one N.nonneg lt).mul_const ‖β‖).const_mul δ).const_mul (h₁.γ + 1)).add hw' |>.const_mul 2
    simp only [zero_mul, mul_zero, add_zero] at t0
    refine squeeze_zero (fun n => operator_quantity_nonneg _ _ _) (fun n => (kahler_perturbation_comparison_1 N _).trans ?_) t0
    refine mul_le_mul_of_nonneg_left ((valuation_comparison_add_le _ _ _ _).trans (add_le_add ?_ (le_of_eq ?_))) (by norm_num)
    · have d1 : h₁.D (h₁.D' (h₁.D (h₁.G (U n)))) = A (h.term A n β) := by
        have := congrArg h₁.D (sp (U n))
        rwa [map_add, map_add, exists_ball_eventually_regular h₁.mul_eq_zero_1, exists_ball_eventually_regular h₁.sq, zero_add, zero_add, exists_derivative_valuation_step] at this
      have g := h₁.field_tower_derivation_property_of_uniformity (h₁.D' (h₁.D (h₁.G (U n))))
      rw [exists_ball_eventually_regular h₁.mul_deriv_eq_zero, exists_ball_eventually_regular h₁.sq', d1, sub_zero, norm_zero, add_zero] at g
      have a1 : ‖A (h.term A n β)‖ ≤ δ * (δ ^ n * ‖β‖) := (n746359 N _).1.trans (mul_le_mul_of_nonneg_left (hs n).2.2.2 N.nonneg)
      have a2 := mul_le_mul_of_nonneg_left a1 h₁.gamma_nonneg
      unfold valuation_nat_cast_eq_one_of_ne_zero
      rw [exists_ball_eventually_regular h₁.sq', d1, norm_zero]
      linarith
    · unfold valuation_nat_cast_eq_one_of_ne_zero
      rw [map_sub, map_sub, exists_ball_eventually_regular h₁.mul_eq_zero_1, exists_ball_eventually_regular h₁.mul_eq_zero_2, tez_100, twm_100, sub_zero, norm_zero, add_zero, add_zero]

theorem inner_neg_operator_mul (N : KahlerPerturbation h h₁ P P' x x' A A' δ) (v z : S) : ⟪(-(h.D * h.G * A')) v, z⟫_ℂ = -⟪v, A (h.D' (h.G z))⟫_ℂ := by
  have c : Commute h.D' (h.D * h.D' + h.D' * h.D) := by
    change h.D' * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D'
    rw [mul_add, add_mul, ← mul_assoc h.D' h.D', mul_assoc h.D h.D', h.sq', zero_mul, mul_zero, add_zero, zero_add, mul_assoc]
  have c' : h.D' (h.G z) = h.G (h.D' z) := LinearMap.congr_fun (h.comm _ c).2.eq z
  change ⟪-(h.D (h.G (A' v))), z⟫_ℂ = _
  rw [inner_neg_left, h.adj _ _, h.self_quotient _ _, N.shift.relative_quotient.symm _ _, c']
end height_condition_finitely_generated_subfield
open height_condition_finitely_generated_subfield

theorem group_norm_of_bounded_presentation_1 (hS : BoundedPolynomialPresentation) : submodule_norm_bound_1 := by
  intro S _ _ h h₁ P P' x x' A A' δ N β β' w w' hβ hβ' hw hw'
  obtain ⟨hs, -⟩ := hS S h h₁ P P' x x' A A' δ N β hβ
  obtain ⟨hs', -⟩ := hS S h.flat_condition_transpose h₁.flat_condition_transpose P' P (-x') (-x) A' A δ N.flat_condition_transpose β' hβ'
  obtain ⟨tez_100, r, k, hr, tr⟩ := addition_formula_derivatives hS N hβ hw
  obtain ⟨h_loc_14471, r', k', hr', exists_transformed_matrix_data⟩ := addition_formula_derivatives hS N.flat_condition_transpose hβ' hw'
  have u0 : h.term A 0 β = β := rfl
  have v0 : h.flat_condition_transpose.term A' 0 β' = β' := rfl
  have us : ∀ j, h.term A (j + 1) β = -(h.D' (h.G (A (h.term A j β)))) := fun j => by
    unfold ConePolynomialSystem.term
    rw [pow_succ']
    rfl
  have abs_sum_le_of_forall_le : ∀ j, h.flat_condition_transpose.term A' (j + 1) β' = (-(h.D * h.G * A')) (h.flat_condition_transpose.term A' j β') := fun j => by
    unfold ConePolynomialSystem.term
    rw [pow_succ']
    rfl
  generalize hu : (fun j => h.term A j β) = u
  generalize wed_100 : (fun j => h.flat_condition_transpose.term A' j β') = v
  have hu' : ∀ j, h.term A j β = u j := congrFun hu
  have hv' : ∀ j, h.flat_condition_transpose.term A' j β' = v j := congrFun wed_100
  simp only [hu', hv'] at hs hs' hr hr' u0 v0 us abs_sum_le_of_forall_le
  have bu : ∀ j, valuation_nat_cast_eq_one_of_ne_zero h.D h.D' (u j) ≤ δ ^ j * ‖β‖ := fun j => (hs j).2.2.2
  have bv : ∀ j, valuation_nat_cast_eq_one_of_ne_zero h.D h.D' (v j) ≤ δ ^ j * ‖β'‖ := fun j => (operator_error_comm h.D' h.D _).trans_le (hs' j).2.2.2
  replace exists_transformed_matrix_data : Tendsto (fun n => valuation_nat_cast_eq_one_of_ne_zero h.D h.D' (r' n)) atTop (𝓝 0) := exists_transformed_matrix_data.congr fun n => operator_error_comm h.D h.D' _
  replace h_loc_14471 : h₁.D' w' = 0 := h_loc_14471
  replace hr' : ∀ n, ∑ j ∈ Finset.range (n + 1), v j - r' n = w' + h₁.D' (k' n) := hr'
  have pair : ∀ y : Module.End ℂ S, Commute y h₁.D → ∀ n,
      ⟪∑ j ∈ Finset.range (n + 1), v j - r' n, y (∑ j ∈ Finset.range (n + 1), u j - r n)⟫_ℂ = ⟪w', y w⟫_ℂ := by
    intro y hy n
    have shifted_entry_eq_diagonal_entry : ∀ z, y (h₁.D z) = h₁.D (y z) := fun z => LinearMap.congr_fun hy.eq z
    have z0 : h₁.D (y (w + h₁.D (k n))) = 0 := by rw [← shifted_entry_eq_diagonal_entry, map_add h₁.D, tez_100, exists_ball_eventually_regular h₁.sq, add_zero, map_zero]
    rw [hr, hr', inner_add_left, h₁.adj.symm (k' n) _, z0, inner_zero_right, add_zero, map_add, inner_add_right, shifted_entry_eq_diagonal_entry, ← h₁.adj.symm w' _, h_loc_14471,
      inner_zero_left, add_zero]
  have tt := tr.prodMk_nhds exists_transformed_matrix_data
  refine ⟨?_, fun y c hy hc => ?_⟩
  · have mul_vec_eq_zero_iff_of_intertwining : ∀ n, ⟪∑ j ∈ Finset.range (n + 1), v j, ∑ j ∈ Finset.range (n + 1), u j⟫_ℂ = ⟪β', β⟫_ℂ := by
      intro n
      have d0 : h.D' (∑ j ∈ Finset.range (n + 1), u j) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => (hs j).2.1
      have h0 : h.H (∑ j ∈ Finset.range (n + 1), u j) = β := by
        rw [Finset.sum_range_succ', map_add, map_sum, Finset.sum_eq_zero fun j _ => (hs j).2.2.1, zero_add, u0, hβ]
      generalize ∑ j ∈ Finset.range (n + 1), u j = U at d0 h0
      have def_101 : ∀ j, ⟪v (j + 1), U⟫_ℂ = 0 := fun j => by
        rw [abs_sum_le_of_forall_le]
        change ⟪-(h.D (h.G (A' (v j)))), U⟫_ℂ = 0
        rw [inner_neg_left, h.adj _ _, d0, inner_zero_right, neg_zero]
      have ist_100 : ⟪β', U⟫_ℂ = ⟪β', β⟫_ℂ := by rw [← h0, ← h.split_lie_quotient_2 β' U, hβ']
      rw [Finset.sum_range_succ', inner_add_left, sum_inner, Finset.sum_eq_zero fun j _ => def_101 j, zero_add, v0, ist_100]
    have hF : Continuous fun p : ℝ × ℝ => p.2 * p.1 + p.2 * (2 * (δ ^ 0 * ‖β‖)) + 2 * (δ ^ 0 * ‖β'‖) * p.1 := by fun_prop
    have t0 := (hF.tendsto (0, 0)).comp tt
    simp only [mul_zero, zero_mul, add_zero] at t0
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine ge_of_tendsto' t0 fun n => ?_
    have p1 : ⟪∑ j ∈ Finset.range (n + 1), v j - r' n, ∑ j ∈ Finset.range (n + 1), u j - r n⟫_ℂ = ⟪w', w⟫_ℂ := pair 1 (Commute.one_left _) n
    have g1 := (norm_le_operator_bound _ _ _).trans (exists_iterate_stable_prime_subset h.D h.D' u N.nonneg N.small (norm_nonneg _) bu 0 (n + 1))
    have g2 := (norm_le_operator_bound _ _ _).trans (exists_iterate_stable_prime_subset h.D h.D' v N.nonneg N.small (norm_nonneg _) bv 0 (n + 1))
    simp only [zero_add] at g1 g2
    have o := mul_vec_eq_zero_iff_of_intertwining n
    generalize ∑ j ∈ Finset.range (n + 1), u j = U at p1 g1 o
    generalize ∑ j ∈ Finset.range (n + 1), v j = V at p1 g2 o
    have e : ⟪w', w⟫_ℂ - ⟪β', β⟫_ℂ = ⟪r' n, r n⟫_ℂ - ⟪r' n, U⟫_ℂ - ⟪V, r n⟫_ℂ := by
      rw [← p1, ← o, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    have hb : ∀ (p q : S) (a a' : ℝ), ‖p‖ ≤ a → ‖q‖ ≤ a' → ‖⟪q, p⟫_ℂ‖ ≤ a' * a := fun p q a a' h h' =>
      (norm_inner_le_norm q p).trans (mul_le_mul h' h (norm_nonneg _) ((norm_nonneg _).trans h'))
    rw [e]
    exact norm_sub_le_of_le (norm_sub_le_of_le (hb _ _ _ _ (norm_le_operator_bound _ _ _) (norm_le_operator_bound _ _ _)) (hb _ _ _ _ g1 (norm_le_operator_bound _ _ _))) (hb _ _ _ _ (norm_le_operator_bound _ _ _) g2)
  · rcases lt_or_ge c 0 with c0 | c0
    · have z : ∀ p : S, p = 0 := fun p => by
        by_contra hp
        have a1 := (norm_pos_iff.2 hp).trans_le (norm_le_operator_bound h.D h.D' p)
        have a2 := (norm_nonneg _).trans (hc p p)
        have a3 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos c0 a1) a1
        linarith
      rw [z w', z β']
      simp
    have u1 : u 1 = -(h.D' (h.G (A (u 0)))) := us 0
    have mem_subfield_of_algebraic_sequence : u 2 = -(h.D' (h.G (A (u 1)))) := us 1
    have v1 : v 1 = (-(h.D * h.G * A')) (v 0) := abs_sum_le_of_forall_le 0
    have v2 : v 2 = (-(h.D * h.G * A')) (v 1) := abs_sum_le_of_forall_le 1
    have J : ⟪β', exists_glued_residue_data (h.D' * h.G) A y β⟫_ℂ =
        ⟪v 0, y (u 0)⟫_ℂ + ⟪v 0, y (u 1)⟫_ℂ + ⟪v 1, y (u 0)⟫_ℂ + ⟪v 0, y (u 2)⟫_ℂ + ⟪v 1, y (u 1)⟫_ℂ + ⟪v 2, y (u 0)⟫_ℂ := by
      rw [v2, inner_neg_operator_mul N, v1, inner_neg_operator_mul N, inner_neg_operator_mul N, inner_neg_operator_mul N, mem_subfield_of_algebraic_sequence, u1, u0, v0]
      simp only [exists_glued_residue_data, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, map_neg, inner_add_right, inner_sub_right, inner_neg_right, neg_neg]
      ring
    have hF : Continuous fun p : ℝ × ℝ => c * (δ ^ 0 * ‖β'‖ * (2 * (δ ^ 3 * ‖β‖) + p.1)) + c * (δ ^ 1 * ‖β'‖ * (δ ^ 2 * ‖β‖ + (2 * (δ ^ 3 * ‖β‖) + p.1))) +
        c * (δ ^ 2 * ‖β'‖ * (δ ^ 1 * ‖β‖ + (δ ^ 2 * ‖β‖ + (2 * (δ ^ 3 * ‖β‖) + p.1)))) +
        c * ((2 * (δ ^ 3 * ‖β'‖) + p.2) * (δ ^ 0 * ‖β‖ + (δ ^ 1 * ‖β‖ + (δ ^ 2 * ‖β‖ + (2 * (δ ^ 3 * ‖β‖) + p.1))))) := by fun_prop
    have t0 := ((hF.tendsto (0, 0)).comp tt).comp (tendsto_add_atTop_nat 2)
    refine (ge_of_tendsto' t0 fun n => ?_).trans ?_
    · have sp : ∀ (f : ℕ → S) (q : S), ∑ j ∈ Finset.range (n + 2 + 1), f j - q = f 0 + f 1 + f 2 + (∑ j ∈ Finset.range n, f (3 + j) - q) := fun f q => by
        rw [show n + 2 + 1 = 3 + n by ring, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        abel
      rw [← pair y hy (n + 2), J, sp, sp]
      exact pairing_bound_of_geometric_decay h.D h.D' y c0 hc u v _ _ bu bv
        ((operator_error_sub_le _ _ _ _).trans (add_le_add (exists_iterate_stable_prime_subset h.D h.D' u N.nonneg N.small (norm_nonneg _) bu 3 n) le_rfl))
        ((operator_error_sub_le _ _ _ _).trans (add_le_add (exists_iterate_stable_prime_subset h.D h.D' v N.nonneg N.small (norm_nonneg _) bv 3 n) le_rfl))
    · have d0 := N.nonneg
      have d1 : δ ≤ 1 := N.small.trans (by norm_num)
      have d2 : δ ^ 2 ≤ 1 := pow_le_one₀ d0 d1
      have d3 : δ ^ 3 ≤ 1 := pow_le_one₀ d0 d1
      have M : 0 ≤ c * δ ^ 3 * ‖β'‖ * ‖β‖ := by positivity
      have := mul_le_mul_of_nonneg_right (show 6 + 5 * δ + 4 * δ ^ 2 + 4 * δ ^ 3 ≤ 20 by linarith) M
      refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
      simp only [add_zero]
      ring
end SmoothHypersurfaces_1.centralizes_rational_vector
