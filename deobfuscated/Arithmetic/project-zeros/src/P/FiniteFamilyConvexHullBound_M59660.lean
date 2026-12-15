module

public import P.FiltrationEstimateOfIndep_M36396
import P.SiegelPowNeZero_M06599

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteFamilies
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : Inv_100 B Z W V X} {y : V → double_block_equiv}
  (h0 : T ≠ 0) (hy : 0 < Flat.half_support_integral y) {D : FiniteFamilyData B} {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀)
include h0 hy hD

theorem finite_family_convex_hull_bound (hR : ∀ b, D.exists_finite_valuation_test b ⊆ exists_bounded_integer_arrays y) (N n : ℕ) :
    tensor_family_condition F.toMonotoneTensorFunctional ((T.exists_uniform_valuation_bound_of_is_algebraic N).exists_bounded_integer_kernel_generators (T.exists_uniform_valuation_bound_of_is_algebraic n)) y D.node D.pos
      ((N + n) * projective_residue_value F T y fun b => convexHull ℝ (D.exists_finite_valuation_test b)) fun b => witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) := by
  have hB : block_family_condition (exists_bounded_integer_arrays y) fun b => convexHull ℝ (D.exists_finite_valuation_test b) := fun b =>
    ⟨(left_fiber_nonempty hD b).convexHull, (valuation_test_finite D b).isCompact_convexHull (𝕜 := ℝ),
      convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, wed_100⟩ := exists_integral_derivation_witness F h0 hy hB
  have hN := FiniteCounting_1.siegel_pow_ne_zero h0 N
  have hn := FiniteCounting_1.siegel_pow_ne_zero h0 n
  have := SmallRangeSequence.tensor_condition_of_node_mem F hy hψ (siegel_product_ne_zero hN hn) (block_index_1 y) D.node
    (fun a => ⟨D.pos a, hR _ ⟨a, rfl, rfl⟩⟩) fun a => subset_convexHull ℝ _ ⟨a, rfl, rfl⟩
  simp only [ψ.mul _ hN hn, ψ.pow, wed_100, ← add_mul, width_convex_hull (valuation_test_finite D _).isBounded] at this
  exact this

theorem block_family_weight_comparison (hγ : 0 < γ₀) {K : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K)
    (h_loc_18421 : ∀ b, D.exists_finite_valuation_test b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (h_le_2775 : κ * ∑ b, witt_lift_binary_variable_weight (K b) ≤ θ)
    (hθ : ∀ K' : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K' → (∀ b, K' b ⊆ K b) →
      δ ≤ ∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (K' b)) →
      projective_residue_value F T y K + θ ≤ projective_residue_value F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    projective_residue_value F T y K - κ * δ + κ * ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b)) ≤
      projective_residue_value F T y fun b => convexHull ℝ (D.block_position_set t b) := by
  obtain ⟨hK', hsub⟩ := block_family_convex_hull hK (block_position_set_finite D t) (block_position_set_nonempty hD hγ t) fun b =>
    (block_position_set_subset_convex_hull hD ht b).trans (convexHull_min (h_loc_18421 b) (hK b).2.2.1)
  have hd : ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b)) ≤
      ∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (convexHull ℝ (D.block_position_set t b))) :=
    sum_le_sum fun b _ => by
      rw [width_convex_hull (block_position_set_finite D t b).isBounded]
      linarith [bounded_set_bound_mono (h_loc_18421 b) (hK b).2.1.isBounded]
  by_cases h : δ ≤ ∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (convexHull ℝ (D.block_position_set t b)))
  · have h1 : ∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (convexHull ℝ (D.block_position_set t b))) ≤ ∑ b, witt_lift_binary_variable_weight (K b) :=
      sum_le_sum fun b _ => by linarith [bounded_set_functional_nonneg (hK' b).2.1.isBounded]
    linarith [hθ _ hK' hsub h, mul_le_mul_of_nonneg_left (hd.trans h1) hκ, mul_nonneg hκ hδ]
  · linarith [projective_residue_value_antitone F h0 hy hK' hK hsub,
      mul_le_mul_of_nonneg_left (hd.trans (not_le.1 h).le) hκ]

theorem finite_family_scale_estimate_2 [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ exists_bounded_integer_arrays y)
    {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (h_loc_11424 : Flat.half_support_integral y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b)) * Real.log (Fintype.card W) ≤
      F.val (is_term_eval_section (T.siegel_node_weight D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b)) ≤
        projective_residue_value F T y fun b => convexHull ℝ (D.block_position_set t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (projective_residue_value F T y fun b => convexHull ℝ (D.exists_finite_valuation_test b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  have hc : ∀ (Y : Type) [Fintype Y] (k : ℕ), Real.log (Fintype.card (Fin k → Y)) =
      k * Real.log (Fintype.card Y) := fun Y _ k => by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (Fintype.card D.C * (Flat.half_support_integral y * Real.log 2)) / (q * ε'))
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, exists_bounded_automorphy_factor_1, com_102⟩ :=
    finite_valuation_estimate_3 F h0 hy hD hγ hR hκ he (half_pos hε') (q * r)
      (Nat.mul_pos hq (Nat.cast_pos.1 hr0))
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have h_exists_73 := extended_block_support_bound F hD (T.exists_uniform_valuation_bound_of_is_algebraic (q * r * m)) (T.exists_uniform_valuation_bound_of_is_algebraic (r * m)) (FiniteCounting_1.siegel_pow_ne_zero h0 _) y
    (half_support_integral_extend_le hD hR) t hact (finite_family_convex_hull_bound F h0 hy hD hR _ _) fun i => by
      have := mul_le_mul_of_nonneg_left (h_loc_11424.trans (mul_le_mul_of_nonneg_left (hD.gamma_le_weight i)
        (by positivity))) (by positivity : (0 : ℝ) ≤ r * m)
      have := exists_bounded_automorphy_factor_1 i
      rw [hc]
      push_cast at *
      linarith
  have := node_weight_evaluation_bound F T D.node (r * m) (Sum.elim y D.pos)
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ r * m)
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < q * ε')).1 hr
  have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ r * (q * ε'))
  rw [hc, hc] at h_exists_73
  push_cast at *
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < r * m)
  linarith

omit hD in
theorem log_card_le_section_value [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → double_block_equiv),
      Function.Surjective node →
      s + (∑ b, witt_lift_binary_variable_weight (recursive_specialization node pos b)) * Real.log (Fintype.card W) ≤
        F.val (is_term_eval_section (T.siegel_node_weight node) (Sum.elim y pos))) : s ≤ projective_residue_value F T y fun _ => exists_bounded_integer_arrays y := by
  obtain ⟨K, hK, polynomial_height_condition_holds_8, stable_subspace_of_commuting_span⟩ := le_sum_weight_differences F h0 hy
  rw [← polynomial_height_condition_holds_8]
  refine le_of_forall_pos_le_add fun e he => ?_
  have hL : 0 ≤ Real.log (Fintype.card Z) := Real.log_natCast_nonneg _
  have hd : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
  set e1 := e / (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z))
  have he1 : 0 < e1 := div_pos he hd
  obtain ⟨g, hg, hcap⟩ := exists_prime_power_window K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) he1
  set c := Flat.half_support_integral y * (1 + Real.log (Fintype.card Z)) / g with h2
  have hc : 0 < c := by positivity
  obtain ⟨θ, hθ, h_loc_3681⟩ := stable_subspace_of_commuting_span (e1 / c) (by positivity)
  have hV : 0 ≤ ∑ b, witt_lift_binary_variable_weight (K b) := sum_nonneg fun b _ => bounded_set_functional_nonneg (hK b).2.1.isBounded
  obtain ⟨q, hq⟩ := exists_nat_gt (c * (∑ b, witt_lift_binary_variable_weight (K b)) / θ)
  have tan_101 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨S, hS, h_loc_14536⟩ := projective_residue_convex_hull_le F h0 hy hK (ε := e1 / (2 * q + 1)) (by positivity)
  obtain ⟨D, hD, h_loc_22387⟩ := hcap S fun b => (hS b).2
  have hR : ∀ b, D.exists_finite_valuation_test b ⊆ K b := fun b => (h_loc_22387 b).2
  have hP := projective_residue_value_antitone F h0 hy (block_family_convex_hull hK (fun b => (S b).finite_toSet)
    (fun b => Finset.coe_nonempty.2 (hS b).1) fun b => (hS b).2).1
    (block_family_convex_hull hK (valuation_test_finite D) (left_fiber_nonempty hD) hR).1 fun b => convexHull_mono (h_loc_22387 b).1
  have := finite_family_scale_estimate_2 F h0 hy hD hg (fun b => (hR b).trans (hK b).2.2.2) (Nat.cast_pos.1 tan_101)
    (κ := c / q) (by positivity)
    (by rw [div_mul_cancel₀ _ tan_101.ne', h2, div_mul_cancel₀ _ hg.ne']; nlinarith)
    (h D.A D.node D.pos hD.exists_theta_mem_mul_with_smul_identity) (block_family_weight_comparison F h0 hy hD hg hK hR (by positivity) (by positivity)
      (by rw [div_mul_eq_mul_div, div_le_iff₀ tan_101]; linarith [(div_lt_iff₀ hθ).1 hq]) h_loc_3681)
    (ε' := e1 / (2 * q + 1)) (by positivity)
  have : (q : ℝ) * (c / q * (e1 / c)) = e1 := by field_simp
  have : (2 * q + 1) * (e1 / (2 * q + 1)) = e1 := by field_simp
  have : e1 * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) = e := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_le_mul_of_nonneg_left (hP.trans h_loc_14536) (by positivity : (0 : ℝ) ≤ q + 1)]

end Ari_102.FiniteConfigurations.FiniteFamilies
