module

public import P.FiltrationEstimateOfIndep_M36396

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteFamilies
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : Inv_100 B Z W V X} {y : V → double_block_equiv}
  (h0 : T ≠ 0) (hy : 0 < Flat.half_support_integral y) {D : FiniteFamilyData B} {ε γ₀ : ℝ} (hD : D.Num_100 ε γ₀)
include h0 hy hD

theorem finite_family_convex_hull_bound (hR : ∀ b, D.exists_finite_valuation_test b ⊆ exists_bounded_integer_arrays y) (N n : ℕ) :
    tensor_family_condition F.toMonotoneTensorFunctional ((T.exists_uniform_valuation_bound_of_is_algebraic N).exists_bounded_integer_kernel_generators (T.exists_uniform_valuation_bound_of_is_algebraic n)) y D.node D.pos
      ((N + n) * projective_residue_value F T y fun b => convexHull ℝ (D.exists_finite_valuation_test b)) fun b => witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) := by
  have hP : block_family_condition (exists_bounded_integer_arrays y) fun b => convexHull ℝ (D.exists_finite_valuation_test b) := fun b =>
    ⟨(left_fiber_nonempty hD b).convexHull, (valuation_test_finite D b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, com_102⟩ := exists_integral_derivation_witness F h0 hy hP
  have hmem : ∀ a, D.pos a ∈ D.exists_finite_valuation_test (D.node a) := fun a => ⟨a, rfl, rfl⟩
  have h := hψ.tensor_condition_of_node_mem F hy (siegel_product_ne_zero (siegel_pow_ne_zero h0 N) (siegel_pow_ne_zero h0 n)) (block_index_1 y) D.node
    (fun a => ⟨D.pos a, hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (siegel_pow_ne_zero h0 N) (siegel_pow_ne_zero h0 n), ψ.pow, ψ.pow, com_102, ← add_mul] at h
  simpa only [width_convex_hull (valuation_test_finite D _).isBounded] using! h

theorem block_family_weight_comparison (hγ : 0 < γ₀) {K : B → Set double_block_equiv} (hK : block_family_condition (exists_bounded_integer_arrays y) K) (h_loc_18421 : ∀ b, D.exists_finite_valuation_test b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (h_le_2775 : κ * ∑ b, witt_lift_binary_variable_weight (K b) ≤ θ)
    (hθ : ∀ K' : B → Set double_block_equiv, block_family_condition (exists_bounded_integer_arrays y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (K' b)) →
      projective_residue_value F T y K + θ ≤ projective_residue_value F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    projective_residue_value F T y K - κ * δ + κ * ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b)) ≤
      projective_residue_value F T y fun b => convexHull ℝ (D.block_position_set t b) := by
  obtain ⟨hX, valuation_product_bound⟩ := block_family_convex_hull hK (block_position_set_finite D t) (block_position_set_nonempty hD hγ t) fun b =>
    (block_position_set_subset_convex_hull hD ht b).trans (convexHull_min (h_loc_18421 b) (hK b).2.2.1)
  have h_loc_20176 : ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b)) ≤ ∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (convexHull ℝ (D.block_position_set t b))) :=
    sum_le_sum fun b _ => by
      rw [width_convex_hull (block_position_set_finite D t b).isBounded]
      linarith [bounded_set_bound_mono (h_loc_18421 b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (convexHull ℝ (D.block_position_set t b)))) with hle | hle
  · have szp_100 : ∑ b, (witt_lift_binary_variable_weight (K b) - witt_lift_binary_variable_weight (convexHull ℝ (D.block_position_set t b))) ≤ ∑ b, witt_lift_binary_variable_weight (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (bounded_set_functional_nonneg (hX b).2.1.isBounded)
    linarith [hθ _ hX valuation_product_bound hle, mul_le_mul_of_nonneg_left (h_loc_20176.trans szp_100) hκ, mul_nonneg hκ hδ]
  · linarith [projective_residue_value_antitone F h0 hy hX hK valuation_product_bound, mul_le_mul_of_nonneg_left (h_loc_20176.trans hle) hκ]

theorem finite_family_scale_estimate_2 [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.exists_finite_valuation_test b ⊆ exists_bounded_integer_arrays y) {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (h_loc_11424 : Flat.half_support_integral y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, witt_lift_binary_variable_weight (D.exists_finite_valuation_test b)) * Real.log (Fintype.card W) ≤
      F.val (is_term_eval_section (T.siegel_node_weight D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - witt_lift_binary_variable_weight (D.block_position_set t b)) ≤ projective_residue_value F T y fun b => convexHull ℝ (D.block_position_set t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (projective_residue_value F T y fun b => convexHull ℝ (D.exists_finite_valuation_test b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (Fintype.card D.C * (Flat.half_support_integral y * Real.log 2) / η))
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, h_le_5782, com_102⟩ := finite_valuation_estimate_3 F h0 hy hD hγ hR hκ he hε' (q * r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n, hn⟩ : ∃ n, n = r * m := ⟨_, rfl⟩
  have h_le_7275 : ((q * r * m : ℕ) : ℝ) = q * n := by rw [hn, mul_assoc, Nat.cast_mul]
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have form_nonneg_of_mem : (0 : ℝ) < n := ((le_max_left _ _).trans_lt hr).trans_le hrn
  have exh_100 : ∀ (L : Type) [Fintype L], Real.log (Fintype.card (Fin n → L)) = n * Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_exists_73 := extended_block_support_bound F hD (T.exists_uniform_valuation_bound_of_is_algebraic (q * r * m)) (T.exists_uniform_valuation_bound_of_is_algebraic n) (siegel_pow_ne_zero h0 n) y (half_support_integral_extend_le hD hR) t hact
    (finite_family_convex_hull_bound F h0 hy hD hR _ n) fun i => le_trans (by
      rw [exh_100, h_le_7275]
      have h1 := mul_le_mul_of_nonneg_left h_loc_11424 form_nonneg_of_mem.le
      have h2 := mul_le_mul_of_nonneg_left (hD.gamma_le_weight i) (by positivity : 0 ≤ κ * (q * n))
      linarith) (h_le_5782 i)
  have h_mem_832 := (mul_le_mul_of_nonneg_left hs form_nonneg_of_mem.le).trans (node_weight_evaluation_bound F T D.node n _)
  have h_loc_371 : Fintype.card D.C * (Flat.half_support_integral y * Real.log 2) ≤ n * η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [exh_100, exh_100, h_le_7275] at h_exists_73
  rw [h_le_7275] at com_102
  refine le_of_mul_le_mul_left ?_ form_nonneg_of_mem
  linarith

omit hD in
theorem log_card_le_section_value [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → double_block_equiv), Function.Surjective node →
      s + (∑ b, witt_lift_binary_variable_weight (recursive_specialization node pos b)) * Real.log (Fintype.card W) ≤
        F.val (is_term_eval_section (T.siegel_node_weight node) (Sum.elim y pos))) : s ≤ projective_residue_value F T y fun _ => exists_bounded_integer_arrays y := by
  obtain ⟨K, hK, hE, hθ⟩ := le_sum_weight_differences F h0 hy
  have int_109 := Real.log_natCast_nonneg (Fintype.card Z)
  suffices main : ∀ ε > 0, s ≤ projective_residue_value F T y K + ε * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀, hγ, h_arg_8562⟩ := exists_prime_power_window K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) hε
  obtain ⟨c, hc, h_lt_820⟩ : ∃ c > 0, c * γ₀ = Flat.half_support_integral y * (1 + Real.log (Fintype.card Z)) :=
    ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ, h_ne_zero_1249, hθ⟩ := hθ (ε / c) (div_pos hε hc)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (c * (∑ b, witt_lift_binary_variable_weight (K b)) / θ))
  have tan_101 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have h_le_2775 : c / q * ∑ b, witt_lift_binary_variable_weight (K b) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' tan_101]
    exact (div_le_iff₀ h_ne_zero_1249).1 ((le_max_right _ _).trans hq.le)
  have hε' : 0 < ε / (2 * q + 1) := by positivity
  obtain ⟨S, hS, h_mem_2184⟩ := projective_residue_convex_hull_le F h0 hy hK hε'
  obtain ⟨D, hD, h_loc_22387⟩ := h_arg_8562 S fun b => (hS b).2
  have hΦ := (projective_residue_value_antitone F h0 hy
    (block_family_convex_hull hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (block_family_convex_hull hK (valuation_test_finite D) (left_fiber_nonempty hD) fun b => (h_loc_22387 b).2).1
    fun b => convexHull_mono (h_loc_22387 b).1).trans h_mem_2184
  have h_exists_73 := finite_family_scale_estimate_2 F h0 hy hD hγ (fun b => (h_loc_22387 b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 tan_101)
    (div_pos hc tan_101).le (by rw [div_mul_cancel₀ c tan_101.ne', h_lt_820]; linarith) (h D.A D.node D.pos hD.exists_theta_mem_mul_with_smul_identity)
    (block_family_weight_comparison F h0 hy hD hγ hK (fun b => (h_loc_22387 b).2) (div_pos hε hc).le (div_pos hc tan_101).le h_le_2775 hθ) hε'
  have h1 : q * (c / q * (ε / c)) = ε := by field_simp
  have h2 := mul_div_cancel₀ ε (by positivity : (2 * q + 1 : ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ q + 1)]

end Ari_102.FiniteConfigurations.FiniteFamilies
