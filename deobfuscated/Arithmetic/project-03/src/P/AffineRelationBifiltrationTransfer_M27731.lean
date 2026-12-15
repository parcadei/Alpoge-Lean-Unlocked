module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M72789
public import P.HolomorphicBoundOfPolynomialMul_M19270
import P.ExistsFinsetEncoderDecoder_M16271
import P.Count_M89028

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open WeightedRingFiltration LogarithmicSum

set_option linter.unusedSectionVars false

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def affine_relation_bifiltration_transfer (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  deriv_eq_sum_of_weighted_sum (X := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => finite_product_integrality {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

private theorem nonempty_fin_ceil_exp (x : ℝ) : Nonempty (Fin ⌈Real.exp x⌉₊) :=
  ⟨⟨0, Nat.ceil_pos.2 (Real.exp_pos x)⟩⟩

private theorem le_log_ceil_exp_1 (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (Nat.le_ceil _)

private theorem le_exp_add_one {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have h2 := Real.one_le_exp hx
  have h3 := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith

private theorem log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ x + 1 :=
  (Real.log_le_iff_le_exp ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (le_exp_add_one hx)

private theorem constant_assignment_weight_one [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    affine_relation_bifiltration_transfer E len ρ (fun _ => ⟨e, t⟩) = 1 :=
  (dependent_family_evaluation (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) _ e fun _ => t).trans (by simp [finite_product_integrality])

theorem integral_affine_transfer : Integral (affine_relation_bifiltration_transfer E len ρ) := Integral.deriv_eq_sum_of_weighted_sum fun _ => integral_finset_construction _

theorem affine_transfer_ne_zero (hE : E.Nonempty) : affine_relation_bifiltration_transfer E len ρ ≠ 0 := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := nonempty_fin_ceil_exp (ρ / len e)
  have : Nonempty Λ := ⟨e.1⟩
  exact Function.ne_iff.2 ⟨_, (constant_assignment_weight_one ⟨e, he⟩ t).trans_ne one_ne_zero⟩

theorem abs_transfer_le_one (z) : |(affine_relation_bifiltration_transfer E len ρ z : ℝ)| ≤ 1 := by
  by_cases hz : affine_relation_bifiltration_transfer E len ρ z = 0
  · simp [hz]
  obtain ⟨e, x, rfl⟩ := exists_common_index_of_ne_zero hz
  have : Nonempty Λ := ⟨e.1.1⟩
  rw [affine_relation_bifiltration_transfer, dependent_family_evaluation, finite_product_integrality]
  split_ifs <;> simp

theorem log_card_exp_index_le (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hx : 0 ≤ ρ / l := div_nonneg hρ hl.le
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Fintype.card_eq_zero, card_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have hle_121 : (0 : ℝ) < #E := Nat.cast_pos.2 hE.card_pos
  have hcard : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤ #E * Real.exp (ρ / l + 1) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (Real.exp (ρ / l + 1)) fun e _ => ?_).trans_eq (by simp)
    have hle := h e e.2
    refine (le_exp_add_one (div_nonneg hρ (hl.le.trans hle))).trans ?_
    gcongr
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := nonempty_fin_ceil_exp (ρ / len e)
  have : Nonempty (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) := ⟨⟨⟨e, he⟩, t⟩⟩
  refine (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard).trans_eq ?_
  rw [Real.log_mul hle_121.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]

theorem MonotoneTensorFunctional.exists_period_endomorphism (F : MonotoneTensorFunctional Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (is_term_eval_section (affine_relation_bifiltration_transfer E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.nonneg_of_invariant_approximation _⟩
  obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.degree_nonneg_of_frame _ _) (hlen e he).le,
    fun e' lie_bracket_eq_zero_of_ne => (div_le_iff₀ (hlen e' lie_bracket_eq_zero_of_ne)).1 (hmax e' lie_bracket_eq_zero_of_ne), fun ρ _ => le_trans ?_ (F.valuation_le_section _ id ⟨e, he⟩)⟩
  rw [F.pair_indicator_eq_if, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left (le_log_ceil_exp_1 _) (F.degree_nonneg_of_frame _ _)

theorem MonotoneTensorFunctional.tensor_functional_log_card_bound (F : MonotoneTensorFunctional Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (is_term_eval_section (affine_relation_bifiltration_transfer E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  rw [← Fintype.card_coe E]
  refine F.evaluation_sum_bound _ id (add_nonneg hρ hL) fun e => ?_
  obtain ⟨h0, hL, hd⟩ := h e e.2
  rw [F.pair_indicator_eq_if, Fintype.card_fin]
  calc _ ≤ len e * (ρ / len e + 1) :=
        mul_le_mul hd (log_ceil_exp_le (div_nonneg hρ h0.le)) (Real.log_natCast_nonneg _) h0.le
    _ = ρ + len e := by field_simp
    _ ≤ ρ + L := by linarith

theorem weighted_edge_length_bound {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ) (hE : E.Nonempty) (hρ : 0 < ρ)
    (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    tensor_comparison (eval_section_eq_edge_sum en A) (exists_uniform_valuation_bound_of_is_algebraic m (affine_relation_bifiltration_transfer E len ρ)) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨t₀⟩ := nonempty_fin_ceil_exp (ρ / len e₀)
  have : Nonempty Λ := ⟨e₀.1⟩
  let N : E → ℝ := fun e => ∑ w ∈ edges_with_endpoints en e, Real.log (Fintype.card (A w))
  have hN : ∀ e, 0 ≤ N e := fun e => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  let k : E → ℕ := fun e => ⌈len e * N e / ρ⌉₊
  have h_loc_4981 := tensor_comparison_of_prod_le A en E k (fun e => ⌈Real.exp (ρ / len e)⌉₊) (fun w => (h w).imp_right And.left)
    fun e => prod_card_le_of_sum_log_le A _ (by
      have h1 : len e * N e / ρ ≤ k e := Nat.le_ceil _
      rw [div_le_iff₀ hρ] at h1
      rw [← mul_div_assoc, le_div_iff₀' (hlen e e.2)]
      exact h1)
  have hsum : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (sum_fiber_le_sum en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    obtain ⟨-, eva_108, hwe⟩ := mem_filter.1 hw
    exact hwe ▸ ((h w).resolve_left eva_108).2
  have hk : (∑ e, k e : ℝ) ≤ m := by
    have h1 : (∑ e, k e : ℝ) ≤ ∑ e : E, (len e * N e / ρ + 1) := sum_le_sum fun e _ =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_coe, nsmul_one] at h1
    refine h1.trans (le_of_mul_le_mul_left ?_ hρ)
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
    linarith
  have h_loc_5629 : ∀ e : E, tensor_comparison (finite_product_integrality {e.1.1, e.1.2}) (affine_relation_bifiltration_transfer E len ρ) :=
    tensor_comparison.tensor_comparison_component_sum (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => finite_product_integrality {e.1.1, e.1.2}
  refine (h_loc_4981.trans (tensor_comparison.family_comparison_of_pointwise fun i => h_loc_5629 i.1)).trans (tensor_comparison_of_card_le_2 _ (constant_assignment_weight_one ⟨e₀, he₀⟩ t₀) ?_)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact_mod_cast hk

theorem integral_tensor_pair_bound [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : MonotoneTensorFunctional Λ), F.val (is_term_eval_section (B i) id) ≤ a i * F.val (is_term_eval_section T₁ id) + c i * F.val (is_term_eval_section T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) ≤ α →
      ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ), (J : ℝ) ≤ Real.exp (η * j) ∧
        family_comparison_of_pointwise (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          rational_family_comparison (Real.exp (r * (j + α + β))) (R t) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic α T₁) (exists_uniform_valuation_bound_of_is_algebraic β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have complex_coordinates : 0 < η / 2 := half_pos hη
  have h0 : ∀ i, exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (a i) T₁) (exists_uniform_valuation_bound_of_is_algebraic (c i) T₂) ≠ 0 := fun i => siegel_product_ne_zero (siegel_pow_ne_zero h₁.2 _) (siegel_pow_ne_zero h₂.2 _)
  have ten_101 : ∀ i, ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, functional_comparison_bound (K * Real.exp (η / 2 * n)) (H ^ n) (exists_uniform_valuation_bound_of_is_algebraic n (B i))
      (exists_uniform_valuation_bound_of_is_algebraic n (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (a i) T₁) (exists_uniform_valuation_bound_of_is_algebraic (c i) T₂))) := fun i => by
    have h_loc_16134 := BasedComparisonFamily.eventually_exists_subexp_index_1 (S := B i) (h0 i) (fun F => by
      rw [F.mul _ _ _ (siegel_pow_ne_zero h₁.2 _) (siegel_pow_ne_zero h₂.2 _), F.pow, F.pow]
      exact h i F) complex_coordinates
    obtain ⟨m, hm, J, blo_104, hres⟩ := ((eventually_gt_atTop 0).and h_loc_16134).exists
    exact functional_comparison_bound.exists_subobject_reindexing (h0 i) complex_coordinates.le hm blo_104 hres
  choose K H hK hH ten_101 using ten_101
  have h_ne_zero_173 : ∀ i, 0 ≤ H i := fun i => zero_le_one.trans (hH i)
  have h_le_7456 : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => h_ne_zero_173 i
  have hl₁ := rational_family_bound_nonneg T₁
  have hl₂ := rational_family_bound_nonneg T₂
  refine ⟨∑ i, H i + exists_quartic_decomposition T₁ + exists_quartic_decomposition T₂, ?_⟩
  have h_loc_16619 : Tendsto (fun j : ℕ => Real.exp (η / 2 * j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop complex_coordinates)
  filter_upwards [h_loc_16619.eventually_ge_atTop (∏ i, K i)] with j hj ω α β hα hβ
  refine (functional_comparison_bound.prime_bound_finset_combination h₁ h₂ (H := ∑ i, H i) (fun i n => (ten_101 i n).mono le_rfl
    (pow_le_pow_left₀ (h_ne_zero_173 i) (single_le_sum (fun i _ => h_ne_zero_173 i) (mem_univ i)) n)) ω hα hβ).mono ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine (mul_le_mul_of_nonneg_right (auxiliary_product_pow_le_exp h_le_7456 j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hα0 : (0 : ℝ) ≤ α := α.cast_nonneg
    have h_ne_zero_1056 : (0 : ℝ) ≤ β := β.cast_nonneg
    nlinarith [mul_nonneg h_le_7456 hα0, mul_nonneg h_le_7456 h_ne_zero_1056, mul_nonneg hl₁ hj0, mul_nonneg hl₁ h_ne_zero_1056, mul_nonneg hl₂ hj0,
      mul_nonneg hl₂ hα0]

end Ari_102
