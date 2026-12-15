module

public import P.SublatticeShiftAndTailConditions_M18939
import P.ExistsUniformValuationBoundOfIsAlgebra_M49674
import P.EventuallyIntegralPolynomialApproximat_M27392
import P.TensorEstimatePolynomialTransform_M55033
import P.ExistsUniformValuationBoundOfIsAlgebra_M53096

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem WeightedFiniteSets.finite_family_comparison {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → WeightedFiniteSets V) :
    ∃ w : WeightedFiniteSets V, rational_weight_compatibility w.exists_ring_model_of_product_independence (family_comparison_of_pointwise fun i => (z i).exists_ring_model_of_product_independence) :=
  integral_functional_condition.family_comparison_of_pointwise fun i => integral_functional_condition.exists_ring_model_of_product_independence (z i)

section cl
variable {F : MonotoneTensorFunctional P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G)
  (hne_106 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG hne_106

set_option linter.unusedSectionVars false

theorem quadratic_form_sub_le (hT : Integral T) (h0 : T ≠ 0) : is_algebraic_of_mem_adjoin_1 F ℓ G T y ≤ F.val (is_term_eval_section T y) := by
  haveI := Fact.mk hℓ
  exact tensor_functional_estimate_2.quadratic_form_sub_le hne_106 (n := 1) (tensor_functional_estimate_2.mono hne_106 (tensor_functional_estimate_2.prime_condition_mono hne_106 (endomorphism_product_single T).1
    (tensor_functional_estimate_2.parametrization_of_codim_one (rational_functional_condition.regular_of_integral_fraction hT))) (by simp)) h0 one_pos

theorem subspace_divisor_of_le (h : tensor_comparison S T) (h0 : S ≠ 0) : is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_large_tensor_estimate hne_106 (h.exists_residue_specialization.local_factor_congruence h0) ha
  exact (hd.prime_condition_mono hne_106 (h.exists_uniform_valuation_bound_of_is_algebraic n)).quadratic_form_sub_le hne_106 h0 hn

theorem lift_bound_union_le (hS : S ≠ 0) (hT : T ≠ 0) :
    is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators S T) y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G S y + is_algebraic_of_mem_adjoin_1 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := half_pos hε
  obtain ⟨n, hn, hS', hT'⟩ := ((eventually_gt_atTop 0).and
    ((eventually_tensor_estimate hne_106 hS (lt_add_of_pos_right (is_algebraic_of_mem_adjoin_1 F ℓ G S y) h2)).and
    (eventually_tensor_estimate hne_106 hT (lt_add_of_pos_right (is_algebraic_of_mem_adjoin_1 F ℓ G T y) h2)))).exists
  have := (tensor_functional_estimate_2.prime_condition_mono hne_106 (configuration_weight_shift S T n).1 (hS'.exists_bounded_integer_kernel_generators hne_106 hT')).mono hne_106 (mul_add _ _ _).symm.le
  linarith [this.quadratic_form_sub_le hne_106 (siegel_product_ne_zero hS hT) hn]

theorem closure_inverse_power_eq (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) :
    is_algebraic_of_mem_adjoin_1 F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n T) y = n * is_algebraic_of_mem_adjoin_1 F ℓ G T y := by
  haveI := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · obtain ⟨m, hm, hd⟩ :=
      exists_large_tensor_estimate hne_106 h0 (lt_add_of_pos_right (is_algebraic_of_mem_adjoin_1 F ℓ G T y) (div_pos hε hn'))
    have := tensor_functional_estimate_2.prime_condition_mono hne_106 (S := exists_uniform_valuation_bound_of_is_algebraic m (exists_uniform_valuation_bound_of_is_algebraic n T)) (T := exists_uniform_valuation_bound_of_is_algebraic n (exists_uniform_valuation_bound_of_is_algebraic m T))
      (tensor_comparison.sub' (fun _ x i j => x j i) fun _ => Finset.prod_comm) (hd.exists_uniform_valuation_bound_of_is_algebraic hne_106 n)
    have := (this.mono hne_106 (mul_left_comm _ _ _).le).quadratic_form_sub_le hne_106 (siegel_pow_ne_zero h0 n) hm
    rwa [mul_add, mul_div_cancel₀ _ hn'.ne'] at this
  · obtain ⟨m, hm, hd⟩ := exists_large_tensor_estimate hne_106 (siegel_pow_ne_zero h0 n) ha
    have := (tensor_functional_estimate_2.prime_condition_mono hne_106 (mul_le_pow_add T m n).1 hd).tensor_multiplicity_bound hne_106 h0
    exact le_of_mul_le_mul_left (by rw [← mul_assoc]; exact_mod_cast this) (Nat.cast_pos.2 hm)

private theorem scaled_tensor_bound_le (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    is_algebraic_of_mem_adjoin_1 F ℓ G (c • T) y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hd⟩ := exists_large_tensor_estimate hne_106 h0 (lt_add_of_pos_right (is_algebraic_of_mem_adjoin_1 F ℓ G T y) hε)
  have := (hd.smul hne_106 (c ^ n)).mono hne_106
    (s := n * (is_algebraic_of_mem_adjoin_1 F ℓ G T y + ε - padicValRat ℓ c))
    (le_of_eq (by rw [padicValRat.pow]; push_cast; ring))
  rw [show c ^ n • exists_uniform_valuation_bound_of_is_algebraic n T = exists_uniform_valuation_bound_of_is_algebraic n (c • T) from funext fun _ => by
    simp [exists_uniform_valuation_bound_of_is_algebraic, Finset.prod_mul_distrib]] at this
  linarith [this.quadratic_form_sub_le hne_106 (smul_ne_zero hc h0) hn]

theorem scaled_tensor_bound_eq (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    is_algebraic_of_mem_adjoin_1 F ℓ G (c • T) y = is_algebraic_of_mem_adjoin_1 F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_antisymm (scaled_tensor_bound_le hℓ hG hne_106 h0 hc) ?_
  have := scaled_tensor_bound_le hℓ hG hne_106 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv] at this
  push_cast at this
  linarith

private theorem matrix_lift_monotone {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : weighted_integer_polynomial_family_condition A e S T)
    (h0 : S ≠ 0) :
    is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_large_tensor_estimate hne_106 (h.local_factor_congruence h0) ha
  have := tensor_functional_estimate_2.lift_bound_of_functional_estimate hG hne_106 (h.exists_uniform_valuation_bound_of_is_algebraic n) (siegel_pow_ne_zero h0 n) hd
  rw [closure_inverse_power_eq hℓ hG hne_106 h0 hn] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 hn)

theorem eventually_integral_polynomial_approximation (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧
      (∀ x, ∃ k : ℤ, exists_uniform_valuation_bound_of_is_algebraic n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (is_term_eval_section T y) - is_algebraic_of_mem_adjoin_1 F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (is_term_eval_section U y) ≤ n * F.val (is_term_eval_section T y) - η) := by
  haveI := Fact.mk hℓ
  filter_upwards [eventually_tensor_estimate hne_106 h0 (lt_add_of_pos_right (is_algebraic_of_mem_adjoin_1 F ℓ G T y) hε)] with n hd η
  exact (hd.eventually_integral_polynomial_approximation hG hne_106 (hT.exists_uniform_valuation_bound_of_is_algebraic n) _).imp fun b ⟨U, hU, hc, hb, wed_100⟩ =>
    ⟨U, hU, hc, hb, fun h => (wed_100 h).trans_eq (by ring)⟩

private theorem tensor_kernel_composition (hS : S ≠ 0) (hT : T ≠ 0) (hU : integral_functional_condition U) :
    is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators S (exists_bounded_integer_kernel_generators T U)) y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators S T) y + F.val (is_term_eval_section U y) := by
  linarith [subspace_divisor_of_le hℓ hG hne_106 (kernel_generators_assoc S T U).2 (siegel_product_ne_zero hS (siegel_product_ne_zero hT hU.local_factor_congruence)),
    lift_bound_union_le hℓ hG hne_106 (siegel_product_ne_zero hS hT) hU.local_factor_congruence, quadratic_form_sub_le hℓ hG hne_106 hU.finite_monomial_family_bound hU.local_factor_congruence]

omit hℓ hG hne_106 in
private theorem le_tensor_functional_estimate {a : ℝ}
    (h : ∀ z : WeightedFiniteSets V, a ≤ is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence) y - F.val (is_term_eval_section z.exists_ring_model_of_product_independence y)) :
    a ≤ tensor_functional_estimate_1 F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact h z)

private theorem exists_section_valuation_gap_lt {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → tensor_functional_estimate_1 F ℓ G (T i) y < s) :
    ∃ w : WeightedFiniteSets V, ∀ i, T i ≠ 0 →
      is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators (T i) w.exists_ring_model_of_product_independence) y - F.val (is_term_eval_section w.exists_ring_model_of_product_independence y) < s := by
  let d : ι → WeightedFiniteSets V → ℝ := fun i z => is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators (T i) z.exists_ring_model_of_product_independence) y - F.val (is_term_eval_section z.exists_ring_model_of_product_independence y)
  have hz : ∀ i, ∃ z : WeightedFiniteSets V, T i ≠ 0 → d i z < s := fun i => by
    by_contra! hc
    exact (h i (hc ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (le_tensor_functional_estimate fun z => (hc z).2)
  choose z hz using hz
  have key : ∀ i, T i ≠ 0 → ∀ a b w : WeightedFiniteSets V, rational_weight_compatibility w.exists_ring_model_of_product_independence (exists_bounded_integer_kernel_generators a.exists_ring_model_of_product_independence b.exists_ring_model_of_product_independence) → d i w ≤ d i a :=
      fun i hi a b w e => by
    simp only [d]
    linarith [subspace_divisor_of_le hℓ hG hne_106 (tensor_comparison.exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix (T i)) e.1) (siegel_product_ne_zero hi w.model_ne_zero_of_coeff_ne_zero),
      tensor_kernel_composition hℓ hG hne_106 hi a.model_ne_zero_of_coeff_ne_zero (integral_functional_condition.exists_ring_model_of_product_independence b), F.exists_residue_specialization e.2.exists_residue_specialization y,
      F.mul _ _ y a.model_ne_zero_of_coeff_ne_zero b.model_ne_zero_of_coeff_ne_zero]
  let r : WeightedFiniteSets V → WeightedFiniteSets V → Prop := fun a b => ∀ i, T i ≠ 0 → d i b ≤ d i a
  haveI : IsTrans (WeightedFiniteSets V) r := ⟨fun a b c h1 h2 i hi => (h2 i hi).trans (h1 i hi)⟩
  haveI : Nonempty (WeightedFiniteSets V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed r id := fun a b => by
    obtain ⟨w, e⟩ := integral_functional_condition.exists_bounded_integer_kernel_generators (integral_functional_condition.exists_ring_model_of_product_independence a) (integral_functional_condition.exists_ring_model_of_product_independence b)
    exact ⟨w, (key · · a b w e),
      (key · · b a w ⟨e.1.trans (generator_swap_relation _ _).1, (generator_swap_relation _ _).1.trans e.2⟩)⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : SublatticeShiftAndTailConditions F ℓ G y)
include ht

theorem section_value_difference (h0 : T ≠ 0) (z : WeightedFiniteSets V) :
    tensor_functional_estimate_1 F ℓ G T y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence) y - F.val (is_term_eval_section z.exists_ring_model_of_product_independence y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have := subspace_divisor_of_le hℓ hG hne_106 (S := T x • w.exists_ring_model_of_product_independence) (T := exists_bounded_integer_kernel_generators T w.exists_ring_model_of_product_independence)
    (tensor_comparison.sub' (fun v a => (x v, a)) fun _ => by simp [exists_bounded_integer_kernel_generators])
    (smul_ne_zero hx w.model_ne_zero_of_coeff_ne_zero)
  rw [scaled_tensor_bound_eq hℓ hG hne_106 w.model_ne_zero_of_coeff_ne_zero hx] at this
  linarith [ht w]

private theorem tensor_functional_difference_bound (h0 : T ≠ 0) (hU : integral_functional_condition U) :
    tensor_functional_estimate_1 F ℓ G T y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators T U) y - F.val (is_term_eval_section U y) := by
  obtain ⟨w, e⟩ := hU
  linarith [subspace_divisor_of_le hℓ hG hne_106 (tensor_comparison.exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix T) e.1) (siegel_product_ne_zero h0 w.model_ne_zero_of_coeff_ne_zero),
    section_value_difference hℓ hG hne_106 ht h0 w, F.congr e y]

theorem tensor_functional_le_section (hT : Integral T) (h0 : T ≠ 0) : tensor_functional_estimate_1 F ℓ G T y ≤ F.val (is_term_eval_section T y) := by
  let z : WeightedFiniteSets V := ⟨0, Fin.elim0, Fin.elim0⟩
  linarith [section_value_difference hℓ hG hne_106 ht h0 z, F.mul T z.exists_ring_model_of_product_independence y h0 z.model_ne_zero_of_coeff_ne_zero,
    quadratic_form_sub_le hℓ hG hne_106 (hT.exists_bounded_integer_kernel_generators z.finite_monomial_family_bound) (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero)]

theorem tensor_functional_prime_smul (h0 : T ≠ 0) : tensor_functional_estimate_1 F ℓ G ((ℓ : ℚ) • T) y = tensor_functional_estimate_1 F ℓ G T y - 1 := by
  have h_ne_zero_134 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hk (z : WeightedFiniteSets V) :
      is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators ((ℓ : ℚ) • T) z.exists_ring_model_of_product_independence) y = is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence) y - 1 := by
    rw [show exists_bounded_integer_kernel_generators ((ℓ : ℚ) • T) z.exists_ring_model_of_product_independence = (ℓ : ℚ) • exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence from
        funext fun _ => by simp [exists_bounded_integer_kernel_generators, mul_assoc],
      scaled_tensor_bound_eq hℓ hG hne_106 (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero) h_ne_zero_134, padicValRat.self hℓ.one_lt]
    simp
  refine le_antisymm (le_sub_iff_add_le.2 (le_tensor_functional_estimate fun z => ?_)) (le_tensor_functional_estimate fun z => ?_) <;>
    linarith [hk z, section_value_difference hℓ hG hne_106 ht (smul_ne_zero h_ne_zero_134 h0) z, section_value_difference hℓ hG hne_106 ht h0 z]

theorem tensor_functional_le_of_comparison (h : tensor_comparison S T) (h0 : S ≠ 0) : tensor_functional_estimate_1 F ℓ G S y ≤ tensor_functional_estimate_1 F ℓ G T y :=
  le_tensor_functional_estimate fun z => by
    linarith [section_value_difference hℓ hG hne_106 ht h0 z,
      subspace_divisor_of_le hℓ hG hne_106 (tensor_comparison.exists_bounded_integer_kernel_generators h (tensor_comparison.exists_root_reflection_matrix z.exists_ring_model_of_product_independence)) (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero)]

theorem tensor_functional_kernel_le (hS : S ≠ 0) (hT : T ≠ 0) :
    tensor_functional_estimate_1 F ℓ G (exists_bounded_integer_kernel_generators S T) y ≤ tensor_functional_estimate_1 F ℓ G S y + tensor_functional_estimate_1 F ℓ G T y :=
  sub_le_iff_le_add.1 <| le_tensor_functional_estimate fun z => sub_le_comm.1 <| le_tensor_functional_estimate fun w => by
    linarith [tensor_functional_difference_bound hℓ hG hne_106 ht (siegel_product_ne_zero hS hT) ((integral_functional_condition.exists_ring_model_of_product_independence z).exists_bounded_integer_kernel_generators (integral_functional_condition.exists_ring_model_of_product_independence w)),
      subspace_divisor_of_le hℓ hG hne_106 (S := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators S T) (exists_bounded_integer_kernel_generators z.exists_ring_model_of_product_independence w.exists_ring_model_of_product_independence)) (T := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators S z.exists_ring_model_of_product_independence) (exists_bounded_integer_kernel_generators T w.exists_ring_model_of_product_independence))
        (tensor_comparison.sub' (fun _ p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) fun _ => by simp only [exists_bounded_integer_kernel_generators]; ring)
        (siegel_product_ne_zero (siegel_product_ne_zero hS hT) (siegel_product_ne_zero z.model_ne_zero_of_coeff_ne_zero w.model_ne_zero_of_coeff_ne_zero)),
      lift_bound_union_le hℓ hG hne_106 (siegel_product_ne_zero hS z.model_ne_zero_of_coeff_ne_zero) (siegel_product_ne_zero hT w.model_ne_zero_of_coeff_ne_zero),
      F.mul z.exists_ring_model_of_product_independence w.exists_ring_model_of_product_independence y z.model_ne_zero_of_coeff_ne_zero w.model_ne_zero_of_coeff_ne_zero]

theorem tensor_functional_power (n : ℕ) (h0 : T ≠ 0) : tensor_functional_estimate_1 F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n T) y = n * tensor_functional_estimate_1 F ℓ G T y := by
  rcases n with _ | n
  · refine le_antisymm ?_ (le_tensor_functional_estimate fun z => ?_)
    · simpa [F.pow] using
        tensor_functional_le_section hℓ hG hne_106 ht (T := exists_uniform_valuation_bound_of_is_algebraic 0 T) (fun _ => ⟨1, by simp [exists_uniform_valuation_bound_of_is_algebraic]⟩) (siegel_pow_ne_zero h0 0)
    · push_cast
      linarith [ht z, subspace_divisor_of_le hℓ hG hne_106 (S := z.exists_ring_model_of_product_independence) (T := exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic 0 T) z.exists_ring_model_of_product_independence)
        (tensor_comparison.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic]) z.model_ne_zero_of_coeff_ne_zero]
  have hm' : (0 : ℝ) < ↑(n + 1) := by positivity
  refine le_antisymm ((div_le_iff₀' hm').1 (le_tensor_functional_estimate fun z => ?_)) (le_tensor_functional_estimate fun z => ?_)
  · rw [div_le_iff₀ hm']
    linarith [tensor_functional_difference_bound hℓ hG hne_106 ht (siegel_pow_ne_zero h0 (n + 1)) ((integral_functional_condition.exists_ring_model_of_product_independence z).exists_uniform_valuation_bound_of_is_algebraic (n + 1)),
      subspace_divisor_of_le hℓ hG hne_106 (configuration_weight_shift T z.exists_ring_model_of_product_independence (n + 1)).2
        (siegel_product_ne_zero (siegel_pow_ne_zero h0 _) (siegel_pow_ne_zero z.model_ne_zero_of_coeff_ne_zero _)),
      closure_inverse_power_eq hℓ hG hne_106 (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero) n.succ_pos, F.pow z.exists_ring_model_of_product_independence y (n + 1)]
  · have := mul_le_mul_of_nonneg_left (section_value_difference hℓ hG hne_106 ht h0 z) hm'.le
    have := closure_inverse_power_eq hℓ hG hne_106 (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero) n.succ_pos
    have := subspace_divisor_of_le hℓ hG hne_106 (S := exists_uniform_valuation_bound_of_is_algebraic (n + 1) (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence))
      (T := exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (n + 1) T) (exists_bounded_integer_kernel_generators z.exists_ring_model_of_product_independence (exists_uniform_valuation_bound_of_is_algebraic n z.exists_ring_model_of_product_independence)))
      (tensor_comparison.sub' (fun _ x => (fun i => (x i).1, (x 0).2, fun j => (x j.succ).2)) fun _ => by
        simp only [exists_uniform_valuation_bound_of_is_algebraic, exists_bounded_integer_kernel_generators, Fin.prod_univ_succ, Finset.prod_mul_distrib])
      (siegel_pow_ne_zero (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero) _)
    push_cast at *
    linarith [tensor_kernel_composition hℓ hG hne_106 (siegel_pow_ne_zero h0 (n + 1)) z.model_ne_zero_of_coeff_ne_zero ((integral_functional_condition.exists_ring_model_of_product_independence z).exists_uniform_valuation_bound_of_is_algebraic n),
      F.pow z.exists_ring_model_of_product_independence y n]

theorem tensor_functional_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → tensor_functional_estimate_1 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    tensor_functional_estimate_1 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := exists_section_valuation_gap_lt hℓ hG hne_106 T
    fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have := tensor_sum_log_bound hne_106 (fun i => exists_bounded_integer_kernel_generators (T i) w.exists_ring_model_of_product_independence) (s := s + ε + F.val (is_term_eval_section w.exists_ring_model_of_product_independence y))
    (fun i hi => by
      linarith [hw i fun h => hi (by ext; simp [h, exists_bounded_integer_kernel_generators])])
    (by rw [← kernel_generators_sum T w.exists_ring_model_of_product_independence]; exact siegel_product_ne_zero h0 w.model_ne_zero_of_coeff_ne_zero)
  rw [← kernel_generators_sum T w.exists_ring_model_of_product_independence] at this
  linarith [section_value_difference hℓ hG hne_106 ht h0 w]

theorem tensor_functional_le_of_domination {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : weighted_integer_polynomial_family_condition A e S T)
    (h0 : S ≠ 0) :
    tensor_functional_estimate_1 F ℓ G S y ≤ tensor_functional_estimate_1 F ℓ G T y :=
  le_tensor_functional_estimate fun z => by
    obtain ⟨B, hB⟩ := h.integer_kernel_generator_comparison z.exists_ring_model_of_product_independence
    linarith [section_value_difference hℓ hG hne_106 ht h0 z, matrix_lift_monotone hℓ hG hne_106 hB (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero)]

theorem tensor_functional_product_bound {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V)
    (h0 : T ≠ 0) :
    tensor_functional_estimate_1 F ℓ G (exists_bounded_integer_kernel_generators T (finite_product_integrality (A := M) U)) y =
      tensor_functional_estimate_1 F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hu := F.eval_section_val (A := M) U y
  have hu0 := finite_assignment_bound (A := M) U
  refine le_antisymm ?_ (le_tensor_functional_estimate fun z => ?_)
  · linarith [tensor_functional_kernel_le hℓ hG hne_106 ht h0 hu0, tensor_functional_le_section hℓ hG hne_106 ht (integral_finset_construction (A := M) U) hu0]
  · linarith [subspace_divisor_of_le hℓ hG hne_106 (kernel_generators_assoc T (finite_product_integrality (A := M) U) z.exists_ring_model_of_product_independence).2
        (siegel_product_ne_zero h0 (siegel_product_ne_zero hu0 z.model_ne_zero_of_coeff_ne_zero)),
      tensor_functional_difference_bound hℓ hG hne_106 ht h0 ((integral_functional_condition.finite_product_integrality (M := M) U).exists_bounded_integer_kernel_generators (integral_functional_condition.exists_ring_model_of_product_independence z)),
      F.mul _ _ y hu0 z.model_ne_zero_of_coeff_ne_zero]

def normalized_flat_functional : BoundedTensorFunctional V where
  val T := tensor_functional_estimate_1 F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.g_nonneg_1 _
  standard_growth_le U := ((canonical_tensor_functional F y).standard_growth_le U).trans hG
  mono := tensor_functional_le_of_comparison hℓ hG hne_106 ht
  kernel_generators_eq := tensor_functional_kernel_le hℓ hG hne_106 ht
  pow := tensor_functional_power hℓ hG hne_106 ht
  sum_le T _ := tensor_functional_sum_le hℓ hG hne_106 ht T
  siegel_value_le_of_polynomial_map := tensor_functional_le_of_domination hℓ hG hne_106 ht
  unit := tensor_functional_product_bound hℓ hG hne_106 ht
end cl

end Ari_102.FiniteConfigurations
