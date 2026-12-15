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
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem WeightedFiniteSets.finite_family_comparison {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → WeightedFiniteSets V) :
    ∃ w : WeightedFiniteSets V, rational_weight_compatibility w.exists_ring_model_of_product_independence (family_comparison_of_pointwise fun i => (z i).exists_ring_model_of_product_independence) := integral_functional_condition.family_comparison_of_pointwise fun i => .exists_ring_model_of_product_independence (z i)

section cl
variable {F : MonotoneTensorFunctional P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hne_106 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG hne_106

set_option linter.unusedSectionVars false

theorem quadratic_form_sub_le (hT : Integral T) (h0 : T ≠ 0) : is_algebraic_of_mem_adjoin_1 F ℓ G T y ≤ F.val (is_term_eval_section T y) := by
  have := Fact.mk hℓ
  refine tensor_functional_estimate_2.quadratic_form_sub_le hne_106 ?_ h0 one_pos
  simpa [F.pow] using tensor_functional_estimate_2.parametrization_of_codim_one (F := F) (G := G) (y := y) (rational_functional_condition.regular_of_integral_fraction (ℓ := ℓ) (hT.exists_uniform_valuation_bound_of_is_algebraic 1))

theorem subspace_divisor_of_le (h : tensor_comparison S T) (h0 : S ≠ 0) : is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_large_tensor_estimate hne_106 (h.exists_residue_specialization.local_factor_congruence h0) ha
  exact (hd.prime_condition_mono hne_106 (h.exists_uniform_valuation_bound_of_is_algebraic n)).quadratic_form_sub_le hne_106 h0 hn

theorem lift_bound_union_le (hS : S ≠ 0) (hT : T ≠ 0) : is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators S T) y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G S y + is_algebraic_of_mem_adjoin_1 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_tensor_estimate hne_106 hS ha).and (eventually_tensor_estimate hne_106 hT hb))).exists
  exact tensor_functional_estimate_2.quadratic_form_sub_le hne_106 (mul_add (n : ℝ) a b ▸ (h1.exists_bounded_integer_kernel_generators hne_106 h2).prime_condition_mono hne_106 (configuration_weight_shift S T n).1) (siegel_product_ne_zero hS hT) hn

theorem closure_inverse_power_eq (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : is_algebraic_of_mem_adjoin_1 F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n T) y = n * is_algebraic_of_mem_adjoin_1 F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := exists_large_tensor_estimate hne_106 h0 ha
    refine tensor_functional_estimate_2.quadratic_form_sub_le hne_106 ?_ (siegel_pow_ne_zero h0 n) hm
    rw [mul_left_comm]
    exact (hd.exists_uniform_valuation_bound_of_is_algebraic hne_106 n).prime_condition_mono hne_106
      (tensor_comparison.sub' (T := exists_uniform_valuation_bound_of_is_algebraic n (exists_uniform_valuation_bound_of_is_algebraic m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := exists_large_tensor_estimate hne_106 (siegel_pow_ne_zero h0 n) ha
    have := (hd.prime_condition_mono hne_106 (mul_le_pow_add T m n).1).tensor_multiplicity_bound hne_106 h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem scaled_tensor_bound_le (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    is_algebraic_of_mem_adjoin_1 F ℓ G (c • T) y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := exists_large_tensor_estimate hne_106 h0 ha
  refine tensor_functional_estimate_2.quadratic_form_sub_le hne_106 ?_ (smul_ne_zero hc h0) hn
  rw [show exists_uniform_valuation_bound_of_is_algebraic n (c • T) = c ^ n • exists_uniform_valuation_bound_of_is_algebraic n T from funext fun _ => by simp [exists_uniform_valuation_bound_of_is_algebraic, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul hne_106 (c ^ n)

theorem scaled_tensor_bound_eq (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : is_algebraic_of_mem_adjoin_1 F ℓ G (c • T) y = is_algebraic_of_mem_adjoin_1 F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (scaled_tensor_bound_le hℓ hG hne_106 h0 hc) ?_
  have := scaled_tensor_bound_le hℓ hG hne_106 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem matrix_lift_monotone {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : weighted_integer_polynomial_family_condition A e S T) (h0 : S ≠ 0) :
    is_algebraic_of_mem_adjoin_1 F ℓ G S y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_large_tensor_estimate hne_106 (h.local_factor_congruence h0) ha
  have := hd.lift_bound_of_functional_estimate hG hne_106 (h.exists_uniform_valuation_bound_of_is_algebraic n) (siegel_pow_ne_zero h0 n)
  rw [closure_inverse_power_eq hℓ hG hne_106 h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem eventually_integral_polynomial_approximation (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, exists_uniform_valuation_bound_of_is_algebraic n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (is_term_eval_section T y) - is_algebraic_of_mem_adjoin_1 F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (is_term_eval_section U y) ≤ n * F.val (is_term_eval_section T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [eventually_tensor_estimate (F := F) (ℓ := ℓ) (y := y) hne_106 h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, wed_100⟩ :=
    hn.eventually_integral_polynomial_approximation hG hne_106 (hT.exists_uniform_valuation_bound_of_is_algebraic n) (n * (F.val (is_term_eval_section T y) - is_algebraic_of_mem_adjoin_1 F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (wed_100 h).trans_eq (by ring)⟩

private theorem tensor_kernel_composition (hS : S ≠ 0) (hT : T ≠ 0) (hU : integral_functional_condition U) :
    is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators S (exists_bounded_integer_kernel_generators T U)) y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators S T) y + F.val (is_term_eval_section U y) :=
  (subspace_divisor_of_le hℓ hG hne_106 (kernel_generators_assoc S T U).2 (siegel_product_ne_zero hS (siegel_product_ne_zero hT hU.local_factor_congruence))).trans
    ((lift_bound_union_le hℓ hG hne_106 (siegel_product_ne_zero hS hT) hU.local_factor_congruence).trans
      (add_le_add le_rfl (quadratic_form_sub_le hℓ hG hne_106 hU.finite_monomial_family_bound hU.local_factor_congruence)))

omit hℓ hG hne_106 in
private theorem le_tensor_functional_estimate {a : ℝ} (h : ∀ z : WeightedFiniteSets V, a ≤ is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence) y - F.val (is_term_eval_section z.exists_ring_model_of_product_independence y)) :
    a ≤ tensor_functional_estimate_1 F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem exists_section_valuation_gap_lt {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → tensor_functional_estimate_1 F ℓ G (T i) y < s) :
    ∃ w : WeightedFiniteSets V, ∀ i, T i ≠ 0 → is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators (T i) w.exists_ring_model_of_product_independence) y - F.val (is_term_eval_section w.exists_ring_model_of_product_independence y) < s := by
  let d (i : ι) (z : WeightedFiniteSets V) : ℝ := is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators (T i) z.exists_ring_model_of_product_independence) y - F.val (is_term_eval_section z.exists_ring_model_of_product_independence y)
  have hz (i : ι) : ∃ z : WeightedFiniteSets V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (le_tensor_functional_estimate fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : WeightedFiniteSets V} (hw : rational_weight_compatibility w.exists_ring_model_of_product_independence (exists_bounded_integer_kernel_generators z.exists_ring_model_of_product_independence z'.exists_ring_model_of_product_independence)) (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := subspace_divisor_of_le hℓ hG hne_106 ((tensor_comparison.exists_root_reflection_matrix (T i)).exists_bounded_integer_kernel_generators hw.1) (siegel_product_ne_zero hi w.model_ne_zero_of_coeff_ne_zero)
    have h2 := tensor_kernel_composition hℓ hG hne_106 hi z.model_ne_zero_of_coeff_ne_zero (.exists_ring_model_of_product_independence z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.model_ne_zero_of_coeff_ne_zero z'.model_ne_zero_of_coeff_ne_zero)
    simp only [d]
    linarith
  have : IsTrans (WeightedFiniteSets V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (WeightedFiniteSets V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : WeightedFiniteSets V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (integral_functional_condition.exists_ring_model_of_product_independence z).exists_bounded_integer_kernel_generators (.exists_ring_model_of_product_independence z')
    ⟨w, key hw, key ⟨hw.1.trans (generator_swap_relation _ _).1, (generator_swap_relation _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : SublatticeShiftAndTailConditions F ℓ G y)
include ht

theorem section_value_difference (h0 : T ≠ 0) (z : WeightedFiniteSets V) :
    tensor_functional_estimate_1 F ℓ G T y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence) y - F.val (is_term_eval_section z.exists_ring_model_of_product_independence y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := subspace_divisor_of_le hℓ hG hne_106 (S := T x • w.exists_ring_model_of_product_independence) (T := exists_bounded_integer_kernel_generators T w.exists_ring_model_of_product_independence) (tensor_comparison.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.model_ne_zero_of_coeff_ne_zero)
  rw [scaled_tensor_bound_eq hℓ hG hne_106 w.model_ne_zero_of_coeff_ne_zero hx] at h
  linarith [ht w]

private theorem tensor_functional_difference_bound (h0 : T ≠ 0) (hU : integral_functional_condition U) :
    tensor_functional_estimate_1 F ℓ G T y ≤ is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators T U) y - F.val (is_term_eval_section U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (section_value_difference hℓ hG hne_106 ht h0 w).trans
    (sub_le_sub_right (subspace_divisor_of_le hℓ hG hne_106 ((tensor_comparison.exists_root_reflection_matrix T).exists_bounded_integer_kernel_generators hw.1) (siegel_product_ne_zero h0 w.model_ne_zero_of_coeff_ne_zero)) _)

theorem tensor_functional_le_section (hT : Integral T) (h0 : T ≠ 0) : tensor_functional_estimate_1 F ℓ G T y ≤ F.val (is_term_eval_section T y) := by
  let z : WeightedFiniteSets V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := quadratic_form_sub_le hℓ hG hne_106 (hT.exists_bounded_integer_kernel_generators z.finite_monomial_family_bound) (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero)
  rw [F.mul _ _ y h0 z.model_ne_zero_of_coeff_ne_zero] at h
  linarith [section_value_difference hℓ hG hne_106 ht h0 z]

theorem tensor_functional_prime_smul (h0 : T ≠ 0) : tensor_functional_estimate_1 F ℓ G ((ℓ : ℚ) • T) y = tensor_functional_estimate_1 F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : WeightedFiniteSets V) : is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators ((ℓ : ℚ) • T) z.exists_ring_model_of_product_independence) y = is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence) y - 1 := by
    rw [show exists_bounded_integer_kernel_generators ((ℓ : ℚ) • T) z.exists_ring_model_of_product_independence = (ℓ : ℚ) • exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence from funext fun _ => mul_assoc _ _ _,
      scaled_tensor_bound_eq hℓ hG hne_106 (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (le_tensor_functional_estimate fun z => ?_)) (le_tensor_functional_estimate fun z => ?_)
  · linarith [section_value_difference hℓ hG hne_106 ht (smul_ne_zero hc h0) z, key z]
  · linarith [section_value_difference hℓ hG hne_106 ht h0 z, key z]

theorem tensor_functional_le_of_comparison (h : tensor_comparison S T) (h0 : S ≠ 0) : tensor_functional_estimate_1 F ℓ G S y ≤ tensor_functional_estimate_1 F ℓ G T y :=
  le_tensor_functional_estimate fun z => (section_value_difference hℓ hG hne_106 ht h0 z).trans
    (sub_le_sub_right (subspace_divisor_of_le hℓ hG hne_106 (h.exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix _)) (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero)) _)

theorem tensor_functional_kernel_le (hS : S ≠ 0) (hT : T ≠ 0) :
    tensor_functional_estimate_1 F ℓ G (exists_bounded_integer_kernel_generators S T) y ≤ tensor_functional_estimate_1 F ℓ G S y + tensor_functional_estimate_1 F ℓ G T y := by
  refine sub_le_iff_le_add.1 (le_tensor_functional_estimate fun z => sub_le_comm.1 (le_tensor_functional_estimate fun w => ?_))
  have h1 := tensor_functional_difference_bound hℓ hG hne_106 ht (siegel_product_ne_zero hS hT) ((integral_functional_condition.exists_ring_model_of_product_independence z).exists_bounded_integer_kernel_generators (.exists_ring_model_of_product_independence w))
  have h2 := subspace_divisor_of_le hℓ hG hne_106 (S := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators S T) (exists_bounded_integer_kernel_generators z.exists_ring_model_of_product_independence w.exists_ring_model_of_product_independence)) (T := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators S z.exists_ring_model_of_product_independence) (exists_bounded_integer_kernel_generators T w.exists_ring_model_of_product_independence))
    (tensor_comparison.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (siegel_product_ne_zero (siegel_product_ne_zero hS hT) (siegel_product_ne_zero z.model_ne_zero_of_coeff_ne_zero w.model_ne_zero_of_coeff_ne_zero))
  have h3 := lift_bound_union_le hℓ hG hne_106 (siegel_product_ne_zero hS z.model_ne_zero_of_coeff_ne_zero) (siegel_product_ne_zero hT w.model_ne_zero_of_coeff_ne_zero)
  rw [F.mul _ _ y z.model_ne_zero_of_coeff_ne_zero w.model_ne_zero_of_coeff_ne_zero] at h1
  linarith

theorem tensor_functional_power (n : ℕ) (h0 : T ≠ 0) : tensor_functional_estimate_1 F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n T) y = n * tensor_functional_estimate_1 F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (le_tensor_functional_estimate fun z => sub_nonneg.2 ((ht z).trans (subspace_divisor_of_le hℓ hG hne_106 ?_ z.model_ne_zero_of_coeff_ne_zero)))
    · simpa [F.pow] using tensor_functional_le_section hℓ hG hne_106 ht (T := exists_uniform_valuation_bound_of_is_algebraic 0 T) (fun _ => ⟨1, by simp [exists_uniform_valuation_bound_of_is_algebraic]⟩) (siegel_pow_ne_zero h0 0)
    · exact tensor_comparison.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : WeightedFiniteSets V) := closure_inverse_power_eq hℓ hG hne_106 (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (le_tensor_functional_estimate fun z => (div_le_iff₀' hn).2 ?_)) (le_tensor_functional_estimate fun z => ?_)
  ·
    have h1 := tensor_functional_difference_bound hℓ hG hne_106 ht (siegel_pow_ne_zero h0 (n + 1)) ((integral_functional_condition.exists_ring_model_of_product_independence z).exists_uniform_valuation_bound_of_is_algebraic (n + 1))
    have h2 := subspace_divisor_of_le hℓ hG hne_106 (configuration_weight_shift T z.exists_ring_model_of_product_independence (n + 1)).2
      (siegel_product_ne_zero (siegel_pow_ne_zero h0 _) (siegel_pow_ne_zero z.model_ne_zero_of_coeff_ne_zero _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (section_value_difference hℓ hG hne_106 ht h0 z) hn.le
    have h2 := subspace_divisor_of_le hℓ hG hne_106 (S := exists_uniform_valuation_bound_of_is_algebraic (n + 1) (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence)) (T := exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (n + 1) T) (exists_bounded_integer_kernel_generators z.exists_ring_model_of_product_independence (exists_uniform_valuation_bound_of_is_algebraic n z.exists_ring_model_of_product_independence)))
      ((configuration_weight_shift T z.exists_ring_model_of_product_independence (n + 1)).1.trans ((tensor_comparison.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators
        (tensor_comparison.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (siegel_pow_ne_zero (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero) _)
    have h3 := tensor_kernel_composition hℓ hG hne_106 (siegel_pow_ne_zero h0 (n + 1)) z.model_ne_zero_of_coeff_ne_zero ((integral_functional_condition.exists_ring_model_of_product_independence z).exists_uniform_valuation_bound_of_is_algebraic n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem tensor_functional_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → tensor_functional_estimate_1 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    tensor_functional_estimate_1 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := exists_section_valuation_gap_lt hℓ hG hne_106 T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := section_value_difference hℓ hG hne_106 ht h0 w
  have h2 := tensor_sum_log_bound (F := F) (ℓ := ℓ) (y := y) hne_106 (fun i => exists_bounded_integer_kernel_generators (T i) w.exists_ring_model_of_product_independence) (s := s + ε + F.val (is_term_eval_section w.exists_ring_model_of_product_independence y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [exists_bounded_integer_kernel_generators, h]))).le)
    (kernel_generators_sum T w.exists_ring_model_of_product_independence ▸ siegel_product_ne_zero h0 w.model_ne_zero_of_coeff_ne_zero)
  rw [kernel_generators_sum] at h1
  linarith

theorem tensor_functional_le_of_domination {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : weighted_integer_polynomial_family_condition A e S T) (h0 : S ≠ 0) :
    tensor_functional_estimate_1 F ℓ G S y ≤ tensor_functional_estimate_1 F ℓ G T y :=
  le_tensor_functional_estimate fun z =>
    let ⟨_, hB⟩ := h.integer_kernel_generator_comparison z.exists_ring_model_of_product_independence
    (section_value_difference hℓ hG hne_106 ht h0 z).trans
      (sub_le_sub_right (matrix_lift_monotone hℓ hG hne_106 hB (siegel_product_ne_zero h0 z.model_ne_zero_of_coeff_ne_zero)) _)

theorem tensor_functional_product_bound {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    tensor_functional_estimate_1 F ℓ G (exists_bounded_integer_kernel_generators T (finite_product_integrality (A := M) U)) y =
      tensor_functional_estimate_1 F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : integral_functional_condition (finite_product_integrality (A := M) U) := .finite_product_integrality U
  rw [← F.eval_section_val]
  refine le_antisymm ((tensor_functional_kernel_le hℓ hG hne_106 ht h0 hU.local_factor_congruence).trans
    (add_le_add le_rfl (tensor_functional_le_section hℓ hG hne_106 ht hU.finite_monomial_family_bound hU.local_factor_congruence))) (le_tensor_functional_estimate fun z => ?_)
  have h1 := tensor_functional_difference_bound hℓ hG hne_106 ht h0 (hU.exists_bounded_integer_kernel_generators (.exists_ring_model_of_product_independence z))
  have h2 := subspace_divisor_of_le hℓ hG hne_106 (kernel_generators_assoc T (finite_product_integrality (A := M) U) z.exists_ring_model_of_product_independence).2
    (siegel_product_ne_zero h0 (siegel_product_ne_zero hU.local_factor_congruence z.model_ne_zero_of_coeff_ne_zero))
  rw [F.mul _ _ y hU.local_factor_congruence z.model_ne_zero_of_coeff_ne_zero] at h1
  linarith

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
