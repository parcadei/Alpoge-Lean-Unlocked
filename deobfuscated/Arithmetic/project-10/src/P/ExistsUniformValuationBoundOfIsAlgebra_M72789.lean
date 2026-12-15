module

public import P.ExistsQuarticDecomposition_M41801

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open LogarithmicSum

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {O : GrowthScale} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem tensor_growth_comparison.labelled_relation_of_based_comparison (hT : Integral T) (h : BasedComparisonFamily S T) : tensor_growth_comparison O S T := by
  obtain ⟨H, h⟩ := h.exists_rational_comparison
  have hH := zero_le_one.trans h.one_le_log_norm_discr_sum
  refine tensor_growth_comparison.tensor_growth_of_integral_1 hT (H + exists_quartic_decomposition S) fun η hη => (O.eventual_lower_bound_stable 0).mono fun C _ n _ θ => ?_
  have h1 : H ^ n ≤ Real.exp ((H + exists_quartic_decomposition S) * n) :=
    (auxiliary_product_pow_le_exp hH n).trans (by gcongr; linarith [rational_family_bound_nonneg S])
  have h2 : exists_quartic_decomposition (exists_uniform_valuation_bound_of_is_algebraic n S) ≤ Real.exp ((H + exists_quartic_decomposition S) * n) := (power_complexity_le_exp n S).trans (by gcongr; linarith)
  exact (((h.exists_uniform_valuation_bound_of_is_algebraic n).mono h1).weighted_law_of_approximation (fun x => (abs_eval_le_quartic_bound _ x).trans h2) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (by positivity)) le_rfl

protected theorem tensor_growth_comparison.trans (hU : Integral U) (h : tensor_growth_comparison O S T) (h' : tensor_growth_comparison O T U) : tensor_growth_comparison O S U := by
  obtain ⟨r, hr, h'⟩ := h'.approx
  set b : ℝ := (Fintype.card (∀ v, Y v) : ℝ) with hb
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := Nat.cast_nonneg _
  refine tensor_growth_comparison.tensor_growth_of_integral_1 hU (b + r) fun η hη => ?_
  have hK : 1 ≤ 2 + η + b := by linarith
  refine (GrowthScale.StableLiftFamily.stable_lift_rescale (GrowthScale.StableLiftFamily.eve_100 (h _ (half_pos hη)) (h' _ (half_pos hη))) hK).mono ?_
  rintro C hC n ⟨h_le_1542, h, h'⟩ θ
  obtain ⟨J, blo_104, A, e, W, h⟩ := h θ
  have hN : (Fintype.card (∀ v, Fin n → Y v) : ℝ) ≤ Real.exp (b * n) := by
    rw [card_pi_fin_eq_pow, Nat.cast_pow]
    exact auxiliary_product_pow_le_exp analytic_polynomial_condition_of_special_linear n
  have key := weighted_law_comparison.is_homogeneous_bind_bihomogeneous (S' := fun j => signed_transform_bound (A j) (exists_uniform_valuation_bound_of_is_algebraic n T)) (c := fun j => (2 ^ e j)⁻¹)
    (fun x => by simpa only [div_eq_inv_mul] using h x)
    fun j => (h' _).signed_transform_bound (A j) (Real.one_le_exp (by positivity)) hN (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  have hn : (1 : ℝ) ≤ n := (one_le_mul_of_one_le_of_one_le hK hC).trans h_le_1542
  have h_loc_21039 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
  have complex_coordinates : η * n ≤ η * (C * n) := by gcongr
  have hb' : b * n ≤ b * (C * n) := by gcongr
  have hlt_103 : 0 ≤ η * n := by positivity
  refine key.mono ?_ ?_ (by rw [← Real.exp_add, add_mul])
  · have h1 : J * (Real.exp (b * n) * Real.exp (-((2 + η + b) * C) * n)) ≤
        Real.exp (-((2 + η + b) * C * n - η / 2 * n - b * n)) := by
      refine (mul_le_mul_of_nonneg_right blo_104 (by positivity)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    refine (add_le_add le_rfl h1).trans ?_
    rw [neg_mul, neg_mul]
    exact exp_neg_add_exp_neg_le (by nlinarith) (by nlinarith)
  · refine (mul_le_mul_of_nonneg_right blo_104 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

theorem tensor_growth_comparison.bilinear_rat_smul_left (h : tensor_growth_comparison O S T) (c : ℚ) : tensor_growth_comparison O (c • S) T := by
  refine fun η hη => GrowthScale.StableLiftFamily.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, blo_104, A, e, W, h⟩ := hn (θ * c ^ n)
  refine ⟨J, blo_104, A, e, W, fun x => ?_⟩
  have : exists_uniform_valuation_bound_of_is_algebraic n (c • S) x = c ^ n * exists_uniform_valuation_bound_of_is_algebraic n S x := by simp [exists_uniform_valuation_bound_of_is_algebraic, prod_mul_distrib]
  simpa only [this, Rat.cast_mul, Rat.cast_pow, mul_assoc] using h x

theorem tensor_growth_comparison.transfer_of_based_comparison (hU : Integral U) (h : BasedComparisonFamily S T) (h' : tensor_growth_comparison O T U) : tensor_growth_comparison O S U := by
  obtain ⟨q, hq, hT⟩ := exists_bounded_integral_multiplier T
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have h1 := BasedComparisonFamily.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ hq'] at h1
  exact (tensor_growth_comparison.labelled_relation_of_based_comparison hT (h.trans h1)).trans hU (h'.bilinear_rat_smul_left q)

theorem tensor_growth_comparison.tensor_growth_trans (hU : Integral U) (h : tensor_growth_comparison O S T) (h' : BasedComparisonFamily T U) : tensor_growth_comparison O S U :=
  h.trans hU (tensor_growth_comparison.labelled_relation_of_based_comparison hU h')

protected theorem tensor_growth_comparison.exists_bounded_integer_kernel_generators (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : tensor_growth_comparison O S T) :
    tensor_growth_comparison O (exists_bounded_integer_kernel_generators S U) (exists_bounded_integer_kernel_generators T U) := by
  have hu := rational_family_bound_nonneg U
  refine fun η hη => (GrowthScale.StableLiftFamily.stable_lift_rescale (h η hη) (K := 1 + exists_quartic_decomposition U) (by linarith)).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  obtain ⟨J, blo_104, hA⟩ := hn θ
  have h1 := hA.exists_bounded_integer_kernel_generators (hU.exists_uniform_valuation_bound_of_is_algebraic n) fun z => (abs_eval_le_quartic_bound _ z).trans (power_complexity_le_exp n U)
  refine ⟨J, blo_104, (h1.rename _ _ (product_family_comparison n S U) (product_family_comparison n T U)).mono ?_⟩
  have : exists_quartic_decomposition U * n ≤ exists_quartic_decomposition U * (C * n) := by gcongr; exact le_mul_of_one_le_left n.cast_nonneg hC
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

protected theorem tensor_growth_comparison.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : tensor_growth_comparison O S T) :
    tensor_growth_comparison O (push f S) (push f T) := by
  refine fun η hη => GrowthScale.StableLiftFamily.mono (h η hη) fun C _ n hn θ => ?_
  obtain ⟨J, blo_104, hA⟩ := hn θ
  exact ⟨J, blo_104, (hA.push f).rename (fun _ z v i => z i v) (fun _ => Equiv.piComm _) (fun _ => rfl) fun _ => rfl⟩

protected theorem tensor_growth_comparison.exists_uniform_valuation_bound_of_is_algebraic (h : tensor_growth_comparison O S T) (k : ℕ) : tensor_growth_comparison O (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic k T) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact tensor_growth_comparison.labelled_relation_of_based_comparison (fun _ => ⟨1, by simp [exists_uniform_valuation_bound_of_is_algebraic]⟩) (BasedComparisonFamily.sub' (fun _ _ => Fin.elim0) fun _ => by simp [exists_uniform_valuation_bound_of_is_algebraic])
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  refine fun η hη => (GrowthScale.StableLiftFamily.eval_weighted_homogeneous_scale (h (η / k) (by positivity)) le_rfl).mono ?_
  rintro C hC n ⟨-, hn⟩ θ
  have hnk : (n : ℝ) ≤ (n * k : ℕ) := by
    push_cast
    exact le_mul_of_one_le_right n.cast_nonneg hk'
  obtain ⟨J, blo_104, hA⟩ := hn (n * k) (by rwa [one_mul]) θ
  refine ⟨J, blo_104.trans_eq ?_, (hA.rename _ _ (span_power_bound_comp n k S) (span_power_bound_comp n k T)).mono ?_⟩
  · congr 1
    push_cast
    field_simp
  · rw [Real.exp_le_exp, one_mul, neg_mul, neg_mul, neg_le_neg_iff]
    gcongr

private theorem weighted_comparison_tensor {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, weighted_law_comparison θ acc J H (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m S)) T) (θ : ℝ) :
    weighted_law_comparison θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (exists_uniform_valuation_bound_of_is_algebraic (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := span_bound_factorization l m r S
  set a : (∀ v, Fin r → X v) → ∀ v, (Fin (l * m + r) → X v) → SignType :=
    fun x₀ v x => if x₀ v = g₀ v x then 1 else 0 with ha
  have key := weighted_law_comparison.is_homogeneous_bind_bihomogeneous (θ := θ) (acc := 0) (S := exists_uniform_valuation_bound_of_is_algebraic (l * m + r) S) (W := 0)
    (S' := fun x₀ x => (∏ v, (a x₀ v (x v) : ℚ)) * exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m S) fun v => g₁ v (x v))
    (c := fun x₀ => θ * exists_uniform_valuation_bound_of_is_algebraic r S x₀) (fun x => ?_) fun x₀ => (h _).fg_adjoin_and_is_transcendence_basis (a x₀) g₁ fun _ => rfl
  · simpa only [zero_add, card_pi_fin_eq_pow, Nat.cast_pow] using key
  · rw [Fintype.sum_eq_single fun v => g₀ v (x v)]
    · simp [ha, hg, mul_assoc]
    · intro x₀ hx
      obtain ⟨v, wed_100⟩ := Function.ne_iff.1 hx
      rw [prod_eq_zero (mem_univ v) (by simp [ha, wed_100])]
      simp

theorem tensor_growth_comparison.tensor_growth_of_integral (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      tensor_growth_comparison O (exists_uniform_valuation_bound_of_is_algebraic m S) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) (exists_uniform_valuation_bound_of_is_algebraic m T))) : tensor_growth_comparison O S T := by
  have ht := rational_family_bound_nonneg T
  refine tensor_growth_comparison.tensor_growth_of_integral_1 hT (exists_quartic_decomposition T) fun η hη => ?_
  have complex_coordinates : 0 < η / 3 := by positivity
  obtain ⟨m, J, hm, blo_104, h⟩ := h _ complex_coordinates
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  set N := (c + 1) ^ m with hN
  have lie_103 : 0 ≤ N := by positivity
  refine ((GrowthScale.StableLiftFamily.eval_weighted_homogeneous_scale (h _ complex_coordinates) (K := 4 * m) (by linarith)).eve_100
    ((O.eventual_lower_bound_stable N).eve_100 (O.eventual_lower_bound_stable (N / (η / 3))))).mono ?_
  rintro C hC n ⟨⟨h_le_1542, h⟩, h_le_7275, h_le_4828⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  set n := l * m + r with hn
  have hn' : (n : ℝ) = l * m + r := by simp [hn]
  have hr' : (r : ℝ) ≤ m := Nat.cast_le.2 hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h_lt_825 : (m : ℝ) ≤ m * C := le_mul_of_one_le_right m.cast_nonneg hC
  have hnl : (n : ℝ) ≤ 2 * (l * m) := by linarith
  have hlm : (l : ℝ) ≤ l * m := le_mul_of_one_le_right l.cast_nonneg hm'
  have h_loc_16502 : c ^ r ≤ N := (pow_le_pow_left₀ hc0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)
  have h_loc_3813 : ∀ θ, weighted_law_comparison θ (Real.exp (-(4 * m * C) * l)) (Real.exp (η / 3 * n) * Real.exp (η / 3 * n))
      (Real.exp (exists_quartic_decomposition T * n)) (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m S)) (exists_uniform_valuation_bound_of_is_algebraic n T) := fun θ => by
    obtain ⟨J', hJ', hA⟩ := h l (by linarith) θ
    have h1 : finite_assignment_approximation θ _ J' (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m S)) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin l → Fin J) univ) (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m T))) :=
      hA.rename (fun _ x => x) (fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl) fun y => by
        simp only [product_family_comparison, Equiv.apply_symm_apply, finite_product_power_bound]
    have h2 : exists_quartic_decomposition (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m T)) ≤ Real.exp (exists_quartic_decomposition T * (l * m : ℕ)) := by
      rw [quartic_invariant_pow, quartic_invariant_pow, ← pow_mul']
      exact auxiliary_product_pow_le_exp ht _
    have h3 : rational_family_comparison (exists_quartic_decomposition T ^ r) (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m T)) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
      simpa [hn] using (mul_le_pow_add T l m).2.functional_comparison_trans (rational_family_comparison.comparison_span_powers hT h0 (abs_eval_le_quartic_bound T) (Nat.le_add_right _ r))
    refine ((h1.integral_kernel_estimate (Real.one_le_exp (by positivity)) h2).right h3).mono le_rfl ?_ ?_
    · refine mul_le_mul (hJ'.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) complex_coordinates.le)))
        ?_ (by positivity) (by positivity)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      refine (pow_le_pow_left₀ J.cast_nonneg blo_104 l).trans ?_
      rw [← Real.exp_nat_mul, mul_left_comm]
      gcongr
      linarith
    · rw [hn', mul_add, Real.exp_add, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (auxiliary_product_pow_le_exp ht r) (Real.exp_pos _).le
  refine (weighted_comparison_tensor h_loc_3813 θ).mono ?_ ?_ le_rfl
  · refine (mul_le_mul_of_nonneg_right (h_loc_16502.trans (h_le_7275.trans (valuation_le_of_comap_le_pow _))) (Real.exp_pos _).le).trans ?_
    have h1 : (n : ℝ) ≤ C * n := le_mul_of_one_le_left n.cast_nonneg hC
    have h2 : C * n ≤ C * (2 * (l * m)) := by gcongr
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [div_le_iff₀' complex_coordinates] at h_le_4828
    refine (mul_le_mul_of_nonneg_right (h_loc_16502.trans (h_le_4828.trans (valuation_le_of_comap_le_pow _))) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

theorem MonotoneTensorFunctional.dist_le_of_observable_family_close.le {P : Type} {F : MonotoneTensorFunctional P} (hF : F.dist_le_of_observable_family_close O) (hT : Integral T) (h0 : T ≠ 0) (h : tensor_growth_comparison O S T)
    (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) : F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T y) := hF S T y hS hT hS0 h0 h

end Ari_102
