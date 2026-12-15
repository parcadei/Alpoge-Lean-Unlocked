module

public import P.ExistsQuarticDecomposition_M41801

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open LogarithmicSum

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

variable {O : GrowthScale} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem tensor_growth_comparison.labelled_relation_of_based_comparison (hT : Integral T) (h : BasedComparisonFamily S T) : tensor_growth_comparison O S T := by
  obtain ⟨H, hH⟩ := h.exists_rational_comparison
  have := hH.one_le_log_norm_discr_sum
  refine tensor_growth_comparison.tensor_growth_of_integral_1 hT (H + exists_quartic_decomposition S) fun η hη =>
    (GrowthScale.eventual_lower_bound_stable O 0).mono fun C _ n hn θ => ?_
  have := rational_family_bound_nonneg S
  refine (((hH.exists_uniform_valuation_bound_of_is_algebraic n).mono ((auxiliary_product_pow_le_exp (by linarith) n).trans
    (Real.exp_le_exp.2 (by nlinarith)))).weighted_law_of_approximation (fun x => ?_) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg hη.le hn)) le_rfl
  exact (abs_eval_le_quartic_bound _ x).trans ((power_complexity_le_exp n S).trans (Real.exp_le_exp.2 (by nlinarith)))

protected theorem tensor_growth_comparison.trans (hU : Integral U) (h : tensor_growth_comparison O S T) (h' : tensor_growth_comparison O T U) : tensor_growth_comparison O S U := by
  obtain ⟨r, -, h'⟩ := h'.approx
  set b := (Fintype.card (∀ v, Y v) : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine tensor_growth_comparison.tensor_growth_of_integral_1 hU (b + r) fun η hη => ?_
  set K := 2 + η + b with h_loc_6184
  have hK : (1 : ℝ) ≤ K := by linarith
  refine ((GrowthScale.StableLiftFamily.stable_lift_rescale (h _ (half_pos hη)) hK).eve_100
    (GrowthScale.StableLiftFamily.stable_lift_rescale (h' _ (half_pos hη)) hK)).mono fun C hC n ⟨⟨h_ne_zero_472, hA⟩, _, hB⟩ θ => ?_
  obtain ⟨J, blo_104, A, e, W, hW⟩ := hA θ
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have key := weighted_law_comparison.is_homogeneous_bind_bihomogeneous (θ := θ) (S := exists_uniform_valuation_bound_of_is_algebraic n S) (c := fun j => ((2 : ℝ) ^ e j)⁻¹)
    (S' := fun j => signed_transform_bound (A j) (exists_uniform_valuation_bound_of_is_algebraic n T)) (W := W)
    (fun x => by simpa only [div_eq_inv_mul] using hW x) fun j =>
    (hB (2 ^ e j)⁻¹).signed_transform_bound (A j) (Real.one_le_exp (mul_nonneg hb n.cast_nonneg))
      (by rw [card_pi_fin_eq_pow, Nat.cast_pow]; exact auxiliary_product_pow_le_exp hb n) (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  refine key.mono ?_ ((mul_le_mul_of_nonneg_right blo_104 (Real.exp_pos _).le).trans_eq ?_)
    (by rw [← Real.exp_add, add_mul])
  · have projection_eq_of_bracket_eq_zero : (η + b) * n ≤ (η + b) * (C * n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hC) (by linarith)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right blo_104 (by positivity))).trans ?_
    simp only [← Real.exp_add, neg_mul]
    convert exp_neg_add_exp_neg_le (a := K * C * n) (a' := K * C * n - η / 2 * n - b * n) (b := C * n)
      (by nlinarith) (by nlinarith) using 3
    ring
  · rw [← Real.exp_add]; congr 1; ring

theorem tensor_growth_comparison.bilinear_rat_smul_left (h : tensor_growth_comparison O S T) (c : ℚ) : tensor_growth_comparison O (c • S) T := by
  intro η hη
  obtain ⟨n₀, hn₀, h⟩ := h η hη
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨J, blo_104, A, e, W, hW⟩ := h C hC n hn (θ * c ^ n)
  refine ⟨J, blo_104, A, e, W, fun x => ?_⟩
  have hx : (exists_uniform_valuation_bound_of_is_algebraic n (c • S) x : ℝ) = (c : ℝ) ^ n * exists_uniform_valuation_bound_of_is_algebraic n S x := by
    simp [exists_uniform_valuation_bound_of_is_algebraic, Finset.prod_mul_distrib]
  rw [hx, ← mul_assoc]
  exact hW x

theorem tensor_growth_comparison.transfer_of_based_comparison (hU : Integral U) (h : BasedComparisonFamily S T) (h' : tensor_growth_comparison O T U) : tensor_growth_comparison O S U := by
  obtain ⟨q, hq, h_loc_17165⟩ := exists_bounded_integral_multiplier T
  have hT := BasedComparisonFamily.smul ((q : ℚ)⁻¹) ((q : ℚ) • T)
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 hq.ne')] at hT
  exact (tensor_growth_comparison.labelled_relation_of_based_comparison h_loc_17165 (h.trans hT)).trans hU (h'.bilinear_rat_smul_left q)

theorem tensor_growth_comparison.tensor_growth_trans (hU : Integral U) (h : tensor_growth_comparison O S T) (h' : BasedComparisonFamily T U) : tensor_growth_comparison O S U := by
  exact h.trans hU (tensor_growth_comparison.labelled_relation_of_based_comparison hU h')

protected theorem tensor_growth_comparison.exists_bounded_integer_kernel_generators (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : tensor_growth_comparison O S T) :
    tensor_growth_comparison O (exists_bounded_integer_kernel_generators S U) (exists_bounded_integer_kernel_generators T U) := by
  intro η hη
  refine (GrowthScale.StableLiftFamily.stable_lift_rescale (h η hη) (le_add_of_nonneg_right (rational_family_bound_nonneg U))).mono
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, blo_104, hA⟩ := hA θ
  refine ⟨J, blo_104, ((hA.exists_bounded_integer_kernel_generators (hU.exists_uniform_valuation_bound_of_is_algebraic n) fun z => (abs_eval_le_quartic_bound _ z).trans (power_complexity_le_exp n U)).rename
    (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    (product_family_comparison n S U) (product_family_comparison n T U)).mono ?_⟩
  rw [← Real.exp_add]
  have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n.cast_nonneg hC) (rational_family_bound_nonneg U)
  exact Real.exp_le_exp.2 (by nlinarith)

protected theorem tensor_growth_comparison.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : tensor_growth_comparison O S T) :
    tensor_growth_comparison O (push f S) (push f T) := by
  intro η hη
  refine GrowthScale.StableLiftFamily.mono (h η hη) fun C _ n hA θ => ?_
  obtain ⟨J, blo_104, hA⟩ := hA θ
  exact ⟨J, blo_104, (hA.push f).rename (fun _ => Equiv.piComm fun (_ : Fin n) v => X v)
    (fun _ => Equiv.piComm fun (_ : Fin n) v => Y v) (fun _ => rfl) fun _ => rfl⟩

protected theorem tensor_growth_comparison.exists_uniform_valuation_bound_of_is_algebraic (h : tensor_growth_comparison O S T) (k : ℕ) : tensor_growth_comparison O (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic k T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact tensor_growth_comparison.labelled_relation_of_based_comparison (fun x => ⟨1, by simp [exists_uniform_valuation_bound_of_is_algebraic]⟩) ⟨fun _ _ _ => 1, fun x => by simp [map_sum_bilinear_columns, exists_uniform_valuation_bound_of_is_algebraic]⟩
  intro η hη
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine GrowthScale.StableLiftFamily.mono (GrowthScale.StableLiftFamily.eval_weighted_homogeneous_scale (h (η / k) (div_pos hη (by linarith))) le_rfl)
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, blo_104, hA⟩ := hA (n * k) (by push_cast; nlinarith) θ
  refine ⟨J, blo_104.trans_eq (by rw [Nat.cast_mul]; congr 1; field_simp), (hA.rename
    (fun _ => auxiliary_polynomial_bounds_pow n k _) (fun _ => auxiliary_polynomial_bounds_pow n k _) (span_power_bound_comp n k S)
    (span_power_bound_comp n k T)).mono ?_⟩
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left val_151 (mul_nonneg (zero_le_one.trans hC) n.cast_nonneg)]

private theorem weighted_comparison_tensor {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, weighted_law_comparison θ acc J H (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m S)) T) (θ : ℝ) :
    weighted_law_comparison θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (exists_uniform_valuation_bound_of_is_algebraic (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := span_bound_factorization l m r S
  refine (weighted_law_comparison.is_homogeneous_bind_bihomogeneous (W := 0) (acc := 0)
    (c := fun k : ∀ v, Fin r → X v => θ * exists_uniform_valuation_bound_of_is_algebraic r S k)
    (S' := fun k x => (∏ v, ((if k v = g₀ v (x v) then 1 else 0 : SignType) : ℚ)) *
      exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m S) fun v => g₁ v (x v))
    (fun x => by
      rw [hg x, Fintype.sum_eq_single (fun v => g₀ v (x v))]
      · simp [mul_assoc]
      · intro k hk
        have : ¬ ∀ v, k v = g₀ v (x v) := fun h => hk (funext h)
        simp [apply_ite (fun s : SignType => (s : ℚ)), Fintype.prod_boole, this])
    fun k => (h (θ * exists_uniform_valuation_bound_of_is_algebraic r S k)).fg_adjoin_and_is_transcendence_basis (fun v y => if k v = g₀ v y then 1 else 0) g₁ fun _ => rfl).mono
    (by rw [card_pi_fin_eq_pow, Nat.cast_pow, zero_add]) (by rw [card_pi_fin_eq_pow, Nat.cast_pow]) le_rfl

theorem tensor_growth_comparison.tensor_growth_of_integral (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      tensor_growth_comparison O (exists_uniform_valuation_bound_of_is_algebraic m S) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) (exists_uniform_valuation_bound_of_is_algebraic m T))) : tensor_growth_comparison O S T := by
  have level_ne_one : 1 ≤ exists_quartic_decomposition T := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := hT y
    refine (abs_eval_le_quartic_bound T y).trans' ?_
    rw [hk] at hy ⊢
    exact_mod_cast Int.one_le_abs (by rintro rfl; simp at hy)
  refine tensor_growth_comparison.tensor_growth_of_integral_1 hT (exists_quartic_decomposition T) fun η hη => ?_
  have h_lt_468 : 0 < η / 3 := by linarith
  obtain ⟨m, J₀, hm, hJ₀, hle⟩ := h _ h_lt_468
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (Fintype.card (∀ v, X v) : ℝ)
  refine (((GrowthScale.StableLiftFamily.eval_weighted_homogeneous_scale (hle _ h_lt_468) (by linarith : (1 : ℝ) ≤ 4 * m)).eve_100
    (GrowthScale.eventual_lower_bound_stable O ((c + 1) ^ m))).eve_100 (GrowthScale.eventual_lower_bound_stable O ((c + 1) ^ m / (η / 3)))).mono
    fun C hC n ⟨⟨⟨h_ne_zero_472, hA⟩, hN1⟩, hN2⟩ θ => ?_
  obtain ⟨l, r, hn, hr⟩ : ∃ l r, l * m + r = n ∧ r < m :=
    ⟨_, _, Nat.div_add_mod' n m, Nat.mod_lt n hm⟩
  have hnn : (n : ℝ) = l * m + r := by rw [← hn]; push_cast; ring
  rw [hnn] at h_ne_zero_472 hN1 hN2
  have hrR : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
  have hl : (1 : ℝ) ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at h_ne_zero_472; nlinarith
    · exact_mod_cast hl
  have hlm : (l : ℝ) * m + r ≤ 2 * l * m := by nlinarith
  have h_le_3802 : (0 : ℝ) ≤ l * m := by positivity
  have eval_sum_elim_eq_algebra_map_mul : ∀ θ, weighted_law_comparison θ (Real.exp (-(4 * m * C) * l))
      (Real.exp (η / 3 * n) * Real.exp (η / 3 * n)) (Real.exp (exists_quartic_decomposition T * n)) (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m S))
      (exists_uniform_valuation_bound_of_is_algebraic n T) := fun θ => by
    obtain ⟨J₁, hJ₁, hB⟩ := hA l (by rw [hnn]; nlinarith) θ
    have hB' := hB.rename (T' := exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic l (finite_product_integrality (A := Fin J₀) univ)) (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m T)))
      (fun _ => id)
      (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
      fun y => by simp only [product_family_comparison, Equiv.apply_symm_apply]
    rw [finite_product_power_bound] at hB'
    have hH : 1 ≤ exists_quartic_decomposition (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m T)) := by
      rw [quartic_invariant_pow, quartic_invariant_pow]; exact one_le_pow₀ (one_le_pow₀ level_ne_one)
    refine ((hB'.integral_kernel_estimate hH le_rfl).right ((mul_le_pow_add T l m).2.functional_comparison_trans
      (rational_family_comparison.comparison_span_powers hT h0 (abs_eval_le_quartic_bound T) (Nat.le.intro hn)))).mono le_rfl ?_ ?_
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      refine mul_le_mul (hJ₁.trans (Real.exp_le_exp.2 (by
        rw [hnn]; exact mul_le_mul_of_nonneg_left (by nlinarith) h_lt_468.le)))
        ((pow_le_pow_left₀ J₀.cast_nonneg hJ₀ l).trans ?_) (by positivity) (by positivity)
      rw [← Real.exp_nat_mul, hnn]
      exact Real.exp_le_exp.2 (by nlinarith)
    · rw [quartic_invariant_pow, quartic_invariant_pow, ← pow_mul, ← pow_add, mul_comm m l, Nat.add_sub_of_le (Nat.le.intro hn)]
      exact auxiliary_product_pow_le_exp (rational_family_bound_nonneg T) n
  subst hn
  have h_loc_16502 : c ^ r ≤ (c + 1) ^ m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
  have hN : (c + 1) ^ m ≤ η / 3 * ((l * m + r : ℕ) : ℝ) :=
    ((div_le_iff₀ h_lt_468).1 hN2).trans_eq (by rw [hnn]; ring)
  refine (weighted_comparison_tensor eval_sum_elim_eq_algebra_map_mul θ).mono ?_ ((mul_le_mul_of_nonneg_right (h_loc_16502.trans
    (hN.trans (valuation_le_of_comap_le_pow _))) (by positivity)).trans_eq ?_) le_rfl
  · refine (mul_le_mul_of_nonneg_right (h_loc_16502.trans (hN1.trans (valuation_le_of_comap_le_pow _)))
      (Real.exp_pos _).le).trans ?_
    have := mul_le_mul_of_nonneg_left hlm (by linarith : (0 : ℝ) ≤ 1 + C)
    rw [← Real.exp_add, hnn]
    exact Real.exp_le_exp.2 (by nlinarith [le_mul_of_one_le_left h_le_3802 hC])
  · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem MonotoneTensorFunctional.dist_le_of_observable_family_close.le {P : Type} {F : MonotoneTensorFunctional P} (hF : F.dist_le_of_observable_family_close O) (hT : Integral T) (h0 : T ≠ 0)
    (h : tensor_growth_comparison O S T) (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) :
    F.val (is_term_eval_section S y) ≤ F.val (is_term_eval_section T y) := by
  exact hF S T y hS hT hS0 h0 h

end Ari_102
