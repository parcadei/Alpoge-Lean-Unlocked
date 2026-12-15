import Mathlib
import P.CompatibleValuationFamily_M90262
import P.DifferentialPolynomialConditionHolds_M66196
import P.EllipticPolynomialDescent_M11292
import P.IsOpenMatrixCompatibility_M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.H.PolynomialDerivative

open MvPolynomial Finset Metric

noncomputable section





def prime_weighted_sum (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) : MvPolynomial (Fin 8) ℂ :=
  ∑ β ∈ B, monomial (Finsupp.equivFunOnFinite.symm β) (w β : ℂ)

theorem coeff_prime_weighted_sum (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (β : Fin 8 → ℕ)
    (hβ : β ∈ B) : (prime_weighted_sum B w).coeff (Finsupp.equivFunOnFinite.symm β) = (w β : ℂ) := by
  unfold prime_weighted_sum
  rw [coeff_sum, Finset.sum_eq_single β]
  · simp [coeff_monomial]
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro h; exact hb (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h; exact absurd hβ h

theorem prime_weighted_sum_ne_zero (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (h : ∃ β ∈ B, w β ≠ 0) :
    prime_weighted_sum B w ≠ 0 := by
  obtain ⟨β, hβ, hw⟩ := h
  intro h0
  have := coeff_prime_weighted_sum B w β hβ
  rw [h0] at this
  exact hw (by simpa using this.symm)

theorem prime_weighted_sum_is_homogeneous (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    (prime_weighted_sum (supported_multiindices J D) w).IsHomogeneous D := by
  unfold prime_weighted_sum
  apply IsHomogeneous.sum
  intro β hβ
  apply isHomogeneous_monomial
  simp only [supported_multiindices, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [Finsupp.degree_eq_sum]
  simpa using hβ.1

theorem prime_weighted_sum_mem_supported (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    prime_weighted_sum (supported_multiindices J D) w ∈ supported ℂ (J : Set (Fin 8)) := by
  unfold prime_weighted_sum
  refine Subalgebra.sum_mem _ fun β hβ => ?_
  simp only [supported_multiindices, Finset.mem_filter] at hβ
  rw [monomial_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  refine Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ (X_mem_supported.2 ?_) _
  by_contra blo_104
  rw [Finsupp.mem_support_iff] at hj
  exact hj (by simpa using hβ.2 j blo_104)

theorem eval_prime_weighted_sum_int (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (y : Fin 8 → ℤ) :
    eval (fun j => (y j : ℂ)) (prime_weighted_sum B w) = ((∑ β ∈ B, w β * ∏ j, y j ^ β j : ℤ) : ℂ) := by
  unfold prime_weighted_sum
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro i; simp

theorem one_le_auxiliary_degree (ε : ℝ) (hε : 0 < ε) : 1 ≤ precision_threshold ε := by
  unfold precision_threshold
  exact Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)

theorem auxiliary_degree_succ_eq (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) :
    approximation_threshold_1 δ' ε + 1 = 2 ^ 26 * δ' ^ 8 * precision_threshold ε := by
  unfold approximation_threshold_1
  have h1 := one_le_auxiliary_degree ε hε
  have : 0 < 2 ^ 26 * δ' ^ 8 * precision_threshold ε :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) (by omega)
  omega

theorem period_series_relation (h_le_8729 : compatible_valuation_family_card_bound) (h1b : differential_polynomial_independence) (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) (z : ℕ)
    (hz3 : 3 ≤ z) (h_loc_18056 : z ≤ 8) (J : Finset (Fin 8)) (blo_104 : J.card = z) :
    8 * (precision_threshold ε * (approximation_threshold_1 δ' ε + 1)) * (CompatibleValuationFamily (z - 2) δ' (approximation_order δ' ε)).card ≤
      (supported_multiindices J (approximation_order δ' ε)).card := by
  have he := auxiliary_degree_succ_eq δ' ε hδ hε
  have hB := h1b J (approximation_threshold_1 δ' ε) (by rw [← Finset.card_pos, blo_104]; omega)
  have hG := h_le_8729 (z - 2) δ' (approximation_order δ' ε) (by omega) (by omega) hδ
  have hD : approximation_order δ' ε + 1 ≤ 8 * (approximation_threshold_1 δ' ε + 1) := by unfold approximation_order; omega
  rw [blo_104] at hB
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 3 := ⟨z - 3, by omega⟩
  have hk : k ≤ 5 := by omega
  rw [show k + 3 - 2 - 1 = k by omega] at hG
  rw [show k + 3 - 1 = k + 2 by omega] at hB
  have h_loc_9582 : 8 ^ k ≤ 8 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk
  set E := approximation_threshold_1 δ' ε
  set h := precision_threshold ε
  calc 8 * (h * (E + 1)) * (CompatibleValuationFamily (k + 3 - 2) δ' (approximation_order δ' ε)).card
      ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (approximation_order δ' ε + 1) ^ k) := Nat.mul_le_mul_left _ hG
    _ ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (8 * (E + 1)) ^ k) := by gcongr
    _ = 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ k * (E + 1) ^ (k + 1) := by rw [mul_pow]; ring
    _ ≤ 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ 5 * (E + 1) ^ (k + 1) := by gcongr
    _ = (E + 1) * (E + 1) ^ (k + 1) := by rw [he]; ring
    _ = (E + 1) ^ (k + 2) := by ring
    _ ≤ _ := by unfold approximation_order; exact hB





theorem exists_small_relation_of_card_bound {ι K : Type} [Fintype K] [DecidableEq ι] (B : Finset ι) (c : K → ι → ℂ)
    (h_arg_6589 : ℝ) (hc : ∀ k, ∀ β ∈ B, ‖c k β‖ ≤ h_arg_6589) (X : ℕ) (hX : 1 ≤ X)
    (hcard : (2 * (⌈(X : ℝ) * (B.card * X * h_arg_6589)⌉₊ + 1) + 1) ^ (2 * Fintype.card K) <
      (X + 1) ^ B.card) :
    ∃ w : ι → ℤ, (∃ β ∈ B, w β ≠ 0) ∧ (∀ β, |w β| ≤ X) ∧
      ∀ k, ‖∑ β ∈ B, (w β : ℂ) * c k β‖ ≤ 2 / X := by
  classical
  set N : ℕ := ⌈(X : ℝ) * (B.card * X * h_arg_6589)⌉₊ + 1 with hN
  let S : (↥B → Fin (X + 1)) → K → ℂ := fun v k => ∑ β : ↥B, (((v β : ℕ) : ℂ)) * c k β
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let f : (↥B → Fin (X + 1)) → K × Bool → ℤ := fun v analytic_growth_bound_of_local_estimates => ⌊(X : ℝ) * part analytic_growth_bound_of_local_estimates.2 (S v analytic_growth_bound_of_local_estimates.1)⌋
  have h_loc_24704 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hS : ∀ v k, ‖S v k‖ ≤ B.card * X * h_arg_6589 := by
    intro v k
    calc ‖S v k‖ ≤ ∑ β : ↥B, ‖(((v β : ℕ) : ℂ)) * c k β‖ := norm_sum_le _ _
      _ ≤ ∑ _β : ↥B, (X : ℝ) * h_arg_6589 := by
          refine Finset.sum_le_sum fun β _ => ?_
          rw [norm_mul, Complex.norm_natCast]
          have h1 : ((v β : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (v β).isLt
          have h2 := hc k β.1 β.2
          calc ((v β : ℕ) : ℝ) * ‖c k β‖ ≤ X * ‖c k β‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ X * h_arg_6589 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B.card * X * h_arg_6589 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have shear_error_le_max : ∀ b z, |part b z| ≤ ‖z‖ := by
    intro b z; cases b
    · exact Complex.abs_im_le_norm z
    · exact Complex.abs_re_le_norm z
  have hmaps : Set.MapsTo f (Finset.univ : Finset (↥B → Fin (X + 1)))
      (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N) := by
    intro v _
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro analytic_growth_bound_of_local_estimates
    rw [Finset.mem_Icc]
    have hp := (abs_le.mp ((shear_error_le_max analytic_growth_bound_of_local_estimates.2 (S v analytic_growth_bound_of_local_estimates.1)).trans (hS v analytic_growth_bound_of_local_estimates.1)))
    have hc1 : (X : ℝ) * (B.card * X * h_arg_6589) ≤ ⌈(X : ℝ) * (B.card * X * h_arg_6589)⌉₊ := Nat.le_ceil _
    have h_loc_24386 : (0 : ℝ) ≤ X := by positivity
    constructor
    · have := Int.sub_one_lt_floor ((X : ℝ) * part analytic_growth_bound_of_local_estimates.2 (S v analytic_growth_bound_of_local_estimates.1))
      have h3 : (X : ℝ) * (-(B.card * X * h_arg_6589)) ≤ X * part analytic_growth_bound_of_local_estimates.2 (S v analytic_growth_bound_of_local_estimates.1) :=
        mul_le_mul_of_nonneg_left hp.1 h_loc_24386
      have h4 : (-(N : ℤ) : ℝ) < ⌊(X : ℝ) * part analytic_growth_bound_of_local_estimates.2 (S v analytic_growth_bound_of_local_estimates.1)⌋ := by
        push_cast [hN]; linarith
      exact_mod_cast h4.le
    · have h3 : (X : ℝ) * part analytic_growth_bound_of_local_estimates.2 (S v analytic_growth_bound_of_local_estimates.1) ≤ X * (B.card * X * h_arg_6589) :=
        mul_le_mul_of_nonneg_left hp.2 h_loc_24386
      have h5 : (⌊(X : ℝ) * part analytic_growth_bound_of_local_estimates.2 (S v analytic_growth_bound_of_local_estimates.1)⌋ : ℝ) ≤ (N : ℤ) := by
        have := Int.floor_le ((X : ℝ) * part analytic_growth_bound_of_local_estimates.2 (S v analytic_growth_bound_of_local_estimates.1))
        push_cast [hN]; linarith
      exact_mod_cast h5
  have hct : (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N).card <
      (Finset.univ : Finset (↥B → Fin (X + 1))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_bool]
    have : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this, mul_comm (Fintype.card K) 2]
    exact hcard
  obtain ⟨v, -, v', -, eva_108, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hct hmaps
  let w : ι → ℤ := fun β => if h : β ∈ B then ((v ⟨β, h⟩ : ℕ) : ℤ) - ((v' ⟨β, h⟩ : ℕ) : ℤ) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp eva_108
    refine ⟨b.1, b.2, ?_⟩
    simp only [w, dif_pos b.2]
    intro h0
    apply hb
    apply Fin.ext
    have : ((v b : ℕ) : ℤ) = ((v' b : ℕ) : ℤ) := by simpa using sub_eq_zero.mp h0
    exact_mod_cast this
  · intro β
    simp only [w]
    split_ifs with h
    · have h1 := Nat.lt_succ_iff.mp (v ⟨β, h⟩).isLt
      have h2 := Nat.lt_succ_iff.mp (v' ⟨β, h⟩).isLt
      rw [abs_le]; constructor <;> omega
    · simp
  · intro k
    have hsum : ∑ β ∈ B, (w β : ℂ) * c k β = S v k - S v' k := by
      rw [← Finset.sum_coe_sort B]
      simp only [S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [w, dif_pos β.2]
      push_cast; ring
    rw [hsum]
    have h_loc_24386 : (0 : ℝ) < X := by positivity
    have key : ∀ b, |part b (S v k - S v' k)| < 1 / X := by
      intro b
      have hf := congrFun hfe (k, b)
      simp only [f] at hf
      have := Int.abs_sub_lt_one_of_floor_eq_floor hf
      rw [← mul_sub] at this
      have hl : part b (S v k) - part b (S v' k) = part b (S v k - S v' k) := by
        cases b <;> simp [part]
      rw [hl, abs_mul, abs_of_pos h_loc_24386] at this
      rw [lt_div_iff₀ h_loc_24386]; linarith
    have h1 := key true
    have h2 := key false
    simp only [part, if_true, Bool.false_eq_true, if_false] at h1 h2
    calc ‖S v k - S v' k‖ ≤ |(S v k - S v' k).re| + |(S v k - S v' k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 / X := by rw [show (2 : ℝ) / X = 1 / X + 1 / X by ring]; linarith





theorem exists_quartic_duplication_matrix {ι : Type} (B Γ : Finset ι) (n : ℕ) (w : ι → ℤ) (lp integer_constraint_entry h_arg_14163 : ι → ℂ)
    (φv : ι → ι → ℂ) (a : ι → ι → ℕ → ℂ) (τ R : ℂ) (e h_arg_10875 Y X h_arg_6589 ε0 : ℝ)
    (he : ∀ β ∈ B, ‖h_arg_14163 β - ∑ γ ∈ Γ, φv β γ * integer_constraint_entry γ‖ ≤ e)
    (hρ : ∀ β ∈ B, ∀ γ ∈ Γ, ‖φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l‖ ≤ h_arg_10875)
    (hY : ∀ γ ∈ Γ, ‖integer_constraint_entry γ‖ ≤ Y) (hw : ∀ β ∈ B, |(w β : ℝ)| ≤ X) (mul_map_div_of_fixed : ∀ β ∈ B, ‖lp β‖ ≤ h_arg_6589)
    (hτ : ‖τ / R‖ ≤ 1) (hR : R ≠ 0) (hΛ : 0 ≤ h_arg_6589) (h_mem_1528 : 0 ≤ Y)
    (hL : ∀ γ ∈ Γ, ∀ l ∈ range n, ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖ ≤ ε0) :
    ‖∑ β ∈ B, (w β : ℂ) * lp β * h_arg_14163 β‖ ≤
      Γ.card * n * (Y * ε0) + B.card * (X * h_arg_6589 * (e + Γ.card * (h_arg_10875 * Y))) := by
  set Q : ℂ := ∑ γ ∈ Γ, ∑ l ∈ range n,
    integer_constraint_entry γ * (τ / R) ^ l * ∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l) with h_loc_22225
  have hQ : ‖Q‖ ≤ Γ.card * n * (Y * ε0) := by
    calc ‖Q‖ ≤ ∑ γ ∈ Γ, ∑ l ∈ range n, Y * ε0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          rw [norm_mul, norm_mul, norm_pow]
          have h1 := hY γ hγ
          have h2 := hL γ hγ l hl
          have h3 : ‖τ / R‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
          have h4 : 0 ≤ ε0 := (norm_nonneg _).trans h2
          calc ‖integer_constraint_entry γ‖ * ‖τ / R‖ ^ l * ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖
              ≤ Y * 1 * ε0 := by gcongr
            _ = Y * ε0 := by ring
      _ = Γ.card * n * (Y * ε0) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hQ' : Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ∑ γ ∈ Γ, (∑ l ∈ range n, a β γ l * τ ^ l) * integer_constraint_entry γ := by
    have hG : ∀ β γ l, integer_constraint_entry γ * (τ / R) ^ l * ((w β : ℂ) * (lp β * a β γ l * R ^ l)) =
        (w β : ℂ) * lp β * (a β γ l * τ ^ l * integer_constraint_entry γ) := by
      intro β γ l
      rw [div_pow]
      have : R ^ l ≠ 0 := pow_ne_zero _ hR
      field_simp
    calc Q = ∑ γ ∈ Γ, ∑ l ∈ range n, ∑ β ∈ B, (w β : ℂ) * lp β * (a β γ l * τ ^ l * integer_constraint_entry γ) := by
          rw [h_loc_22225]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => hG β γ l
      _ = ∑ γ ∈ Γ, ∑ β ∈ B, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * integer_constraint_entry γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ β ∈ B, ∑ γ ∈ Γ, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * integer_constraint_entry γ) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  have hdiff : ∑ β ∈ B, (w β : ℂ) * lp β * h_arg_14163 β - Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ((h_arg_14163 β - ∑ γ ∈ Γ, φv β γ * integer_constraint_entry γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * integer_constraint_entry γ) := by
    rw [hQ', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have h_loc_5629 : ∀ β ∈ B, ‖(w β : ℂ) * lp β *
      ((h_arg_14163 β - ∑ γ ∈ Γ, φv β γ * integer_constraint_entry γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * integer_constraint_entry γ)‖ ≤
        X * h_arg_6589 * (e + Γ.card * (h_arg_10875 * Y)) := by
    intro β hβ
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have h2 : ‖∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * integer_constraint_entry γ‖ ≤
        Γ.card * (h_arg_10875 * Y) := by
      have h_loc_9582 : ∑ γ ∈ Γ, ‖(φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * integer_constraint_entry γ‖ ≤
          ∑ h_arg_7046 ∈ Γ, h_arg_10875 * Y := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_mul]
        exact mul_le_mul (hρ β hβ γ hγ) (hY γ hγ) (norm_nonneg _)
          ((norm_nonneg _).trans (hρ β hβ γ hγ))
      rw [Finset.sum_const, nsmul_eq_mul] at h_loc_9582
      exact (norm_sum_le _ _).trans h_loc_9582
    have h3 := norm_add_le (h_arg_14163 β - ∑ γ ∈ Γ, φv β γ * integer_constraint_entry γ)
      (∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * integer_constraint_entry γ)
    have h4 : ‖(h_arg_14163 β - ∑ γ ∈ Γ, φv β γ * integer_constraint_entry γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * integer_constraint_entry γ‖ ≤
          e + Γ.card * (h_arg_10875 * Y) := h3.trans (add_le_add (he β hβ) h2)
    have h5 := hw β hβ
    have abv_100 := mul_map_div_of_fixed β hβ
    have h_loc_24386 : 0 ≤ X := (abs_nonneg _).trans h5
    have h7 : |(w β : ℝ)| * ‖lp β‖ ≤ X * h_arg_6589 :=
      mul_le_mul h5 abv_100 (norm_nonneg _) h_loc_24386
    exact mul_le_mul h7 h4 (norm_nonneg _) (mul_nonneg h_loc_24386 hΛ)
  have hP : ‖∑ β ∈ B, (w β : ℂ) * lp β * h_arg_14163 β - Q‖ ≤
      B.card * (X * h_arg_6589 * (e + Γ.card * (h_arg_10875 * Y))) := by
    rw [hdiff]
    have h_loc_102 := Finset.sum_le_sum h_loc_5629
    rw [Finset.sum_const, nsmul_eq_mul] at h_loc_102
    exact (norm_sum_le _ _).trans h_loc_102
  calc ‖∑ β ∈ B, (w β : ℂ) * lp β * h_arg_14163 β‖
      = ‖Q + (∑ β ∈ B, (w β : ℂ) * lp β * h_arg_14163 β - Q)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Q‖ + ‖∑ β ∈ B, (w β : ℂ) * lp β * h_arg_14163 β - Q‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hQ hP



theorem ceil_power_growth_bound (X add_le_of_power_bounds e : ℕ) (h_arg_6589 : ℝ) (hΛ : 0 ≤ h_arg_6589) (hX1 : 1 ≤ X)
    (hX : 2 * (add_le_of_power_bounds : ℝ) * h_arg_6589 + 6 ≤ X) (hB : 4 * e ≤ add_le_of_power_bounds) (hB1 : 1 ≤ add_le_of_power_bounds) :
    (2 * (⌈(X : ℝ) * (add_le_of_power_bounds * X * h_arg_6589)⌉₊ + 1) + 1) ^ e < (X + 1) ^ add_le_of_power_bounds := by
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    rw [pow_zero]
    exact Nat.one_lt_pow (by omega) (by omega)
  · have h_loc_24704 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hc : (⌈(X : ℝ) * (add_le_of_power_bounds * X * h_arg_6589)⌉₊ : ℝ) < (X : ℝ) * (add_le_of_power_bounds * X * h_arg_6589) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (X : ℝ) ^ 3 ≤ ((X :     ℝ) + 1) ^ 4 := by
      calc (X : ℝ) ^ 3 ≤ ((X : ℝ)     + 1) ^ 3 := by gcongr; linarith
        _ ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_right₀    (by linarith) (by norm_num)
    have h4 : (X : ℝ) ^ 2 * (2 * add_le_of_power_bounds * h_arg_6589 + 6) ≤ (X : ℝ) ^ 3 := by
      rw [show (X : ℝ) ^ 3 = (X :     ℝ) ^ 2 * X by ring]
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have h5 : (1 : ℝ) ≤ (X : ℝ) ^     2 := one_le_pow₀ h_loc_24704
    have hlt : ((2 * (⌈(X : ℝ) * (add_le_of_power_bounds * X * h_arg_6589)⌉₊ + 1) + 1 : ℕ) : ℝ) < (((X + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlt' : 2 * (⌈(X : ℝ) * (add_le_of_power_bounds * X * h_arg_6589)⌉₊ + 1) + 1 < (X + 1) ^ 4 := by exact_mod_cast hlt
    calc (2 * (⌈(X : ℝ) * (add_le_of_power_bounds * X * h_arg_6589)⌉₊ + 1) + 1) ^ e < ((X + 1) ^ 4) ^ e :=
          Nat.pow_lt_pow_left hlt'    (by omega)
      _ = (X + 1) ^ (4 * e) := by     rw [← pow_mul]
      _ ≤ (X + 1) ^ add_le_of_power_bounds := Nat.pow_le_pow_right (by omega) hB

theorem finsupp_monomial_expansion (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (homogeneous_pred : ∀ j, 1 ≤ lam j) (u : ℂ)
    (β : Fin 8 → ℕ) : pow_smul_mem_filtration (x u) β = (∏ j, ((lam j : ℝ) : ℂ) ^ β j) * weighted_phase_monomial x lam u β := by
  unfold pow_smul_mem_filtration weighted_phase_monomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : ((lam j : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith [homogeneous_pred j]
  rw [← mul_pow, mul_div_cancel₀ _ this]

theorem bivariate_specialization_bound (lam : Fin 8 → ℝ) (Λ : ℝ) (homogeneous_pred : ∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) (D : ℕ)
    (β : Fin 8 → ℕ) (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) :
    ‖∏ j, ((lam j : ℝ) : ℂ) ^ β j‖ ≤ Λ ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [norm_prod, ← hβ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(homogeneous_pred j).1])]
  exact pow_le_pow_left₀ (by linarith [(homogeneous_pred j).1]) (homogeneous_pred j).2 _

theorem norm_weighted_phase_monomial_le (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (homogeneous_pred : ∀ j, 1 ≤ lam j) (u : ℂ) (T : ℝ)
    (hx : ∀ j, |(x u j : ℝ)| ≤ T) (D : ℕ) (γ : Fin 8 → ℕ)
    (hγ : γ ∈ Finset.Nat.antidiagonalTuple 8 D) : ‖weighted_phase_monomial x lam u γ‖ ≤ T ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hγ
  unfold weighted_phase_monomial
  rw [norm_prod, ← hγ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg (by linarith [homogeneous_pred j] : (0 : ℝ) ≤ lam j)]
  refine pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by linarith [homogeneous_pred j])) ?_ _
  exact (div_le_self (abs_nonneg _) (homogeneous_pred j)).trans (hx j)

theorem uniform_period_estimate (PeriodUniformization tower_specialization_condition complex_function_growth_condition η h_arg_6589 g b nn A mm : ℝ) (hT : 0 < PeriodUniformization) (hY : complex_function_growth_condition * (2 / tower_specialization_condition) = 2 / PeriodUniformization)
    (int_109 : tower_specialization_condition * (complex_function_growth_condition * η) = 1 / PeriodUniformization) (hg : g ≤ A) (hb : b ≤ A) (hg0 : 0 ≤ g)
    (form_nonneg_of_mem : 0 ≤ nn) (hΛ : 0 ≤ h_arg_6589) (hm : 0 ≤ mm) (h_ne_zero_861 : 0 ≤ A)
    (hC : 2 * nn * A + A * h_arg_6589 * (1 + 4 * mm) + 2 * A * A * h_arg_6589 + 2 * A * h_arg_6589 + 6 < PeriodUniformization) :
    g * nn * (complex_function_growth_condition * (2 / tower_specialization_condition)) + b * (tower_specialization_condition * h_arg_6589 * ((1 + 4 * mm) * η * complex_function_growth_condition + g * (2 * η * complex_function_growth_condition))) < 1 := by
  have h0 : g * nn * (complex_function_growth_condition * (2 / tower_specialization_condition)) + b * (tower_specialization_condition * h_arg_6589 * ((1 + 4 * mm) * η * complex_function_growth_condition + g * (2 * η * complex_function_growth_condition))) =
      g * nn * (2 / PeriodUniformization) + b * (h_arg_6589 * ((1 + 4 * mm) + 2 * g) * (tower_specialization_condition * (complex_function_growth_condition * η))) := by
    rw [hY]; ring
  rw [h0, int_109]
  have h1 : g * nn * (2 / PeriodUniformization) + b * (h_arg_6589 * ((1 + 4 * mm) + 2 * g) * (1 / PeriodUniformization)) =
      (2 * g * nn + b * h_arg_6589 * (1 + 4 * mm) + 2 * b * g * h_arg_6589) / PeriodUniformization := by
    field_simp; ring
  rw [h1, div_lt_one hT]
  have h2 : 2 * g * nn ≤ 2 * A * nn := by gcongr
  have h3 : b * h_arg_6589 * (1 + 4 * mm) ≤ A * h_arg_6589 * (1 + 4 * mm) := by gcongr
  have h4 : 2 * b * g * h_arg_6589 ≤ 2 * A * A * h_arg_6589 := by gcongr
  have h5 : 0 ≤ 2 * A * h_arg_6589 := by positivity
  nlinarith


theorem absolute_value_valuation_condition_holds : binary_polynomial_absolute_value_condition := by
  intro δ' m ε hδ hε
  obtain ⟨Λ, h_le_94, hΛ, h_arg_8443, H⟩ := elliptic_polynomial_descent δ' m hδ
  set D := approximation_order δ' ε with h_arg_1973
  set n := precision_threshold ε * (approximation_threshold_1 δ' ε + 1) with h_arg_14238
  set A : ℕ := (Finset.Nat.antidiagonalTuple 8 D).card with h_arg_14139
  set C0 : ℝ := 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D + 2 * A * Λ ^ D + 6
    with analytic_geometry
  have h_le_8342 : 0 ≤ Λ ^ D := pow_nonneg (by linarith) _
  refine ⟨h_le_94 / 2, by positivity, ⌈C0⌉₊ + 1, ?_⟩
  intro z x T U c t ch hz3 h_loc_18056 hm adj_101 h_loc_6446 hrel nonvanishing_on_closed_ball_of_frequently
  have h_lt_1099 : C0 < (T : ℝ) := by
    have h1 := Nat.le_ceil C0
    have h2 : ((⌈C0⌉₊ + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast adj_101
    push_cast at h2; linarith
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_loc_22546 : (0 : ℝ) ≤ 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D := by
    positivity
  have h_le_2747 : 6 ≤ C0 := by
    have : (0 : ℝ) ≤ 2 * A * Λ ^ D := by positivity
    rw [analytic_geometry]; linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_le_4916 : 1 ≤ T := by exact_mod_cast pol_110
  set R : ℝ := h_le_94 / 2 with h_loc_18331
  have hR : 0 < R := by positivity
  have hrp : (T : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by linarith)
  have h_le_8587 : 0 ≤ (T : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  set η : ℝ := (T : ℝ) ^ (-(2 * (D : ℝ) + 2)) with h_arg_14563
  have hη : η = 1 / (T : ℝ) ^ (2 * D + 2) := by
    rw [h_arg_14563, Real.rpow_neg (by linarith), one_div]
    congr 1
    rw [show (2 * (D : ℝ) + 2) = ((2 * D + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h_loc_18580 : (0 : ℝ) < T := by linarith
  have hlt_103 : 0 ≤ η := by rw [hη]; positivity
  have h_loc_15205 : R * (T : ℝ) ^ (-ε) ≤ R := by
    have := mul_le_mul_of_nonneg_left hrp hR.le
    rwa [mul_one] at this
  have h_le_3319 : 0 ≤ R * (T : ℝ) ^ (-ε) := mul_nonneg hR.le h_le_8587
  obtain ⟨lam, homogeneous_pred, h_arg_8783⟩ := H z x T U c (h_le_94 / 2 * (T : ℝ) ^ (-ε) / 2) η t ch hz3 h_loc_18056 hm h_loc_6446 hrel
    nonvanishing_on_closed_ball_of_frequently (by rw [← h_loc_18331]; linarith)
  have h_le_5226 : ∀ j, 1 ≤ lam j := fun j => (homogeneous_pred j).1
  intro J blo_104
  have h_loc_7022 : J.card = z := by omega
  set B := supported_multiindices J D with h_arg_4920
  set Γ := CompatibleValuationFamily (z - 2) δ' D with h_arg_3444
  have h_subset_80 : B ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have h_subset_8 : Γ ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hBA : (B.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card h_subset_80
  have h_loc_18106 : (Γ.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card h_subset_8
  set n' := (2 * D + 2) * T with hn'
  have h_loc_17861 : ∀ β : Fin 8 → ℕ, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      β ∈ Finset.Nat.antidiagonalTuple 8 D →
        (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 h_le_94)) ∧
        (∀ w ∈ ball (0 : ℂ) h_le_94, ∑ γ ∈ Γ, ‖φ γ w‖ ≤ 1) ∧
        ∀ u ∈ U, ‖weighted_phase_monomial x lam u β - ∑ γ ∈ Γ, φ γ (t u) * weighted_phase_monomial x lam u γ‖ ≤
          ((1 / 2 : ℝ) ^ n' + 4 * m * η) * (T : ℝ) ^ D := by
    intro β
    by_cases hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D
    · obtain ⟨φ, h⟩ := h_arg_8783 D n' β hβ
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hβ⟩
  choose φ hφ using h_loc_17861
  have h_loc_16179 : ∀ β ∈ B, ∀ γ ∈ Γ, ∀ l : ℕ, ‖EllipticFunctionArithmetic.complex_structure_intertwine l (φ β γ) 0‖ * R ^ l ≤ 1 := by
    intro β hβ γ hγ l
    obtain ⟨hd, hs, -⟩ := hφ β (h_subset_80 hβ)
    refine EllipticFunctionArithmetic.A.elliptic_differential_independence (φ β γ) 0 R 1 hR ?_ ?_ l
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hR.ne']
      exact (hd γ).mono (closedBall_subset_ball (by rw [h_loc_18331]; linarith))
    · intro w hw
      have hw' : w ∈ ball (0 : ℂ) h_le_94 :=
        closedBall_subset_ball (by rw [h_loc_18331]; linarith) hw
      exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
  set lp : (Fin 8 → ℕ) → ℂ := fun β => ∏ j, ((lam j : ℝ) : ℂ) ^ β j with h_arg_9601
  set cc : ↥Γ × Fin n → (Fin 8 → ℕ) → ℂ := fun k β =>
    lp β * EllipticFunctionArithmetic.complex_structure_intertwine (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ) with h_arg_11961
  have hcc : ∀ k, ∀ β ∈ B, ‖cc k β‖ ≤ Λ ^ D := by
    intro k β hβ
    rw [h_arg_11961]
    show ‖lp β * EllipticFunctionArithmetic.complex_structure_intertwine (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ)‖ ≤ Λ ^ D
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1 := bivariate_specialization_bound lam Λ homogeneous_pred D β (h_subset_80 hβ)
    have h2 := h_loc_16179 β hβ k.1 k.1.2 k.2
    calc ‖lp β‖ * ‖EllipticFunctionArithmetic.complex_structure_intertwine (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)
        = ‖lp β‖ * (‖EllipticFunctionArithmetic.complex_structure_intertwine (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)) := by ring
      _ ≤ Λ ^ D * 1 := mul_le_mul h1 h2 (by positivity) h_le_8342
      _ = Λ ^ D := mul_one _
  have h_loc_18314 := period_series_relation differential_polynomial_condition_holds_3 differential_polynomial_independence_holds δ' ε hδ hε z hz3 h_loc_18056 J h_loc_7022
  have hB1 : 1 ≤ B.card := by
    have := supported_multiindices_nonempty J (by rw [← Finset.card_pos, h_loc_7022]; omega) (approximation_threshold_1 δ' ε)
    exact Finset.card_pos.mpr this
  set X : ℕ := T ^ (D + 1) with h_loc_21112
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have h_loc_24704 : (X : ℝ) = (T : ℝ) ^ (D + 1) := by rw [h_loc_21112]; push_cast; rfl
  have h_loc_732 : (T : ℝ) ≤ X := by rw [h_loc_24704]; exact le_self_pow₀ pol_110 (by omega)
  have hcard : (2 * (⌈(X : ℝ) * (B.card * X * Λ ^ D)⌉₊ + 1) + 1) ^
      (2 * Fintype.card (↥Γ × Fin n)) < (X + 1) ^ B.card := by
    refine ceil_power_growth_bound X B.card _ (Λ ^ D) h_le_8342 hX1 ?_ ?_ hB1
    · have : 2 * (B.card : ℝ) * Λ ^ D ≤ 2 * A * Λ ^ D := by gcongr
      have h_loc_12130 := h_lt_1099
      rw [analytic_geometry] at h_loc_12130
      linarith
    · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      calc 4 * (2 * (Γ.card * n)) = 8 * n * Γ.card := by ring
        _ ≤ B.card := h_loc_18314
  obtain ⟨w, hw0, h_mem_432, h_le_1649⟩ := exists_small_relation_of_card_bound B cc (Λ ^ D) hcc X hX1 hcard
  refine ⟨prime_weighted_sum B w, prime_weighted_sum_ne_zero B w hw0, prime_weighted_sum_is_homogeneous J D w, prime_weighted_sum_mem_supported J D w, ?_⟩
  intro u hu
  rw [eval_prime_weighted_sum_int]
  set P : ℤ := ∑ β ∈ B, w β * ∏ j, x u j ^ β j with h_loc_20177
  have hPc : (P : ℂ) = ∑ β ∈ B, (w β : ℂ) * lp β * weighted_phase_monomial x lam u β := by
    rw [h_loc_20177]; push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_assoc, ← finsupp_monomial_expansion x lam h_le_5226 u β]
    rfl
  have htu : ‖t u‖ ≤ R * (T : ℝ) ^ (-ε) / 2 := nonvanishing_on_closed_ball_of_frequently.1 u hu
  have h_le_6537 : ‖t u‖ / R ≤ (T : ℝ) ^ (-ε) := by
    rw [div_le_iff₀ hR, mul_comm]; linarith
  have h_loc_7038 : 2 * (D : ℝ) + 2 ≤ ε * n := by
    have h1 : (16 : ℝ) / ε ≤ precision_threshold ε := Nat.le_ceil _
    have h2 : (16 : ℝ) ≤ ε * precision_threshold ε := by rw [div_le_iff₀ hε] at h1; linarith
    rw [h_arg_14238, h_arg_1973]
    unfold approximation_order
    push_cast
    have h3 : (0 : ℝ) ≤ approximation_threshold_1 δ' ε := Nat.cast_nonneg _
    have h4 : 16 * ((approximation_threshold_1 δ' ε : ℝ) + 1) ≤ ε * precision_threshold ε * ((approximation_threshold_1 δ' ε : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : ε * ((precision_threshold ε : ℝ) * ((approximation_threshold_1 δ' ε : ℝ) + 1)) = ε * precision_threshold ε * ((approximation_threshold_1 δ' ε : ℝ) + 1) := by ring
    rw [h5]; linarith
  have hrn : (‖t u‖ / R) ^ n ≤ η := by
    calc (‖t u‖ / R) ^ n ≤ ((T : ℝ) ^ (-ε)) ^ n :=
          pow_le_pow_left₀ (by positivity) h_le_6537 _
      _ = (T : ℝ) ^ (-ε * n) := (Real.rpow_mul_natCast (by linarith) _ _).symm
      _ ≤ η := by
          rw [h_arg_14563]
          exact Real.rpow_le_rpow_of_exponent_le pol_110 (by linarith)
  have h_loc_2946 : (1 / 2 : ℝ) ^ n' ≤ η := by
    rw [hη, one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : T ^ (2 * D + 2) ≤ 2 ^ n' := by
      rw [hn', pow_mul']
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    exact_mod_cast h1
  have h_loc_3471 := exists_quartic_duplication_matrix B Γ n w lp (fun γ => weighted_phase_monomial x lam u γ) (fun β => weighted_phase_monomial x lam u β)
    (fun β γ => φ β γ (t u)) (fun β γ l => EllipticFunctionArithmetic.complex_structure_intertwine l (φ β γ) 0) (t u) (R : ℂ)
    ((1 + 4 * m) * η * (T : ℝ) ^ D) (2 * η) ((T : ℝ) ^ D) X (Λ ^ D) (2 / X)
    (fun β hβ => ((hφ β (h_subset_80 hβ)).2.2 u hu).trans (by
      have : (0 : ℝ) ≤ (T : ℝ) ^ D := by positivity
      have h_le_3817 : (1 + 4 * (m : ℝ)) * η = η + 4 * m * η := by ring
      rw [h_le_3817]
      exact mul_le_mul_of_nonneg_right (by linarith) this))
    (fun β hβ γ hγ => by
      obtain ⟨hd, hs, -⟩ := hφ β (h_subset_80 hβ)
      have hdc : DiffContOnCl ℂ (φ β γ) (ball 0 R) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball 0 hR.ne']
        exact (hd γ).mono (closedBall_subset_ball (by rw [h_loc_18331]; linarith))
      have hb : ∀ w ∈ closedBall (0 : ℂ) R, ‖φ β γ w‖ ≤ 1 := by
        intro w hw
        have hw' : w ∈ ball (0 : ℂ) h_le_94 :=
          closedBall_subset_ball (by rw [h_loc_18331]; linarith) hw
        exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
      have height_pair_one : ‖t u - 0‖ ≤ R / 2 := by rw [sub_zero]; linarith
      have h := EllipticFunctionArithmetic.A.elliptic_finite_set_condition (φ β γ) 0 R 1 hR hdc hb n (t u) height_pair_one
      simp only [sub_zero] at h
      calc _ ≤ 2 * 1 * (‖t u‖ / R) ^ n := h
        _ ≤ 2 * η := by linarith)
    (fun γ hγ => norm_weighted_phase_monomial_le x lam h_le_5226 u T (h_loc_6446 u hu) D γ (h_subset_8 hγ))
    (fun β _ => by
      have := h_mem_432 β
      have h2 : |(w β : ℝ)| ≤ ((X : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2)
    (fun β hβ => bivariate_specialization_bound lam Λ homogeneous_pred D β (h_subset_80 hβ))
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; linarith)
    (by rw [Complex.ofReal_ne_zero]; exact hR.ne') h_le_8342 (by positivity)
    (fun γ hγ l hl => by
      have := h_le_1649 (⟨γ, hγ⟩, ⟨l, Finset.mem_range.mp hl⟩)
      simpa [h_arg_11961] using this)
  have hP1 : ‖(P : ℂ)‖ < 1 := by
    rw [hPc]
    refine lt_of_le_of_lt h_loc_3471 ?_
    have hY : (T : ℝ) ^ D * (2 / X) = 2 / T := by
      rw [h_loc_24704, pow_succ]; field_simp
    have int_109 : (X : ℝ) * ((T : ℝ) ^ D * η) = 1 / T := by
      rw [h_loc_24704, hη]; field_simp; ring
    rw [analytic_geometry] at h_lt_1099
    exact uniform_period_estimate T X ((T : ℝ) ^ D) η (Λ ^ D) Γ.card B.card n A m h_loc_18580 hY int_109 h_loc_18106 hBA
      (Nat.cast_nonneg _) form_nonneg_of_mem h_le_8342 hm0 h_ne_zero_861 h_lt_1099
  have hP0 : P = 0 := by
    rw [Complex.norm_intCast] at hP1
    have : |P| < 1 := by exact_mod_cast hP1
    exact Int.abs_lt_one_iff.mp this
  rw [hP0, Int.cast_zero]

end

end EllipticFunctionArithmetic.H.PolynomialDerivative

namespace EllipticFunctionArithmetic.H

theorem elliptic_absolute_value_valuation : EllipticFunctionArithmetic.H.binary_polynomial_absolute_value_condition := PolynomialDerivative.absolute_value_valuation_condition_holds

end EllipticFunctionArithmetic.H
