import Mathlib
import P.LogProductRatioLeMatrixBound_M49818

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.ModularValuationData

section h_arg_14528

variable {K : Type} [Field K]

noncomputable def integer_valuation_1 (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

theorem valuation_eq_integer_lift (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    v x = (integer_valuation_1 v x : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  rw [integer_valuation_1, ← hn, WithTop.untopD_coe]

theorem integer_valuation_mul (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    integer_valuation_1 v (x * y) = integer_valuation_1 v x + integer_valuation_1 v y := by
  have h := v.map_mul x y
  rw [valuation_eq_integer_lift v hx, valuation_eq_integer_lift v hy, valuation_eq_integer_lift v (mul_ne_zero hx hy)] at h
  exact_mod_cast h

theorem integer_valuation_one (v : AddValuation K (WithTop ℤ)) : integer_valuation_1 v 1 = 0 := by
  have h := valuation_eq_integer_lift v one_ne_zero
  rw [AddValuation.map_one] at h
  exact_mod_cast h.symm

theorem integer_valuation_inv (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    integer_valuation_1 v x⁻¹ = - integer_valuation_1 v x := by
  have h := integer_valuation_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, integer_valuation_one] at h
  omega

theorem integer_valuation_pow (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    integer_valuation_1 v (x ^ n) = n * integer_valuation_1 v x := by
  induction n with
  | zero => simp [integer_valuation_one]
  | succ n ih =>
    rw [pow_succ, integer_valuation_mul v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem integer_valuation_div (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    integer_valuation_1 v (x / y) = integer_valuation_1 v x - integer_valuation_1 v y := by
  rw [div_eq_mul_inv, integer_valuation_mul v hx (inv_ne_zero hy), integer_valuation_inv v hy]
  ring

theorem integer_valuation_add_of_lt (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (h : v x < v y) :
    x + y ≠ 0 ∧ integer_valuation_1 v (x + y) = integer_valuation_1 v x := by
  have e := AddValuation.map_add_eq_of_lt_left v h
  have hxy : x + y ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr hx e.symm
  refine ⟨hxy, ?_⟩
  rw [valuation_eq_integer_lift v hxy, valuation_eq_integer_lift v hx] at e
  exact_mod_cast e

theorem uniformizer_integer_valuation (v : AddValuation K (WithTop ℤ)) {π : K} (h : v π = 1) :
    π ≠ 0 ∧ integer_valuation_1 v π = 1 := by
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  refine ⟨hπ, ?_⟩
  have e := valuation_eq_integer_lift v hπ
  rw [h] at e
  exact_mod_cast e.symm

theorem normalized_valuations_eq_of_inclusion (v1 v2 : AddValuation K (WithTop ℤ)) (h_loc_14093 h_loc_9111 : K) (h1 : v1 h_loc_14093 = 1)
    (h2 : v2 h_loc_9111 = 1) (H : ∀ a : K, 0 ≤ v2 a → 0 ≤ v1 a) : v1 = v2 := by
  obtain ⟨h_loc_6046, e1⟩ := uniformizer_integer_valuation v1 h1
  obtain ⟨h_loc_19987, e2⟩ := uniformizer_integer_valuation v2 h2
  have H' : ∀ a : K, a ≠ 0 → 0 ≤ integer_valuation_1 v2 a → 0 ≤ integer_valuation_1 v1 a := by
    intro a ha h
    have := H a (by rw [valuation_eq_integer_lift v2 ha]; exact_mod_cast h)
    rw [valuation_eq_integer_lift v1 ha] at this
    exact_mod_cast this
  have P : ∀ a : K, a ≠ 0 → 0 < integer_valuation_1 v1 a → 0 < integer_valuation_1 v2 a := by
    intro a ha h
    by_contra hc
    push Not at hc
    have := H' a⁻¹ (inv_ne_zero ha) (by rw [integer_valuation_inv v2 ha]; omega)
    rw [integer_valuation_inv v1 ha] at this
    omega
  have Z : ∀ y : K, y ≠ 0 → integer_valuation_1 v2 y = 0 → integer_valuation_1 v1 y = 0 := by
    intro y hy h
    have a1 := H' y hy (by omega)
    have a2 := H' y⁻¹ (inv_ne_zero hy) (by rw [integer_valuation_inv v2 hy]; omega)
    rw [integer_valuation_inv v1 hy] at a2
    omega
  have hπi : h_loc_9111⁻¹ ≠ 0 := inv_ne_zero h_loc_19987
  have hr : 0 < integer_valuation_1 v2 h_loc_14093 := P h_loc_14093 h_loc_6046 (by omega)
  have hs : 1 ≤ integer_valuation_1 v1 h_loc_9111 := by
    have h0 : 0 ≤ integer_valuation_1 v1 h_loc_9111 := H' h_loc_9111 h_loc_19987 (by omega)
    by_contra hc
    have hz : integer_valuation_1 v1 h_loc_9111 = 0 := by omega
    have hx0 : h_loc_14093 * h_loc_9111⁻¹ ^ ((integer_valuation_1 v2 h_loc_14093).toNat + 1) ≠ 0 := mul_ne_zero h_loc_6046 (pow_ne_zero _ hπi)
    have hpos : 0 < integer_valuation_1 v1 (h_loc_14093 * h_loc_9111⁻¹ ^ ((integer_valuation_1 v2 h_loc_14093).toNat + 1)) := by
      rw [integer_valuation_mul v1 h_loc_6046 (pow_ne_zero _ hπi), integer_valuation_pow v1 hπi, integer_valuation_inv v1 h_loc_19987, e1, hz]
      simp
    have h3 := P _ hx0 hpos
    rw [integer_valuation_mul v2 h_loc_6046 (pow_ne_zero _ hπi), integer_valuation_pow v2 hπi, integer_valuation_inv v2 h_loc_19987, e2] at h3
    have h4 : ((integer_valuation_1 v2 h_loc_14093).toNat : ℤ) = integer_valuation_1 v2 h_loc_14093 := Int.toNat_of_nonneg hr.le
    push_cast at h3
    omega
  have key : ∀ x : K, x ≠ 0 → integer_valuation_1 v1 x = integer_valuation_1 v2 x * integer_valuation_1 v1 h_loc_9111 := by
    intro x hx
    rcases le_or_gt 0 (integer_valuation_1 v2 x) with hk | hk
    · have hy : x * h_loc_9111⁻¹ ^ (integer_valuation_1 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπi)
      have h4 : ((integer_valuation_1 v2 x).toNat : ℤ) = integer_valuation_1 v2 x := Int.toNat_of_nonneg hk
      have := Z _ hy (by rw [integer_valuation_mul v2 hx (pow_ne_zero _ hπi), integer_valuation_pow v2 hπi, integer_valuation_inv v2 h_loc_19987, e2, h4]; ring)
      rw [integer_valuation_mul v1 hx (pow_ne_zero _ hπi), integer_valuation_pow v1 hπi, integer_valuation_inv v1 h_loc_19987, h4] at this
      linarith
    · have hy : x * h_loc_9111 ^ (-integer_valuation_1 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ h_loc_19987)
      have h4 : ((-integer_valuation_1 v2 x).toNat : ℤ) = -integer_valuation_1 v2 x := Int.toNat_of_nonneg (by omega)
      have := Z _ hy (by rw [integer_valuation_mul v2 hx (pow_ne_zero _ h_loc_19987), integer_valuation_pow v2 h_loc_19987, e2, h4]; ring)
      rw [integer_valuation_mul v1 hx (pow_ne_zero _ h_loc_19987), integer_valuation_pow v1 h_loc_19987, h4] at this
      linarith
  have hs1 : integer_valuation_1 v1 h_loc_9111 = 1 := by
    have := key h_loc_14093 h_loc_6046
    rw [e1] at this
    nlinarith
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [valuation_eq_integer_lift v1 hx, valuation_eq_integer_lift v2 hx, key x hx, hs1, mul_one]

theorem exists_minimal_prime_separators (v1 v2 : AddValuation K (WithTop ℤ)) (h_loc_14093 h_loc_9111 : K) (h1 : v1 h_loc_14093 = 1)
    (h2 : v2 h_loc_9111 = 1) (eva_108 : v1 ≠ v2) : ∃ x : K, x ≠ 0 ∧ integer_valuation_1 v1 x < 0 ∧ 0 < integer_valuation_1 v2 x := by
  have A : ∃ a : K, 0 ≤ v2 a ∧ v1 a < 0 := by
    by_contra hc
    push Not at hc
    exact eva_108 (normalized_valuations_eq_of_inclusion v1 v2 h_loc_14093 h_loc_9111 h1 h2 hc)
  have B : ∃ b : K, 0 ≤ v1 b ∧ v2 b < 0 := by
    by_contra hc
    push Not at hc
    exact eva_108 (normalized_valuations_eq_of_inclusion v2 v1 h_loc_9111 h_loc_14093 h2 h1 hc).symm
  obtain ⟨a, polynomial_differentiation, harnack_imaginary_part⟩ := A
  obtain ⟨b, hb1, hb2⟩ := B
  have ha0 : a ≠ 0 := by rintro rfl; simp at harnack_imaginary_part
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; simp at hb2
  rw [valuation_eq_integer_lift v2 ha0] at polynomial_differentiation
  rw [valuation_eq_integer_lift v1 ha0] at harnack_imaginary_part
  rw [valuation_eq_integer_lift v1 analytic_polynomial_condition_of_special_linear] at hb1
  rw [valuation_eq_integer_lift v2 analytic_polynomial_condition_of_special_linear] at hb2
  norm_cast at polynomial_differentiation harnack_imaginary_part hb1 hb2
  refine ⟨a / b, div_ne_zero ha0 analytic_polynomial_condition_of_special_linear, ?_, ?_⟩ <;> rw [integer_valuation_div _ ha0 analytic_polynomial_condition_of_special_linear] <;> omega

theorem witt_matrix_estimate {ι : Type} [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ))
    (pi : ι → K) (hpi : ∀ j, nu j (pi j) = 1) (hinj : Function.Injective nu) (j : ι) :
    ∀ S : Finset ι, j ∉ S → ∃ x : K, x ≠ 0 ∧ integer_valuation_1 (nu j) x < 0 ∧ ∀ i ∈ S, 0 < integer_valuation_1 (nu i) x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨hp, e⟩ := uniformizer_integer_valuation (nu j) (hpi j)
    refine ⟨(pi j)⁻¹, inv_ne_zero hp, ?_, by simp⟩
    rw [integer_valuation_inv _ hp, e]
    norm_num
  | insert k S h_mem_802 ih =>
    intro hj
    have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨a, ha0, haj, haS⟩ := ih (fun h => hj (Finset.mem_insert_of_mem h))
    obtain ⟨b, analytic_polynomial_condition_of_special_linear, hbj, h_loc_1268⟩ :=
      exists_minimal_prime_separators (nu j) (nu k) (pi j) (pi k) (hpi j) (hpi k) (fun h => hjk (hinj h))
    set n : ℕ := (∑ i ∈ S, |integer_valuation_1 (nu i) b|).toNat + 1 with hn
    have hnb : ∀ i ∈ S, -integer_valuation_1 (nu i) b < n := by
      intro i hi
      have h1 : |integer_valuation_1 (nu i) b| ≤ ∑ i ∈ S, |integer_valuation_1 (nu i) b| :=
        Finset.single_le_sum (f := fun i => |integer_valuation_1 (nu i) b|) (fun i _ => abs_nonneg _) hi
      have h2 : (∑ i ∈ S, |integer_valuation_1 (nu i) b|) ≤ ((∑ i ∈ S, |integer_valuation_1 (nu i) b|).toNat : ℤ) :=
        Int.self_le_toNat _
      have h3 := neg_abs_le (integer_valuation_1 (nu i) b)
      rw [hn]
      push_cast
      linarith
    have hn1 : (1 : ℤ) ≤ n := by rw [hn]; push_cast; omega
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
    by_cases hka : 0 ≤ integer_valuation_1 (nu k) a
    · refine ⟨a ^ n * b, mul_ne_zero han analytic_polynomial_condition_of_special_linear, ?_, ?_⟩
      · rw [integer_valuation_mul _ han analytic_polynomial_condition_of_special_linear, integer_valuation_pow _ ha0]
        nlinarith
      · intro i hi
        rw [integer_valuation_mul _ han analytic_polynomial_condition_of_special_linear, integer_valuation_pow _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · have := haS i hi
          have := hnb i hi
          nlinarith
    · push Not at hka
      have exi_138 : ∀ i, integer_valuation_1 (nu i) a < 0 → a ^ n + 1 ≠ 0 ∧ integer_valuation_1 (nu i) (a ^ n + 1) = n * integer_valuation_1 (nu i) a := by
        intro i hi
        have hlt : nu i (a ^ n) < nu i 1 := by
          rw [AddValuation.map_one, valuation_eq_integer_lift _ han, integer_valuation_pow _ ha0]
          exact_mod_cast (by nlinarith : (n : ℤ) * integer_valuation_1 (nu i) a < 0)
        obtain ⟨h1, h2⟩ := integer_valuation_add_of_lt (nu i) han hlt
        exact ⟨h1, by rw [h2, integer_valuation_pow _ ha0]⟩
      have small : ∀ i ∈ S, integer_valuation_1 (nu i) (a ^ n + 1) = 0 := by
        intro i hi
        have hlt : nu i 1 < nu i (a ^ n) := by
          rw [AddValuation.map_one, valuation_eq_integer_lift _ han, integer_valuation_pow _ ha0]
          have := haS i hi
          exact_mod_cast (by nlinarith : (0 : ℤ) < n * integer_valuation_1 (nu i) a)
        obtain ⟨_, h2⟩ := integer_valuation_add_of_lt (nu i) one_ne_zero hlt
        rw [add_comm, h2, integer_valuation_one]
      obtain ⟨has_matrix_derivative_at_ratio, hdj⟩ := exi_138 j haj
      have hdk := (exi_138 k hka).2
      refine ⟨a ^ n * b / (a ^ n + 1), div_ne_zero (mul_ne_zero han analytic_polynomial_condition_of_special_linear) has_matrix_derivative_at_ratio, ?_, ?_⟩
      · rw [integer_valuation_div _ (mul_ne_zero han analytic_polynomial_condition_of_special_linear) has_matrix_derivative_at_ratio, integer_valuation_mul _ han analytic_polynomial_condition_of_special_linear, integer_valuation_pow _ ha0, hdj]
        linarith
      · intro i hi
        rw [integer_valuation_div _ (mul_ne_zero han analytic_polynomial_condition_of_special_linear) has_matrix_derivative_at_ratio, integer_valuation_mul _ han analytic_polynomial_condition_of_special_linear, integer_valuation_pow _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hdk]; linarith
        · rw [small i hi]
          have := haS i hi
          have := hnb i hi
          nlinarith

end h_arg_14528

end residue_matrix_condition_6.X.ModularValuationData

namespace residue_matrix_condition_6.X.ModularValuationData

section Poly

open Polynomial

variable {exists_integral_lift_of_integer K : Type} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]

theorem valuation_aeval_nonneg (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : exists_integral_lift_of_integer, c ≠ 0 → v (algebraMap exists_integral_lift_of_integer K c) = 0) (hs : 0 ≤ v σ) (p : exists_integral_lift_of_integer[X]) :
    0 ≤ v (aeval σ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n a =>
    rw [aeval_monomial, AddValuation.map_mul, AddValuation.map_pow]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [h0 a ha, zero_add]; exact nsmul_nonneg hs n

theorem valuation_aeval_eq_zero_of_not_dvd (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : exists_integral_lift_of_integer, c ≠ 0 → v (algebraMap exists_integral_lift_of_integer K c) = 0) (hs : 0 ≤ v σ) {q f : exists_integral_lift_of_integer[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (hf : ¬ q ∣ f) : v (aeval σ f) = 0 := by
  obtain ⟨u, w, huw⟩ := (hq.coprime_iff_not_dvd).mpr hf
  have e := congrArg (aeval σ) huw
  rw [map_add, map_mul, map_mul, map_one] at e
  refine le_antisymm ?_ (valuation_aeval_nonneg σ v h0 hs f)
  by_contra hlt
  push Not at hlt
  have h1 : 0 < v (aeval σ u * aeval σ q) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hqv (le_add_of_nonneg_left (valuation_aeval_nonneg σ v h0 hs u))
  have h2 : 0 < v (aeval σ w * aeval σ f) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (valuation_aeval_nonneg σ v h0 hs w))
  have h3 := v.map_lt_add h1 h2
  rw [e, v.map_one] at h3
  exact lt_irrefl _ h3

theorem aeval_ne_zero_of_transcendental_of_ne_zero_1 {σ : K} (trace_bound_of_entry_bounds : Transcendental exists_integral_lift_of_integer σ) {p : exists_integral_lift_of_integer[X]} (hp : p ≠ 0) :
    aeval σ p ≠ 0 := fun h => hp (transcendental_iff.mp trace_bound_of_entry_bounds p h)

theorem irreducible_valuation_bound (σ : K) (trace_bound_of_entry_bounds : Transcendental exists_integral_lift_of_integer σ) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : exists_integral_lift_of_integer, c ≠ 0 → v (algebraMap exists_integral_lift_of_integer K c) = 0) (hs : 0 ≤ v σ) {q : exists_integral_lift_of_integer[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (n : ℕ) {f1 : exists_integral_lift_of_integer[X]} (hf1 : f1 ≠ 0)
    (hnd : ¬ q ∣ f1) : integer_valuation_1 v (aeval σ (q ^ n * f1)) = n * integer_valuation_1 v (aeval σ q) := by
  have tan_101 := aeval_ne_zero_of_transcendental_of_ne_zero_1 trace_bound_of_entry_bounds hq.ne_zero
  have eq_zero_of_rat_mul_integral := aeval_ne_zero_of_transcendental_of_ne_zero_1 trace_bound_of_entry_bounds hf1
  rw [map_mul, map_pow, integer_valuation_mul v (pow_ne_zero _ tan_101) eq_zero_of_rat_mul_integral, integer_valuation_pow v tan_101]
  have h := valuation_aeval_eq_zero_of_not_dvd σ v h0 hs hq hqv hnd
  rw [valuation_eq_integer_lift v eq_zero_of_rat_mul_integral] at h
  have h' : integer_valuation_1 v (aeval σ f1) = 0 := by exact_mod_cast h
  rw [h', add_zero]

theorem integer_valuation_pos (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (h : 0 < v x) :
    0 < integer_valuation_1 v x := by
  rw [valuation_eq_integer_lift v hx] at h
  exact_mod_cast h

theorem compare_valuations_on_transcendental_generator (σ : K) (trace_bound_of_entry_bounds : Transcendental exists_integral_lift_of_integer σ) (v1 v2 : AddValuation K (WithTop ℤ))
    (hei_103 : ∀ c : exists_integral_lift_of_integer, c ≠ 0 → v1 (algebraMap exists_integral_lift_of_integer K c) = 0) (hs1 : 0 ≤ v1 σ)
    (h_ne_143 : ∀ c : exists_integral_lift_of_integer, c ≠ 0 → v2 (algebraMap exists_integral_lift_of_integer K c) = 0) (det_eq_weight_two_minor : 0 ≤ v2 σ) {q : exists_integral_lift_of_integer[X]}
    (hq : Irreducible q) (tangent_size_one_of_height_axioms : 0 < v1 (aeval σ q)) (rat_norm_inv_two_le_one : 0 < v2 (aeval σ q)) {c : K}
    (hc : c ∈ IntermediateField.adjoin exists_integral_lift_of_integer {σ}) (h : 0 ≤ v1 c) : 0 ≤ v2 c := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := exists_integral_lift_of_integer) c).mp hc
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨a, r1, hra, rfl⟩ := WfDvdMonoid.max_power_factor hr hq
  obtain ⟨b, s1, qua_113, rfl⟩ := WfDvdMonoid.max_power_factor hs hq
  have hr1 : r1 ≠ 0 := by rintro rfl; exact hra (dvd_zero _)
  have h_ne_zero_630 : s1 ≠ 0 := by rintro rfl; exact qua_113 (dvd_zero _)
  have hR := aeval_ne_zero_of_transcendental_of_ne_zero_1 trace_bound_of_entry_bounds hr
  have hS := aeval_ne_zero_of_transcendental_of_ne_zero_1 trace_bound_of_entry_bounds hs
  have tan_101 := aeval_ne_zero_of_transcendental_of_ne_zero_1 trace_bound_of_entry_bounds hq.ne_zero
  have e1 := integer_valuation_pos v1 tan_101 tangent_size_one_of_height_axioms
  have e2 := integer_valuation_pos v2 tan_101 rat_norm_inv_two_le_one
  rw [valuation_eq_integer_lift v1 (div_ne_zero hR hS), integer_valuation_div v1 hR hS,
    irreducible_valuation_bound σ trace_bound_of_entry_bounds v1 hei_103 hs1 hq tangent_size_one_of_height_axioms a hr1 hra,
    irreducible_valuation_bound σ trace_bound_of_entry_bounds v1 hei_103 hs1 hq tangent_size_one_of_height_axioms b h_ne_zero_630 qua_113] at h
  rw [valuation_eq_integer_lift v2 (div_ne_zero hR hS), integer_valuation_div v2 hR hS,
    irreducible_valuation_bound σ trace_bound_of_entry_bounds v2 h_ne_143 det_eq_weight_two_minor hq rat_norm_inv_two_le_one a hr1 hra,
    irreducible_valuation_bound σ trace_bound_of_entry_bounds v2 h_ne_143 det_eq_weight_two_minor hq rat_norm_inv_two_le_one b h_ne_zero_630 qua_113]
  have h' : (0 : ℤ) ≤ a * integer_valuation_1 v1 (aeval σ q) - b * integer_valuation_1 v1 (aeval σ q) := by exact_mod_cast h
  have hab : (b : ℤ) ≤ a := by
    by_contra hc
    push Not at hc
    nlinarith
  have : (0 : ℤ) ≤ a * integer_valuation_1 v2 (aeval σ q) - b * integer_valuation_1 v2 (aeval σ q) := by nlinarith
  exact_mod_cast this

end Poly

end residue_matrix_condition_6.X.ModularValuationData

namespace residue_matrix_condition_6.X.ModularValuationData

section Count

open Polynomial

variable {exists_integral_lift_of_integer K : Type} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]

theorem valuation_aeval_prod_eq_zero (σ : K) (v : AddValuation K (WithTop ℤ)) (s : Multiset exists_integral_lift_of_integer[X])
    (h : ∀ q ∈ s, v (aeval σ q) = 0) : v (aeval σ s.prod) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul, v.map_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)), add_zero]

theorem finite_family_valuation_approximation (σ : K) (trace_bound_of_entry_bounds : Transcendental exists_integral_lift_of_integer σ)
    [FiniteDimensional (IntermediateField.adjoin exists_integral_lift_of_integer {σ}) K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K)
    (hP : ∀ j, residue_matrix_condition_6.G.uniformizer_condition_2 (κ := exists_integral_lift_of_integer) σ (nu j) (pi j)) (hinj : Function.Injective nu)
    {q : exists_integral_lift_of_integer[X]} (hq : Irreducible q) (G : Finset ι) (hG : ∀ j ∈ G, 0 < nu j (aeval σ q)) :
    G.card ≤ Module.finrank (IntermediateField.adjoin exists_integral_lift_of_integer {σ}) K := by
  classical
  set L := IntermediateField.adjoin exists_integral_lift_of_integer {σ} with hL
  have hx : ∀ j, ∃ x : K, x ≠ 0 ∧ integer_valuation_1 (nu j) x < 0 ∧
      ∀ i ∈ Finset.univ.erase j, 0 < integer_valuation_1 (nu i) x :=
    fun j => witt_matrix_estimate nu pi (fun j => (hP j).2.2) hinj j _ (Finset.notMem_erase j _)
  choose x hx0 hxj hxi using hx
  have li : LinearIndependent L (fun j : G => x j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    set T := Finset.univ.filter (fun i : G => g i ≠ 0) with hT
    obtain ⟨eventually_eq_of_equal_invariants, h_arg_5229, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image T (fun i => integer_valuation_1 (nu j.1) (g i : K))
      ⟨j, by simp [hT, hj]⟩
    have h_ne_zero_197 : g eventually_eq_of_equal_invariants ≠ 0 := (Finset.mem_filter.mp h_arg_5229).2
    have h_loc_13521 : (g eventually_eq_of_equal_invariants : K) ≠ 0 := by simpa using h_ne_zero_197
    have h_loc_16179 : ∀ i : G, 0 ≤ nu eventually_eq_of_equal_invariants.1 ((g i : K) / (g eventually_eq_of_equal_invariants : K)) := by
      intro i
      by_cases hgi : g i = 0
      · simp [hgi]
      have h_loc_4059 : (g i : K) ≠ 0 := by simpa using hgi
      have hmi := stable_subspace_of_commuting_span i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)
      have h1 : 0 ≤ nu j.1 ((g i : K) / (g eventually_eq_of_equal_invariants : K)) := by
        rw [valuation_eq_integer_lift _ (div_ne_zero h_loc_4059 h_loc_13521), integer_valuation_div _ h_loc_4059 h_loc_13521]
        exact_mod_cast sub_nonneg.mpr hmi
      exact compare_valuations_on_transcendental_generator σ trace_bound_of_entry_bounds (nu j.1) (nu eventually_eq_of_equal_invariants.1) (hP j.1).1 (hP j.1).2.1 (hP eventually_eq_of_equal_invariants.1).1
        (hP eventually_eq_of_equal_invariants.1).2.1 hq (hG j.1 j.2) (hG eventually_eq_of_equal_invariants.1 eventually_eq_of_equal_invariants.2) (L.div_mem (g i).2 (g eventually_eq_of_equal_invariants).2) h1
    have h_loc_544 : ∑ i : G, (g i : K) * x i.1 = 0 := by
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
    have hsum : ∑ i : G, ((g i : K) / (g eventually_eq_of_equal_invariants : K)) * x i.1 = 0 := by
      calc ∑ i : G, ((g i : K) / (g eventually_eq_of_equal_invariants : K)) * x i.1
          = (g eventually_eq_of_equal_invariants : K)⁻¹ * ∑ i : G, (g i : K) * x i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_eq_mul_inv]
            ring
        _ = 0 := by rw [h_loc_544, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eventually_eq_of_equal_invariants), div_self h_loc_13521, one_mul] at hsum
    have hneg : nu eventually_eq_of_equal_invariants.1 (x eventually_eq_of_equal_invariants.1) < 0 := by
      rw [valuation_eq_integer_lift _ (hx0 eventually_eq_of_equal_invariants.1)]
      exact_mod_cast hxj eventually_eq_of_equal_invariants.1
    have hlt : nu eventually_eq_of_equal_invariants.1 (x eventually_eq_of_equal_invariants.1) <
        nu eventually_eq_of_equal_invariants.1 (∑ i ∈ Finset.univ.erase eventually_eq_of_equal_invariants, ((g i : K) / (g eventually_eq_of_equal_invariants : K)) * x i.1) := by
      apply AddValuation.map_lt_sum _ ((AddValuation.ne_top_iff _).mpr (hx0 eventually_eq_of_equal_invariants.1))
      intro i hi
      have hij : i.1 ≠ eventually_eq_of_equal_invariants.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
      rw [AddValuation.map_mul]
      have hpos : 0 < nu eventually_eq_of_equal_invariants.1 (x i.1) := by
        rw [valuation_eq_integer_lift _ (hx0 i.1)]
        exact_mod_cast hxi i.1 eventually_eq_of_equal_invariants.1 (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      calc nu eventually_eq_of_equal_invariants.1 (x eventually_eq_of_equal_invariants.1) < 0 := hneg
        _ < nu eventually_eq_of_equal_invariants.1 (x i.1) := hpos
        _ ≤ _ := le_add_of_nonneg_left (h_loc_16179 i)
    have e := AddValuation.map_add_eq_of_lt_left _ hlt
    rw [hsum, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff _).mpr (hx0 eventually_eq_of_equal_invariants.1) e.symm
  have := li.fintype_card_le_finrank
  simpa using this

theorem modular_matrix_valuation_criterion : residue_matrix_condition_6.X.dedekind_place_condition_20 := by
  intro exists_integral_lift_of_integer K _ _ _ _ σ trace_bound_of_entry_bounds hfin N ρ integral_exponent_matrix hN exists_weighted_homogeneous_monic_relation hρ ι _ nu pi hinj hP hpos
  classical
  set T := (UniqueFactorizationMonoid.normalizedFactors N).toFinset with hT
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hN
  have hex : ∀ j, ∃ q ∈ T, 0 < nu j (aeval σ q) := by
    intro j
    by_contra hc
    push Not at hc
    have hz : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors N, nu j (aeval σ q) = 0 :=
      fun q hq => le_antisymm (hc q (Multiset.mem_toFinset.mpr hq))
        (valuation_aeval_nonneg σ (nu j) (hP j).1 (hP j).2.1 q)
    have height_bound_prod := valuation_aeval_prod_eq_zero σ (nu j) _ hz
    obtain ⟨r, hr, h_loc_1261⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hu0 : nu j (aeval σ (u : exists_integral_lift_of_integer[X])) = 0 := by
      rw [← h_loc_1261, aeval_C]
      exact (hP j).1 r hr.ne_zero
    have h := hpos j
    rw [← hu, map_mul, AddValuation.map_mul, height_bound_prod, hu0, add_zero] at h
    exact lt_irrefl _ h
  choose f h_loc_21738 h_loc_15643 using hex
  have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := T) (f := f)
    (fun j _ => h_loc_21738 j)
  have h_mem_1815 : ∀ q ∈ T, (Finset.univ.filter (fun j => f j = q)).card ≤ ρ := by
    intro q hq
    refine (finite_family_valuation_approximation σ trace_bound_of_entry_bounds nu pi hP hinj
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
      _ ?_).trans hρ
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact h_loc_15643 j
  have hme_102 : T.card ≤ integral_exponent_matrix := by
    refine (Multiset.toFinset_card_le _).trans (le_trans ?_ exists_weighted_homogeneous_monic_relation)
    have h_le_2070 : N.natDegree = (Multiset.map Polynomial.natDegree
        (UniqueFactorizationMonoid.normalizedFactors N)).sum := by
      rw [← Polynomial.natDegree_multiset_prod _
        (UniqueFactorizationMonoid.zero_notMem_normalizedFactors N)]
      exact Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated ⟨u, hu⟩).symm
    rw [h_le_2070]
    have := Multiset.card_nsmul_le_sum
      (s := Multiset.map Polynomial.natDegree (UniqueFactorizationMonoid.normalizedFactors N))
      (a := 1) (by
        intro d hd
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos)
    simpa using this
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ = _ := hcard
    _ ≤ T.card • ρ := Finset.sum_le_card_nsmul _ _ _ h_mem_1815
    _ ≤ integral_exponent_matrix * ρ := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hme_102

end Count

end residue_matrix_condition_6.X.ModularValuationData

namespace residue_matrix_condition_6.X

theorem intermediate_field_valuation_criterion_2 : dedekind_place_condition_20 := ModularValuationData.modular_matrix_valuation_criterion

end residue_matrix_condition_6.X
