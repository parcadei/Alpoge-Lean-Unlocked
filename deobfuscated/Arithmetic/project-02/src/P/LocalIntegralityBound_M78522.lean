import P.ExistsPartialSpecializationLift_M19882

noncomputable section
namespace w_arith.UniformTestBounds.LocalFieldExtension_1
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x z : L}

theorem valuation_mul_lt_one_of_lt_of_le_2 (P : PadicComplexValuation K L) {a b : L} (ha : P.1 a < 1) (hb : P.1 b ≤ 1) : P.1 (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' hb).trans_lt ha

theorem coordinate_derivative_congruence (P : PadicComplexValuation K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    (H H' : K[X][Y]) :
    P.1 (aevalAeval x z (deriv_coordinate_ratio (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H) < 1 ∧
      P.1 (aevalAeval x z (derivative (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H') < 1 := by
  have hx := valuation_le_one_of_close_constant P ha
  have hz := valuation_le_one_of_close_constant P hb
  constructor
  · convert P.1.map_add_lt (valuation_mul_lt_one_of_lt_of_le_2 P ha (valuation_aeval_le P hx hz (diagonal_commutator_eq_smul H))) (valuation_mul_lt_one_of_lt_of_le_2 P hb (valuation_aeval_le P hx hz (diagonal_commutator_eq_smul H'))) using 2
    simp only [bivariate_derivation_identity, partial_derivative_add, diagonal_derivation_mul, partial_derivative_sub, partial_derivative_const_1, partial_derivative_y]
    simp
    ring
  · convert P.1.map_add_lt (valuation_mul_lt_one_of_lt_of_le_2 P ha (valuation_aeval_le P hx hz (derivative H)))
      (valuation_mul_lt_one_of_lt_of_le_2 P hb (valuation_aeval_le P hx hz (derivative H'))) using 2
    simp
    ring

theorem regular_linear_combination (a b : K) (H H' : K[X][Y]) : aevalAeval x z (C (X - C a) * H + (Y - C (C b)) * H') =
    (x - algebraMap K L a) * aevalAeval x z H + (z - algebraMap K L b) * aevalAeval x z H' := by
  simp

theorem exists_bivariate_linear_decomposition (P : PadicComplexValuation K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    {p : K[X][Y]} (hp : P.1 (aevalAeval x z p) < 1) : ∃ H H' : K[X][Y], p = C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨c, H, H', rfl⟩ := exists_eval_sub_eq_sum a b p
  have hx := valuation_le_one_of_close_constant P ha
  have hz := valuation_le_one_of_close_constant P hb
  have : c = 0 := by
    refine constant_eq_of_valuation_sub_lt_one P ?_ (by simpa using hp)
    convert P.1.map_add_lt (valuation_mul_lt_one_of_lt_of_le_2 P ha (valuation_aeval_le P hx hz H)) (valuation_mul_lt_one_of_lt_of_le_2 P hb (valuation_aeval_le P hx hz H')) using 2
    simp
    ring
  exact ⟨H, H', by simp [this]⟩

theorem valuation_one_iff_sub_lt_one (P : PadicComplexValuation K L) {a b : L} (h : P.1 (a - b) < 1) : P.1 a = 1 ↔ P.1 b = 1 :=
  ⟨fun e => (P.1.map_eq_of_sub_lt (((P.1.map_sub_swap _ _).trans_lt h).trans_eq e.symm)).trans e,
    fun e => (P.1.map_eq_of_sub_lt (h.trans_eq e.symm)).trans e⟩

def place_subalgebra_1 (A : Subring L) (P : PadicComplexValuation K L) : Subring L where
  carrier := {y | ∃ s ∈ A, P.1 s = 1 ∧ s * y ∈ A}
  mul_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert mul_mem m m' using 1; ring⟩
  add_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert add_mem (mul_mem ht m) (mul_mem hs m') using 1; ring⟩
  one_mem' := ⟨1, one_mem _, by simp, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp, by simp⟩
  neg_mem' := fun ⟨s, hs, e, m⟩ => ⟨s, hs, e, by simpa using m⟩

theorem mem_place_subalgebra {A : Subring L} {P : PadicComplexValuation K L} {y : L} (h : y ∈ A) : y ∈ place_subalgebra_1 A P := ⟨1, one_mem _, by simp, by simpa⟩

theorem inv_mem_place_subalgebra {A : Subring L} {P : PadicComplexValuation K L} {y : L} (h : y ∈ place_subalgebra_1 A P) (e : P.1 y = 1) : y⁻¹ ∈ place_subalgebra_1 A P := by
  obtain ⟨s, hs, e', m⟩ := h
  have : y ≠ 0 := fun z => by simp [z] at e
  exact ⟨_, m, by simp [e, e'], by rwa [mul_inv_cancel_right₀ this]⟩

theorem local_integrality_bound (P : PadicComplexValuation K L) (O : Subring L) (le : ∀ a ∈ O, P.1 a ≤ 1) (inv : ∀ a ∈ O, P.1 a = 1 → a⁻¹ ∈ O) {s : L}
    (s0 : s ≠ 0) (hs : P.1 s < 1) (gen : ∀ a ∈ O, P.1 a < 1 → a / s ∈ O) (n : ℕ) :
    ∀ p ∈ O, ∀ q ∈ O, q ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le q ≤ n → P.1 (p / q) ≤ 1 → p / q ∈ O := by
  induction n with
  | zero =>
    intro p hp q hq q0 o _
    rw [div_eq_mul_inv]
    exact mul_mem hp (inv q hq ((le q hq).eq_of_not_lt fun c => ((P.valuation_factor_pos_of_finite q0).2 c).not_ge (by simpa using o)))
  | succ n ih =>
    intro p hp q hq q0 o h
    rcases (le q hq).eq_or_lt with e | l
    · rw [div_eq_mul_inv]; exact mul_mem hp (inv q hq e)
    have lp : P.1 p < 1 := by
      have := valuation_mul_lt_one_of_lt_of_le_2 P l h
      rwa [mul_div_cancel₀ _ q0] at this
    have e := P.valuation_exponent_mul (div_ne_zero q0 s0) s0
    rw [div_mul_cancel₀ _ s0] at e
    have := (P.valuation_factor_pos_of_finite s0).2 hs
    rw [← div_div_div_cancel_right₀ s0] at h ⊢
    exact ih _ (gen p hp lp) _ (gen q hq l) (div_ne_zero q0 s0) (by omega) h

variable [IsAlgClosed K] [Mie_100 K L]

theorem valuation_bound_of_algebraic_relation (P : PadicComplexValuation K L) (A : Subring L) (le : ∀ a ∈ A, P.1 a ≤ 1) (hc : ∀ a, algebraMap K L a ∈ A)
    (hx : x ∈ A) (hz : z ∈ A) (tr : Transcendental K x) {G : K[X][Y]} (hG : aevalAeval x z G = 0)
    (cont_diff_at_smul_fderiv_apply : P.1 (aevalAeval x z (deriv_coordinate_ratio G)) = 1 ∨ P.1 (aevalAeval x z (derivative G)) = 1)
    (poly : ∀ a ∈ A, ∃ w ∈ A, P.1 w = 1 ∧ ∃ p : K[X][Y], w * a = aevalAeval x z p) {p q : L} (hp : p ∈ A) (hq : q ∈ A)
    (h : P.1 (p / q) ≤ 1) : p / q ∈ place_subalgebra_1 A P := by
  rcases eq_or_ne q 0 with rfl | q0
  · simp
  have ha := P.from_spec_eval_of_is_affine_open (le x hx)
  have hb := P.from_spec_eval_of_is_affine_open (le z hz)
  have mem : ∀ H : K[X][Y], aevalAeval x z H ∈ place_subalgebra_1 A P := fun H =>
    mem_place_subalgebra (aeval_aeval_mem_subring (R := ⊤) (fun a _ => hc a) hx hz fun _ _ => trivial)
  have h_loc_2974 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => transcendental_iff_not_mem_range.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  obtain ⟨s, s0, hs, m, m'⟩ : ∃ s ≠ 0, P.1 s < 1 ∧ (x - algebraMap K L (P.ev x)) / s ∈ place_subalgebra_1 A P ∧
      (z - algebraMap K L (P.ev z)) / s ∈ place_subalgebra_1 A P := by
    obtain ⟨H, H', rfl⟩ := exists_bivariate_linear_decomposition P ha hb (p := G) (by simp [hG])
    obtain ⟨d, d'⟩ := coordinate_derivative_congruence P ha hb H H'
    rw [valuation_one_iff_sub_lt_one P d, valuation_one_iff_sub_lt_one P d'] at cont_diff_at_smul_fderiv_apply
    rw [regular_linear_combination] at hG
    rcases cont_diff_at_smul_fderiv_apply with e | e
    · have n : aevalAeval x z H ≠ 0 := fun c => by rw [c] at e; simp at e
      have h_lt_532 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => by
        rw [c, zero_mul, add_zero] at hG; exact mul_ne_zero h_loc_2974 n hG
      refine ⟨_, h_lt_532, hb, ?_, by rw [div_self h_lt_532]; exact one_mem _⟩
      convert neg_mem (mul_mem (mem H') (inv_mem_place_subalgebra (mem H) e)) using 1
      field_simp
      linear_combination hG
    · have n : aevalAeval x z H' ≠ 0 := fun c => by rw [c] at e; simp at e
      refine ⟨_, h_loc_2974, ha, by rw [div_self h_loc_2974]; exact one_mem _, ?_⟩
      convert neg_mem (mul_mem (mem H) (inv_mem_place_subalgebra (mem H') e)) using 1
      field_simp
      linear_combination hG
  refine local_integrality_bound P _ ?_ (fun a => inv_mem_place_subalgebra) s0 hs ?_ (P.valuation_pow_degree_le_of_total_degree_le q).toNat _ (mem_place_subalgebra hp) _ (mem_place_subalgebra hq) q0
    (Int.self_le_toNat _) h
  · rintro a ⟨t, -, e, ht⟩
    simpa [e] using le _ ht
  · rintro a ⟨t, ht, e, global_bound_of_local_estimates⟩ l
    obtain ⟨w, hw, e', r, hr⟩ := poly _ global_bound_of_local_estimates
    obtain ⟨H, H', rfl⟩ := exists_bivariate_linear_decomposition P ha hb (p := r) (by rw [← hr]; simpa [e, e'] using l)
    rw [regular_linear_combination] at hr
    have t0 : t ≠ 0 := fun c => by simp [c] at e
    have wei_121 : w ≠ 0 := fun c => by simp [c] at e'
    convert mul_mem (mul_mem (add_mem (mul_mem m (mem H)) (mul_mem m' (mem H'))) (inv_mem_place_subalgebra (mem_place_subalgebra hw) e'))
      (inv_mem_place_subalgebra (mem_place_subalgebra ht) e) using 1
    field_simp
    linear_combination hr

theorem padic_integral_polynomial_representation (P : PadicComplexValuation K L) (hx : P.1 x ≤ 1) (hz : P.1 z ≤ 1) (tr : Transcendental K x) {G : K[X][Y]}
    (hG : ∀ p, aevalAeval x z p = 0 ↔ G ∣ p) (poly : ∀ y, P.1 y ≤ 1 → ∃ p q : K[X][Y],
      P.1 (aevalAeval x z q) = 1 ∧ aevalAeval x z q * y = aevalAeval x z p)
    (h : P.1 (aevalAeval x z (deriv_coordinate_ratio G)) < 1) (h' : P.1 (aevalAeval x z (derivative G)) < 1) : False := by
  have ha := P.from_spec_eval_of_is_affine_open hx
  have hb := P.from_spec_eval_of_is_affine_open hz
  have h_loc_2974 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => transcendental_iff_not_mem_range.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  have period_function_space := (hG G).2 dvd_rfl
  have key : ∀ H H' : K[X][Y], (x - algebraMap K L (P.ev x)) * aevalAeval x z H +
      (z - algebraMap K L (P.ev z)) * aevalAeval x z H' = 0 →
      P.1 (aevalAeval x z H) ≠ 1 ∧ P.1 (aevalAeval x z H') ≠ 1 := fun H H' e => by
    rw [← regular_linear_combination, hG] at e
    obtain ⟨T, e⟩ := e
    obtain ⟨d, d'⟩ := coordinate_derivative_congruence P ha hb H H'
    rw [Ne, Ne, ← valuation_one_iff_sub_lt_one P d, ← valuation_one_iff_sub_lt_one P d', e, bivariate_derivation_identity, diagonal_derivation_mul, derivative_mul]
    simp only [map_add (aevalAeval x z), map_mul (aevalAeval x z), period_function_space, zero_mul, add_zero]
    exact ⟨(valuation_mul_lt_one_of_lt_of_le_2 P h (valuation_aeval_le P hx hz T)).ne, (valuation_mul_lt_one_of_lt_of_le_2 P h' (valuation_aeval_le P hx hz T)).ne⟩
  rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (x - algebraMap K L (P.ev x))) with l | l
  · obtain ⟨p, q, e, r⟩ := poly (-(z - algebraMap K L (P.ev z)) / (x - algebraMap K L (P.ev x)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key p q (by rw [← r]; field_simp; ring)).2 e
  · have h_lt_532 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => h_loc_2974 (by simpa [c] using l)
    obtain ⟨p, q, e, r⟩ := poly (-(x - algebraMap K L (P.ev x)) / (z - algebraMap K L (P.ev z)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key q p (by rw [← r]; field_simp; ring)).1 e

end w_arith.UniformTestBounds.LocalFieldExtension_1
