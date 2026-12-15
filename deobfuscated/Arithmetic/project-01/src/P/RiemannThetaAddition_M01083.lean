import P.ExistsBoundedEliminantOfInvariantFamil_M35441
import P.NumberFieldCoordinateConditions_M00896
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.CompatibleRealComplexCoordinates
open Matrix Complex SiegelGeometry.number_field_prime_condition_16 SiegelGeometry.weighted_degree_sequence_condition
variable {g : ℕ}

theorem sum_dot_product_translate {a b c d p a' b' c' d' p' : Fin g → ℂ} (h : a + b + c + d + p + p = 0) (h' : a' + b' + c' + d' + p' + p' = 0) :
    (a + p) ⬝ᵥ (a' + p') + (b + p) ⬝ᵥ (b' + p') + (c + p) ⬝ᵥ (c' + p') + (d + p) ⬝ᵥ (d' + p') =
      a ⬝ᵥ a' + b ⬝ᵥ b' + c ⬝ᵥ c' + d ⬝ᵥ d' := by
  have e1 := congrArg (· ⬝ᵥ p') h
  have e2 := congrArg (p ⬝ᵥ ·) h'
  simp only [add_dotProduct, dotProduct_add, zero_dotProduct, dotProduct_zero] at e1 e2 ⊢
  linear_combination e1 + e2

theorem ex_half_int_eq_sign : ex (1 / 2) = -1 := by
  rw [ex, ← exp_pi_mul_I]; congr 1; ring

theorem sum_binary_characters_of_parity (s : Fin g → ℤ) (f : (Fin g → Fin 2) → ℂ) (α : Fin g → Fin 2) (h : ∀ j, s j % 2 = (α j : ℕ)) :
    ∑ m : power_series_order_ideal g → Fin 2, f (m ∘ .inr) * ex (∑ j, ((m (.inl j) : ℕ) : ℂ) * ((s j - (m (.inr j) : ℕ)) / 2)) = 2 ^ g * f α := by
  have e : ∀ t : Fin g → ℂ, ∑ β : Fin g → Fin 2, ex (∑ j, ((β j : ℕ) : ℂ) * t j) = ∏ j, (1 + ex (t j)) := fun t => by
    have := Fintype.prod_sum fun (j : Fin g) (b : Fin 2) => ex (((b : ℕ) : ℂ) * t j)
    simpa [ex, Finset.mul_sum, exp_sum] using this.symm
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  change ∑ a : Fin g → Fin 2, ∑ β : Fin g → Fin 2, f a * ex (∑ j, ((β j : ℕ) : ℂ) * ((s j - (a j : ℕ)) / 2)) = _
  simp only [← Finset.mul_sum, e]
  rw [Finset.sum_eq_single α (fun a _ ne => ?_) (by simp), mul_comm, Finset.prod_congr (g := fun _ => (2 : ℂ)) rfl fun j _ => ?_]
  · simp
  · obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + (α j : ℕ) := ⟨s j / 2, by have := h j; omega⟩
    rw [ex_eq_of_sub_even (b := 0) r (by rw [hr]; push_cast; ring), ex_zero_2]; norm_num
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    obtain ⟨r, hr⟩ : ∃ r, s j = 2 * r + 1 + (a j : ℕ) := ⟨(s j - (a j : ℕ)) / 2, by have := h j; omega⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [ex_eq_of_sub_even (b := 1 / 2) r (by rw [hr]; push_cast; ring), ex_half_int_eq_sign]; norm_num

abbrev matrix_index_family_2 (g : ℕ) := (((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ)) × (Fin g → ℤ)
theorem complex_transform_product_identity {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (a b c d : power_series_order_ideal g → ℂ) :
    HasSum (fun n : matrix_index_family_2 g => term τ a n.1.1.1 * term τ b n.1.1.2 * term τ c n.1.2 * term τ d n.2)
      (period_point_functional τ a * period_point_functional τ b * period_point_functional τ c * period_point_functional τ d) :=
  have s := summable_norm_theta_term h
  have t := fun y => (s y).of_norm.hasSum
  have s2 := (s a).mul_norm (s b)
  have mul_vec_eq_zero_of_det_ne_zero := s2.mul_norm (s c)
  (((t a).mul (t b) s2.of_norm).mul (t c) mul_vec_eq_zero_of_det_ne_zero.of_norm).mul (t d) (mul_vec_eq_zero_of_det_ne_zero.mul_norm (s d)).of_norm

def E (τ : WittCoordinateLift g) (u b a : Fin g → ℂ) : ℂ := u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b + a ⬝ᵥ b / 2

theorem riemann_theta_addition {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {a b c d y : power_series_order_ideal g → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (period_point_functional τ a * period_point_functional τ b * period_point_functional τ c * period_point_functional τ d) = ∑ m : power_series_order_ideal g → Fin 2, ex (exists_integral_adjoint_separator (J (Fin g) ℤ) y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) / 2) *
      (period_point_functional τ (a + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) * period_point_functional τ (b + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) *
        period_point_functional τ (c + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) * period_point_functional τ (d + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m))) := by
  let q : matrix_index_family_2 g → Fin g → ℤ := fun k j => (k.1.1.1 j + k.1.1.2 j + k.1.2 j + k.2 j) / 2
  have exists_uniform_adjoint_residual_bound : Function.Involutive fun k : matrix_index_family_2 g => ((((k.1.1.1 - q k, k.1.1.2 - q k), k.1.2 - q k), k.2 - q k) : matrix_index_family_2 g) :=
    fun k => by ext j <;> simp only [q, Pi.sub_apply] <;> omega
  refine ((exists_uniform_adjoint_residual_bound.toPerm _).hasSum_iff.2 ((complex_transform_product_identity h a b c d).mul_left (2 ^ g))).unique ?_
  refine HasSum.congr_fun (hasSum_sum fun m (_ : m ∈ Finset.univ) => (complex_transform_product_identity h (a + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m))
    (b + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) (c + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) (d + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m))).mul_left
      (ex (exists_integral_adjoint_separator (J (Fin g) ℤ) y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) / 2))) ?_
  rintro ⟨⟨⟨k, l⟩, n⟩, o⟩
  have e1 : a ∘ .inl + b ∘ .inl + c ∘ .inl + d ∘ .inl + y ∘ .inl + y ∘ .inl = 0 := congrArg (· ∘ Sum.inl) e
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  let A : (Fin g → Fin 2) → Fin g → ℂ := fun α j => (2 : ℂ)⁻¹ * ((α j : ℕ) : ℤ)
  let F : (Fin g → ℤ) → (power_series_order_ideal g → ℂ) → (Fin g → ℂ) → ℂ := fun k x A =>
    E τ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - (x ∘ .inr + y ∘ .inr + A)) (x ∘ .inl + y ∘ .inl) (x ∘ .inr + y ∘ .inr + A)
  let α : Fin g → Fin 2 := fun j => ⟨((k + l + n + o) j % 2).toNat, by omega⟩
  have hα : ∀ j, (k + l + n + o) j % 2 = (α j : ℕ) := fun j => by simp only [α]; omega
  refine Eq.trans (congrArg (2 ^ g * ·) ?_) ((sum_binary_characters_of_parity (k + l + n + o) (fun α =>
    ex (F k a (A α) + F l b (A α) + F n c (A α) + F o d (A α) - A α ⬝ᵥ y ∘ .inl)) α hα).symm.trans
      (Finset.sum_congr rfl fun m _ => ?_))
  · change term τ a (k - q _) * term τ b (l - q _) * term τ c (n - q _) * term τ d (o - q _) = _
    generalize hq : q (((k, l), n), o) = r
    have u : ∀ (k : Fin g → ℤ) (x : Fin g → ℂ), prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - (x + y ∘ .inr + A α) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (k - r) - x + (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero r - y ∘ .inr - A α) :=
      fun k x => by rw [map_sub]; abel
    have spe_100 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (k - r) - a ∘ .inr + (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (l - r) - b ∘ .inr) + (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (n - r) - c ∘ .inr) + (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (o - r) - d ∘ .inr) +
        (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero r - y ∘ .inr - A α) + (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero r - y ∘ .inr - A α) = 0 := by
      funext j
      have x : ((k j + l j + n j + o j : ℤ) : ℂ) = ((2 * r j + (α j : ℕ) : ℤ) : ℂ) := by
        rw [← hα, ← hq]; congr 1; simp only [q, Pi.add_apply]; omega
      have deformed_anticommutator := congrFun e2 j
      simp only [A, Pi.add_apply, Pi.sub_apply, int_family_apply, Pi.zero_apply] at deformed_anticommutator ⊢
      push_cast at x ⊢
      linear_combination x - deformed_anticommutator
    have r1 := sum_dot_product_translate spe_100 (by simpa only [mulVec_add, mulVec_zero] using congrArg (τ *ᵥ ·) spe_100)
    have r2 := sum_dot_product_translate spe_100 e1
    have add_le_mul_add_div := sum_dot_product_translate e2 e1
    have mul_pow_add_sq_le := congrArg (A α ⬝ᵥ ·) e1
    simp only [term, ← determinant_product_equations_add, F, E, u, mulVec_add, add_dotProduct _ (A α), dotProduct_add (A α), dotProduct_zero] at mul_pow_add_sq_le ⊢
    congr 1
    linear_combination -r1 / 2 - r2 - add_le_mul_add_div / 2 - mul_pow_add_sq_le / 2
  · have x1 : ∀ x : power_series_order_ideal g → ℂ, (x + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) ∘ .inl = x ∘ .inl + y ∘ .inl + A (m ∘ .inl) := fun _ => rfl
    have deformed_anticommutator : ∀ x : power_series_order_ideal g → ℂ, (x + y + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) ∘ .inr = x ∘ .inr + y ∘ .inr + A (m ∘ .inr) := fun _ => rfl
    have cubic_parameter_bound : exists_integral_adjoint_separator (J (Fin g) ℤ) y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (weighted_product_bound m)) / 2 = y ∘ .inr ⬝ᵥ A (m ∘ .inl) - A (m ∘ .inr) ⬝ᵥ y ∘ .inl := by
      simp only [symplectic_pairing_eq_dot_difference, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by simp only [A, Function.comp, int_family_apply, weighted_product_bound]; ring
    have delta_le_initial_mul_pow_two : ∑ j, ((m (.inl j) : ℕ) : ℂ) * ((((k + l + n + o) j : ℤ) - (m (.inr j) : ℕ)) / 2) =
        (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero l + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero o - A (m ∘ .inr) - A (m ∘ .inr)) ⬝ᵥ A (m ∘ .inl) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [A, Function.comp, int_family_apply, Pi.add_apply, Pi.sub_apply]; push_cast; ring
    have r := congrArg (· ⬝ᵥ A (m ∘ .inl)) e2
    simp only [term, ← determinant_product_equations_add, F, E, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, dotProduct_add _ _ (A (m ∘ .inl)), add_dotProduct _ _ (A (m ∘ .inl)),
      sub_dotProduct _ _ (A (m ∘ .inl)), zero_dotProduct] at r ⊢
    congr 1
    linear_combination r / 2

theorem complex_transform_neg (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℂ) : period_point_functional τ (-y) = period_point_functional τ y := by
  rw [period_point_functional, period_point_functional, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ .inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ .inr) := rfl
  simp only [term, e1, e2, Equiv.neg_apply, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]

theorem transform_div_nat (τ : WittCoordinateLift g) (a : IntegralLieBracketBasis g) (N : ℚ) : (exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / N) = period_point_functional τ ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
  rw [theta_translate_eq_exp_mul]; congr 1; funext i; simp [int_family_apply, div_eq_inv_mul]
theorem adjoint_separator_eq_linearized_chart (a b : IntegralLieBracketBasis g) : exists_integral_adjoint_separator (J (Fin g) ℤ) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) = map_aeval_eq_zero_of_ker_le a b := by rw [exists_integral_adjoint_separator, complexify_matrix_mul_vec_eq, cast_dot_product, map_aeval_eq_zero_of_ker_le]
theorem rational_shift_invariance (τ : WittCoordinateLift g) (a n : IntegralLieBracketBasis g) {N : ℤ} (h : N ≠ 0) : (exists_rational_intertwiner_of_weight_vanishing τ fun i => ((a + N • n) i : ℚ) / N) =
    ex (exists_combined_theta_data n / 2 + map_aeval_eq_zero_of_ker_le n a / (2 * N)) * exists_rational_intertwiner_of_weight_vanishing τ fun i => (a i : ℚ) / N := by
  have : (N : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  rw [transform_div_nat, transform_div_nat, map_add, complex_map_nsmul, smul_add, Rat.cast_intCast, inv_smul_smul₀ this, complex_function_transform_add_shift, number_field_prime_condition_16.exists_bounded_eliminant_of_invariant_family, cast_dot_product, separator_smul_right,
    adjoint_separator_eq_linearized_chart, ← determinant_product_equations_add]
  congr 2
  congr 1
  field_simp

theorem valuative_matrix_condition_1 : valuative_matrix_condition_2 := by
  intro g h h0 τ hτ
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, theta_coefficient_1 h τ a = period_point_functional τ ((2 * h : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := fun a => (transform_div_nat τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : IntegralLieBracketBasis g, (2 * h : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a + (2 : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m := fun a m => by
    rw [map_add, complex_map_nsmul, smul_add, smul_smul]; congr 2; push_cast; field_simp
  refine ⟨⟨by simp [not_mem_of_residue_relations, ex_zero_2], fun a b => by simp only [not_mem_of_residue_relations, ← determinant_product_equations_add]; congr 1; push_cast; ring, ?_,
    fun a => by rw [u, u, map_neg, smul_neg, complex_transform_neg], fun a n => ?_, fun _ => 0, fun a b c d y e => ?_⟩, fun a => ?_⟩
  · rw [not_mem_of_residue_relations, ← ex_half_int_eq_sign]; congr 1; push_cast; field_simp; norm_num
  · have := rational_shift_invariance τ a n (N := 2 * h) (by positivity)
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at this
    rw [theta_coefficient_1, this, not_mem_of_residue_relations]
    congr 2; push_cast; field_simp; ring
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [riemann_theta_addition hτ (y := (2 * h : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [separator_smul_left, adjoint_separator_eq_linearized_chart, not_mem_of_residue_relations]; congr 1; push_cast; field_simp; ring
  · by_contra! z
    simp only [u, v] at z
    generalize (2 * h : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = x at z
    obtain ⟨p, hp⟩ := Function.ne_iff.1 (complex_transform_ne_zero hτ)
    replace hp : period_point_functional τ p ≠ 0 := hp
    have ana_103 := fun p => ((complex_function_condition_of_mem hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
    rcases (ana_103 (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (ana_103 p) (fun t _ => by
      have := riemann_theta_addition hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
        (y := -(x + (p + t • -(x + x)))) (by abel)
      rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
      simpa only [z, complex_transform_neg, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
        pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
    · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
    · exact hp (by simpa using w 0 trivial)

end SiegelGeometry.CompatibleRealComplexCoordinates
