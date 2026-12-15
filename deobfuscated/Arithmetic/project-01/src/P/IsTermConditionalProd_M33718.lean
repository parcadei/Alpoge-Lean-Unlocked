import P.EquivariantCoordinateAlgebra_M96394
import P.ExistsBoundedEliminantOfInvariantFamil_M35441

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties
open Matrix Complex SiegelGeometry.number_field_prime_condition_16
variable {g : ℕ}

theorem complex_transform_eq_cast (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : complex_series_value τ y = period_point_functional τ (siegel_lattice_integrality y) := by
  unfold complex_series_value period_point_functional term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, int_family_apply, siegel_lattice_integrality, sub_eq_add_neg, neg_div]

theorem lattice_pairing_identity (x y : power_series_order_ideal g → ℝ) : (MatrixSubmoduleGeometry.exists_integral_adjoint_separator (-J (Fin g) ℤ) x y : ℂ) = -exists_integral_adjoint_separator (J (Fin g) ℤ) (siegel_lattice_integrality x) (siegel_lattice_integrality y) := by
  simp [MatrixSubmoduleGeometry.exists_integral_adjoint_separator, exists_integral_adjoint_separator, dotProduct, mulVec, complexify_quadratic_matrix_apply, siegel_lattice_integrality, -Fintype.sum_sum_type]

theorem lattice_embedding_add (x y : power_series_order_ideal g → ℝ) : siegel_lattice_integrality (x + y) = siegel_lattice_integrality x + siegel_lattice_integrality y := funext fun _ => ofReal_add _ _

theorem symplectic_transform_formula (τ : WittCoordinateLift g) (q p : power_series_order_ideal g → ℝ) : MatrixSubmoduleGeometry.PeriodUniformization (-J (Fin g) ℤ) q (complex_series_value τ) p =
    ex (-exists_integral_adjoint_separator (J (Fin g) ℤ) (siegel_lattice_integrality q) (siegel_lattice_integrality p) / 2) * period_point_functional τ (siegel_lattice_integrality p + siegel_lattice_integrality q) := by
  rw [MatrixSubmoduleGeometry.PeriodUniformization, complex_transform_eq_cast, lattice_embedding_add, ← lattice_pairing_identity, MatrixSubmoduleGeometry.eval_product_coeff_relation, ex, ofReal_div, ofReal_ofNat]

theorem is_term_conditional_prod (l1 : coefficientNorm_1) : ad_on_lower_blocks := by
  refine fun g τ h => ⟨?_, fun q w => ?_⟩
  · rw [funext (complex_transform_eq_cast τ)]
    exact (complex_function_condition_of_mem h).1.comp (by unfold siegel_lattice_integrality; fun_prop)
  have sq : ∀ v, exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ v = -v := fun v => by
    rw [mulVec_mulVec, ← map_mul, ((l1 g).1 τ h).1, map_neg, map_one, neg_mulVec, one_mulVec]
  have e1 : (MatrixSubmoduleGeometry.exists_bounded_radical_certificate (-J (Fin g) ℤ) (-complex_of_rooted_direction_system τ) w : ℂ) = exists_integral_adjoint_separator (J (Fin g) ℤ) (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ siegel_lattice_integrality w) (siegel_lattice_integrality w) := by
    rw [MatrixSubmoduleGeometry.exists_bounded_radical_certificate, lattice_pairing_identity, ← matrix_action_on_siegel_lattice, map_neg, neg_mulVec, ← neg_one_smul ℂ, ← neg_one_smul ℂ (_ *ᵥ _), separator_smul_left]
    simp
  have e2 : ∀ t : ℂ, siegel_lattice_integrality (MatrixSubmoduleGeometry.exists_uniform_bound_of_small_sq_integral (-complex_of_rooted_direction_system τ) t w) = t • ((1 / 2 : ℂ) • siegel_lattice_integrality w + (I / 2) • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ siegel_lattice_integrality w) +
      (starRingEnd ℂ t) • ((1 / 2 : ℂ) • siegel_lattice_integrality w + (-I / 2) • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ siegel_lattice_integrality w) := fun t => by
    rw [matrix_action_on_siegel_lattice, MatrixSubmoduleGeometry.exists_uniform_bound_of_small_sq_integral, neg_mulVec]
    ext i
    apply Complex.ext <;> simp [siegel_lattice_integrality] <;> ring
  have spe_100 : ∀ s : ℂ, number_field_prime_condition_16.bou_100 (J (Fin g) ℤ) (period_point_functional τ) (s • ((1 / 2 : ℂ) • siegel_lattice_integrality w + (-I / 2) • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ siegel_lattice_integrality w)) := by
    intro s
    obtain ⟨v, wed_100⟩ := (eigenvector_iff_support_weight l1 h (s • ((1 / 2 : ℂ) • siegel_lattice_integrality w + (-I / 2) • exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ siegel_lattice_integrality w))).1 (by
      simp only [mulVec_smul, mulVec_add, sq]
      match_scalars
      · linear_combination s / 2 * I_mul_I
      · ring)
    exact wed_100 ▸ bounded_period_graph h.1 v
  generalize exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) *ᵥ siegel_lattice_integrality w = v at e1 e2 spe_100
  convert (show Differentiable ℂ fun t : ℂ => ex (t * (-exists_integral_adjoint_separator (J (Fin g) ℤ) (siegel_lattice_integrality q) ((1 / 2 : ℂ) • siegel_lattice_integrality w + (I / 2) • v) / 2))
    by fun_prop).mul ((complex_function_condition_of_mem h).2 (siegel_lattice_integrality q) ((1 / 2 : ℂ) • siegel_lattice_integrality w + (I / 2) • v)) using 2
  rename_i t
  rw [symplectic_transform_formula, e2, add_comm _ (siegel_lattice_integrality q), ← add_assoc, spe_100, ← mul_assoc, mul_right_comm, Pi.mul_apply, ex, ex, ex, ← exp_add,
    ← exp_add]
  congr 2
  push_cast
  simp only [quadratic_pairing_add_left, separator_add_right, separator_smul_left, separator_smul_right, e1, ← mul_conj']
  have a := symplectic_form_chart.commute_local_parameter_pow v v
  have b := symplectic_form_chart.commute_local_parameter_pow (siegel_lattice_integrality w) (siegel_lattice_integrality w)
  have c := symplectic_form_chart.commute_local_parameter_pow v (siegel_lattice_integrality w)
  linear_combination -(Real.pi * t * starRingEnd ℂ t) * (I / 8 * b - I ^ 3 / 8 * a + I ^ 2 / 4 * c -
    exists_integral_adjoint_separator (J (Fin g) ℤ) v (siegel_lattice_integrality w) / 2 * I_mul_I) - Real.pi * I * starRingEnd ℂ t / 2 *
    (symplectic_form_chart.commute_local_parameter_pow (siegel_lattice_integrality q) (siegel_lattice_integrality w) - I * symplectic_form_chart.commute_local_parameter_pow (siegel_lattice_integrality q) v)

theorem ex_half_int_eq_sign (n : ℤ) : ex (n / 2) = 1 ∨ ex (n / 2) = -1 :=
  mul_self_eq_one_iff.1 (by rw [← determinant_product_equations_add, add_halves, quadratic_exp_invariant_int_shift])

theorem finite_bound_of_coefficient_norm (l1 : coefficientNorm_1) (base : absolute_value_hypothesis) (d1 : ad_on_lower_blocks) : integral_extension_condition_3 := by
  refine fun g => ⟨⟨by simp [J_squared], ?_⟩, fun τ h => ?_⟩
  · rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have val : ∀ y : power_series_order_ideal g → ℚ, complex_series_value τ (fun i => (y i : ℝ)) = exists_rational_intertwiner_of_weight_vanishing τ y := fun y => by simp [complex_series_value, exists_rational_intertwiner_of_weight_vanishing]
  obtain ⟨sq, sp, p, -⟩ := (l1 g).1 τ h
  have e : ∀ x y, MatrixSubmoduleGeometry.exists_integral_adjoint_separator (-J (Fin g) ℤ) ((-complex_of_rooted_direction_system τ) *ᵥ x) y = x ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ y := fun x y => by
    rw [finite_type_of_open_fiber_point, ← eq_neg_of_add_eq_zero_left sp, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, MatrixSubmoduleGeometry.exists_integral_adjoint_separator,
      show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = bifiltration_and_deriv_compatibility_of_over (-J (Fin g) ℤ) from rfl, map_neg, map_symplectic_matrix_real, neg_mulVec, neg_mulVec,
      neg_dotProduct_neg]
  refine ⟨⟨⟨by simp, isUnit_det_of_left_inverse (B := J _ ℤ) (by simp [J_squared]), by simpa using sq, fun x y => ?_,
    fun x hx => (p.dotProduct_mulVec_pos hx).trans_eq (e x x).symm⟩, d1 g τ h, fun a => ?_, fun x => ?_, fun h0 => ?_⟩, val⟩
  · rw [e, e, dotProduct_mulVec, ← mulVec_transpose, show (finite_type_of_open_fiber_point τ)ᵀ = finite_type_of_open_fiber_point τ from p.1, dotProduct_comm]
  · have : MatrixSubmoduleGeometry.PeriodUniformization (-J (Fin g) ℤ) (MatrixSubmoduleGeometry.mixed_monomial_coordinate a) (complex_series_value τ) = exists_bounded_eliminant_of_invariant_family a • complex_series_value τ := funext fun p => by
      rw [symplectic_transform_formula, show siegel_lattice_integrality (MatrixSubmoduleGeometry.mixed_monomial_coordinate a) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a from funext fun i => ofReal_intCast _, complex_function_transform_add_shift, ← mul_assoc,
        mul_left_comm, ← determinant_product_equations_add, neg_div, neg_add_cancel, ex_zero_2, mul_one, Pi.smul_apply, complex_transform_eq_cast, smul_eq_mul]
    rw [this, exists_bounded_eliminant_of_invariant_family, cast_dot_product]
    exact (ex_half_int_eq_sign _).imp (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · rw [complex_transform_eq_cast, complex_transform_eq_cast, period_point_functional, period_point_functional, ← (Equiv.neg _).tsum_eq, show siegel_lattice_integrality (-x) = -siegel_lattice_integrality x from funext fun _ => ofReal_neg _]
    congr 1; ext n
    simp only [term, Equiv.neg_apply, map_neg, Pi.neg_comp, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
  · obtain ⟨M, M0, b⟩ := base g 1 one_pos
    obtain ⟨-, 𝒯, B⟩ := b M M0 dvd_rfl
    obtain ⟨T, hT, adjoint_relation_of_local_coordinates⟩ := B.exists_bounded_eliminant_of_invariant_family τ h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
    exact Finset.prod_ne_zero_iff.1 adjoint_relation_of_local_coordinates c hc ((val _).symm.trans (congrFun h0 _))

def coordinate_field_condition_matrix (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℂ) (m : Fin g → ℂ) : ℂ :=
  ex ((m - y ∘ .inr) ⬝ᵥ τ *ᵥ (m - y ∘ .inr) / 2 + (m - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)

theorem coordinate_matrix_identity (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℂ) (a b : Fin g → ℂ) (k : Fin g → ℤ) :
    ex (-exists_integral_adjoint_separator (J (Fin g) ℤ) (Sum.elim b a) y / 2) * term τ (y + Sum.elim b a) k =
      ex (b ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - b ⬝ᵥ a / 2) * coordinate_field_condition_matrix τ y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - a) := by
  have e1 : (y + Sum.elim b a) ∘ .inl = y ∘ .inl + b := rfl
  have e2 : (y + Sum.elim b a) ∘ .inr = a + y ∘ .inr := add_comm (y ∘ .inr) a
  simp only [term, coordinate_field_condition_matrix, ← determinant_product_equations_add, e1, e2, symplectic_pairing_eq_dot_difference, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring

theorem coordinate_matrix_half_sum_identity (τ : WittCoordinateLift g) (x y z w : power_series_order_ideal g → ℂ) (a b c d : Fin g → ℂ) :
    coordinate_field_condition_matrix τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (a + b + c + d)) *
      coordinate_field_condition_matrix τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (coordinate_field_condition_matrix τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (a - b + c - d)) *
      coordinate_field_condition_matrix τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (a - b - c + d))) =
    coordinate_field_condition_matrix τ x a * coordinate_field_condition_matrix τ y b * (coordinate_field_condition_matrix τ z c * coordinate_field_condition_matrix τ w d) := by
  simp only [coordinate_field_condition_matrix, ← determinant_product_equations_add]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Pi.smul_comp, Pi.add_comp, Pi.sub_comp, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem has_sum_fourfold_product {κ : Type} {a b c d : κ → ℂ} (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hc : Summable fun n => ‖c n‖) (hd : Summable fun n => ‖d n‖) :
    HasSum (fun n : (κ × κ) × κ × κ => a n.1.1 * b n.1.2 * (c n.2.1 * d n.2.2))
      ((∑' n, a n) * (∑' n, b n) * (∑' n, c n) * ∑' n, d n) := by
  have h1 := ha.mul_norm hb
  have h2 := hc.mul_norm hd
  rw [mul_assoc, tsum_mul_tsum_of_summable_norm ha hb, tsum_mul_tsum_of_summable_norm hc hd,
    tsum_mul_tsum_of_summable_norm h1 h2]
  exact (summable_mul_of_summable_norm h1 h2).hasSum

def exists_common_pullback_ring (c : Fin g → Fin 2) : Fin g → ℤ := fun i => (c i : ℕ)

abbrev hb (c : Fin g → Fin 2) : Fin g → ℂ := (1 / 2 : ℂ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (exists_common_pullback_ring c)

theorem sum_binary_characters_eq_zero (m : Fin g → ℤ) {j : Fin g} (h : Odd (m j)) :
    ∑ β : Fin g → Fin 2, ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) = 0 := by
  obtain ⟨k, hk⟩ := h
  have := Fintype.prod_sum (fun i (b : Fin 2) => ex (1 / 2 * (b : ℕ) * m i))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [Fin.sum_univ_two, ex_eq_of_sub_even (a := _ * (_ : Fin 2).1 * _) (b := 0) 0 (by simp), ex_zero_2,
      ex_eq_of_sub_even (b := 1 / 2) k (by simp [hk]; ring), ex, show 2 * Real.pi * I * (1 / 2) = Real.pi * I by ring,
      exp_pi_mul_I, add_neg_cancel])] at this
  rw [this]
  simp [ex, dotProduct, Finset.mul_sum, exp_sum, int_family_apply, exists_common_pullback_ring]

theorem valuation_bound_mapped_linear_sum : real_regularity_at := by
  intro g τ h
  refine ⟨fun c => ex ((exists_common_pullback_ring (c ∘ .inl) ⬝ᵥ exists_common_pullback_ring (c ∘ .inr) : ℤ) / 2), fun c => ex_half_int_eq_sign _, fun x y z w => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - exists_common_pullback_ring p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, exists_common_pullback_ring, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, exists_common_pullback_ring, ← forall_and] using h
  have S := summable_norm_theta_term h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((has_sum_fourfold_product (S (siegel_lattice_integrality x)) (S (siegel_lattice_integrality y)) (S (siegel_lattice_integrality z)) (S (siegel_lattice_integrality w))).mul_left (2 ^ g))
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [complex_transform_eq_cast]
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have c1 : ∀ v : power_series_order_ideal g → ℝ, siegel_lattice_integrality ((1 / 2 : ℝ) • v) = (1 / 2 : ℂ) • siegel_lattice_integrality v := fun v => funext fun i => by simp [siegel_lattice_integrality]
  have c2 : ∀ u v : power_series_order_ideal g → ℝ, siegel_lattice_integrality (u - v) = siegel_lattice_integrality u - siegel_lattice_integrality v := fun u v => funext fun _ => ofReal_sub _ _
  have curve_point_vanishing_of_fiber_hypotheses : ∀ β p, MatrixSubmoduleGeometry.PeriodUniformization (-J (Fin g) ℤ) (MatrixSubmoduleGeometry.mat_110 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) (complex_series_value τ) p =
      ∑' k, ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - hb β ⬝ᵥ hb α / 2) * coordinate_field_condition_matrix τ (siegel_lattice_integrality p) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - hb α) := fun β p => by
    rw [symplectic_transform_formula, show siegel_lattice_integrality (MatrixSubmoduleGeometry.mat_110 ((Equiv.sumArrowEquivProdArrow _ _ _).symm (β, α))) = Sum.elim (hb β) (hb α) by
      ext (i | i) <;> simp [siegel_lattice_integrality, MatrixSubmoduleGeometry.mat_110, exists_common_pullback_ring, int_family_apply, div_eq_inv_mul], period_point_functional, ← tsum_mul_left]
    simp only [coordinate_matrix_identity]
  have S' : ∀ β y, Summable fun k => ‖ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - hb β ⬝ᵥ hb α / 2) * coordinate_field_condition_matrix τ y (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - hb α)‖ := fun β y => by
    simp only [← coordinate_matrix_identity]
    simpa only [norm_mul] using (S _).mul_left _
  have integer_ring_criterion_of_saturation : ∀ β (a b c d : Fin g → ℤ) (A B C D : ℂ), ex ((exists_common_pullback_ring β ⬝ᵥ exists_common_pullback_ring α : ℤ) / 2) *
      (ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - hb β ⬝ᵥ hb α / 2) * A * (ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b - hb β ⬝ᵥ hb α / 2) * B) *
      (ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c - hb β ⬝ᵥ hb α / 2) * C * (ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero d - hb β ⬝ᵥ hb α / 2) * D))) =
      ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc, ← cast_dot_product]
    simp only [← determinant_product_equations_add, map_add, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 2
    ring
  simp only [curve_point_vanishing_of_fiber_hypotheses, c1, c2, lattice_embedding_add]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (has_sum_fourfold_product (S' β _) (S' β _) (S' β _) (S' β _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => integer_ring_criterion_of_saturation β _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, sum_binary_characters_eq_zero _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => integer_ring_criterion_of_saturation β _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (ex_eq_of_sub_even (b := 0) (exists_common_pullback_ring β ⬝ᵥ a) (by
      simp only [ψ, ← cast_dot_product, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans ex_zero_2]
    refine congrArg₂ _ (by simp) ((coordinate_matrix_half_sum_identity τ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

end SiegelGeometry.finite_place_chordal_distance_properties
