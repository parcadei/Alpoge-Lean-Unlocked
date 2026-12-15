import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace valued_subfield_hypothesis_holds

def automorphy_factor_pow_ne_zero_and_continuous {F : Type} [Field F] (δ DomainScaleBound : F → F) (g h : F) : F :=
  (δ g * DomainScaleBound h - δ h * DomainScaleBound g) / (g * h) / 2

def exists_valuation_comparison_family {F : Type} [Field F] (δ q DomainScaleBound : F → F) (g h : F) : F :=
  automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound g h ^ 2 + q g / g ^ 2 * (DomainScaleBound h / h) ^ 2 + q h / h ^ 2 * (DomainScaleBound g / g) ^ 2 +
    DomainScaleBound g / g * (DomainScaleBound h / h)

lemma sum_assignment_terms {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = exists_valuation_comparison_family δ q D g h := rfl

lemma automorphy_factor_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : sec_103 D δ g h = automorphy_factor_pow_ne_zero_and_continuous δ D g h := rfl

lemma rank_correction_bound {F : Type} [Field F] (δ q DomainScaleBound : F → F) (x0 x1 z : F) (h2 : (2 : F) ≠ 0)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (hz : z ≠ 0) (hs : x0 + x1 + z = 1)
    (hD : DomainScaleBound z = -(DomainScaleBound x0 + DomainScaleBound x1)) (h_loc_21879 : DomainScaleBound (-1) = 0) (hq : q (x0 + x1 + z + -1) = 0)
    (hδ : δ (x0 + x1 + z + -1) = 0) :
    x0 ^ 2 * exists_valuation_comparison_family δ q DomainScaleBound x0 z + x1 ^ 2 * exists_valuation_comparison_family δ q DomainScaleBound x1 z -
        x0 * x1 * (DomainScaleBound z / z) * ((DomainScaleBound x0 / x0 - DomainScaleBound x1 / x1) + DomainScaleBound z / z) =
      -((DomainScaleBound z / z) ^ 2 * (q (x0 + x1) - q x0 - q x1 - x0 * x1 -
          ((δ (x0 + x1) - δ x0 - δ x1) / 2) ^ 2))
      - (DomainScaleBound z / z) ^ 2 * (q (x0 + x1 + z) - q (x0 + x1) - q z - (x0 + x1) * z -
          ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2) ^ 2)
      - (DomainScaleBound z / z) ^ 2 * (q (x0 + x1 + z + -1) - q (x0 + x1 + z) - q (-1) -
          (x0 + x1 + z) * -1 - ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2) ^ 2)
      - (exists_valuation_comparison_family δ q DomainScaleBound (-1) z - (DomainScaleBound z / z) ^ 2)
      - 2 * (x0 * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound x0 z * (x1 * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound x1 z) + x0 * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound x0 z * (-1 * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound (-1) z)
          + x1 * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound x1 z * (-1 * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound (-1) z)
          - (DomainScaleBound z / z) ^ 2 * ((δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2)
            + (δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2)
            + (δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2))
          + q z / z ^ 2 * DomainScaleBound x0 * DomainScaleBound x1 + (DomainScaleBound z / z) ^ 2 * (x0 * x1 + z * (x0 + x1))
          + DomainScaleBound z / z * x1 * DomainScaleBound x0) := by
  rw [hq, hδ]
  simp only [exists_valuation_comparison_family, automorphy_factor_pow_ne_zero_and_continuous, hD, h_loc_21879]
  obtain rfl : x1 = 1 - x0 - z := by linear_combination hs
  field_simp
  ring

lemma automorphy_factor_linear_identity {F : Type} [Field F] (δ DomainScaleBound : F → F) (a b c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hD : DomainScaleBound c = -(DomainScaleBound a + DomainScaleBound b)) :
    b * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound b c + a * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound a c = DomainScaleBound c / c * ((δ a + δ b + δ c) / 2) := by
  simp only [automorphy_factor_pow_ne_zero_and_continuous]
  rw [hD]
  field_simp
  ring

lemma conv {F : Type} [Field F] (δ DomainScaleBound : F → F) (U a c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (h_loc_21159 : DomainScaleBound (-a) = -DomainScaleBound a) (h_loc_1476 : DomainScaleBound (-c) = -DomainScaleBound c) :
    U * (-a * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound (-a) (-c)) = -(U * a * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound a c
      - (δ (-a) + δ a) / 2 * (U * (DomainScaleBound c / c)) + (δ (-c) + δ c) / 2 / c * (U * a * (DomainScaleBound a / a))) := by
  simp only [automorphy_factor_pow_ne_zero_and_continuous, h_loc_21159, h_loc_1476]
  field_simp
  ring

lemma automorphy_factor_neg_identity {F : Type} [Field F] (δ DomainScaleBound : F → F) (U c : F) (h2 : (2 : F) ≠ 0)
    (hc : c ≠ 0) (h_loc_21879 : DomainScaleBound (-1) = 0) (h_loc_1476 : DomainScaleBound (-c) = -DomainScaleBound c) :
    U * (-1 * automorphy_factor_pow_ne_zero_and_continuous δ DomainScaleBound (-1) (-c)) = δ (-1) / 2 * (U * (DomainScaleBound c / c)) := by
  simp only [automorphy_factor_pow_ne_zero_and_continuous, h_loc_21879, h_loc_1476]
  field_simp
  ring


section
variable {F : Type} [Field F] (w : Valuation F Γ)

lemma valuation_div_le_of_le_mul {X Y : F} {r : Γ} (hY : Y ≠ 0) (h : w X ≤ w Y * r) : w (X / Y) ≤ r := by
  have hw : w Y ≠ 0 := (Valuation.ne_zero_iff w).mpr hY
  rw [map_div₀]
  calc w X / w Y = w X * (w Y)⁻¹ := div_eq_mul_inv _ _
    _ ≤ w Y * r * (w Y)⁻¹ := mul_le_mul_left h _
    _ = r := by rw [mul_comm (w Y) r, mul_assoc, mul_inv_cancel₀ hw, mul_one]

lemma valuation_mul_le_of_le_one_1 {A B : F} {R : Γ} (hA : w A ≤ 1) (hB : w B ≤ R) : w (A * B) ≤ R := by
  rw [map_mul]
  calc w A * w B ≤ 1 * R := mul_le_mul' hA hB
    _ = R := one_mul R

lemma transcendence_under_algebraic_extension {P Q C : F} {R : Γ} (hP : w P ≤ R) (hQ : w Q ≤ R) (hC : w C ≤ 1) :
    w (P * Q * C) ≤ R ^ 2 := by
  rw [map_mul, map_mul, sq]
  calc w P * w Q * w C ≤ R * R * 1 := mul_le_mul' (mul_le_mul' hP hQ) hC
    _ = R * R := mul_one _

lemma separability_of_monic_family (U ω A1 A2 root_pairing_trichotomy_2 E2 frame_residual mixed_anticommutator_eq_scaled_delta h_le_4472 e1 e2 spe_100 eq_zero_of_quadratic_nonpos d0 d1 x0 x1 z : F) (R : Γ)
    (hω : w (U * ω) ≤ R) (hy0 : w (U * frame_residual) ≤ R) (hy1 : w (U * mixed_anticommutator_eq_scaled_delta) ≤ R) (h_loc_18248 : w (U * h_le_4472) ≤ R)
    (has_matrix_derivative_at_ratio : w (U * d0) ≤ R) (exists_normalized_moment_derivative : w (U * d1) ≤ R) (he1 : w e1 ≤ 1) (intertwine_transformed_operator : w e2 ≤ 1)
    (h_loc_4200 : w spe_100 ≤ 1) (hQ : w eq_zero_of_quadratic_nonpos ≤ 1) (hx0 : w x0 ≤ 1) (hx1 : w x1 ≤ 1) (hz : w z ≤ 1)
    (hA1 : w A1 ≤ w 2) (hA2 : w A2 ≤ w 2) (complex_derivative_eq : w root_pairing_trichotomy_2 ≤ w 2) (hE : w E2 ≤ w 2 * w ω ^ 2) :
    w (U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * root_pairing_trichotomy_2 - E2 -
      2 * (frame_residual * mixed_anticommutator_eq_scaled_delta + frame_residual * h_le_4472 + mixed_anticommutator_eq_scaled_delta * h_le_4472 - ω ^ 2 * (e1 * e2 + e1 * spe_100 + e2 * spe_100) + eq_zero_of_quadratic_nonpos * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0))) ≤ w 2 * R ^ 2 := by
  have key : U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * root_pairing_trichotomy_2 - E2 -
      2 * (frame_residual * mixed_anticommutator_eq_scaled_delta + frame_residual * h_le_4472 + mixed_anticommutator_eq_scaled_delta * h_le_4472 - ω ^ 2 * (e1 * e2 + e1 * spe_100 + e2 * spe_100) + eq_zero_of_quadratic_nonpos * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0)) =
      -((U * ω) ^ 2 * A1) - (U * ω) ^ 2 * A2 - (U * ω) ^ 2 * root_pairing_trichotomy_2 - U ^ 2 * E2 -
      2 * ((U * frame_residual) * (U * mixed_anticommutator_eq_scaled_delta) * 1 + (U * frame_residual) * (U * h_le_4472) * 1 + (U * mixed_anticommutator_eq_scaled_delta) * (U * h_le_4472) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * spe_100 + e2 * spe_100) + (U * d0) * (U * d1) * eq_zero_of_quadratic_nonpos
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) := by ring
  rw [key]
  have hA : ∀ A : F, w A ≤ w 2 → w ((U * ω) ^ 2 * A) ≤ w 2 * R ^ 2 := fun A h => by
    rw [map_mul, map_pow]
    calc w (U * ω) ^ 2 * w A ≤ R ^ 2 * w 2 := mul_le_mul' (pow_le_pow_left' hω 2) h
      _ = w 2 * R ^ 2 := mul_comm _ _
  have hle_121 : w (U ^ 2 * E2) ≤ w 2 * R ^ 2 := by
    rw [map_mul, map_pow]
    calc w U ^ 2 * w E2 ≤ w U ^ 2 * (w 2 * w ω ^ 2) := mul_le_mul_right hE _
      _ = w 2 * w (U * ω) ^ 2 := by rw [map_mul, mul_pow]; ac_rfl
      _ ≤ w 2 * R ^ 2 := mul_le_mul_right (pow_le_pow_left' hω 2) _
  have h1 : w (1 : F) ≤ 1 := by rw [map_one]
  have hee : w (e1 * e2 + e1 * spe_100 + e2 * spe_100) ≤ 1 :=
    w.map_add_le (w.map_add_le (valuation_mul_le_of_le_one_1 w he1 intertwine_transformed_operator) (valuation_mul_le_of_le_one_1 w he1 h_loc_4200)) (valuation_mul_le_of_le_one_1 w intertwine_transformed_operator h_loc_4200)
  have hxx : w (x0 * x1 + z * (x0 + x1)) ≤ 1 :=
    w.map_add_le (valuation_mul_le_of_le_one_1 w hx0 hx1) (valuation_mul_le_of_le_one_1 w hz (w.map_add_le hx0 hx1))
  have hS : w ((U * frame_residual) * (U * mixed_anticommutator_eq_scaled_delta) * 1 + (U * frame_residual) * (U * h_le_4472) * 1 + (U * mixed_anticommutator_eq_scaled_delta) * (U * h_le_4472) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * spe_100 + e2 * spe_100) + (U * d0) * (U * d1) * eq_zero_of_quadratic_nonpos
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) ≤ R ^ 2 :=
    w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le
      (transcendence_under_algebraic_extension w hy0 hy1 h1) (transcendence_under_algebraic_extension w hy0 h_loc_18248 h1)) (transcendence_under_algebraic_extension w hy1 h_loc_18248 h1)) (transcendence_under_algebraic_extension w hω hω hee))
      (transcendence_under_algebraic_extension w has_matrix_derivative_at_ratio exists_normalized_moment_derivative hQ)) (transcendence_under_algebraic_extension w hω hω hxx)) (transcendence_under_algebraic_extension w hω has_matrix_derivative_at_ratio hx1)
  have h_le_950 : w (2 * ((U * frame_residual) * (U * mixed_anticommutator_eq_scaled_delta) * 1 + (U * frame_residual) * (U * h_le_4472) * 1 + (U * mixed_anticommutator_eq_scaled_delta) * (U * h_le_4472) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * spe_100 + e2 * spe_100) + (U * d0) * (U * d1) * eq_zero_of_quadratic_nonpos
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1)) ≤
      w 2 * R ^ 2 := by
    rw [map_mul]; exact mul_le_mul_right hS _
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le
    (by rw [Valuation.map_neg]; exact hA A1 hA1) (hA A2 hA2)) (hA root_pairing_trichotomy_2 complex_derivative_eq)) hle_121) h_le_950

end

end valued_subfield_hypothesis_holds

theorem valued_subfield_hypothesis_holds : valued_subfield_hypothesis_1 := by
  intro hL K F _ _ _ _ _ D u hs w δ q exists_norm_reduction hA hF hmax
  have hL2 : ∀ h : F, h ≠ 0 → w (gram_form_eq_quadratic_of_sum D δ q (-1) h - exists_integral_adjoint_separator D h ^ 2) ≤ w 2 * w (exists_integral_adjoint_separator D h) ^ 2 :=
    fun h hh => (hL K F D u hs w δ q exists_norm_reduction hA hF 1 h 1 one_ne_zero hh one_ne_zero).2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hU : u 3 ≠ 0 := hs.ne 3
  have hle : ∀ i, w (u i) ≤ w (u 3) := fun i => by
    rw [hmax]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hs.eq
  have h_loc_9890 : ∀ g h : F, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hA.add g h; rwa [Nat.cast_ofNat] at this
  have h_loc_10046 : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hA.mul g h; rwa [Nat.cast_ofNat] at this
  have prime_bound_le : δ 0 = 0 := by
    have h := h_loc_10046 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h := h_loc_10046 1 1
    simp only [map_one, mul_one, one_mul] at h
    have h' : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [h', Valuation.map_neg] at h
  have h_loc_18390 : w (δ (-1)) ≤ w 2 := by
    have h := h_loc_9890 1 (-1)
    rw [add_neg_cancel, prime_bound_le, Valuation.map_neg, map_one, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]; exact w.map_sub_le (by rw [Valuation.map_neg]; exact h) hδ1
  have tan_101 : q 0 = 0 := by
    have h := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hμ : ∀ g, w (δ (-g) + δ g) ≤ w 2 * w g := fun g => by
    have h := h_loc_10046 (-1) g
    rw [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]; refine w.map_add_le h ?_
    rw [map_mul]
    calc w g * w (δ (-1)) ≤ w g * w 2 := mul_le_mul_right h_loc_18390 _
      _ = w 2 * w g := mul_comm _ _
  have h_loc_17817 : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w (δ (g + h) - δ g - δ h) ≤ w 2 := fun g h hg hh =>
    calc _ ≤ w 2 * max (w g) (w h) := h_loc_9890 g h
      _ ≤ w 2 * 1 := mul_le_mul_right (max_le hg hh) _
      _ = w 2 := mul_one _
  have he : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w ((δ (g + h) - δ g - δ h) / 2) ≤ 1 :=
    fun g h hg hh => valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w h2 (by rw [mul_one]; exact h_loc_17817 g h hg hh)
  have hFa : ∀ g h : F, w g ≤ 1 → w h ≤ 1 →
      w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w 2 :=
    fun g h hg hh => calc _ ≤ w 2 * max (w g) (w h) ^ 2 := hF.add g h
      _ ≤ w 2 * 1 := mul_le_mul_right (pow_le_one' (max_le hg hh) 2) _
      _ = w 2 := mul_one _
  have h_loc_21879 : D (-1 : F) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have h_exists_127 : ∀ g : F, D (-g) = -D g := fun g => map_neg D g
  have h_le_3400 : transfer_derivation_bounds D δ q u = gram_form_eq_quadratic_of_sum D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by simp only [transfer_derivation_bounds, neg_div]
  have s2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have mul_vec_eq_zero_of_det_ne_zero : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have h_loc_3445 : transfer_derivation_bounds D δ q (u ∘ swap 0 1) = gram_form_eq_quadratic_of_sum D δ q (-(u 0 / u 3)) (-(u 2 / u 3)) := by
    simp only [transfer_derivation_bounds, Function.comp_apply, swap_apply_right, s2, mul_vec_eq_zero_of_det_ne_zero, neg_div]
  have h_loc_14010 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
  rw [h_le_3400, h_loc_3445, show recursive_weight_bound D u = exists_integral_adjoint_separator D (u 0 / u 1) + exists_integral_adjoint_separator D (u 2 / u 3) from rfl, h_loc_14010]
  have hu0 : u 0 = u 3 * (u 0 / u 3) := by field_simp
  have hu1 : u 1 = u 3 * (u 1 / u 3) := by field_simp
  have hu2 : u 2 = u 3 * (u 2 / u 3) := by field_simp
  have hwa : w (u 0 / u 3) ≤ 1 := valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w hU (by rw [mul_one]; exact hle 0)
  have hwb : w (u 1 / u 3) ≤ 1 := valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w hU (by rw [mul_one]; exact hle 1)
  have hwc : w (u 2 / u 3) ≤ 1 := valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w hU (by rw [mul_one]; exact hle 2)
  have ha : u 0 / u 3 ≠ 0 := div_ne_zero (hs.ne 0) hU
  have hb : u 1 / u 3 ≠ 0 := div_ne_zero (hs.ne 1) hU
  have hc : u 2 / u 3 ≠ 0 := div_ne_zero (hs.ne 2) hU
  generalize u 0 / u 3 = a at hu0 hwa ha ⊢
  generalize u 1 / u 3 = b at hu1 hwb hb ⊢
  generalize u 2 / u 3 = c at hu2 hwc hc ⊢
  have habc : a + b + c = -1 := by
    rw [hu0, hu1, hu2] at hsum
    have h' : u 3 * (a + b + c + 1) = 0 := by linear_combination hsum
    have := (mul_eq_zero.mp h').resolve_left hU
    linear_combination this
  rw [hu0, hu1]
  have h_loc_2216 : D c = -(D a + D b) := by
    have h := congrArg D habc
    rw [map_add, map_add, h_loc_21879] at h
    linear_combination h
  have hwn : ∀ g : F, w g ≤ 1 → w (-g) ≤ 1 := fun g hg => by rwa [Valuation.map_neg]
  have hw1 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  have h_loc_13567 : w (u 3 * a * valued_subfield_hypothesis_holds.automorphy_factor_pow_ne_zero_and_continuous δ D a c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * exists_integral_adjoint_separator D c)) := by
    calc w (u 3 * a * valued_subfield_hypothesis_holds.automorphy_factor_pow_ne_zero_and_continuous δ D a c) = w (u 3 * a) * w (sec_103 D δ a c) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hRb : w (u 3 * b * valued_subfield_hypothesis_holds.automorphy_factor_pow_ne_zero_and_continuous δ D b c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * exists_integral_adjoint_separator D c)) := by
    calc w (u 3 * b * valued_subfield_hypothesis_holds.automorphy_factor_pow_ne_zero_and_continuous δ D b c) = w (u 3 * b) * w (sec_103 D δ b c) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have h_le_244 : w (u 3 * a * (D a / a)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * exists_integral_adjoint_separator D c)) := by
    calc w (u 3 * a * (D a / a)) = w (u 3 * a) * w (exists_integral_adjoint_separator D a) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have h_le_8211 : w (u 3 * b * (D b / b)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * exists_integral_adjoint_separator D c)) := by
    calc w (u 3 * b * (D b / b)) = w (u 3 * b) * w (exists_integral_adjoint_separator D b) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have h_mem_2484 : w (u 3 * (D c / c)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * exists_integral_adjoint_separator D c)) := le_max_right _ _
  have h_le_8774 : ∀ g, w g ≤ 1 → w ((δ (-g) + δ g) / 2) ≤ 1 := fun g hg =>
    valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w h2 (le_trans (hμ g)
      (by rw [mul_one]; exact mul_le_mul_right hg _ |>.trans (le_of_eq (mul_one _))))
  have h_loc_15469 : ∀ g, g ≠ 0 → w ((δ (-g) + δ g) / 2 / g) ≤ 1 := fun g hg =>
    valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w hg (by rw [mul_one]; exact valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w h2 (hμ g))
  refine ⟨?_, ?_⟩
  ·
    have shifted_commutator_sandwich_eq_zero : u 3 * b * sec_103 D δ b c + u 3 * a * sec_103 D δ a c =
        u 3 * exists_integral_adjoint_separator D c * ((δ a + δ b + δ c) / 2) := by
      rw [valued_subfield_hypothesis_holds.automorphy_factor_eq, valued_subfield_hypothesis_holds.automorphy_factor_eq, mul_assoc, mul_assoc, ← mul_add,
        valued_subfield_hypothesis_holds.automorphy_factor_linear_identity δ D a b c h2 ha hb hc h_loc_2216]
      simp only [exists_integral_adjoint_separator]; ring
    have e : δ a + δ b + δ c = -(δ (a + b) - δ a - δ b) - (δ (a + b + c) - δ (a + b) - δ c) +
        δ (-1) := by rw [← habc]; ring
    have hS : w ((δ a + δ b + δ c) / 2) ≤ 1 := by
      refine valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w h2 ?_
      rw [mul_one, e]
      refine w.map_add_le (w.map_sub_le ?_ (h_loc_17817 _ _ (w.map_add_le hwa hwb) hwc)) h_loc_18390
      rw [Valuation.map_neg]; exact h_loc_17817 _ _ hwa hwb
    rw [shifted_commutator_sandwich_eq_zero, map_mul]
    calc w (u 3 * exists_integral_adjoint_separator D c) * w ((δ a + δ b + δ c) / 2) ≤ w (u 3 * exists_integral_adjoint_separator D c) * 1 :=
        mul_le_mul_right hS _
      _ = w (u 3 * exists_integral_adjoint_separator D c) := mul_one _
  ·
    have h_loc_9907 : exists_integral_adjoint_separator D (a / b) = D a / a - D b / b := by
      simp only [exists_integral_adjoint_separator]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    have valuation_aeval_eq_one_map : (u 3 * b) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-b) (-c) + (u 3 * a) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-a) (-c) -
        u 3 * a * (u 3 * b) * exists_integral_adjoint_separator D c * (exists_integral_adjoint_separator D (a / b) + exists_integral_adjoint_separator D c) =
        u 3 ^ 2 * ((-a) ^ 2 * valued_subfield_hypothesis_holds.exists_valuation_comparison_family δ q D (-a) (-c) +
          (-b) ^ 2 * valued_subfield_hypothesis_holds.exists_valuation_comparison_family δ q D (-b) (-c) -
          -a * -b * (D (-c) / -c) * ((D (-a) / -a - D (-b) / -b) + D (-c) / -c)) := by
      rw [valued_subfield_hypothesis_holds.sum_assignment_terms, valued_subfield_hypothesis_holds.sum_assignment_terms, h_loc_9907]; simp only [exists_integral_adjoint_separator, h_exists_127, neg_div_neg_eq]; ring
    have hs' : -a + -b + -c = 1 := by linear_combination -habc
    have h_loc_8439 : -a + -b + -c + -1 = 0 := by linear_combination -habc
    rw [valuation_aeval_eq_one_map, valued_subfield_hypothesis_holds.rank_correction_bound δ q D (-a) (-b) (-c) h2 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (neg_ne_zero.mpr hc) hs' (by rw [h_exists_127, h_exists_127, h_exists_127, h_loc_2216]; ring) h_loc_21879 (by rw [h_loc_8439, tan_101])
      (by rw [h_loc_8439, prime_bound_le])]
    have hωc : D (-c) / -c = D c / c := by rw [h_exists_127, neg_div_neg_eq]
    refine valued_subfield_hypothesis_holds.separability_of_monic_family w (u 3) (D (-c) / -c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [hωc]; exact h_mem_2484) ?_ ?_ ?_ ?_ ?_ (he _ _ (hwn a hwa) (hwn b hwb))
      (he _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (he _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1) ?_
      (hwn a hwa) (hwn b hwb) (hwn c hwc) (hFa _ _ (hwn a hwa) (hwn b hwb))
      (hFa _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (hFa _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1)
      (hL2 (-c) (neg_ne_zero.mpr hc))
    · rw [valued_subfield_hypothesis_holds.conv δ D (u 3) a c h2 ha hc (h_exists_127 a) (h_exists_127 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le h_loc_13567 (valued_subfield_hypothesis_holds.valuation_mul_le_of_le_one_1 w (h_le_8774 a hwa) h_mem_2484))
        (valued_subfield_hypothesis_holds.valuation_mul_le_of_le_one_1 w (h_loc_15469 c hc) h_le_244)
    · rw [valued_subfield_hypothesis_holds.conv δ D (u 3) b c h2 hb hc (h_exists_127 b) (h_exists_127 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hRb (valued_subfield_hypothesis_holds.valuation_mul_le_of_le_one_1 w (h_le_8774 b hwb) h_mem_2484))
        (valued_subfield_hypothesis_holds.valuation_mul_le_of_le_one_1 w (h_loc_15469 c hc) h_le_8211)
    · rw [valued_subfield_hypothesis_holds.automorphy_factor_neg_identity δ D (u 3) c h2 hc h_loc_21879 (h_exists_127 c)]
      exact valued_subfield_hypothesis_holds.valuation_mul_le_of_le_one_1 w (valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w h2 (by rw [mul_one]; exact h_loc_18390)) h_mem_2484
    · have e : u 3 * D (-a) = -(u 3 * a * (D a / a)) := by rw [h_exists_127]; field_simp
      rw [e, Valuation.map_neg]; exact h_le_244
    · have e : u 3 * D (-b) = -(u 3 * b * (D b / b)) := by rw [h_exists_127]; field_simp
      rw [e, Valuation.map_neg]; exact h_le_8211
    · exact valued_subfield_hypothesis_holds.valuation_div_le_of_le_mul w (pow_ne_zero 2 (neg_ne_zero.mpr hc))
        (by rw [mul_one, map_pow]; exact hF.bound (-c))

end w_arith.LevelSeven_1
