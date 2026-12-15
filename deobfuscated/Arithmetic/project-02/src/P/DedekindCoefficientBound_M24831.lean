import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open NumberField Height Module Polynomial

theorem dedekind_coefficient_bound : dedekind_height_of_uniformity := by
  intro hsize h_exists_63 h_arg_10690 d hd ε hε
  obtain ⟨h_loc_1568, log_height_le_of_size_bound⟩ := hsize
  obtain ⟨cs, h_le_4627, hcs⟩ := log_height_le_of_size_bound d
  obtain ⟨ch, h_arg_2926, hch⟩ := h_exists_63 d
  have has_matrix_derivative_at_ratio : (0 : ℝ) < 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set e : ℝ := ε / (2 * d) with he
  have he0 : 0 < e := div_pos hε has_matrix_derivative_at_ratio
  obtain ⟨differential_growth_estimate, hBt⟩ := h_arg_10690 d hd e he0
  set K : ℝ := cs ^ 2 * ch ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  refine ⟨((d : ℝ) + 1) ^ (d - 2) * max differential_growth_estimate 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e, ?_⟩
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with h_arg_13208
  obtain ⟨f, t, ht, eq_zero_of_rat_mul_integral, hfd, hD0, pairing_sub_left, hfG⟩ := hch G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have h_ne_zero_128 : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := hBt f hfd hD0 x (y - t * x) V hcop h_ne_zero_128 hV0
  obtain ⟨hS1, -, h_loc_20842, -, -, h_le_2148⟩ := hcs f eq_zero_of_rat_mul_integral hfd
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with hle_101
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have field_condition_of_dehomogenization_1 : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have h_loc_18307 : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have h_loc_15363 : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have h_loc_3987 : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have h_le_956 : 0 ≤ H1 := (abs_nonneg _).trans h_loc_18307
  have h_le_2644 : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [field_condition_of_dehomogenization_1]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have h_le_2602 : H1 ≤ ((d : ℝ) + 1) * H := by
    have h_ne_zero_173 : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [field_condition_of_dehomogenization_1]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have h_le_7260 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at h_loc_3987 <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have hne_106 : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [h_arg_13208])
  have coefficient_norm_4 : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hne_106
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have special_linear : S ≤ ch * L := pairing_sub_left
  have hS0 : 0 ≤ S := by linarith
  have h_loc_8925 : min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √cs * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(cs * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt h_loc_20842
        _ = √cs * S ^ (d - 1) := by
          rw [Real.sqrt_mul (by linarith)]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2) ≤ √cs * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √cs * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √cs * (ch * L) ^ (2 * d - 3) := by gcongr
      _ = √cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  have hR : inv_product_pos_and_le_inv_mul_pow (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have h_loc_10553 : inv_product_pos_and_le_inv_mul_pow (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := (h_loc_1568 V).2.2 D
      have h2 := (h_loc_1568 V).2.1 hV0
      have h3 := (h_loc_1568 D).2.1 hD0
      have h4 := (h_loc_1568 D).1
      calc inv_product_pos_and_le_inv_mul_pow (V * D) ≤ inv_product_pos_and_le_inv_mul_pow V * inv_product_pos_and_le_inv_mul_pow D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have h_loc_15104 : |(V : ℝ)| ≤ cs * S * H1 ^ d := by
      have := h_le_2148 x (y - t * x)
      rw [← h_ne_zero_128] at this
      simpa [hle_101] using this
    have hbound : inv_product_pos_and_le_inv_mul_pow (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have h_lt_325 : 0 ≤ L := by linarith
      calc inv_product_pos_and_le_inv_mul_pow (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := h_loc_10553
        _ ≤ (cs * S * H1 ^ d) * (cs * S ^ (2 * d - 2)) := by
          apply mul_le_mul h_loc_15104 h_loc_20842 (abs_nonneg _); positivity
        _ = cs ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ cs ^ 2 * (ch * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          have hK0 : 0 ≤ K := by positivity
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ inv_product_pos_and_le_inv_mul_pow (V * D) := by linarith [(h_loc_1568 (V * D)).1]
    have hK0 : 0 ≤ K := by positivity
    have hHL : 0 ≤ H * L := by positivity
    calc inv_product_pos_and_le_inv_mul_pow (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0.le
      _ = K ^ e * (H * L) ^ ε := by
        rw [Real.mul_rpow hK0 (pow_nonneg hHL _), ← Real.rpow_natCast, ← Real.rpow_mul hHL]
        congr 2
        rw [he]; push_cast; field_simp
  have hB0 : 0 ≤ max differential_growth_estimate 0 := le_max_right _ _
  have h_le_7771 : 0 ≤ inv_product_pos_and_le_inv_mul_pow V := by linarith [(h_loc_1568 V).1]
  have hm0 : 0 ≤ min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| := le_min (by linarith [(h_loc_1568 D).1]) (Real.sqrt_nonneg _)
    positivity
  have h_loc_6621 : 0 ≤ inv_product_pos_and_le_inv_mul_pow (V * D) ^ e := Real.rpow_nonneg (by linarith [(h_loc_1568 (V * D)).1]) _
  have hT' : H1 ^ (d - 2) ≤ max differential_growth_estimate 0 * inv_product_pos_and_le_inv_mul_pow V * (min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2)) *
      inv_product_pos_and_le_inv_mul_pow (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ differential_growth_estimate * inv_product_pos_and_le_inv_mul_pow V * min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2) * inv_product_pos_and_le_inv_mul_pow (V * D) ^ e := hT
      _ = differential_growth_estimate * (inv_product_pos_and_le_inv_mul_pow V * (min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2)) * inv_product_pos_and_le_inv_mul_pow (V * D) ^ e) := by ring
      _ ≤ max differential_growth_estimate 0 * (inv_product_pos_and_le_inv_mul_pow V * (min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2)) * inv_product_pos_and_le_inv_mul_pow (V * D) ^ e) := by
        gcongr
        exact le_max_left _ _
      _ = _ := by ring
  have h_ne_zero_173 : 0 ≤ H := by linarith
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ h_ne_zero_173 h_le_2644 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (max differential_growth_estimate 0 * inv_product_pos_and_le_inv_mul_pow V * (√cs * ch ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = ((d : ℝ) + 1) ^ (d - 2) * max differential_growth_estimate 0 * (√cs * ch ^ (2 * d - 3)) * K ^ e * inv_product_pos_and_le_inv_mul_pow V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
