module

public import P.CeilingBoundOfFiniteIndex_M13287

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.subspace_bound_condition
open w_arith.PolynomialMeasure_10.Pair

private theorem common_factor_dvd_coordinates (x : Fin 3 → ℤ) (i : Fin 3) : integer_vector_weight_1 x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

private theorem integer_vector_weight_pos {x : Fin 3 → ℤ} (hx : x ≠ 0) : 0 < integer_vector_weight_1 x := by
  have h0 : 0 ≤ integer_vector_weight_1 x := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  refine lt_of_le_of_ne h0 (Ne.symm fun h => hx ?_)
  unfold integer_vector_weight_1 at h
  funext i
  simpa using Finset.gcd_eq_zero_iff.1 h i (Finset.mem_univ i)

private theorem weight_mul_primitive_entry (x : Fin 3 → ℤ) (i : Fin 3) :
    integer_vector_weight_1 x * integer_vector_transform x i = x i :=
  Int.mul_ediv_cancel' (common_factor_dvd_coordinates x i)

private theorem weight_transform_eq_one {x : Fin 3 → ℤ} (hx : x ≠ 0) : integer_vector_weight_1 (integer_vector_transform x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

private theorem size_eq_weight_sq_mul_normalized_size (x : Fin 3 → ℤ) :
    complex_family_size x = integer_vector_weight_1 x ^ 2 * complex_family_size (integer_vector_transform x) := by
  have h : x = integer_vector_weight_1 x • integer_vector_transform x := funext fun i => (weight_mul_primitive_entry x i).symm
  unfold complex_family_size
  conv_lhs => rw [h]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

private theorem abs_coord_le_family_size (x : Fin 3 → ℤ) (i : Fin 3) : |x i| ≤ complex_family_size x := by
  have h1 : x i * x i ≤ complex_family_size x := by
    unfold complex_family_size dotProduct
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  calc |x i| ≤ |x i| ^ 2 := Int.le_self_sq _
    _ = x i * x i := by rw [sq, abs_mul_abs_self]
    _ ≤ complex_family_size x := h1

private theorem card_sheared_box_le {m : ℕ} (T : Finset (Fin 3 → ℤ)) (hT : ∀ x ∈ T, complex_family_size x = m) :
    (T.card : ℝ) ≤ (2 * m + 1) ^ 3 := by
  have hsub : T ⊆ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(m : ℤ)) m := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have h := abs_coord_le_family_size x i
    rw [hT x hx] at h
    exact Finset.mem_Icc.2 (abs_le.1 h)
  have hc := Finset.card_le_card hsub
  rw [Fintype.card_piFinset, Int.card_Icc] at hc
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  have h2 : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [h2] at hc
  exact_mod_cast hc

private theorem card_fixed_size_vectors_le (compact_product_measure_estimate : finite_index_set_condition_1) {m₀ : ℝ → ℕ} (small : finite_family_threshold m₀) {δ : ℝ}
    (hδ : 0 < δ) {n m : ℕ} {g r : ℝ} (hg : 1 ≤ g) (hn : (n : ℝ) = g ^ 2 * m) (hm : 0 < m) (hr : 0 ≤ r)
    (T : Finset (Fin 3 → ℤ)) (hT : ∀ x ∈ T, complex_family_size x = m ∧ integer_vector_weight_1 x = 1)
    (hd : ∀ x ∈ T, ∀ y ∈ T, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r / g) :
    (T.card : ℝ) ≤ 204 * (2 * m₀ δ + 1) ^ 3 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hg2 : 1 ≤ g ^ 2 := one_le_pow₀ hg
  have hmn : (m : ℝ) ≤ n := by rw [hn]; nlinarith
  have form_nonneg_of_mem : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have h : 0 < n := by exact_mod_cast form_nonneg_of_mem
    exact_mod_cast h
  have hX : 1 ≤ 1 + r ^ 2 / √(n : ℝ) := le_add_of_nonneg_right (by positivity)
  have hB : (1 : ℝ) ≤ (2 * m₀ δ + 1) ^ 3 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (m₀ δ) : (0 : ℝ) ≤ m₀ δ)])
  have size_le_theta_pow : 1 ≤ (n : ℝ) ^ (3 * δ) := Real.one_le_rpow hn1 (by positivity)
  rcases lt_or_ge m (m₀ δ) with hlt | has_independent_restrictions
  · have hmM : (m : ℝ) ≤ m₀ δ := by exact_mod_cast hlt.le
    calc (T.card : ℝ) ≤ (2 * m + 1) ^ 3 := card_sheared_box_le T fun x hx => (hT x hx).1
      _ ≤ (2 * m₀ δ + 1) ^ 3 := by gcongr
      _ = 1 * (2 * m₀ δ + 1) ^ 3 * 1 * 1 := by ring
      _ ≤ 204 * (2 * m₀ δ + 1) ^ 3 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by gcongr; norm_num
  · set t : ℝ := (m : ℝ) ^ (1 / 4 - δ) with h_arg_6956
    have ht : 0 < t := Real.rpow_pos_of_pos hm' _
    have analytic_estimate_of_local_bounds : t ^ 4 * (m : ℝ) ^ (4 * δ) = m := by
      rw [h_arg_6956, ← Real.rpow_natCast, ← Real.rpow_mul hm'.le, ← Real.rpow_add hm',
        show (1 / 4 - δ) * ((4 : ℕ) : ℝ) + 4 * δ = 1 by push_cast; ring, Real.rpow_one]
    have height_pair_one : t ^ 2 * (m : ℝ) ^ (2 * δ) = √(m : ℝ) := by
      rw [h_arg_6956, ← Real.rpow_natCast, ← Real.rpow_mul hm'.le, ← Real.rpow_add hm', Real.sqrt_eq_rpow]
      congr 1
      push_cast
      ring
    obtain ⟨local_sq_error_cutoff_estimate, h_loc_18716, h_loc_18314⟩ := compact_product_measure_estimate m (t / 4) (by positivity)
    have hlo_133 : ∀ p ∈ T.image local_sq_error_cutoff_estimate, (({x ∈ T | local_sq_error_cutoff_estimate x = p}).card : ℝ) ≤ (n : ℝ) ^ δ := by
      intro p _
      have hcap := small δ hδ m has_independent_restrictions {x ∈ T | local_sq_error_cutoff_estimate x = p} (fun x hx => hT x (Finset.mem_filter.1 hx).1) (by
        intro x hx y hy i
        obtain ⟨h_loc_6446, hxp⟩ := Finset.mem_filter.1 hx
        obtain ⟨hyT, hyp⟩ := Finset.mem_filter.1 hy
        have h4 : |((x i - y i : ℤ) : ℝ)| ≤ t := by
          have h := h_loc_18716 x y (hT x h_loc_6446).1 (hT y hyT).1 (hxp.trans hyp.symm) i
          linarith
        calc ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ)
            = |((x i - y i : ℤ) : ℝ)| ^ 4 * (m : ℝ) ^ (4 * δ) := by rw [Even.pow_abs ⟨2, rfl⟩]
          _ ≤ t ^ 4 * (m : ℝ) ^ (4 * δ) := by gcongr
          _ = m := analytic_estimate_of_local_bounds)
      calc _ ≤ (m : ℝ) ^ δ := hcap
        _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow hm'.le hmn hδ.le
    have hsum : (T.card : ℝ) ≤ ((T.image local_sq_error_cutoff_estimate).card : ℝ) * (n : ℝ) ^ δ := by
      rw [Finset.card_eq_sum_card_image local_sq_error_cutoff_estimate T, Nat.cast_sum]
      calc ∑ p ∈ T.image local_sq_error_cutoff_estimate, (({x ∈ T | local_sq_error_cutoff_estimate x = p}).card : ℝ) ≤ ∑ p ∈ T.image local_sq_error_cutoff_estimate, (n : ℝ) ^ δ :=
            Finset.sum_le_sum hlo_133
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hg0 : 0 < g := by linarith
    have hpc := h_loc_18314 (r / g) T (div_nonneg hr hg0.le) (fun x hx => (hT x hx).1) hd
    set a : ℝ := r / g / (t / 4) with h_arg_1638
    have h_loc_3947 : a * (g * t) = 4 * r := by
      rw [h_arg_1638]
      field_simp
    have h_loc_24654 : √(n : ℝ) = g * √(m : ℝ) := by
      rw [hn, Real.sqrt_mul (by positivity), Real.sqrt_sq hg0.le]
    have hlo_102 : a ^ 2 * √(n : ℝ) ≤ 16 * r ^ 2 * (n : ℝ) ^ (2 * δ) := by
      have h_le_7304 : (m : ℝ) ^ (2 * δ) ≤ (n : ℝ) ^ (2 * δ) := Real.rpow_le_rpow hm'.le hmn (by positivity)
      have h1 : √(n : ℝ) ≤ g ^ 2 * t ^ 2 * (n : ℝ) ^ (2 * δ) := by
        calc √(n : ℝ) = g * (t ^ 2 * (m : ℝ) ^ (2 * δ)) := by rw [h_loc_24654, height_pair_one]
          _ ≤ g ^ 2 * (t ^ 2 * (m : ℝ) ^ (2 * δ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ ≤ g ^ 2 * (t ^ 2 * (n : ℝ) ^ (2 * δ)) := by gcongr
          _ = _ := by ring
      calc a ^ 2 * √(n : ℝ) ≤ a ^ 2 * (g ^ 2 * t ^ 2 * (n : ℝ) ^ (2 * δ)) := by gcongr
        _ = (a * (g * t)) ^ 2 * (n : ℝ) ^ (2 * δ) := by ring
        _ = 16 * r ^ 2 * (n : ℝ) ^ (2 * δ) := by rw [h_loc_3947]; ring
    have h_le_4414 : 0 < √(n : ℝ) := Real.sqrt_pos.2 form_nonneg_of_mem
    have hN2 : 1 ≤ (n : ℝ) ^ (2 * δ) := Real.one_le_rpow hn1 (by positivity)
    have polynomial_differentiation : a ^ 2 ≤ 16 * (n : ℝ) ^ (2 * δ) * (r ^ 2 / √(n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ h_le_4414]
      linarith
    have hq : 0 ≤ r ^ 2 / √(n : ℝ) := by positivity
    have h_loc_6553 : ((T.image local_sq_error_cutoff_estimate).card : ℝ) ≤ 192 * (n : ℝ) ^ (2 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by
      calc ((T.image local_sq_error_cutoff_estimate).card : ℝ) ≤ 6 * (a + 2) ^ 2 := hpc
        _ ≤ 12 * a ^ 2 + 48 := by nlinarith [sq_nonneg (a - 2)]
        _ ≤ 192 * (n : ℝ) ^ (2 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by nlinarith
    have h_loc_3836 : (192 : ℝ) ≤ 204 * (2 * m₀ δ + 1) ^ 3 := by linarith
    calc (T.card : ℝ) ≤ ((T.image local_sq_error_cutoff_estimate).card : ℝ) * (n : ℝ) ^ δ := hsum
      _ ≤ 192 * (n : ℝ) ^ (2 * δ) * (1 + r ^ 2 / √(n : ℝ)) * (n : ℝ) ^ δ := by gcongr
      _ = 192 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by
        rw [show 3 * δ = 2 * δ + δ by ring, Real.rpow_add form_nonneg_of_mem]
        ring
      _ ≤ 204 * (2 * m₀ δ + 1) ^ 3 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by gcongr

theorem finite_set_coordinate_bound_1 : finite_index_hypothesis_1 := by
  intro divisors compact_product_measure_estimate m₀ small ε hε n hn r hr S hS hd
  have hδ : 0 < ε / 8 := by positivity
  have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h0
    have h : (n : ℤ) = 0 := by rw [← hS x hx, h0]; simp [complex_family_size]
    omega
  have hper : ∀ g ∈ S.image integer_vector_weight_1, (({x ∈ S | integer_vector_weight_1 x = g}).card : ℝ) ≤
      204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ)) := by
    intro g hg
    obtain ⟨x₀, hx₀, h_arg_14183⟩ := Finset.mem_image.1 hg
    have h_lt_593 : 0 < g := h_arg_14183 ▸ integer_vector_weight_pos (hx0 x₀ hx₀)
    have hnorm : ∀ x ∈ S, integer_vector_weight_1 x = g → (n : ℤ) = g ^ 2 * complex_family_size (integer_vector_transform x) := fun x hx hxg => by
      rw [← hS x hx, size_eq_weight_sq_mul_normalized_size x, hxg]
    have hs0 : 0 ≤ complex_family_size (integer_vector_transform x₀) := by
      unfold complex_family_size dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    set m : ℕ := (complex_family_size (integer_vector_transform x₀)).toNat
    have h_le_8158 : (m : ℤ) = complex_family_size (integer_vector_transform x₀) := Int.toNat_of_nonneg hs0
    have hnm : (n : ℤ) = g ^ 2 * m := by rw [h_le_8158]; exact hnorm x₀ hx₀ h_arg_14183
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hnm
        simp at hnm
        omega
      · exact h
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 h_lt_593.ne'
    have hsq : ∀ x ∈ S, integer_vector_weight_1 x = g → complex_family_size (integer_vector_transform x) = m := fun x hx hxg =>
      mul_left_cancel₀ hg2 ((hnorm x hx hxg).symm.trans hnm)
    have hinj : Set.InjOn integer_vector_transform
        (({x ∈ S | integer_vector_weight_1 x = g} : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) := by
      intro x hx y hy hxy
      obtain ⟨-, hxg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨-, hyg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      funext i
      calc x i = integer_vector_weight_1 x * integer_vector_transform x i := (weight_mul_primitive_entry x i).symm
        _ = integer_vector_weight_1 y * integer_vector_transform y i := by rw [hxg, hyg, hxy]
        _ = y i := weight_mul_primitive_entry y i
    rw [← Finset.card_image_of_injOn hinj]
    have h_loc_23712 : (0 : ℝ) < g := by exact_mod_cast h_lt_593
    refine card_fixed_size_vectors_le compact_product_measure_estimate small hδ (g := (g : ℝ)) (by exact_mod_cast h_lt_593) ?_ hm hr _ ?_ ?_
    · have h := congrArg (Int.cast : ℤ → ℝ) hnm
      push_cast at h
      exact h
    · intro x' hx'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨hxS, hxg⟩ := Finset.mem_filter.1 hx
      exact ⟨hsq x hxS hxg, weight_transform_eq_one (hx0 x hxS)⟩
    · intro x' hx' y' hy' i
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      obtain ⟨hxS, hxg⟩ := Finset.mem_filter.1 hx
      obtain ⟨hyS, hyg⟩ := Finset.mem_filter.1 hy
      have he : ((x i - y i : ℤ) : ℝ) = (g : ℝ) * ((integer_vector_transform x i - integer_vector_transform y i : ℤ) : ℝ) := by
        rw [← weight_mul_primitive_entry x i, ← weight_mul_primitive_entry y i, hxg, hyg]
        push_cast
        ring
      have h := hd x hxS y hyS i
      rw [he, abs_mul, abs_of_pos h_loc_23712] at h
      rw [le_div_iff₀ h_loc_23712]
      linarith
  have hG : ((S.image integer_vector_weight_1).card : ℝ) ≤ iteration_bound (ε / 8) * (n : ℝ) ^ (ε / 8) := by
    have hle : (S.image integer_vector_weight_1).card ≤ n.divisors.card := by
      apply Finset.card_le_card_of_injOn Int.toNat
      · intro g hg
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have hpos := integer_vector_weight_pos (hx0 x hx)
        rw [Finset.mem_coe, Nat.mem_divisors]
        refine ⟨?_, hn.ne'⟩
        have hdvd : integer_vector_weight_1 x ∣ (n : ℤ) := by
          rw [← hS x hx, size_eq_weight_sq_mul_normalized_size x]
          exact Dvd.intro (integer_vector_weight_1 x * complex_family_size (integer_vector_transform x)) (by ring)
        rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos.le]
        exact hdvd
      · intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        have hxp := integer_vector_weight_pos (hx0 x hx)
        have hyp := integer_vector_weight_pos (hx0 y hy)
        omega
    calc ((S.image integer_vector_weight_1).card : ℝ) ≤ n.divisors.card := by exact_mod_cast hle
      _ ≤ _ := divisors _ hδ n hn
  have hD : 0 ≤ iteration_bound (ε / 8) := by
    unfold iteration_bound
    positivity
  have hX : 0 ≤ 1 + r ^ 2 / √(n : ℝ) := by positivity
  have hC : 0 ≤ approximation_scale m₀ ε := by
    unfold approximation_scale
    positivity
  have ten_101 : (n : ℝ) ^ (4 * (ε / 8)) ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc (S.card : ℝ) = ∑ g ∈ S.image integer_vector_weight_1, (({x ∈ S | integer_vector_weight_1 x = g}).card : ℝ) := by
        rw [Finset.card_eq_sum_card_image integer_vector_weight_1 S, Nat.cast_sum]
    _ ≤ ∑ g ∈ S.image integer_vector_weight_1,
          204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ)) :=
        Finset.sum_le_sum hper
    _ = ((S.image integer_vector_weight_1).card : ℝ) *
          (204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ iteration_bound (ε / 8) * (n : ℝ) ^ (ε / 8) *
          (204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ))) := by
        gcongr
    _ = approximation_scale m₀ ε * (n : ℝ) ^ (4 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ)) := by
        rw [approximation_scale, show 4 * (ε / 8) = ε / 8 + 3 * (ε / 8) by ring, Real.rpow_add form_nonneg_of_mem]
        ring
    _ ≤ approximation_scale m₀ ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ)) := by gcongr

end w_arith.PolynomialMeasure_10.subspace_bound_condition
