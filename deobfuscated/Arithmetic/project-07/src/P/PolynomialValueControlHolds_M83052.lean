module
public import P.HomogeneousVanishingBound_M88718
public import P.ExistsBranchedFibersAndPullback_M79420
public import P.DistanceSqExtrapolationBound_M15808
public import P.PolynomialGrowthLowerBound_M30428

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
namespace PolynomialSupport_2
open MvPolynomial
open scoped Polynomial

theorem shift_bound_of_growth (k : ℕ) (e₁ A G y w V s : ℝ) (he₁ : 0 < e₁) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hy : 1 ≤ y) (h_loc_24887 : 2 * G / e₁ ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V)
    (h : e₁ * |s| * y ^ k ≤ A * y ^ (k - 1) * w ^ (k - 1) * V + G * y ^ (k - 1) * (1 + |s|))
    (hk : 1 ≤ k) :
    |s| * y ≤ 2 * (A + G) / e₁ * w ^ (k - 1) * (1 + V) := by
  have hyk : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ]; congr 1; omega
  have hy0 : 0 < y ^ (k - 1) := by positivity
  have h_loc_7876 : G ≤ e₁ * y / 2 := by rw [div_le_iff₀ he₁] at h_loc_24887; linarith
  have hs := abs_nonneg s
  have hw1 : 1 ≤ w ^ (k - 1) := one_le_pow₀ hw
  have key : e₁ / 2 * (|s| * y) ≤ A * w ^ (k - 1) * V + G := by
    have h2 : y ^ (k - 1) * (e₁ / 2 * (|s| * y)) ≤ y ^ (k - 1) * (A * w ^ (k - 1) * V + G) := by
      rw [hyk] at h
      nlinarith [mul_le_mul_of_nonneg_left h_loc_7876 (mul_nonneg hy0.le hs)]
    exact le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₁]
  nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.2 hw1) hV), mul_nonneg hG (sub_nonneg.2 hw1),
    mul_nonneg hG hV, mul_nonneg (mul_nonneg hG (sub_nonneg.2 hw1)) hV, mul_nonneg hA hV]

theorem absorb_small_rpow (k L : ℕ) (ε₀ K y V : ℝ) (hL : ε₀ * L ≤ 1 / 2) (hK : 0 ≤ K)
    (hy : 1 ≤ y) (hV : 0 ≤ V) (h : y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1)) :
    y ≤ K ^ 2 * (1 + V) ^ (4 * k + 2) := by
  have hy0 : 0 < y := by linarith
  have hw : (y ^ ε₀) ^ L ≤ Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy hL
  have hX : 0 ≤ (1 + V) ^ (2 * k + 1) := by positivity
  have h1 : Real.sqrt y * Real.sqrt y ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by
    rw [Real.mul_self_sqrt hy0.le]
    calc y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1) := h
      _ ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by gcongr
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have h2 : Real.sqrt y ≤ K * (1 + V) ^ (2 * k + 1) := by
    have : Real.sqrt y * Real.sqrt y ≤ Real.sqrt y * (K * (1 + V) ^ (2 * k + 1)) := by linarith
    exact le_of_mul_le_mul_left this hsq
  have h3 := mul_self_le_mul_self hsq.le h2
  rw [Real.mul_self_sqrt hy0.le] at h3
  calc y ≤ K * (1 + V) ^ (2 * k + 1) * (K * (1 + V) ^ (2 * k + 1)) := h3
    _ = K ^ 2 * (1 + V) ^ (4 * k + 2) := by ring

theorem shift_growth_bound (k : ℕ) (ε ε₀ h_loc_23860 h_loc_14266 y V s : ℝ) (hε₀ : 0 < ε₀)
    (hε : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε) (h_arg_5435 : 0 ≤ h_loc_23860) (h_arg_2723 : 0 ≤ h_loc_14266) (hy : 1 ≤ y)
    (hV : 0 ≤ V)
    (hyV : y ≤ h_loc_14266 * (1 + V) ^ (4 * k + 2)) (hs : |s| * y ≤ h_loc_23860 * (y ^ ε₀) ^ (k - 1) * (1 + V)) :
    |s| * y ≤ h_loc_23860 * h_loc_14266 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
  have hy0 : 0 ≤ y := by linarith
  have hV1 : 1 ≤ 1 + V := by linarith
  have he : 0 ≤ ε₀ * (k - 1 : ℕ) := by positivity
  have h1 : (y ^ ε₀) ^ (k - 1) ≤ h_loc_14266 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    calc y ^ (ε₀ * (k - 1 : ℕ)) ≤ (h_loc_14266 * (1 + V) ^ (4 * k + 2)) ^ (ε₀ * (k - 1 : ℕ)) :=
          Real.rpow_le_rpow hy0 hyV he
      _ = h_loc_14266 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ((4 * k + 2 : ℕ) * (ε₀ * (k - 1 : ℕ))) := by
          rw [Real.mul_rpow h_arg_2723 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ h_loc_14266 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
          have h4 :
              ((4 * k + 2 : ℕ) : ℝ) * (ε₀ * (k - 1 : ℕ)) = ε₀ * (k - 1 : ℕ) * (4 * k + 2) := by
            push_cast; ring
          gcongr
          linarith
  calc |s| * y ≤ h_loc_23860 * (y ^ ε₀) ^ (k - 1) * (1 + V) := hs
    _ ≤ h_loc_23860 * (h_loc_14266 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε) * (1 + V) := by gcongr
    _ = h_loc_23860 * h_loc_14266 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

theorem abs_binomial_sum_le (D i : ℕ) (c : ℕ → ℝ) (T V s : ℝ) (hT : 0 ≤ T)
    (hc : ∀ n, |c n| ≤ T ^ n * V) :
    |∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ) * c (n + i) * (-s) ^ n| ≤
      (∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ)) * T ^ i * V * (1 + T * |s|) ^ D := by
  have hV : 0 ≤ V := le_trans (abs_nonneg _) ((hc 0).trans (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have h_le_3980 : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hTs : 0 ≤ T * |s| := by positivity
  have h1 : (T * |s|) ^ n ≤ (1 + T * |s|) ^ D :=
    (pow_le_pow_left₀ hTs (by linarith) n).trans (pow_le_pow_right₀ (by linarith) h_le_3980)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
  have h2 : |c (n + i)| * |s| ^ n ≤ T ^ i * V * (1 + T * |s|) ^ D := by
    calc |c (n + i)| * |s| ^ n ≤ T ^ (n + i) * V * |s| ^ n := by gcongr; exact hc _
      _ = T ^ i * V * (T * |s|) ^ n := by ring
      _ ≤ T ^ i * V * (1 + T * |s|) ^ D := by gcongr
  calc ((n + i).choose i : ℝ) * |c (n + i)| * |s| ^ n
      = ((n + i).choose i : ℝ) * (|c (n + i)| * |s| ^ n) := by ring
    _ ≤ ((n + i).choose i : ℝ) * (T ^ i * V * (1 + T * |s|) ^ D) := by gcongr
    _ = ((n + i).choose i : ℝ) * T ^ i * V * (1 + T * |s|) ^ D := by ring

theorem growth_bound_of_shift (i k : ℕ) (e₂ M padic_subfield h_loc_23860 y w V s : ℝ) (he₂ : 0 < e₂) (hM : 0 ≤ M) (h_le_8499 : 0 ≤ padic_subfield)
    (hy : 1 ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V) (hk : 1 ≤ k)
    (hs : |s| * y ≤ h_loc_23860 * w ^ (k - 1) * (1 + V))
    (h : e₂ * y ^ (i + 1) ≤ M * (padic_subfield * y * w) ^ i * V * (1 + padic_subfield * y * w * |s|) ^ (2 * k)) :
    y ≤ M * padic_subfield ^ i * (1 + padic_subfield * h_loc_23860) ^ (2 * k) / e₂ * w ^ (i + k * (2 * k)) *
      (1 + V) ^ (2 * k + 1) := by
  have hwk : w * w ^ (k - 1) = w ^ k := by rw [← pow_succ']; congr 1; omega
  have h_le_3041 : 1 ≤ w ^ k := one_le_pow₀ hw
  have int_109 : 1 + padic_subfield * y * w * |s| ≤ (1 + padic_subfield * h_loc_23860) * w ^ k * (1 + V) := by
    have : padic_subfield * y * w * |s| ≤ padic_subfield * h_loc_23860 * w ^ k * (1 + V) := by
      calc padic_subfield * y * w * |s| = padic_subfield * w * (|s| * y) := by ring
        _ ≤ padic_subfield * w * (h_loc_23860 * w ^ (k - 1) * (1 + V)) := by gcongr
        _ = padic_subfield * h_loc_23860 * (w * w ^ (k - 1)) * (1 + V) := by ring
        _ = padic_subfield * h_loc_23860 * w ^ k * (1 + V) := by rw [hwk]
    nlinarith [mul_le_mul h_le_3041 (le_refl (1 + V)) (by linarith) (by linarith : (0:ℝ) ≤ w ^ k)]
  have h_diff : 0 ≤ 1 + padic_subfield * y * w * |s| := by positivity
  have ten_101 : (1 + padic_subfield * y * w * |s|) ^ (2 * k) ≤
      (1 + padic_subfield * h_loc_23860) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k) := by
    calc (1 + padic_subfield * y * w * |s|) ^ (2 * k) ≤ ((1 + padic_subfield * h_loc_23860) * w ^ k * (1 + V)) ^ (2 * k) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
  have hy0 : 0 < y ^ i := by positivity
  have h2 : y ^ i * (e₂ * y) ≤ y ^ i * (M * padic_subfield ^ i * (1 + padic_subfield * h_loc_23860) ^ (2 * k) *
      w ^ (i + k * (2 * k)) * (1 + V) ^ (2 * k + 1)) := by
    have hV1 : V ≤ 1 + V := by linarith
    calc y ^ i * (e₂ * y) = e₂ * y ^ (i + 1) := by ring
      _ ≤ M * (padic_subfield * y * w) ^ i * V * (1 + padic_subfield * y * w * |s|) ^ (2 * k) := h
      _ ≤ M * (padic_subfield * y * w) ^ i * (1 + V) *
          ((1 + padic_subfield * h_loc_23860) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k)) := by gcongr
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₂]
  linarith

end PolynomialSupport_2

open MvPolynomial PolynomialSupport_2 in
theorem polynomial_value_control_holds : polynomial_value_control := by
  intro h_loc_17609 f k a b ε hk hε h_loc_2867
  obtain ⟨F, a', b', h_le_8769, h_inj_66, hsupp, ⟨mk, h_arg_9640, h_loc_18299, h_loc_20576⟩, ⟨m768693, h_arg_12976, hmi⟩⟩ := h_loc_2867
  have val_151 : 1 ≤ k := by omega
  have hpj : (distance_sq_extrapolation_bound F (m768693 0)).coeff (m768693 1) = F.coeff m768693 := iterated_coeff_eq_coeff F m768693
  have h_ne_zero_183 : F.coeff m768693 ≠ 0 := mem_support_iff.1 h_arg_12976
  have hp0 : distance_sq_extrapolation_bound F (m768693 0) ≠ 0 := fun h => h_ne_zero_183 (by rw [← hpj, h, Polynomial.coeff_zero])
  have hpd : m768693 1 ≤ (distance_sq_extrapolation_bound F (m768693 0)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hpj]; exact h_ne_zero_183)
  obtain ⟨e₀, R₀, he₀, hR₀, hei_109⟩ := polynomial_growth_lower_bound _ hp0
  have hD : ∀ m ∈ F.support, m 0 ≤ 2 * k := fun m hm => by
    rcases (hsupp m hm).1 with h | h <;> omega
  set i := m768693 0 with hi
  set L := i + k * (2 * k) with hL
  set ε₀ : ℝ := min (1 / (2 * ((L : ℝ) + 1))) (ε / ((4 * k + 2) * k)) with h_arg_4793
  have h_loc_23798 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have h_le_5322 : ε₀ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ L := by positivity
    linarith)
  have h_le_8538 : ε₀ * L ≤ 1 / 2 := by
    have h1 : ε₀ * (2 * ((L : ℝ) + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have h_loc_6636 : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε := by
    have h1 : ε₀ * ((4 * k + 2) * k) ≤ ε := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ (4 * k + 2) * k)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  obtain ⟨H, C₀, hH, hC₀, h_le_3895⟩ := h_loc_17609 f ε₀ hε₀
  set δ := a' - a with h_arg_13908
  have prime_bound_le : 0 < |δ| := abs_pos.2 (sub_ne_zero.2 h_le_8769)
  set α := a' / (a' - a) with hα
  set β := 1 / (a' - a) with hβ
  set κ := |δ| / 2 with hκ
  set K₁ := 2 + |a| + κ with hK₁
  set K₃ := 2 * |α| + |β| * K₁ with hK₃
  set padic_subfield := C₀ * K₁ * K₃ with h_le_8499
  set h_loc_12850 := 1 + κ + |b| + |δ| + |b'| with h_le_1716
  set γ := F.coeff mk with hγ
  have h_ne_zero_669 : γ ≠ 0 := mem_support_iff.1 h_arg_9640
  set e₁ := k * |γ| * (|δ| / 4) ^ k with he₁
  set SmoothHypersurfaces_1 := ∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ) with h_mem_130
  set G := SmoothHypersurfaces_1 * h_loc_12850 ^ (k - 1) with hG
  set h_loc_23860 := 2 * (padic_subfield ^ (k - 1) + G) / e₁ with h_arg_5435
  set M := ∑ n ∈ Finset.range (2 * k + 1), ((n + i).choose i : ℝ) with hM
  set e₂ := e₀ * (|δ| / 4) ^ (i + 1) with he₂
  set h_loc_14266 := M * padic_subfield ^ i * (1 + padic_subfield * h_loc_23860) ^ (2 * k) / e₂ with h_arg_2723
  set c := max (max 1 (4 * |b'| / |δ|)) (max (2 * G / e₁) (4 * R₀ / |δ|)) with hc
  have h_loc_8506 : 0 < κ := by positivity
  have h_le_502 : 1 ≤ K₁ := by have := abs_nonneg a; linarith
  have hc1 : 1 ≤ c := le_max_of_le_left (le_max_left _ _)
  have hcb : 4 * |b'| / |δ| ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have combine_polynomial_atlases : 2 * G / e₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcR : 4 * R₀ / |δ| ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have h_le_3985 : 0 < e₁ :=
    mul_pos (mul_pos (Nat.cast_pos.2 (by omega)) (abs_pos.2 h_ne_zero_669)) (pow_pos (div_pos prime_bound_le four_pos) k)
  have h_loc_9398 : 0 < e₂ := mul_pos he₀ (pow_pos (div_pos prime_bound_le four_pos) _)
  have h_loc_7097 : 0 ≤ C₀ := by linarith
  have h_le_2341 : 0 ≤ K₃ := by have := abs_nonneg α; have := abs_nonneg β; positivity
  have h_le_3559 : 0 ≤ padic_subfield := mul_nonneg (mul_nonneg h_loc_7097 (by linarith)) h_le_2341
  have h_le_5767 : 1 ≤ h_loc_12850 := by
    have := abs_nonneg b; have := abs_nonneg b'; have := abs_nonneg δ; linarith
  have h_le_3680 : 0 ≤ SmoothHypersurfaces_1 := Finset.sum_nonneg fun m _ => by positivity
  have hne_106 : 0 ≤ G := mul_nonneg h_le_3680 (pow_nonneg (by linarith) _)
  have h_le_6536 : 0 ≤ h_loc_23860 := div_nonneg (by have := pow_nonneg h_le_3559 (k - 1); linarith) h_le_3985.le
  have first_period_eq : 0 ≤ M := Finset.sum_nonneg fun n _ => by positivity
  have h_le_7929 : 0 ≤ h_loc_14266 := div_nonneg (mul_nonneg (mul_nonneg first_period_eq (pow_nonneg h_le_3559 _))
    (pow_nonneg (by have := mul_nonneg h_le_3559 h_le_6536; linarith) _)) h_loc_9398.le
  clear_value c h_loc_14266 e₂ M h_loc_23860 G SmoothHypersurfaces_1 e₁ γ h_loc_12850 padic_subfield K₃ K₁ κ β α δ ε₀ L
  refine ⟨H, max (h_loc_14266 ^ 2) (h_loc_23860 * (h_loc_14266 ^ 2) ^ (ε₀ * (k - 1 : ℕ))), hH, κ, c, h_loc_8506, by linarith, ?_⟩
  intro z hz h_loc_9833
  obtain ⟨coordinate_height_bound_one, hz2⟩ := hz
  simp only [Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at coordinate_height_bound_one hz2
  set x : ℝ := (z.1 : ℝ) with hx
  set y : ℝ := (z.2 : ℝ) with hy
  set V := |(val f z : ℝ)| with hV
  have hV0 : 0 ≤ V := abs_nonneg _
  have hy1 : 1 ≤ y := hc1.trans hz2.le
  have hyb : 4 * |b'| / |δ| ≤ y := hcb.trans hz2.le
  have h_loc_24887 : 2 * G / e₁ ≤ y := combine_polynomial_atlases.trans hz2.le
  have hyR : 4 * R₀ / |δ| ≤ y := hcR.trans hz2.le
  have hxa : |x - a * y| ≤ κ * y := coordinate_height_bound_one
  have h_loc_21116 : |x| ≤ (|a| + κ) * y := by
    have h1 : |x| ≤ |x - a * y| + |a * y| := by
      have := abs_add_le (x - a * y) (a * y); rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    linarith
  set s := x - a * y - b with hs
  set t := x - a' * y - b' with ht
  set w := y ^ ε₀ with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy1 hε₀.le
  set φ := aeval (exists_branched_fibers_and_pullback x y α β) (map (algebraMap ℚ ℝ) f) with h_loc_3056
  clear_value w t s V y x
  have hφ : φ = aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F := by
    rw [h_loc_3056, h_inj_66, hα, hβ, hs, ht]; exact aeval_affine_substitution a a' b b' x y h_le_8769 F
  have log_height_le_of_size_bound : hom_100 z ≤ K₁ * y := by
    have : hom_100 z = 1 + |x| + |y| := by rw [hx, hy]; rfl
    rw [this, abs_of_pos (by linarith : (0 : ℝ) < y), hK₁]
    linarith
  have h_loc_20439 : 0 ≤ hom_100 z := by unfold hom_100; positivity
  have h_le_5976 : hom_100 z ^ ε₀ ≤ K₁ * w := by
    calc hom_100 z ^ ε₀ ≤ (K₁ * y) ^ ε₀ := Real.rpow_le_rpow h_loc_20439 log_height_le_of_size_bound hε₀.le
      _ = K₁ ^ ε₀ * w := by rw [hw]; exact Real.mul_rpow (by linarith) (by linarith)
      _ ≤ K₁ * w := by
        gcongr
        calc K₁ ^ ε₀ ≤ K₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_le_502 h_le_5322
          _ = K₁ := Real.rpow_one K₁
  have hPQ : |α| * (1 + |y|) + |β| * (1 + |x|) ≤ K₃ * y := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < y)]
    have h1 : 1 + |x| ≤ K₁ * y := by rw [hK₁]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    have h3 : |α| * (1 + y) ≤ |α| * (2 * y) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
    rw [hK₃]; linarith
  have adj_101 : 0 ≤ C₀ * hom_100 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) := by positivity
  have hT : C₀ * hom_100 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ padic_subfield * y * w := by
    calc C₀ * hom_100 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ C₀ * (K₁ * w) * (K₃ * y) := by
          gcongr
      _ = padic_subfield * y * w := by rw [h_le_8499]; ring
  have h_loc_16179 : ∀ n, |φ.coeff n| ≤ (padic_subfield * y * w) ^ n * V := fun n => by
    refine (abs_coeff_line_restriction_le x y α β (C₀ * hom_100 z ^ ε₀) (1 + |y|) (1 + |x|) V _
      (fun i j => ?_) n).trans ?_
    · rw [hx, hy, eval_map_iterated_pderiv, hV]; exact h_le_3895 z h_loc_9833 i j
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ adj_101 hT n) hV0
  have finite_place_sum_le_height_add_error : |s| ≤ h_loc_12850 * y := by
    have h1 : |s| ≤ |x - a * y| + |b| := by rw [hs]; exact abs_sub _ _
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b)
    have h3 := mul_nonneg (abs_nonneg δ) (by linarith : (0 : ℝ) ≤ y)
    have h4 := mul_nonneg (abs_nonneg b') (by linarith : (0 : ℝ) ≤ y)
    rw [h_le_1716]; linarith
  have h_loc_12127 : x - a * y - δ * y - b' = t := by rw [h_arg_13908, ht]; ring
  have pointed_extension_bound : |t| ≤ h_loc_12850 * y := by
    rw [← h_loc_12127]
    have h1 : |x - a * y - δ * y - b'| ≤ |x - a * y| + |δ * y| + |b'| := by
      have := abs_sub (x - a * y - δ * y) b'
      have := abs_sub (x - a * y) (δ * y)
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b')
    have h3 := mul_nonneg (abs_nonneg b) (by linarith : (0 : ℝ) ≤ y)
    rw [h_le_1716]; linarith
  have le_kernel_height_of_algebraic_independent : |δ| / 4 * y ≤ |t| := by
    have h1 : |δ * y| ≤ |x - a * y| + |t| + |b'| := by
      have : δ * y = (x - a * y) - t - b' := by rw [← h_loc_12127]; ring
      rw [this]
      have := abs_sub ((x - a * y) - t) b'
      have := abs_sub (x - a * y) t
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    rw [div_le_iff₀ prime_bound_le] at hyb
    rw [hκ] at hxa
    linarith
  have hR1 : 1 ≤ h_loc_12850 * y := one_le_mul_of_one_le_of_one_le h_le_5767 hy1
  have hlead := diagonal_monomial_estimate F k val_151 hsupp mk h_loc_18299 h_loc_20576 s t (h_loc_12850 * y) hR1 finite_place_sum_le_height_add_error pointed_extension_bound
  rw [← hφ, ← hγ, ← h_mem_130] at hlead
  have h_le_4207 : e₁ * |s| * y ^ k ≤ padic_subfield ^ (k - 1) * y ^ (k - 1) * w ^ (k - 1) * V +
      G * y ^ (k - 1) * (1 + |s|) := by
    have h1 : e₁ * |s| * y ^ k ≤ |k * γ * s * t ^ k| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      calc e₁ * |s| * y ^ k = k * |γ| * |s| * (|δ| / 4 * y) ^ k := by rw [he₁, mul_pow]; ring
        _ ≤ k * |γ| * |s| * |t| ^ k := by gcongr
    have h2 : |k * γ * s * t ^ k| ≤ |φ.coeff (k - 1)| + SmoothHypersurfaces_1 * (h_loc_12850 * y) ^ (k - 1) * (1 + |s|) := by
      have := abs_sub_abs_le_abs_sub (k * γ * s * t ^ k) (φ.coeff (k - 1))
      rw [abs_sub_comm] at this
      linarith
    calc e₁ * |s| * y ^ k ≤ (padic_subfield * y * w) ^ (k - 1) * V + SmoothHypersurfaces_1 * (h_loc_12850 * y) ^ (k - 1) * (1 + |s|) := by
          linarith [h_loc_16179 (k - 1)]
      _ = _ := by rw [hG, mul_pow, mul_pow, mul_pow]; ring
  have h_loc_14307 := shift_bound_of_growth k e₁ (padic_subfield ^ (k - 1)) G y w V s h_le_3985 (pow_nonneg h_le_3559 _) hne_106
    hy1 h_loc_24887 hw1 hV0 h_le_4207 val_151
  rw [← h_arg_5435] at h_loc_14307
  have h_loc_2728 := translated_coefficient_binomial_formula F s t i (2 * k) hD
  rw [← hφ] at h_loc_2728
  have hsum := abs_binomial_sum_le (2 * k) i (fun n => φ.coeff n) (padic_subfield * y * w) V s
    (mul_nonneg (mul_nonneg h_le_3559 (by linarith)) (by linarith)) h_loc_16179
  rw [← h_loc_2728, ← hM] at hsum
  have h_le_6537 : R₀ ≤ |t| := by
    rw [div_le_iff₀ prime_bound_le] at hyR
    linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ |t| := hR₀.trans h_le_6537
  have exists_weighted_homogeneous_monic_relation : i + 1 ≤ (distance_sq_extrapolation_bound F i).natDegree := by omega
  have h3 : e₂ * y ^ (i + 1) ≤ e₀ * |t| ^ (distance_sq_extrapolation_bound F i).natDegree := by
    calc e₂ * y ^ (i + 1) = e₀ * (|δ| / 4 * y) ^ (i + 1) := by rw [he₂, mul_pow]; ring
      _ ≤ e₀ * |t| ^ (i + 1) := by gcongr
      _ ≤ e₀ * |t| ^ (distance_sq_extrapolation_bound F i).natDegree := by gcongr
  have h_lt_1185 := growth_bound_of_shift i k e₂ M padic_subfield h_loc_23860 y w V s h_loc_9398 first_period_eq h_le_3559 hy1 hw1 hV0 val_151 h_loc_14307
    (h3.trans ((hei_109 t h_le_6537).trans hsum))
  rw [← h_arg_2723, ← hL, hw] at h_lt_1185
  rw [hw] at h_loc_14307
  have hyV := absorb_small_rpow k L ε₀ h_loc_14266 y V h_le_8538 h_le_7929 hy1 hV0 h_lt_1185
  have h_le_1103 :=
    shift_growth_bound k ε ε₀ h_loc_23860 (h_loc_14266 ^ 2) y V s hε₀ h_loc_6636 h_le_6536 (by positivity) hy1 hV0 hyV h_loc_14307
  have h_loc_4964 : 0 ≤ (1 + V) ^ (4 * k + 2) := by positivity
  have hpow2 : 0 ≤ (1 + V) ^ (1 + ε) := by positivity
  exact ⟨hyV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_loc_4964),
    h_le_1103.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow2)⟩

end w_arith.Deduction_1.BinaryValues_1
