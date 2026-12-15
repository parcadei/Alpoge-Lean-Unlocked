import P.OneLeValuationCover_M96812
import P.ExistsUniformTraceBound_M72284
import P.PolynomialConditionOfIntegralCorrectio_M05004
import P.ExistsPermIffConstantOnClasses_M39343
import P.MvPolynomialOfUnivariate_M91406
import P.PolynomialAbsValueProperty_M57699
import P.ExistsRescaledParameterBounds_M23900
import P.NumberFieldPolynomialAbsoluteValueBoun_M38194
import P.CompareLocalMeasureProfiles_M62615
import P.ExistsSplittingGenerator_M72437
import P.DedekindCoefficientBound_M24831
import P.AbsoluteValueNormalizationHolds_M63822
import P.NumberFieldAbsBound_M95483
import P.FinitePolynomialStatement_M53667
import P.AbsoluteValueCondition_M11845
import P.AbsoluteValueBoundHolds_M60484
import P.GaloisPrimeSetEstimate_M05000
import P.NumberFieldAbsoluteEstimate_M93785
import P.ValuationMonicRootLeOne_M81782
import P.HeightParameterEstimate_M46211
import P.AbsEvalLeOfCoeffBound_M95111
import P.GaloisExtensionProperty_M79074
import P.MemOfCoordinateExtension_M91594

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open NumberField Height Module Polynomial w_arith.V.EffectiveForm_1
open DenseRationalPlaceSystem

theorem le_prime_power_window_9 (G : ℕ → ℕ) (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem two_pow_le_prime_power_window (G : ℕ → ℕ) (hG : Num_100 G) (b : ℕ) : 2 ^ b ≤ G b :=
  ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (hG.2 b)

theorem sq_le_prime_power_window_1 (G : ℕ → ℕ) (hG : Num_100 G) (b : ℕ) : b * b ≤ G b := by
  have h1 : b * b ≤ (b + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact (h1.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

theorem polynomial_bounds_le_growth (G : ℕ → ℕ) (hG : Num_100 G) (g d : ℕ) (con_105 : d ≤ g) (hd : 3 ≤ d) :
    2 * d * (g + 1) ≤ G g ∧ (d + 2) ^ 3 * (6 * d) ≤ G g := by
  have h5 : (g + 2) ^ 5 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ g + 2)).trans (hG.2 g)
  constructor
  · calc 2 * d * (g + 1) ≤ (g + 2) * (g + 2) * (g + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h5
  · calc (d + 2) ^ 3 * (6 * d) ≤ (g + 2) ^ 3 * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by nlinarith)
      _ = (g + 2) ^ 5 := by ring
      _ ≤ G g := h5

theorem iterated_window_mul_pow_le (G G' : ℕ → ℕ) (hl : Lift G G') (g d : ℕ) (con_105 : d ≤ g)
    (hd : 3 ≤ d) : (G (G g) : ℝ) * mem_of_coordinate_extension d ^ (6 * d) ≤ G' g := by
  obtain ⟨hG, exists_strip_exp_power⟩ := hl
  have hE := (polynomial_bounds_le_growth G hG g d con_105 hd).2
  have h_loc_14487 : mem_of_coordinate_extension d ^ (6 * d) = ((2 ^ ((d + 2) ^ 3 * (6 * d)) : ℕ) : ℝ) := by
    unfold mem_of_coordinate_extension; push_cast; rw [← pow_mul]
  rw [h_loc_14487]
  have hA : 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G g) :=
    (Nat.pow_le_pow_right (by norm_num) hE).trans (two_pow_le_prime_power_window G hG _)
  have h3 : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G (G g)) :=
    (Nat.mul_le_mul_left _ hA).trans (sq_le_prime_power_window_1 G hG _)
  have hmono : Monotone (fun n => G^[n] g) := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact le_prime_power_window_9 G hG _
  have h_loc_21002 : G^[3] g ≤ G^[99] g := hmono (by norm_num)
  have hfin : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G' g := h3.trans (h_loc_21002.trans (exists_strip_exp_power g))
  exact_mod_cast hfin

theorem polynomial_bound_mono_10 {d : ℕ} {ε B B' : ℝ} (h : binary_form_solution_log_bound d ε B) (hB : B ≤ B') :
    binary_form_solution_log_bound d ε B' := by
  intro G L hG hsq hL x y H hxy hV0 hH
  have h1 := h G L hG hsq hL x y H hxy hV0 hH
  have h_lt_325 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h_ne_zero_173 : 0 ≤ H := by rw [hH]; exact (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0 ≤ inv_product_pos_and_le_inv_mul_pow (MvPolynomial.eval ![x, y] G) := by
    linarith [one_le_valuation_cover (MvPolynomial.eval ![x, y] G)]
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg h_ne_zero_173 h_lt_325) _
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h_lt_325 _)
  exact mul_le_mul_of_nonneg_right hB hr

set_option maxHeartbeats 800000 in
theorem polynomial_bound_of_differential_growth (hsize : finite_log_bound) (h_exists_63 : homogeneous_polynomial_condition_1) {d : ℕ} (hd : 3 ≤ d)
    {ε e differential_growth_estimate : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hde : 2 * d * e ≤ ε) (h_ne_zero_825 : 0 ≤ differential_growth_estimate)
    (h_arg_10690 : coprime_pair_height_bound_of_homogenized_value d e differential_growth_estimate) : binary_form_solution_log_bound d ε (differential_growth_estimate * mem_of_coordinate_extension d ^ (6 * d)) := by
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with h_arg_13208
  obtain ⟨f, t, ht, eq_zero_of_rat_mul_integral, hfd, hD0, pairing_sub_left, hfG⟩ := h_exists_63 d G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have h_ne_zero_128 : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := h_arg_10690 f hfd hD0 x (y - t * x) V hcop h_ne_zero_128 hV0
  obtain ⟨h_loc_20842, -, -, h_le_2148⟩ := hsize d f eq_zero_of_rat_mul_integral hfd
  have hS1 : 1 ≤ size f := one_le_size_of_ne_zero f eq_zero_of_rat_mul_integral
  set c := mem_of_coordinate_extension d with hc
  clear_value c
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
  have special_linear : S ≤ c * L := pairing_sub_left
  have hS0 : 0 ≤ S := by linarith
  have hc1 : 1 ≤ c := by rw [hc]; unfold mem_of_coordinate_extension; exact one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ c := by linarith
  have h_loc_8925 : min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √c * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(c * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt h_loc_20842
        _ = √c * S ^ (d - 1) := by
          rw [Real.sqrt_mul hc0]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √c * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √c * (c * L) ^ (2 * d - 3) := by gcongr
      _ = √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  set K : ℝ := c ^ 2 * c ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  have hR : inv_product_pos_and_le_inv_mul_pow (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have h_loc_10553 : inv_product_pos_and_le_inv_mul_pow (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := cover_bound_mul V D
      have h2 := integer_weight_le_abs V hV0
      have h3 := integer_weight_le_abs D hD0
      have h4 := one_le_valuation_cover D
      calc inv_product_pos_and_le_inv_mul_pow (V * D) ≤ inv_product_pos_and_le_inv_mul_pow V * inv_product_pos_and_le_inv_mul_pow D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have h_loc_15104 : |(V : ℝ)| ≤ c * S * H1 ^ d := by
      have := h_le_2148 x (y - t * x)
      rw [← h_ne_zero_128] at this
      simpa [hle_101] using this
    have hbound : inv_product_pos_and_le_inv_mul_pow (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have h_lt_325 : 0 ≤ L := by linarith
      calc inv_product_pos_and_le_inv_mul_pow (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := h_loc_10553
        _ ≤ (c * S * H1 ^ d) * (c * S ^ (2 * d - 2)) := by
          apply mul_le_mul h_loc_15104 h_loc_20842 (abs_nonneg _); positivity
        _ = c ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ c ^ 2 * (c * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ inv_product_pos_and_le_inv_mul_pow (V * D) := by linarith [one_le_valuation_cover (V * D)]
    have hHL : 1 ≤ H * L := by nlinarith
    have h_le_5308 : 0 ≤ H * L := by linarith
    calc inv_product_pos_and_le_inv_mul_pow (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0
      _ = K ^ e * (H * L) ^ ((2 * d : ℕ) * e) := by
        rw [Real.mul_rpow hK0 (pow_nonneg h_le_5308 _), ← Real.rpow_natCast, ← Real.rpow_mul h_le_5308]
      _ ≤ K ^ e * (H * L) ^ ε := by
        gcongr
        push_cast
        linarith
  have h_le_7771 : 0 ≤ inv_product_pos_and_le_inv_mul_pow V := by linarith [one_le_valuation_cover V]
  have hm0 : 0 ≤ min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| :=
      le_min (by linarith [one_le_valuation_cover D]) (Real.sqrt_nonneg _)
    positivity
  have h_loc_6621 : 0 ≤ inv_product_pos_and_le_inv_mul_pow (V * D) ^ e :=
    Real.rpow_nonneg (by linarith [one_le_valuation_cover (V * D)]) _
  have hT' : H1 ^ (d - 2) ≤ differential_growth_estimate * inv_product_pos_and_le_inv_mul_pow V * (min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2)) *
      inv_product_pos_and_le_inv_mul_pow (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ differential_growth_estimate * inv_product_pos_and_le_inv_mul_pow V * min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2) * inv_product_pos_and_le_inv_mul_pow (V * D) ^ e := hT
      _ = differential_growth_estimate * inv_product_pos_and_le_inv_mul_pow V * (min (inv_product_pos_and_le_inv_mul_pow D) √|(D : ℝ)| * S ^ (d - 2)) * inv_product_pos_and_le_inv_mul_pow (V * D) ^ e := by ring
  have h_ne_zero_173 : 0 ≤ H := by linarith
  have hdc : (d : ℝ) + 1 ≤ c := by
    have h1 : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (d + 1) ≤ 2 ^ ((d + 2) ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _))
    have h3 : d + 1 ≤ 2 ^ ((d + 2) ^ 3) := by omega
    rw [hc]; unfold mem_of_coordinate_extension; exact_mod_cast h3
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ hc1))
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  have polynomial_height_condition_holds_8 : K ^ e ≤ K := by
    calc K ^ e ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 he1
      _ = K := Real.rpow_one K
  have hKc : K ≤ c ^ 2 * c ^ (2 * d - 1) * c ^ d := by rw [hK]; gcongr
  have h_loc_15434 : √c ≤ c := by
    calc √c ≤ √(c ^ 2) := Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left hc0 hc1)
      _ = c := Real.sqrt_sq hc0
  have hconst : ((d : ℝ) + 1) ^ (d - 2) * differential_growth_estimate * (√c * c ^ (2 * d - 3)) * K ^ e ≤
      differential_growth_estimate * c ^ (6 * d) := by
    calc ((d : ℝ) + 1) ^ (d - 2) * differential_growth_estimate * (√c * c ^ (2 * d - 3)) * K ^ e
        ≤ c ^ (d - 2) * differential_growth_estimate * (c * c ^ (2 * d - 3)) * (c ^ 2 * c ^ (2 * d - 1) * c ^ d) := by
          gcongr
          exact polynomial_height_condition_holds_8.trans hKc
      _ = differential_growth_estimate * c ^ (6 * d - 3) := by
          rw [show 6 * d - 3 = (d - 2) + 1 + (2 * d - 3) + 2 + (2 * d - 1) + d by omega]
          simp only [pow_add, pow_one]
          ring
      _ ≤ differential_growth_estimate * c ^ (6 * d) := by
          gcongr
          omega
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h_le_5180 : 0 ≤ K ^ e := Real.rpow_nonneg hK0 _
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ h_ne_zero_173 h_le_2644 _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (differential_growth_estimate * inv_product_pos_and_le_inv_mul_pow V * (√c * c ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = (((d : ℝ) + 1) ^ (d - 2) * differential_growth_estimate * (√c * c ^ (2 * d - 3)) * K ^ e) * inv_product_pos_and_le_inv_mul_pow V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring
    _ ≤ differential_growth_estimate * c ^ (6 * d) * inv_product_pos_and_le_inv_mul_pow V * L ^ (2 * d - 3) * (H * L) ^ ε := by
      apply mul_le_mul_of_nonneg_right _ hp
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_right hconst h_le_7771

theorem number_field_polynomial_criterion_8 : number_field_polynomial_separation := by
  intro hsize h_exists_63 G G' hlift hP g d con_105 hd
  have hB := iterated_window_mul_pow_le G G' hlift g d con_105 hd
  have h_le_7478 : 2 * d * (g + 1) ≤ G g := (polynomial_bounds_le_growth G hlift.1 g d con_105 hd).1
  have h_le_3399 : d ≤ G g := by nlinarith
  have hT := hP (G g) d h_le_3399 hd
  have he1 : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  have hde : 2 * (d : ℝ) * (1 / ((G g : ℕ) + 1 : ℝ)) ≤ 1 / ((g : ℝ) + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * d * (g + 1) : ℝ) ≤ G g := by exact_mod_cast h_le_7478
    nlinarith
  exact polynomial_bound_mono_10
    (polynomial_bound_of_differential_growth hsize h_exists_63 hd (by positivity) he1 hde (by positivity) hT) hB

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
