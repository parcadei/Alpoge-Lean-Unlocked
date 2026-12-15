import P.NormAtPlaceLeEuclideanNorm_M58982

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1.local_factor_prime_data_condition
open NumberField NumberField.mixedEmbedding Module w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.homogeneous_opposite_map_criterion
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem exists_integer_approximation_house {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : integral_basis_bound b G)
    (ξ : F) : ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * house ξ / G + 1) ∧
      house (ξ - ∑ i, (n i : F) * (b i : F)) ≤ 2 * finrank ℚ F * G := by
  obtain ⟨h_loc_13085, b', h_loc_16134, hb'⟩ := hb
  have hli : LinearIndependent ℚ (fun i => (b i : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun z => Algebra.trace ℚ F (b' i * z)) hg
    simpa [Finset.mul_sum, map_sum, map_smul, h_loc_16134] using this
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
  have hB : ∀ i, B i = (b i : F) := fun i => by simp [B]
  have h_loc_10914 : ∀ j, B.repr ξ j = Algebra.trace ℚ F (b' j * ξ) := by
    intro j
    conv_rhs => rw [← B.sum_repr ξ]
    simp [Finset.mul_sum, map_sum, hB, h_loc_16134]
  have hne_106 : 0 < G := by linarith
  refine ⟨fun i => ⌊B.repr ξ i⌋, fun i => ?_, ?_⟩
  · have h_le_4962 : house (b' i) ≤ 4 / G := by
      rw [le_div_iff₀ hne_106]
      exact hb' i
    have hr : |((B.repr ξ i : ℚ) : ℝ)| ≤ 4 * finrank ℚ F * house ξ / G := by
      rw [h_loc_10914]
      calc _ ≤ finrank ℚ F * house (b' i * ξ) := abs_trace_le_finrank_mul_house _
        _ ≤ finrank ℚ F * (house (b' i) * house ξ) := by gcongr; exact house_mul_le _ _
        _ ≤ finrank ℚ F * (4 / G * house ξ) := by gcongr; exact house_nonneg _
        _ = 4 * finrank ℚ F * house ξ / G := by ring
    have h1 : (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) ≤ ((B.repr ξ i : ℚ) : ℝ) := by
      exact_mod_cast Int.floor_le (B.repr ξ i)
    have h2 : ((B.repr ξ i : ℚ) : ℝ) - 1 < (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by
      exact_mod_cast Int.sub_one_lt_floor (B.repr ξ i)
    have h3 : ((⌊B.repr ξ i⌋ : ℤ) : ℝ) = (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by push_cast; rfl
    rw [h3, abs_le]
    constructor <;> linarith [le_abs_self ((B.repr ξ i : ℚ) : ℝ), neg_abs_le ((B.repr ξ i : ℚ) : ℝ)]
  · have hsum : ξ - ∑ i, ((⌊B.repr ξ i⌋ : ℤ) : F) * (b i : F) =
        ∑ i, ((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F) := by
      nth_rewrite 1 [← B.sum_repr ξ]
      simp only [hB, Rat.smul_def, ← Finset.sum_sub_distrib, ← sub_mul, Int.fract]
      push_cast
      rfl
    rw [hsum]
    calc _ ≤ ∑ i, house (((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F)) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := Finset.sum_le_sum fun i _ => ?_
      _ = 2 * finrank ℚ F * G := by simp; ring
    have hq : |((Int.fract (B.repr ξ i) : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ ((Int.fract (B.repr ξ i) : ℚ) : ℝ) := by
        exact_mod_cast Int.fract_nonneg _
      have h1 : ((Int.fract (B.repr ξ i) : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one _
      constructor <;> linarith
    calc _ ≤ house ((Int.fract (B.repr ξ i) : ℚ) : F) * house (b i : F) := house_mul_le _ _
      _ ≤ 1 * (2 * G) :=
          mul_le_mul ((house_rat_cast_le _).trans hq) (h_loc_13085 i) (house_nonneg _) zero_le_one
      _ = 2 * G := one_mul _

theorem exists_small_different_element : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * log_discriminant F) := by
  set I : FractionalIdeal (𝓞 F)⁰ F := ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
  have hI : I ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    exact differentIdeal_ne_bot
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.mpr (discr_ne_zero F)
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (log_discriminant F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, log_discriminant, mul_div_cancel₀ _ hd.ne',
      Real.exp_log hD]
    push_cast [Nat.cast_natAbs]
    rfl
  obtain ⟨u, hu, valuation_polynomial_data⟩ := ideal_estimate_linear_independence F I (fun _ => Real.exp (log_discriminant F)) hI
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ : 0 < degree_exponential_bound F := by unfold degree_exponential_bound; positivity
  refine ⟨δ, hδ, ?_, ?_⟩
  · rintro rfl
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have h := (valuation_polynomial_data w).1
    simp only [map_zero] at h
    have : 0 < degree_exponential_bound F * Real.exp (log_discriminant F) := mul_pos hμ (Real.exp_pos _)
    linarith
  · refine house_le_of_forall_le fun w => (valuation_polynomial_data w).2.trans (le_of_eq ?_)
    rw [degree_exponential_bound, show 2 * log_discriminant F = log_discriminant F + log_discriminant F by ring, Real.exp_add]
    ring

theorem clog_two_le_log_bound (d : ℕ) (hd : 1 ≤ d) : (Nat.clog 2 d : ℝ) ≤ 1 + 3 / 2 * Real.log d := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have : d = 1 := by omega
    subst this
    simp
  · have hc : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) h
    obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 d = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d) (by omega)
    rw [ht] at hlt
    change 2 ^ t < d at hlt
    have hlt' : (2 : ℝ) ^ t < d := by exact_mod_cast hlt
    have exh_100 : (t : ℝ) * Real.log 2 < Real.log d := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hlt'
    have h2 := Real.log_two_gt_d9
    rw [ht]
    push_cast
    have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith

theorem pow_clog_le_exp (d : ℕ) (hd : 1 ≤ d) (j : ℕ) :
    (d : ℝ) ^ (Nat.clog 2 d + j) ≤ Real.exp ((j + 1 + 3 / 2 * Real.log d) * Real.log d) := by
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have he : (d : ℝ) ^ (Nat.clog 2 d + j) = Real.exp (((Nat.clog 2 d + j : ℕ) : ℝ) * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log has_matrix_derivative_at_ratio]
  rw [he]
  apply Real.exp_le_exp.2
  have hc := clog_two_le_log_bound d hd
  push_cast
  nlinarith

theorem clog_power_exp_bound {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) {G z h : ℝ} (hG : 1 ≤ G)
    (hz : 2 * Real.log (2 * G) ≤ z) (log_height_linear_family : 0 ≤ h) (hh : h ≤ 2 * d * G) :
    (k : ℝ) ^ (Nat.clog 2 k + 1) * Real.exp (Real.log k * (1 + Real.log k / 2)) * (d * h) ≤
      Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) := by
  have has_matrix_derivative_at_ratio : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have h_le_3851 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have h_le_3510 : Real.log k ≤ Real.log d := by
    rcases Nat.eq_zero_or_pos k with rfl | matrix_comparison_of_local_data
    · simpa using hL
    · exact Real.log_le_log (by exact_mod_cast matrix_comparison_of_local_data) (by exact_mod_cast hk)
  have hA : (k : ℝ) ^ (Nat.clog 2 k + 1) ≤ (d : ℝ) ^ (Nat.clog 2 d + 1) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk) _).trans
      (pow_le_pow_right₀ has_matrix_derivative_at_ratio (by have := Nat.clog_mono_right 2 hk; omega))
  have hB : Real.exp (Real.log k * (1 + Real.log k / 2)) ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hC : (d : ℝ) * h ≤ 2 * d ^ 2 * G := by nlinarith
  have hP := pow_clog_le_exp d hd 3
  push_cast at hP
  have differential_eq : (0 : ℝ) < 2 * G := by linarith
  calc (k : ℝ) ^ (Nat.clog 2 k + 1) * Real.exp (Real.log k * (1 + Real.log k / 2)) * (d * h)
      ≤ (d : ℝ) ^ (Nat.clog 2 d + 1) * Real.exp (Real.log d * (1 + Real.log d / 2)) * (2 * d ^ 2 * G) :=
        mul_le_mul (mul_le_mul hA hB (Real.exp_pos _).le (by positivity)) hC
          (mul_nonneg (by positivity) log_height_linear_family) (by positivity)
    _ = 2 * G * ((d : ℝ) ^ (Nat.clog 2 d + 3) * Real.exp (Real.log d * (1 + Real.log d / 2))) := by
        rw [show Nat.clog 2 d + 3 = (Nat.clog 2 d + 1) + 2 by ring, pow_add]
        ring
    _ ≤ 2 * G * (Real.exp ((3 + 1 + 3 / 2 * Real.log d) * Real.log d) *
          Real.exp (Real.log d * (1 + Real.log d / 2))) := by
        gcongr
    _ = 2 * G * Real.exp ((3 + 1 + 3 / 2 * Real.log d) * Real.log d +
          Real.log d * (1 + Real.log d / 2)) := by rw [Real.exp_add]
    _ ≤ 2 * G * Real.exp (100 * (1 + Real.log d) ^ 2) := by
        gcongr
        nlinarith
    _ = Real.exp (Real.log (2 * G) + 100 * (1 + Real.log d) ^ 2) := by
        rw [Real.exp_add, Real.exp_log differential_eq]
    _ ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) := Real.exp_le_exp.2 (by linarith)

theorem affine_ratio_le_exp {d : ℕ} (hd : 1 ≤ d) {G z h : ℝ} (hG : 1 ≤ G)
    (hz : 2 * Real.log (2 * G) ≤ z) (hh : h ≤ Real.exp z) :
    4 * d * h / G + 1 ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) := by
  have hne_106 : 0 < G := by linarith
  have differential_eq : (0 : ℝ) < 2 * G := by linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have e2 : Real.exp (2 * Real.log (2 * G)) = (2 * G) ^ 2 := by
    rw [two_mul (Real.log _), Real.exp_add, Real.exp_log differential_eq]
    ring
  have h_lt_176 : (2 * G) ^ 2 ≤ Real.exp z := e2 ▸ Real.exp_le_exp.2 hz
  set t := Real.exp z / (2 * G) with ht
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by
    rw [ht, le_div_iff₀ differential_eq]
    nlinarith
  have hrhs : Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G)) =
      Real.exp (100 * (1 + Real.log d) ^ 2) * t := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log differential_eq, ht]
    field_simp
  have hlhs : 4 * d * h / G + 1 ≤ (8 * d + 1) * t := by
    have h1 : 4 * d * h / G ≤ 8 * d * t := by
      rw [ht, div_le_iff₀ hne_106]
      have : 8 * (d : ℝ) * (Real.exp z / (2 * G)) * G = 4 * d * Real.exp z := by
        field_simp
        ring
      rw [this]
      nlinarith
    nlinarith
  have hd' : (d : ℝ) = Real.exp (Real.log d) := (Real.exp_log has_matrix_derivative_at_ratio).symm
  have h_loc_15676 : 8 * (d : ℝ) + 1 ≤ Real.exp (100 * (1 + Real.log d) ^ 2) := by
    have h_loc_18083 : Real.exp (100 + Real.log d) ≤ Real.exp (100 * (1 + Real.log d) ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [Real.exp_add, ← hd'] at h_loc_18083
    have := Real.add_one_le_exp (100 : ℝ)
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  rw [hrhs]
  exact hlhs.trans (mul_le_mul_of_nonneg_right h_loc_15676 (by linarith))

theorem auxiliary_index_card_le {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n) {l H : ℝ} (hl : 0 ≤ l) (hH : 1 ≤ H)
    (h_le_1026 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l)) :
    3 * Real.log (2 * (32 * (d : ℝ) ^ (Nat.clog 2 d + 3) * Real.exp l * H)) ≤
      40 * (n : ℝ) ^ 3 * ((1 + Real.log d) ^ 2 + l) := by
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  have hc := clog_two_le_log_bound d hd
  have hN : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  have exh_100 : Real.log (2 * (32 * (d : ℝ) ^ (Nat.clog 2 d + 3) * Real.exp l * H)) =
      6 * Real.log 2 + ((Nat.clog 2 d : ℝ) + 3) * Real.log d + l + Real.log H := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_exp, h32]
    push_cast
    ring
  rw [exh_100]
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  set N := (n : ℝ) ^ 3
  have p1 : Real.log d ≤ N * Real.log d := by nlinarith
  have p2 : Real.log d ^ 2 ≤ N * Real.log d ^ 2 := by nlinarith [sq_nonneg (Real.log d)]
  have projection_eq_of_bracket_eq_zero : l ≤ N * l := by nlinarith
  have transpose_mul_form_eq_form_mul : (Nat.clog 2 d : ℝ) * Real.log d ≤ (1 + 3 / 2 * Real.log d) * Real.log d :=
    mul_le_mul_of_nonneg_right hc hL
  have closed_pair_orbit_bound : N * Real.log 2 ≤ 7 / 10 * N := by nlinarith
  nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1.local_factor_prime_data_condition
