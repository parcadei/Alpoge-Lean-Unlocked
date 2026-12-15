module
public import P.ExistsInvariantLeftIdentity_M93393

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness

def height_cutoff (H : ℝ) : ℕ := ⌈Real.exp H⌉₊

def logarithmic_height_cutoff (H : ℝ) (W : ℕ) : ℕ := ⌊Real.exp (H / W)⌋₊ + 1

theorem le_one_of_log_nonpos {y : ℝ} (hy : 0 < y) (h : Real.log y ≤ 0) : y ≤ 1 := by
  rw [← Real.exp_log hy]; exact Real.exp_le_one_iff.mpr h

theorem exp_add_one_le_exp_succ_1 {t : ℝ} (ht : 0 ≤ t) : Real.exp t + 1 ≤ Real.exp (t + 1) := by
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [Real.exp_add]; nlinarith

theorem rounded_exp_bounds {H : ℝ} (hH : 0 ≤ H) :
    1 ≤ height_cutoff H ∧ Real.exp H ≤ height_cutoff H ∧ Real.log (height_cutoff H) ≤ H + 1 := by
  have h1 : 1 ≤ Real.exp H := Real.one_le_exp hH
  have hle : Real.exp H ≤ height_cutoff H := Nat.le_ceil _
  have hlt : (height_cutoff H : ℝ) < Real.exp H + 1 := Nat.ceil_lt_add_one (Real.exp_pos H).le
  have hpos : (0 : ℝ) < height_cutoff H := by linarith
  refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ height_cutoff H), hle, ?_⟩
  rw [Real.log_le_iff_le_exp hpos]
  linarith [exp_add_one_le_exp_succ_1 hH]

theorem scaled_exp_bounds {H : ℝ} {W : ℕ} (hH : 0 ≤ H) (hW : 0 < W) :
    2 ≤ logarithmic_height_cutoff H W ∧ H / W < Real.log (logarithmic_height_cutoff H W) ∧ Real.log (logarithmic_height_cutoff H W) ≤ H / W + 1 := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have ht : 0 ≤ H / W := div_nonneg hH hW'.le
  have h1 : 1 ≤ Real.exp (H / W) := Real.one_le_exp ht
  have hfl : 1 ≤ ⌊Real.exp (H / W)⌋₊ := Nat.le_floor (by simpa using h1)
  have hlt : Real.exp (H / W) < logarithmic_height_cutoff H W := by
    unfold logarithmic_height_cutoff; push_cast; exact Nat.lt_floor_add_one _
  have hle : (logarithmic_height_cutoff H W : ℝ) ≤ Real.exp (H / W) + 1 := by
    unfold logarithmic_height_cutoff; push_cast; linarith [Nat.floor_le (Real.exp_pos (H / W)).le]
  have hpos : (0 : ℝ) < logarithmic_height_cutoff H W := by linarith
  refine ⟨by unfold logarithmic_height_cutoff; omega, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt hpos]; exact hlt
  · rw [Real.log_le_iff_le_exp hpos]; linarith [exp_add_one_le_exp_succ_1 ht]

theorem log_height_inv_nat_cast {N : ℕ} (hN : 1 ≤ N) :
    Height.logHeight₁ ((N : ℚ)⁻¹) = Real.log N := by
  rw [Height.logHeight₁_inv, Rat.logHeight₁_eq_log_max]
  simp [max_eq_left hN]

theorem norm_map_inv_nat {L : Type} [Field L] (τ : L →+* ℂ) (N : ℕ) :
    ‖τ (((N : ℚ)⁻¹ : ℚ) : L)‖ = (N : ℝ)⁻¹ := by
  rw [map_ratCast]; simp

theorem embedding_norm_inverse_bounds {L : Type} [Field L] (τ : L →+* ℂ) {H : ℝ} {x y : L} (hxy : x * y = 1)
    (hx : ‖τ x‖ ≤ Real.exp H) (hy : ‖τ y‖ ≤ Real.exp H) :
    0 < ‖τ x‖ ∧ ‖τ y‖ = ‖τ x‖⁻¹ ∧ Real.log ‖τ x‖ ≤ H ∧ -Real.log ‖τ x‖ ≤ H := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hpos : 0 < ‖τ x‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr hx0)
  have height_bound_prod : ‖τ x‖ * ‖τ y‖ = 1 := by rw [← norm_mul, ← map_mul, hxy, map_one, norm_one]
  have hinv : ‖τ y‖ = ‖τ x‖⁻¹ := eq_inv_of_mul_eq_one_right height_bound_prod
  refine ⟨hpos, hinv, (Real.log_le_iff_le_exp hpos).mpr hx, ?_⟩
  rw [← Real.log_inv, ← hinv]
  exact (Real.log_le_iff_le_exp (by rw [hinv]; positivity)).mpr hy

theorem number_field_integral_estimate_3 : integral_basis_condition_3 := by
  intro hR Φ s W D₀ l L _ _ x inv ξ φ τ H hW hH hx
  obtain ⟨hN1, h_loc_10798, h_arg_6676⟩ := rounded_exp_bounds hH
  obtain ⟨hM2, h_le_1913, h_le_5587⟩ := scaled_exp_bounds hH hW
  have h_le_1119 : (0 : ℝ) < height_cutoff H := by exact_mod_cast (by omega : 0 < height_cutoff H)
  have h_lt_1269 : (0 : ℝ) < logarithmic_height_cutoff H W := by exact_mod_cast (by omega : 0 < logarithmic_height_cutoff H W)
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have homogeneous_pred : H < W * Real.log (logarithmic_height_cutoff H W) := by
    have := (div_lt_iff₀ hWr).mp h_le_1913; linarith
  have h_le_4621 : H / W ≤ H := div_le_self hH (by exact_mod_cast hW)
  have hb := fun a => embedding_norm_inverse_bounds τ (hx a).1 (hx a).2 (hx (inv a)).2
  choose e he using fun i => hR (-Real.log ‖τ (x (ξ i))‖) (Real.log (logarithmic_height_cutoff H W)) H W hW
    (abs_le.mpr ⟨by linarith [(hb (ξ i)).2.2.1], by linarith [(hb (ξ i)).2.2.2]⟩) homogeneous_pred
  have key : ∀ (k : ℤ) (z : L), ‖τ ((((logarithmic_height_cutoff H W : ℚ)⁻¹ : ℚ) : L) ^ k * z)‖ =
      ((logarithmic_height_cutoff H W : ℝ)⁻¹) ^ k * ‖τ z‖ := by
    intro k z; rw [map_mul, map_zpow₀, norm_mul, norm_zpow, norm_map_inv_nat]
  have h_loc_24795 : ∀ (k : ℤ) (t : ℝ), 0 < t →
      Real.log (((logarithmic_height_cutoff H W : ℝ)⁻¹) ^ k * t) = -(k * Real.log (logarithmic_height_cutoff H W)) + Real.log t := by
    intro k t ht
    rw [Real.log_mul (by positivity) ht.ne', Real.log_zpow, Real.log_inv]; ring
  refine ⟨(logarithmic_height_cutoff H W : ℚ)⁻¹, (height_cutoff H : ℚ)⁻¹, e, by positivity, by positivity, ?_, ?_,
    fun i => (he i).1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [log_height_inv_nat_cast (by omega)]; linarith
  · rw [log_height_inv_nat_cast hN1]; linarith
  · intro a
    rw [map_mul, norm_mul, norm_map_inv_nat, inv_mul_le_iff₀ h_le_1119, mul_one]
    exact (hx a).2.trans h_loc_10798
  · rw [norm_map_inv_nat]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
  · rw [norm_map_inv_nat]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ logarithmic_height_cutoff H W))
  · intro i
    obtain ⟨hpos, hinv, -, -⟩ := hb (ξ i)
    obtain ⟨-, h1, h2⟩ := he i
    constructor
    · rw [key]
      apply le_one_of_log_nonpos (by rw [hinv]; positivity)
      rw [h_loc_24795 _ _ (by rw [hinv]; positivity), hinv, Real.log_inv]
      push_cast; linarith
    · rw [mul_comm, key]
      apply le_one_of_log_nonpos (by positivity)
      rw [h_loc_24795 _ _ hpos]
      push_cast; linarith
  · obtain ⟨hpos, -, -, -⟩ := hb φ
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, norm_div, norm_mul, norm_pow, norm_pow, norm_pow,
      norm_map_inv_nat, norm_map_inv_nat,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv]
    have h1 : (D₀ : ℝ) * Real.log (height_cutoff H) ≤ D₀ * (H + 1) :=
      mul_le_mul_of_nonneg_left h_arg_6676 (Nat.cast_nonneg _)
    have h2 : (W : ℝ) * Real.log (logarithmic_height_cutoff H W) ≤ H + W := by
      have := mul_le_mul_of_nonneg_left h_le_5587 hWr.le
      rwa [mul_add, mul_div_cancel₀ _ hWr.ne', mul_one] at this
    linarith

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
