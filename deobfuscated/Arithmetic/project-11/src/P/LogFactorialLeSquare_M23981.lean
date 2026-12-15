import P.FinitePlaceEvalBound_M76405
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.SubmoduleEstimates
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem selected_minor_vanishing_transfer {R k : ℕ} {L : Fin R → Fin n → K} {om mem_domain_of_image_mem : Fin (n.choose k) → K} :
    mem_domain_of_image_mem ∈ exterior_coordinate_subspace L om ↔
      ∀ J : Fin k → Fin R, selected_row_minors L J ⬝ᵥ om = 0 → selected_row_minors L J ⬝ᵥ mem_domain_of_image_mem = 0 := Iff.rfl

theorem local_product_of_group_action {G : Type} [Fintype G] [DecidableEq G]
    (h_loc_384 : InfinitePlace K → G) (T : Finset (FinitePlace K)) (pol_113 : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (finite_index_system_data v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => h_loc_384 w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => pol_113 v = γ), finite_index_system_data v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => h_loc_384 w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => pol_113 v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ finite_index_system_data v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, finite_index_system_data v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, finite_index_system_data v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => h_loc_384 w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => pol_113 v = γ), finite_index_system_data v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => h_loc_384 w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => pol_113 v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]

theorem initial_product_mul_le {k : ℕ} {lam : Fin n → ℝ} (homogeneous_pred : ∀ j, 0 < lam j) (hmono : Monotone lam)
    (hk : k < n) (val_151 : 1 ≤ k) {I : Fin (n.choose k)} (hI : I ≠ distinguished_subset_index n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (subset_index_embedding n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (subset_index_embedding n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (subset_index_embedding n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (homogeneous_pred _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using index_le_strict_mono_apply (strict_mono_subset_index_embedding I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (subset_index_embedding n k I last) :=
    hmono (Fin.le_def.mpr (last_index_ge_of_ne_initial hk.le val_151 hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (subset_index_embedding n k I b)) * lam (subset_index_embedding n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (homogeneous_pred _).le
          (Finset.prod_nonneg fun b _ => (homogeneous_pred _).le)) (homogeneous_pred _).le
    _ = _ := by ring

theorem log_choose_le (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _

theorem log_factorial_four_pow_le (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)

theorem log_factorial_le_square_1 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (log_factorial_four_pow_le m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))

theorem place_weight_comparison {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (h_ne_zero_406 : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have wed_100 : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (h_ne_zero_406 v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => wed_100 v) hQ) (Finset.prod_nonneg fun v _ => wed_100 v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)

theorem normalized_inverse_estimate_1 {k d R₁ R₂ : ℕ} {relativeLogHeight_1 h_arg_10984 Θ Δ D ExtendedAuxiliaryPolynomialBounds has_normalized_inverse_data ρ h_loc_20432 M c₂ ConvexCoordinateChart field_tower_derivation_property_of_uniformity : ℝ}
    (h_mem_1283 : 0 < relativeLogHeight_1) (h_le_3979 : 0 < field_tower_derivation_property_of_uniformity) (h_loc_13343 : 0 < ExtendedAuxiliaryPolynomialBounds) (h_le_2249 : 0 < has_normalized_inverse_data) (h_lt_505 : 0 ≤ ρ)
    (h_loc_3103 : 0 ≤ h_loc_20432) (first_period_eq : 0 < M) (hc₂ : 0 < c₂) (h_loc_18780 : 0 < ConvexCoordinateChart) (h_le_3767 : 0 ≤ Θ) (hD0 : 0 ≤ D)
    (hrel : relativeLogHeight_1 ≤ h_arg_10984) (hΘ : h_arg_10984 ≤ Θ * (c₂ ^ d * relativeLogHeight_1) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (ConvexCoordinateChart ^ d) ^ R₂) (h_loc_3471 : D ^ k * Δ * Θ ≤ ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d * ρ ^ d * h_loc_20432 ^ k)
    (hM : h_loc_20432 ≤ M) (hρ : ρ * field_tower_derivation_property_of_uniformity ≤ 1) :
    Real.log relativeLogHeight_1 + d * Real.log field_tower_derivation_property_of_uniformity ≤ d * Real.log ExtendedAuxiliaryPolynomialBounds + d * Real.log has_normalized_inverse_data + k * Real.log M +
      R₁ * (d * Real.log c₂ + Real.log relativeLogHeight_1) + k * (R₂ * (d * Real.log ConvexCoordinateChart)) := by
  have hq₁ : 0 < (c₂ ^ d * relativeLogHeight_1) ^ R₁ := by positivity
  have hq₂ : 0 < (ConvexCoordinateChart ^ d) ^ R₂ := by positivity
  have h1 : relativeLogHeight_1 ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * relativeLogHeight_1) ^ R₁ * ((ConvexCoordinateChart ^ d) ^ R₂) ^ k := by
    have bounded_field_representation_one : (1 : ℝ) ≤ Δ * (D * (ConvexCoordinateChart ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc relativeLogHeight_1 ≤ Θ * (c₂ ^ d * relativeLogHeight_1) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * relativeLogHeight_1) ^ R₁ * (Δ * (D * (ConvexCoordinateChart ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg h_le_3767 hq₁.le) bounded_field_representation_one
      _ = _ := by ring
  have h2 : relativeLogHeight_1 ≤ (ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeight_1) ^ R₁ *
      ((ConvexCoordinateChart ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h_loc_3471.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_loc_3103 hM k) (by positivity)
  have h3 : relativeLogHeight_1 * field_tower_derivation_property_of_uniformity ^ d ≤
      ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d * M ^ k * (c₂ ^ d * relativeLogHeight_1) ^ R₁ * ((ConvexCoordinateChart ^ d) ^ R₂) ^ k := by
    calc relativeLogHeight_1 * field_tower_derivation_property_of_uniformity ^ d ≤ (ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeight_1) ^ R₁ *
          ((ConvexCoordinateChart ^ d) ^ R₂) ^ k * field_tower_derivation_property_of_uniformity ^ d := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d * M ^ k * (c₂ ^ d * relativeLogHeight_1) ^ R₁ * ((ConvexCoordinateChart ^ d) ^ R₂) ^ k) *
          (ρ * field_tower_derivation_property_of_uniformity) ^ d := by ring
      _ ≤ (ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d * M ^ k * (c₂ ^ d * relativeLogHeight_1) ^ R₁ * ((ConvexCoordinateChart ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg h_lt_505 h_le_3979.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : relativeLogHeight_1 ≠ 0) (by positivity : field_tower_derivation_property_of_uniformity ^ d ≠ 0),
    Real.log_mul (by positivity : ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d * M ^ k * (c₂ ^ d * relativeLogHeight_1) ^ R₁ ≠ 0)
      (by positivity : ((ConvexCoordinateChart ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * relativeLogHeight_1) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : ExtendedAuxiliaryPolynomialBounds ^ d * has_normalized_inverse_data ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : ExtendedAuxiliaryPolynomialBounds ^ d ≠ 0) (by positivity : has_normalized_inverse_data ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : relativeLogHeight_1 ≠ 0), Real.log_pow] at h4
  linarith

theorem log_factorial_height_bound_1 {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have exists_bounded_lattice_generators_1 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h_loc_23878 : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have spe_100 : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have finite_prime_condition_of_max_valuation_diff : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := log_choose_le n k
  have h_le_5460 : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have map_ring_bifiltration_exp_mul_exp : Real.log n.factorial ≤ (n : ℝ) ^ 2 := log_factorial_le_square_1 n
  have h_le_390 : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans map_ring_bifiltration_exp_mul_exp
  have h_le_1653 : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have bracket_eq_zero_of_fixed : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have h_le_4430 : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have lie_bracket_matrix_intertwine : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (log_factorial_four_pow_le _).trans (mul_le_mul bracket_eq_zero_of_fixed h_le_4430 (Real.log_natCast_nonneg _) (by linarith))
  have bracket_map_of_fixed_vector : (k : ℝ) ≤ n := by exact_mod_cast hk
  have trace_matrix_mul_vec_eq_zero : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have evr_100 : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 := mul_le_mul bracket_map_of_fixed_vector map_ring_bifiltration_exp_mul_exp h_le_390 ha0
  have blm_100 : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right bracket_map_of_fixed_vector hh₁
  have def_100 : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul bracket_eq_zero_of_fixed (add_le_add f2 blm_100) (add_nonneg h_le_1653 (mul_nonneg matrix_comparison_of_local_data hh₁)) (by linarith)
  have par_102 : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul trace_matrix_mul_vec_eq_zero (add_le_add (add_le_add f1 f2) blm_100)
      (add_nonneg (add_nonneg h_le_5460 h_le_1653) (mul_nonneg matrix_comparison_of_local_data hh₁)) (by linarith)
  have auxiliary_height_bound : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul bracket_map_of_fixed_vector (mul_le_mul_of_nonneg_left (add_le_add map_ring_bifiltration_exp_mul_exp le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg h_le_390 (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy field_condition_of_dehomogenization_1 hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr field_condition_of_dehomogenization_1 hy (by linarith)) hza hz (by positivity)
  have map_zeta_ratio_inv_action : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have determinant_product_equations_of_fintype : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have unit_equation_ratio_height_le : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one mem_base_of_mem_dvr_localizations ha0 map_zeta_ratio_inv_action
  have dot_product_singleton_words := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one mem_base_of_mem_dvr_localizations (by positivity) determinant_product_equations_of_fintype
  have ad_cube_apply_eq_ad_apply := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one mem_base_of_mem_dvr_localizations (by positivity) unit_equation_ratio_height_le
  have number_field_polynomial_data_2 := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 map_zeta_ratio_inv_action
  have core_condition_22 := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) determinant_product_equations_of_fintype
  have linear_independence_eq := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one mem_base_of_mem_dvr_localizations ha0 map_zeta_ratio_inv_action
  have analytic_compatibility := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one mem_base_of_mem_dvr_localizations
    (by positivity) determinant_product_equations_of_fintype
  have number_field_eq := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one mem_base_of_mem_dvr_localizations
    (by positivity) unit_equation_ratio_height_le
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have h_le_1907 := mul_le_mul_of_nonneg_right number_field_polynomial_data_2 hh₁
  have h_loc_20933 := mul_le_mul_of_nonneg_right linear_independence_eq hh₁
  have h_le_2842 := mul_le_mul_of_nonneg_right analytic_compatibility hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have h_loc_15897 : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, h_loc_15897, hm1, h_le_1907, h_loc_20933, h_le_2842, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, analytic_compatibility, number_field_eq, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, lie_bracket_matrix_intertwine]

end ExplicitBounds_1.EffectiveSubspace_1.SubmoduleEstimates
