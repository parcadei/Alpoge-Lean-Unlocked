module

public import P.LogNatTwoPow_M46973
public import P.IntegrableIndicatorInvIoc_M45220
public import P.ResidueConditionMono_M52460
public import P.InvariantApproximationCastEq_M92972

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

private theorem div_two_lt_pow_two {n a : ℕ} (h : a < 2 ^ (n + 1)) : a / 2 < 2 ^ n := by
  rw [pow_succ] at h
  generalize 2 ^ n = N at h ⊢
  omega

private theorem double_add_bit_lt_pow {n a b : ℕ} (h : a < 2 ^ n) (hb : b ≤ 1) : 2 * a + b < 2 ^ (n + 1) := by
  rw [pow_succ]
  generalize 2 ^ n = N at h ⊢
  omega

private theorem fin_div_two_lt_pow {n : ℕ} (l : Fin (2 ^ (n + 1))) : l.val / 2 < 2 ^ n := div_two_lt_pow_two l.isLt

private theorem base_two_mul_lt_one {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val < 2 ^ (n + 1) := double_add_bit_lt_pow (b := 0) i.isLt (by norm_num)

private theorem odd_index_lt_pow_two {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val + 1 < 2 ^ (n + 1) := double_add_bit_lt_pow i.isLt le_rfl

private def dyadic_split_equiv (σ : Type) (n : ℕ) : σ × Fin (2 ^ (n + 1)) ≃ (σ × Fin (2 ^ n)) ⊕ (σ × Fin (2 ^ n)) where
  toFun x := if x.2.val % 2 = 0 then Sum.inl (x.1, ⟨x.2.val / 2, fin_div_two_lt_pow x.2⟩)
    else Sum.inr (x.1, ⟨x.2.val / 2, fin_div_two_lt_pow x.2⟩)
  invFun := Sum.elim (fun y => (y.1, ⟨2 * y.2.val, base_two_mul_lt_one y.2⟩))
    (fun y => (y.1, ⟨2 * y.2.val + 1, odd_index_lt_pow_two y.2⟩))
  left_inv := by
    rintro ⟨a, l⟩
    by_cases hl : l.val % 2 = 0
    · simp only [hl, ite_true, Sum.elim_inl]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
    · simp only [hl, ite_false, Sum.elim_inr]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
  right_inv := by
    rintro (⟨a, i⟩ | ⟨a, i⟩)
    · have h1 : (2 * i.val) % 2 = 0 := by omega
      simp only [Sum.elim_inl, h1, ite_true]
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by simp only; omega)))
    · have h1 : ¬ (2 * i.val + 1) % 2 = 0 := by omega
      simp only [Sum.elim_inr, h1, ite_false]
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp only; omega)))

private def prod_fin_one_equiv (σ : Type) : σ × Fin (2 ^ 0) ≃ σ where
  toFun := Prod.fst
  invFun x := (x, ⟨0, by norm_num⟩)
  left_inv := by
    rintro ⟨a, l⟩
    exact Prod.ext rfl (Fin.ext (by have := l.isLt; simp only [pow_zero] at this ⊢; omega))
  right_inv := fun _ => rfl

private theorem two_mul_min_half (a b : ℝ≥0) : 2 * min (min 1 (a - b)) (1 / 2) = min 1 (2 * a - 2 * b) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem two_mul_sub_half (a b : ℝ≥0) : 2 * (min 1 (a - b) - 1 / 2) = min 1 (2 * a - (2 * b + 1)) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div, NNReal.coe_add]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem dyadic_root_family_succ {σ : Type} (P : σ → RootEnumerationCertificate) (n : ℕ) :
    (fun a => double_root_certificate (dyadic_root_family n P) (dyadic_split_equiv σ n a)) = dyadic_root_family (n + 1) P := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hp : (2 : ℝ≥0) ^ (n + 1) * P x j k = 2 * ((2 : ℝ≥0) ^ n * P x j k) := by ring
  by_cases hl : l.val % 2 = 0
  · have e1 : l.val = 2 * (l.val / 2) := by omega
    have exc_100 : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by push_cast; ring
    simp only [dyadic_split_equiv, Equiv.coe_fn_mk, hl, ite_true, double_root_certificate, Sum.elim_inl, scale_root_certificates_2, scale_root_certificates_1, dyadic_root_family]
    rw [hp, exc_100]
    exact two_mul_min_half _ _
  · have e1 : l.val = 2 * (l.val / 2) + 1 := by omega
    have exc_100 : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) + 1 : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by push_cast; ring
    simp only [dyadic_split_equiv, Equiv.coe_fn_mk, hl, ite_false, double_root_certificate, Sum.elim_inr, scale_root_certificates_2, scale_root_certificates, dyadic_root_family]
    rw [hp, exc_100]
    exact two_mul_sub_half _ _

private theorem dyadic_root_family_zero {σ : Type} {P : σ → RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : ∀ α, (P α).AffineRelationSystem m k₀ k₁) :
    dyadic_root_family 0 P = fun a => P (prod_fin_one_equiv σ a) := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hl : (l : ℕ) = 0 := by have := l.isLt; simp only [pow_zero] at this; omega
  simp only [dyadic_root_family, pow_zero, one_mul, hl, Nat.cast_zero, tsub_zero, prod_fin_one_equiv, Equiv.coe_fn_mk]
  exact min_eq_right ((hP x).2.1 j k)

private theorem pow_finrank_mul_le_place_prod {X B : ℝ} {n h₀ : ℕ} (hn : n ≤ h₀) (hB : 0 ≤ B) (h : 2 ^ h₀ * X ≤ B) :
    2 ^ n * X ≤ B := by
  rcases le_total 0 X with hX | hX
  · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hX) h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hX) hB

theorem exists_modular_scale_bound : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate} {D R o ε S S₁ hle_112 : ℝ} (e j h₀ : ℕ),
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AffineRelationSystem m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + hle_112) ≤ S₁ / 8 → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j * h₀ ≤ e →
    ∀ s : RationalBoxApproximation w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (dyadic_root_family h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + hle_112))
          (2 ^ h₀ * (o + 70 * hle_112)) (2 ^ h₀ * (ε + 4 * o₁ sc)),
        ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (dyadic_root_family h₀ P)) s'.y lo (U - 30 * h₀ * Real.log sc.T) (2 ^ h₀ * (δ + 4 * o₁ sc)) := by
  obtain ⟨c, hc⟩ := exists_uniform_modular_scale_bound
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ h_loc_6297 h_lt_1193 P D R o ε S S₁ hle_112 e j h₀ hT hce hSup h_loc_852 bounded_integral_weighted_coeff h_lt_176 coordinate_height_bound_one h_loc_6865 h_loc_4634
    hS1 hsq hS h_arg_9897 hD dedekind_valuation hlo h_loc_6987 h_cont_80 hUT h_le_8852 hj1 hj2 h_le_6828 s
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_2695 : (10 : ℝ) ^ 9 ≤ S₁ := h_loc_4634.power_lower_bound
  have h_loc_11288 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) h_loc_2695
  have h_loc_13248 : (0 : ℝ) < S₁ := by linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg h_loc_11288
  have h_le_1985 : (100 : ℝ) ≤ S := h_loc_4634.bound_refl
  have h_lt_1189 : (0 : ℝ) < S := by linarith
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hδr : 0 ≤ hle_112 := le_trans (by positivity) h_loc_4634.inv_scale_le
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_nonneg adj_101 _
  have hK : 0 ≤ 50 * S₁ ^ 6 * Real.log S := by positivity
  have h_loc_8439 : (0 : ℝ) ≤ z := by linarith
  have hcz : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) h_loc_8439
  have hA : ∀ n n' : ℕ, n ≤ n' → 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ ≤
      5000 * Real.sqrt (2 ^ n' * Fintype.card σ * z) * Real.log S₁ := by
    intro n n' hnn
    have h1 : (2 : ℝ) ^ n * Fintype.card σ * z ≤ 2 ^ n' * Fintype.card σ * z := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnn) hcz
    have h2 := Real.sqrt_le_sqrt h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hL
  have h_ne_zero_861 : ∀ n : ℕ, 0 ≤ 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ := fun n => by
    positivity
  have key : ∀ n : ℕ, n ≤ h₀ → ∀ k : ℕ, k = e - 2 * j * n →
      ∃ s' : RationalBoxApproximation w sc h η (dyadic_root_family n P) (fun _ => 2 ^ k)
          (2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S))
          (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + hle_112))
          (2 ^ n * o + (2 ^ n - 1) * (70 * hle_112)) (2 ^ n * ε + (2 ^ n - 1) * (4 * o₁ sc)),
        ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (dyadic_root_family n P)) s'.y lo (U - 30 * n * Real.log sc.T)
            (2 ^ n * δ + (2 ^ n - 1) * (4 * o₁ sc)) := by
    intro n
    induction n with
    | zero =>
      intro _ k hk
      obtain rfl : k = e := by simpa using hk
      rw [dyadic_root_family_zero h_loc_852]
      obtain ⟨s₁, hs₁⟩ := ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.rational_box_reindex (prod_fin_one_equiv σ) s
      obtain ⟨s₂, hs₂⟩ := RationalBoxApproximation.mono (D' := 2 ^ 0 * D + (2 ^ 0 - 1) * (50 * S₁ ^ 6 * Real.log S))
        (R' := 2 ^ 0 * R + (2 ^ 0 - 1) * (5000 * Real.sqrt (2 ^ 0 * Fintype.card σ * z) * Real.log S₁ + hle_112))
        (o' := 2 ^ 0 * o + (2 ^ 0 - 1) * (70 * hle_112)) (ε' := 2 ^ 0 * ε + (2 ^ 0 - 1) * (4 * o₁ sc))
        (by simp) (by simp) (by simp) (by simp) s₁
      refine ⟨s₂, fun δ hδ => ?_⟩
      rw [hs₂]
      exact residue_condition_mono (by simp) (by simp) (hs₁ lo U δ hδ)
    | succ n ih =>
      intro hn k hk
      have hn' : n ≤ h₀ := Nat.le_of_succ_le hn
      obtain ⟨exists_unit_intertwiner_2, hsn⟩ := ih hn' (e - 2 * j * n) rfl
      obtain rfl : k = e - 2 * j * n - 2 * j := by rw [hk, Nat.sub_sub, mul_add, mul_one]
      have hmul : 2 * j * n + 2 * j ≤ e := by
        have := (Nat.mul_le_mul_left (2 * j) hn).trans h_le_6828
        rwa [mul_add, mul_one] at this
      have hpn : (2 : ℝ) ^ n ≤ 2 ^ h₀ := pow_le_pow_right₀ (by norm_num) hn'
      have h_loc_19703 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have h_loc_12631 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
      have h_loc_5770 : ((n + 1 : ℕ) : ℝ) ≤ h₀ := by exact_mod_cast hn
      have hcard : ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) = 2 ^ n * Fintype.card σ := by
        rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have h_loc_25213 : 0 ≤ 30 * (n : ℝ) * Real.log sc.T := by positivity
      have h_loc_23070 : finite_ball_condition w sc h η m k₀ k₁ lo (U - 30 * n * Real.log sc.T + 30 * Real.log sc.T) zc :=
        finite_ball_condition.mono (by linarith) hSup
      have h_le_7369 : zc ≤ Real.log ((2 ^ (e - 2 * j * n - 2 * j) : ℕ) : ℝ) := by
        refine bounded_integral_weighted_coeff.trans (Real.log_le_log (by positivity) ?_)
        have hle : e - 2 * j * h₀ ≤ e - 2 * j * n - 2 * j := by
          rw [Nat.sub_sub]
          exact Nat.sub_le_sub_left (by have := Nat.mul_le_mul_left (2 * j) hn; rwa [mul_add, mul_one] at this) e
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
      have h_loc_16700 : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 ≤ z :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le e _)
          (Real.log_nonneg (by norm_num))) h_lt_176
      have h_loc_24674 : (2 : ℝ) ^ n * ((Fintype.card σ : ℝ) * z) ≤ 2 ^ h₀ * ((Fintype.card σ : ℝ) * z) :=
        mul_le_mul_of_nonneg_right hpn hcz
      have h_loc_22573 : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
        rw [hcard]
        rw [pow_succ] at h_loc_6865
        linarith
      have h_le_8819 : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ S₁ := by
        rw [hcard]
        rw [pow_succ] at hS1
        linarith
      have h_le_7944 : 10 ^ 5 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ ≤ S₁ := by
        rw [hcard]
        have h1 := hA n h₀ hn'
        have h2 : 0 ≤ 10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1) := by positivity
        have h3 := mul_le_mul_of_nonneg_right h_loc_12631 h2
        linarith
      have h_loc_5131 : 2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + hle_112)
          ≤ S₁ / 8 := by
        have h1 := hA n h₀ hn'
        have h2 := h_ne_zero_861 n
        have h3 : 2 ^ n * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + hle_112) ≤ S₁ / 8 :=
          pow_finrank_mul_le_place_prod hn' (by positivity) h_le_8852
        have h4 : (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + hle_112) ≤
            2 ^ n * (5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + hle_112) := by
          have := mul_le_mul_of_nonneg_left (add_le_add_right h1 hle_112) (by positivity : (0 : ℝ) ≤ 2 ^ n)
          linarith
        linarith
      have h_exists_127 : 2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := by
        have h3 : 2 ^ n * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := pow_finrank_mul_le_place_prod hn' (by positivity) hD
        linarith
      have h_loc_11576 : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 + 60 * Real.log sc.T ≤
          U - 30 * n * Real.log sc.T := by
        have h1 : ((e - 2 * j * n : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e _
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        have h3 : (n : ℝ) ≤ h₀ := by exact_mod_cast hn'
        have h4 := mul_le_mul_of_nonneg_right h3 h_loc_3903
        linarith
      have h_le_5151 : lo + (c + 30) * Real.log sc.T ≤ U - 30 * n * Real.log sc.T - 30 * Real.log sc.T := by
        have h4 := mul_le_mul_of_nonneg_right h_loc_5770 h_loc_3903
        push_cast at h4
        linarith
      have h_le_2377 : U - 30 * n * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      have h_le_1894 : 2 * j ≤ e - 2 * j * n := Nat.le_sub_of_add_le (by rw [add_comm]; exact hmul)
      have h_loc_5199 : 1 ≤ Fintype.card (σ × Fin (2 ^ n)) := by
        rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos h_cont_80 (Nat.two_pow_pos _)
      obtain ⟨s₁, -, hs₁⟩ := hc (U := U - 30 * n * Real.log sc.T) (e - 2 * j * n) j hT hce h_loc_23070
        (dyadic_root_affine_relation n h_loc_852) h_le_7369 h_loc_16700 coordinate_height_bound_one h_loc_22573 h_loc_4634 h_le_8819 h_le_7944 hS h_loc_5131 h_exists_127 h_loc_11576 h_le_5151 h_loc_6987 h_loc_5199 h_le_2377 hj1 hj2 h_le_1894 exists_unit_intertwiner_2
      obtain ⟨s₂, hs₂⟩ := ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.rational_box_reindex (dyadic_split_equiv σ n) s₁
      rw [← dyadic_root_family_succ P n]
      have h_loc_14013 : 2 * (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + hle_112))
          + 5000 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ + hle_112 ≤
          2 ^ (n + 1) * R + (2 ^ (n + 1) - 1) *
            (5000 * Real.sqrt (2 ^ (n + 1) * Fintype.card σ * z) * Real.log S₁ + hle_112) := by
        rw [hcard]
        have h1 := hA n (n + 1) (Nat.le_succ n)
        have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; linarith
        have h3 := mul_le_mul_of_nonneg_left (add_le_add_right h1 hle_112) h2
        rw [pow_succ] at h3 ⊢
        linarith
      obtain ⟨s₃, hs₃⟩ := RationalBoxApproximation.mono (D' := 2 ^ (n + 1) * D + (2 ^ (n + 1) - 1) * (50 * S₁ ^ 6 * Real.log S))
        (o' := 2 ^ (n + 1) * o + (2 ^ (n + 1) - 1) * (70 * hle_112))
        (ε' := 2 ^ (n + 1) * ε + (2 ^ (n + 1) - 1) * (4 * o₁ sc))
        (le_of_eq (by rw [pow_succ]; ring)) h_loc_14013 (le_of_eq (by rw [pow_succ]; ring))
        (le_of_eq (by rw [pow_succ]; ring)) s₂
      refine ⟨s₃, fun δ hδ => ?_⟩
      rw [hs₃]
      exact residue_condition_mono (le_of_eq (by push_cast; ring)) (le_of_eq (by rw [pow_succ]; ring))
        (hs₂ lo _ _ (hs₁ _ (hsn δ hδ)))
  obtain ⟨sf, finite_place_sum_of_projective_image⟩ := key h₀ le_rfl (e - 2 * j * h₀) rfl
  have h_loc_12631 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨sg, hsg⟩ := RationalBoxApproximation.mono
    (D' := 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
    (R' := 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + hle_112))
    (o' := 2 ^ h₀ * (o + 70 * hle_112)) (ε' := 2 ^ h₀ * (ε + 4 * o₁ sc))
    (by linarith) (by linarith [h_ne_zero_861 h₀]) (by linarith) (by linarith) sf
  refine ⟨sg, fun δ hδ => ?_⟩
  rw [hsg]
  exact residue_condition_mono le_rfl (by linarith) (finite_place_sum_of_projective_image δ hδ)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction
