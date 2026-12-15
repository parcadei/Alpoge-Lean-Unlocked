module
public import P.SmoothHomogeneousPresentation_M40442
public import P.FamilyBoundComponent_M59124
public import P.SevenLeScale_M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicWeights_1.MeasureMass

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private def fourfold_ultrascale (sc : RationalUltrascale) (hG : 4 * sc.T ≤ sc.G) (he : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹)
    (hτ : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ 6)⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := sc.log_bound_eq.trans (by linarith [sc.hundred_le_thirtieth_power])
  hundred_le_thirtieth_power := by linarith [sc.hundred_le_thirtieth_power]
  cubic_splitting_bound := hG
  ramification_index_pos := by have := sc.hundred_le_thirtieth_power; positivity
  linear_count_le_log_cube := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.hundred_le_thirtieth_power]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by norm_num))
  tau_pos := sc.tau_pos
  tau_eq_1 := hτ
  bound_trans_eq := by
    have hne_106 : 0 ≤ sc.G := by linarith [sc.hundred_le_thirtieth_power, sc.cubic_splitting_bound]
    refine le_trans (pow_le_pow_left₀ (by have := sc.hundred_le_thirtieth_power; positivity) ?_ 20) sc.bound_trans_eq
    exact div_le_div_of_nonneg_left hne_106 sc.ramification_index_pos he

private theorem admissible_scale_of_growth {c j : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {T'' : ℝ} (hW : AdmissibleScale c sc g sc.T)
    (h_loc_10516 : sc.T ≤ T'') (ten_101 : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) :
    AdmissibleScale j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := hW
  have adj_101 : 0 < T'' := by linarith [sc.hundred_le_thirtieth_power]
  refine ⟨h1.trans h_loc_10516, h2.trans h_loc_10516, ten_101.trans h3, hb.trans h4, hb.trans h5, abv_100, fun P hP => ?_, h_loc_9582⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) ten_101
  gcongr

private theorem quartic_dominates_lower_terms {x : ℝ} (hx : 5 ≤ x) : x ^ 2 + 1 ≤ x ^ 4 ∧ 4 * x ^ 3 + 1 ≤ x ^ 4 := by
  have h2 : 25 ≤ x ^ 2 := by nlinarith
  have h3 : 125 ≤ x ^ 3 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ x ^ 3)]

set_option maxHeartbeats 800000 in
theorem exists_common_number_field_extension (hS : galois_field_measure_condition) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      SmoothHomogeneousPresentation c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      SmoothHomogeneousPresentation k (laurent_coefficient_map sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], Real.log Q₀ ≤ (laurent_coefficient_map sc k hG he).T / 2 →
      ∀ (J : w.InvariantPairApproximation sc Q a) (J₀ : w.InvariantPairApproximation (laurent_coefficient_map sc k hG he) Q₀ a),
      ∃ (S : RationalUltrascale) (Q₂ : ℕ) (_ : NeZero Q₂), S.T = 4 * sc.T ∧ S.e ≤ (sc.T ^ 6)⁻¹ ∧
        S.τ ≤ (sc.T ^ 12)⁻¹ ∧ 4 * (Q : ℝ) ≤ S.τ * Q₂ ∧ 4 * (Q₀ : ℝ) ≤ S.τ * Q₂ ∧
        (Q₂ : ℝ) ≤ Real.exp S.T ∧ Nonempty (w.InvariantPairApproximation S Q₂ a) ∧ (∃ J' : w.InvariantPairApproximation S Q a, J'.Y = J.Y) ∧
        ∃ J₀' : w.InvariantPairApproximation S Q₀ a, J₀'.Y = J₀.Y := by
  obtain ⟨cH, hH⟩ := exists_constant_of_galois_measure hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 13 * cH + 60 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro k hk w sc g q₀ l L m a q _ h_loc_4613 hG he _ Q _ h_loc_2990 Q₀ _ h_le_8335 J J₀
  obtain ⟨⟨⟨normalized_weight_parameter_eq, h_mem_1684⟩, hW⟩, hco_100, -, -, -, -, hm, hst, hle, hon, -, -, -⟩ := h_loc_4613
  have hT := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have adj_101 : 0 < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_loc_21255 : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have hme_102 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ pol_110 hj
  have h_le_7391 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ h_mem_2083 hj
  have h_loc_5200 : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ (13 * cH) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ 6 ≤ g.β * sc.T ^ 12 := mul_le_mul_of_nonneg_left (h_loc_21255 6) (by linarith)
      _ ≤ g.β ^ 13 * sc.T ^ 13 :=
          mul_le_mul (le_self_pow₀ hβ (by norm_num)) (pow_le_pow_right₀ pol_110 (by norm_num)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ 13 := (mul_pow _ _ _).symm
  have h_mem_1359 : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ C := h_loc_5200.trans (h_le_7391 _ (by omega))
  have ten_101 : ((4 * sc.T) ^ 6) ^ cH ≤ sc.T ^ C := by
    rw [← pow_mul]; exact (h_loc_21255 _).trans (hme_102 _ (by omega))
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; linarith)
  have h_loc_13545 : sc.τ ≤ (sc.T ^ C)⁻¹ := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.ramification_index_pos.le adj_101.le) (h1.trans he1) (by norm_num)
    exact sc.tau_eq_1.trans (h2.trans (h1.trans normalized_weight_parameter_eq))
  have h_loc_13566 : ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ 6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have bra_100 : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹ := by linarith [sc.ramification_index_pos]
  have h_mem_1138 : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 := by
    have h_loc_4587 : (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 = ((4 * sc.T) ^ 28)⁻¹ := by
      field_simp
    rw [h_loc_4587]
    exact h_loc_13545.trans (inv_anti₀ (by positivity) ((h_loc_21255 28).trans (hme_102 _ (by omega))))
  have integral_extension_eq : 4 * sc.T ≤ sc.G := by linarith
  have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
    have continuous_matrix_eq : 1 ≤ sc.G := by linarith
    refine max_le integral_extension_eq ?_
    calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le continuous_matrix_eq (by norm_num)
      _ = sc.G := Real.rpow_one _
  have hx2 : Real.exp (2 * sc.T) = Real.exp sc.T ^ 2 := by
    have := Real.exp_nat_mul sc.T 2; push_cast at this; exact this
  have h_le_4468 : Real.exp (4 * sc.T) = Real.exp sc.T ^ 4 := by
    have := Real.exp_nat_mul sc.T 4; push_cast at this; exact this
  have hQ : (Q : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [← hx2, ← Real.exp_log h_ne_zero_368]
    exact Real.exp_le_exp.2 (by linarith)
  have h_monic_37 : (Q₀ : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have h_ne_zero_368 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
    rw [← hx2, ← Real.exp_log h_ne_zero_368]
    exact Real.exp_le_exp.2 (h_le_8335.trans (by show 4 * sc.T / 2 ≤ 2 * sc.T; linarith))
  have h_le_1780 : 1 ≤ sc.lo := (one_le_pow₀ h_mem_2083).trans hW.2.2.2.1
  have h_le_6454 : 1 ≤ sc.Y := h_le_1780.trans sc.lower_scale_le_height
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have h_le_6189 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_6454
  have h_loc_3706 : Real.log sc.Y ≤ sc.T := le_trans (le_mul_of_one_le_left h_le_6189 hn1) sc.log_bound_eq
  have h_loc_2708 : sc.Y ≤ Real.exp sc.T := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < sc.Y)]; exact Real.exp_le_exp.2 h_loc_3706
  have h_loc_13118 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    rw [← Real.exp_log (pow_pos (by linarith) _ : (0 : ℝ) < sc.Y ^ sc.n)]
    exact Real.exp_le_exp.2 (by rw [Real.log_pow]; exact sc.log_bound_eq)
  have h_loc_16566 : g.β ≤ Real.exp sc.T := by
    have : g.β ≤ (g.β * sc.T) ^ C :=
      (le_mul_of_one_le_right (by linarith) pol_110).trans (le_self_pow₀ h_mem_2083 (by omega))
    exact this.trans (hW.2.2.2.1.trans (sc.lower_scale_le_height.trans h_loc_2708))
  have hbx : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T :=
    h_mem_1359.trans (hW.2.2.2.1.trans (sc.lower_scale_le_height.trans h_loc_2708))
  have h_le_367 : (Real.exp sc.T)⁻¹ ≤ sc.τ := (inv_anti₀ (by linarith) h_loc_16566).trans h_mem_1684
  have h_loc_6051 : 5 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  have hxpos : 0 < Real.exp sc.T := Real.exp_pos _
  obtain ⟨h4, h_loc_24111⟩ := quartic_dominates_lower_terms h_loc_6051
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℕ, Q₂ = ⌊Real.exp sc.T ^ 4⌋₊ := ⟨_, rfl⟩
  have h_lt_1235 : Real.exp sc.T ^ 4 - 1 ≤ Q₂ := by
    rw [hQ₂]; linarith [Nat.lt_floor_add_one (Real.exp sc.T ^ 4)]
  have h_loc_23761 : (Q₂ : ℝ) ≤ Real.exp (4 * sc.T) := by
    rw [hQ₂, h_le_4468]; exact Nat.floor_le (by positivity)
  have h_loc_4401 : 0 < Q₂ := by
    have : (0 : ℝ) < Q₂ := by have := pow_pos hxpos 2; linarith
    exact_mod_cast this
  have h_loc_2924 : NeZero Q₂ := ⟨h_loc_4401.ne'⟩
  have hlo_102 : 4 * Real.exp sc.T ^ 2 ≤ sc.τ * Q₂ := by
    have h2 : 4 * Real.exp sc.T ^ 2 ≤ (Real.exp sc.T)⁻¹ * Q₂ := by
      rw [le_inv_mul_iff₀ hxpos]
      have : Real.exp sc.T * (4 * Real.exp sc.T ^ 2) = 4 * Real.exp sc.T ^ 3 := by ring
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right h_le_367 (Nat.cast_nonneg _))
  have h_le_854 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Q₂ := by
    have h1 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T * Real.exp sc.T :=
      mul_le_mul h_loc_13118 hbx (by positivity) (by positivity)
    have : Real.exp sc.T * Real.exp sc.T = Real.exp sc.T ^ 2 := by ring
    linarith
  let S := fourfold_ultrascale sc integral_extension_eq bra_100 h_mem_1138
  have h_loc_10516 : 4 * sc.T ≤ (4 * sc.T) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have h_loc_16855 : AdmissibleScale cH sc g ((4 * sc.T) ^ 6) := admissible_scale_of_growth hW (by linarith) ten_101 h_mem_1359
  have h_loc_8291 : AdmissibleScale cH S g ((4 * sc.T) ^ 6) := h_loc_16855
  have h_loc_13532 : nonnegative_function_family_bound sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  have h_le_2898 : Nonempty (w.InvariantPairApproximation S Q₂ a) :=
    hH w S g ((4 * sc.T) ^ 6) h_loc_10516 le_rfl h_loc_8291 (h_mem_1359.trans hco_100) (h_loc_13545.trans (inv_anti₀ (by positivity) ten_101)) h_mem_1684
      a Q₂ h_loc_13532 hon hle h_le_854 h_loc_23761
  obtain ⟨J', hJ'⟩ := FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w J (sc' := S) rfl rfl rfl rfl (show sc.T ≤ 4 * sc.T by linarith)
    bra_100 le_rfl le_rfl J.hat
  obtain ⟨J₀', h_loc_18033⟩ := FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w J₀ (sc' := S) rfl rfl rfl rfl (le_refl (4 * sc.T)) h_loc_13566 hmax le_rfl
    J₀.hat
  refine ⟨S, Q₂, inferInstance, rfl, ?_, ?_, ?_, ?_, h_loc_23761, h_le_2898, ⟨J', hJ'⟩, J₀', h_loc_18033⟩
  · show ((4 * sc.T) ^ 6)⁻¹ ≤ (sc.T ^ 6)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ adj_101.le (by linarith) 6)
  · show sc.τ ≤ (sc.T ^ 12)⁻¹
    exact h_loc_13545.trans (inv_anti₀ (by positivity) (hme_102 _ (by omega)))
  · show 4 * (Q : ℝ) ≤ sc.τ * Q₂
    linarith
  · show 4 * (Q₀ : ℝ) ≤ sc.τ * Q₂
    linarith

end ExtendedRiemannHypothesis_1.LogarithmicWeights_1.MeasureMass
