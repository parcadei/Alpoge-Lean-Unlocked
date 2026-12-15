module
public import P.AdjointInvariantProjector_M93831
public import P.DistResidueMapLe_M30227
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.EventuallyAndOfFieldExtensions_M51302

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeLogarithm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem dist_finset_sum_character_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem exists_modular_event_bound (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := exists_prime_power_coordinate_pair (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := by positivity
  have h_mem_1963 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 (sc.exists_computable_growth_exponent P hP).2 _
  have height_bound_scaled_monomial := J.hat
  have hτ := sc.tau_pos
  rw [div_le_iff₀ hq]
  nlinarith

theorem uniform_residue_error_bound (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) {R B e₁ τ₁ ε₁ : ℝ} (K : w.EquivariantApproximation sc.ω q sc.n a R B e₁ τ₁ ε₁)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) (hτ : sc.τ ≤ τ₁) :
    sc.ω.hol_101 (sc.e + ε₁) fun P =>
      dist (w.A.map_105 P (J.Y X)) (w.A.map_105 P (K.Y X)) ≤ sc.e + e₁ := by
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (J.names X hX) (K.names X hX)) le_rfl ?_
  rintro P hP ⟨h1, h2⟩
  obtain ⟨E, hE⟩ := exists_modular_event_bound w J hX hP
  calc dist (w.A.map_105 P (J.Y X)) (w.A.map_105 P (K.Y X))
      ≤ dist (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n a E) + dist (w.A.map_105 P (K.Y X)) (w.con_100 P sc.n a E) :=
        dist_triangle_right _ _ _
    _ ≤ sc.e + e₁ := add_le_add (h1 E hE) (h2 E (hE.mono hτ))

theorem scale_ratio_le_tenth {G e e₁ B Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100)
    (hB : B ≤ G) (he : e ≤ e₁ ^ 2) (hΛ : (G / e) ^ 20 ≤ Λ) :
    (G + B + 2000 * (G + 2) * (2 * (G + 2) / e)) / (e₁ ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 10 := by
  set M := G / e with h_arg_5284
  have hM : 10 ^ 4 ≤ M := by rw [h_arg_5284, le_div_iff₀ he0]; nlinarith
  have h_loc_3028 : G = M * e := by rw [h_arg_5284, div_mul_cancel₀ _ he0.ne']
  have h_loc_18843 : (10 : ℝ) ^ 8 ≤ M ^ 17 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 17))
  have first_period_eq : 0 ≤ M := by linarith
  have key : 64 * 10 ^ 5 * G ^ 3 ≤ e ^ 2 * Λ := by
    have h1 : 64 * 10 ^ 5 * G ^ 3 = (M ^ 3 * e ^ 2) * (64 * 10 ^ 5 * e) := by rw [h_loc_3028]; ring
    have h2 : (M ^ 3 * e ^ 2) * (64 * 10 ^ 5 * e) ≤ (M ^ 3 * e ^ 2) * M ^ 17 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 3 * e ^ 2) * M ^ 17 = e ^ 2 * M ^ 20 := by ring
    have h4 : e ^ 2 * M ^ 20 ≤ e ^ 2 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hG' : 0 < G + 2 := by linarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_le_3985 : 0 < e₁ ^ 2 := lt_of_lt_of_le he0 he
  have h_loc_14487 : (G + 2) ^ 3 ≤ 8 * G ^ 3 := by nlinarith [sq_nonneg G, sq_nonneg (G + 2)]
  have hden : 8 * 10 ^ 5 * (G + 2) ^ 3 ≤ e * (e₁ ^ 2 * Λ) := by
    have : e * e ≤ e * e₁ ^ 2 := mul_le_mul_of_nonneg_left he he0.le
    nlinarith
  have hq : (G + 2) ^ 2 ≤ (G + 2) ^ 2 / e := le_div_self (by positivity) he0 (by linarith)
  have hnum : G + B + 2000 * (G + 2) * (2 * (G + 2) / e) ≤ 10 ^ 4 * ((G + 2) ^ 2 / e) := by
    have h1 : 2000 * (G + 2) * (2 * (G + 2) / e) = 4000 * ((G + 2) ^ 2 / e) := by ring
    nlinarith
  have hpos : 0 < e₁ ^ 2 / (8 * (G + 2)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 10 ^ 4 * ((G + 2) ^ 2 / e) ≤ 1 / 10 * (e₁ ^ 2 / (8 * (G + 2)) * Λ) := by
    have hL : 10 ^ 4 * ((G + 2) ^ 2 / e) = 8 * 10 ^ 5 * (G + 2) ^ 3 / (80 * (G + 2) * e) := by
      first | (field_simp; ring) | field_simp
    have h_loc_15205 : 1 / 10 * (e₁ ^ 2 / (8 * (G + 2)) * Λ) = e * (e₁ ^ 2 * Λ) / (80 * (G + 2) * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, h_loc_15205]
    exact div_le_div_of_nonneg_right hden (by positivity)
  linarith

theorem uniform_residue_error_of_radius_le (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc q a) {R B e₁ τ₁ ε₁ : ℝ} (K : w.EquivariantApproximation sc.ω q sc.n a R B e₁ τ₁ ε₁)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) (hτ : sc.τ ≤ τ₁) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he₁ : 0 < e₁) (he : sc.e ≤ e₁ ^ 2) (h_arg_10885 : e₁ ≤ 1 / 10) (hε₁ : ε₁ ≤ 1 / 4) :
    dist (J.Y X) (K.Y X) ≤ 6 * e₁ := by
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hG : 100 ≤ sc.G := hT.trans sc.cubic_splitting_bound
  have he1 : sc.e ≤ 1 / 100 :=
    sc.linear_count_le_log_cube.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hK : 0 < e₁ ^ 2 / (8 * (sc.G + 2)) := by positivity
  have h_loc_13512 := scale_ratio_le_tenth hG he0 he1 hB he sc.bound_trans_eq
  have hε : sc.e + ε₁ + (sc.G + B + 2000 * (sc.G + 2) * (2 * (sc.G + 2) / sc.e)) /
      (e₁ ^ 2 / (8 * (sc.G + 2)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.weighted_fiber_comparison (J.approx X hX) (K.approx X hX) he0 (by linarith) (by linarith) hK sc.ω
    (uniform_residue_error_bound w J K hX hτ) hε
  have hsq : Real.sqrt (8 * (sc.G + 2) * (e₁ ^ 2 / (8 * (sc.G + 2)))) = e₁ := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (sc.G + 2) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he₁.le
  rw [hsq] at hd
  have : e₁ ^ 2 ≤ e₁ / 10 := by nlinarith
  linarith

end ExtendedRiemannHypothesis_1.PrimeLogarithm
