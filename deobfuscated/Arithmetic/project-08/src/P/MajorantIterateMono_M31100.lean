module
public import P.BoundedDegreeValues_M35595

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem submodule_limit_model_mono_1 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, ⟨hA₁, hA₂⟩, h_le_2249, h_loc_13737, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA₁.trans hg, fun i => (hA₂ i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_13737 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem ht_zero_1 : ht (0 : F) = 0 := by
  unfold ht
  simp

private theorem height_one : ht (1 : F) = 0 := by
  unfold ht
  simp

private theorem height_coeff_one_le {H : ℝ} (hH : 0 ≤ H) (j : ℕ) : ht ((1 : F[X]).coeff j) ≤ H := by
  rw [coeff_one]
  split_ifs <;> simp [ht_zero_1, height_one, hH]

private theorem zero_section_action (t y : K) (g : ℕ) {H : ℝ} (hH : 0 ≤ H) : SubmoduleLimitModel F t y g H 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp,
    fun i j => by simp [ht_zero_1, hH], height_coeff_one_le hH, by simp⟩

private theorem exists_submodule_model_bound (t y : K) (r : F[X]) {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hr : r.natDegree ≤ g) (hrc : ∀ j, ht (r.coeff j) ≤ H) : SubmoduleLimitModel F t y g H (aeval t r) := by
  refine ⟨C r, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    height_coeff_one_le hH, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hr]
  · rw [coeff_C]
    split_ifs
    · exact hrc j
    · simp [ht_zero_1, hH]

private theorem submodule_model_monomial_div (t y : K) (Δ : F[X]) (hΔ : Δ ≠ 0) (i j : ℕ) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hi : i ≤ g) (hj : j ≤ g) (h_le_6787 : Δ.natDegree ≤ g)
    (h_loc_1830 : ∀ k, ht (Δ.coeff k) ≤ H) : SubmoduleLimitModel F t y g H (t ^ i * y ^ j / aeval t Δ) := by
  by_cases h0 : aeval t Δ = 0
  · rw [h0, div_zero]
    exact ⟨0, Δ, hΔ, ⟨by simp, fun k => by simp⟩, h_le_6787, fun k l => by simp [ht_zero_1, hH], h_loc_1830,
      by simp⟩
  · refine ⟨monomial j (monomial i 1), Δ, hΔ, ⟨(natDegree_monomial_le _).trans hj, fun k => ?_⟩,
      h_le_6787, fun k l => ?_, h_loc_1830, ?_⟩
    · rw [coeff_monomial]
      split_ifs
      · exact (natDegree_monomial_le _).trans hi
      · simp
    · rw [coeff_monomial]
      split_ifs
      · rw [coeff_monomial]
        split_ifs <;> simp [ht_zero_1, height_one, hH]
      · simp [ht_zero_1, hH]
    · rw [eval₂_monomial]
      field_simp
      simp [mul_comm]

private theorem succ_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 1 ≤ G b :=
  ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem window_mul_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (c : ℕ) : G c * (1 + c) ≤ G (G c) := by
  have h1 := succ_le_prime_power_window hG c
  have h2 := hG.2 (G c)
  have h3 : (G c + 2) ^ 2 ≤ (G c + 2) ^ (G c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) {s s' : ℕ} (h : s ≤ s') :
    G^[s] g ≤ G^[s'] g :=
  Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (succ_le_prime_power_window hG b)) h g

private theorem one_le_window_iterate {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ G^[s] g := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_left 1 _).trans (succ_le_prime_power_window hG _)

variable {G : ℕ → ℕ} {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}

private theorem submodule_limit_model_mono_iterate (hG : Num_100 G) (hH : 0 ≤ H) {s s' : ℕ} (h : s ≤ s') {f : K}
    (hf : SubmoduleLimitModel F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    SubmoduleLimitModel F t y (G^[s'] g) (G^[s'] g * (1 + H)) f := by
  have hle := maj_100 hG g h
  exact submodule_limit_model_mono_1 hf hle (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith))

private theorem exists_polynomial_laurent_approximation (hG : Num_100 G) (hL : chart_representation_and_extension_laws G) (hP : IntegralProjectiveFamily P t y) (hD : D t = 1)
    (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) (hH : height_1 P ≤ H) (h_ne_zero_173 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s) {a b : K}
    (ha : SubmoduleLimitModel F t y (G^[s] g) (G^[s] g * (1 + H)) a)
    (hb : SubmoduleLimitModel F t y (G^[s] g) (G^[s] g * (1 + H)) b) (f : K)
    (hf : f = a + b ∨ f = a * b ∨ f = D a) :
    SubmoduleLimitModel F t y (G^[s + 2] g) (G^[s + 2] g * (1 + H)) f := by
  have e2 : G^[s + 2] g = G (G (G^[s] g)) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [e2]
  have mem_bot_of_is_algebraic : g ≤ G^[s] g := maj_100 hG g (Nat.zero_le s)
  have hc1 : (1 : ℝ) ≤ G^[s] g := by exact_mod_cast one_le_window_iterate hG g hs
  have h_le_2070 : DegreeLe_1 P (G^[s] g) := ⟨exists_weighted_homogeneous_monic_relation.1.trans mem_bot_of_is_algebraic, fun i => (exists_weighted_homogeneous_monic_relation.2 i).trans mem_bot_of_is_algebraic⟩
  have h_le_7456 : height_1 P ≤ G^[s] g * (1 + H) := by nlinarith
  have key := ((hL F K P t y D (G^[s] g) (G^[s] g * (1 + H)) hP hD h_le_2070 h_le_7456).2 a b ha hb).1 f
    (by rcases hf with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
  refine submodule_limit_model_mono_1 key ((Nat.le_succ _).trans (succ_le_prime_power_window hG _)) ?_
  have hm : ((G (G^[s] g) : ℕ) : ℝ) * (1 + (G^[s] g : ℝ)) ≤ (G (G (G^[s] g)) : ℝ) := by
    exact_mod_cast window_mul_le_iterate hG (G^[s] g)
  have hco_100 : (0 : ℝ) ≤ G (G^[s] g) := Nat.cast_nonneg _
  calc (G (G^[s] g) : ℝ) * (1 + G^[s] g * (1 + H))
      ≤ (G (G^[s] g) : ℝ) * ((1 + G^[s] g) * (1 + H)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hco_100
    _ = ((G (G^[s] g) : ℝ) * (1 + G^[s] g)) * (1 + H) := by ring
    _ ≤ (G (G (G^[s] g)) : ℝ) * (1 + H) := mul_le_mul_of_nonneg_right hm (by linarith)

private theorem submodule_limit_model_iterate (hG : Num_100 G) (hL : chart_representation_and_extension_laws G) (hP : IntegralProjectiveFamily P t y)
    (hD : D t = 1) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) (hH : height_1 P ≤ H) (h_ne_zero_173 : 0 ≤ H) {s : ℕ} (hs : 1 ≤ s)
    {x : K} (hx : SubmoduleLimitModel F t y (G^[s] g) (G^[s] g * (1 + H)) x) (k : ℕ) :
    SubmoduleLimitModel F t y (G^[s + 2 * k] g) (G^[s + 2 * k] g * (1 + H)) ((k : K) * x) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact zero_section_action t y _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  | succ k ih =>
    have hx' := submodule_limit_model_mono_iterate hG h_ne_zero_173 (show s ≤ s + 2 * k by omega) hx
    have h := exists_polynomial_laurent_approximation (D := D) hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 (s := s + 2 * k) (by omega) ih hx' _
      (Or.inl rfl)
    rw [show s + 2 * (k + 1) = s + 2 * k + 2 by ring]
    convert h using 1
    push_cast
    ring

private theorem differential_model_bound (hG : Num_100 G) (hL : chart_representation_and_extension_laws G) (hP : IntegralProjectiveFamily P t y)
    (hD : D t = 1) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) (hH : height_1 P ≤ H) (h_ne_zero_173 : 0 ≤ H) {r : F[X]}
    (hr : SubmoduleLimitModel F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : SubmoduleLimitModel F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {e i : ℕ}
    (he : e ≤ g) (hi : i ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : SubmoduleLimitModel F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    SubmoduleLimitModel F t y (G^[s + (2 * g + 6)] g) (G^[s + (2 * g + 6)] g * (1 + H))
      (weighted_derivative_term D t r e i f) := by
  have hrs := submodule_limit_model_mono_iterate hG h_ne_zero_173 (show 4 ≤ s + 2 by omega) hr
  have h_loc_2005 := submodule_limit_model_mono_iterate hG h_ne_zero_173 (show 4 ≤ s by omega) hr'
  have h1 := exists_polynomial_laurent_approximation hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 (by omega) hf hf (D f) (Or.inr (Or.inr rfl))
  have h2 := exists_polynomial_laurent_approximation hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 (s := s + 2) (by omega) hrs h1 _
    (Or.inr (Or.inl rfl))
  have h3 := submodule_limit_model_iterate hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 (s := s + 2 + 2) (by omega) h2 e
  have h4 := exists_polynomial_laurent_approximation hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 (by omega) h_loc_2005 hf _ (Or.inr (Or.inl rfl))
  have h5 := submodule_limit_model_iterate hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 (s := s + 2) (by omega) h4 i
  have h_loc_24669 := submodule_limit_model_mono_iterate hG h_ne_zero_173 (show s + 2 + 2 + 2 * e ≤ s + 2 * g + 4 by omega) h3
  have h_le_825 := submodule_limit_model_mono_iterate hG h_ne_zero_173 (show s + 2 + 2 * i ≤ s + 2 * g + 4 by omega) h5
  have abv_100 := exists_polynomial_laurent_approximation hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 (by omega) h_loc_24669 h_le_825 _ (Or.inl rfl)
  rw [show s + (2 * g + 6) = s + 2 * g + 4 + 2 by ring]
  exact abv_100

private theorem differential_model_product_bound (hG : Num_100 G) (hL : chart_representation_and_extension_laws G) (hP : IntegralProjectiveFamily P t y)
    (hD : D t = 1) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) (hH : height_1 P ≤ H) (h_ne_zero_173 : 0 ≤ H) {r : F[X]}
    (hr : SubmoduleLimitModel F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : SubmoduleLimitModel F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {i : ℕ}
    (hi : i ≤ g) (n : ℕ) (hn : n ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : SubmoduleLimitModel F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    SubmoduleLimitModel F t y (G^[s + n * (2 * g + 6)] g) (G^[s + n * (2 * g + 6)] g * (1 + H))
      (iterate_weighted_derivative D t r i n f) := by
  induction n with
  | zero => simpa [iterate_weighted_derivative] using hf
  | succ n ih =>
    have h := differential_model_bound hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 hr hr' (e := n + 1) hn hi
      (show 4 ≤ s + n * (2 * g + 6) by omega) (ih (by omega))
    rw [show s + (n + 1) * (2 * g + 6) = s + n * (2 * g + 6) + (2 * g + 6) by ring]
    exact h

private theorem differential_model_quotient_bound (hG : Num_100 G) (hL : chart_representation_and_extension_laws G) (hP : IntegralProjectiveFamily P t y)
    (hD : D t = 1) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) (hH : height_1 P ≤ H) (h_ne_zero_173 : 0 ≤ H) {r : F[X]}
    (hr : SubmoduleLimitModel F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t r))
    (hr' : SubmoduleLimitModel F t y (G^[4] g) (G^[4] g * (1 + H)) (aeval t (derivative r))) {n : ℕ}
    (hn : n ≤ g) (M : ℕ) (hM : M ≤ g) {s : ℕ} (hs : 4 ≤ s) {f : K}
    (hf : SubmoduleLimitModel F t y (G^[s] g) (G^[s] g * (1 + H)) f) :
    SubmoduleLimitModel F t y (G^[s + M * (n * (2 * g + 6))] g) (G^[s + M * (n * (2 * g + 6))] g * (1 + H))
      (valuation_transition D t r n M f) := by
  induction M generalizing s f with
  | zero => simpa [valuation_transition] using hf
  | succ M ih =>
    have h1 := differential_model_product_bound hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 hr hr' (i := M + 1) hM n hn hs hf
    have h2 := ih (by omega) (show 4 ≤ s + n * (2 * g + 6) by omega) h1
    rw [show s + (M + 1) * (n * (2 * g + 6)) = s + n * (2 * g + 6) + M * (n * (2 * g + 6)) by
      ring]
    exact h2

theorem controlled_field_model : valuation_transition_submodule_limit_model := by
  intro G hG hL F K _ _ _ _ P t y r D g M H hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 hΔ h_le_6787 hrd hM h_loc_1830 hrc i j hi hj
  have h_le_4488 : g ≤ G^[4] g := maj_100 hG g (Nat.zero_le 4)
  have h4 : 2 * g ≤ G^[4] g := by
    have h1 : G^[1] g ≤ G^[4] g := maj_100 hG g (by omega)
    have h2 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Function.iterate_one] at h1
    nlinarith
  have hc1 : (1 : ℝ) ≤ G^[4] g := by exact_mod_cast one_le_window_iterate hG g (by omega)
  have h_le_121 : H ≤ G^[4] g * (1 + H) := by nlinarith
  have h_loc_12807 : 0 ≤ G^[4] g * (1 + H) := by nlinarith
  have hbase := submodule_model_monomial_div (F := F) t y P.discr hΔ i j h_loc_12807 (by omega)
    (by have := exists_weighted_homogeneous_monic_relation.1; omega) (h_le_6787.trans h_le_4488) (fun k => (h_loc_1830 k).trans h_le_121)
  have rea_104 : SubmoduleLimitModel F t y (G^[2] g) (G^[2] g * (1 + H)) (aeval t r) := by
    have hg2 : g ≤ G^[2] g := maj_100 hG g (Nat.zero_le 2)
    have nor_101 : (1 : ℝ) ≤ G^[2] g := by exact_mod_cast one_le_window_iterate hG g (by omega)
    exact exists_submodule_model_bound t y r (by nlinarith) (hrd.trans hg2) (fun k => (hrc k).trans (by nlinarith))
  have hr := submodule_limit_model_mono_iterate hG h_ne_zero_173 (show 2 ≤ 4 by omega) rea_104
  have has_deriv_at_radial_eval : D (aeval t r) = aeval t (derivative r) := by
    rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
  have hr' := exists_polynomial_laurent_approximation hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 (s := 2) (by omega) rea_104 rea_104 _
    (Or.inr (Or.inr has_deriv_at_radial_eval.symm))
  have h := differential_model_quotient_bound hG hL hP hD exists_weighted_homogeneous_monic_relation hH h_ne_zero_173 hr hr' exists_weighted_homogeneous_monic_relation.1 M hM (le_refl 4) hbase
  refine submodule_limit_model_mono_iterate hG h_ne_zero_173 ?_ h
  have h_loc_12930 : M * (P.natDegree * (2 * g + 6)) ≤ g * (g * (2 * g + 6)) :=
    Nat.mul_le_mul hM (Nat.mul_le_mul_right _ exists_weighted_homogeneous_monic_relation.1)
  have h_le_2584 : (g + 2) ^ 4 ≤ (g + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have exists_mvpolynomial_of_bivariate : 4 + g * (g * (2 * g + 6)) ≤ (g + 2) ^ 4 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  omega

end Corollaries_1.Curves_1
