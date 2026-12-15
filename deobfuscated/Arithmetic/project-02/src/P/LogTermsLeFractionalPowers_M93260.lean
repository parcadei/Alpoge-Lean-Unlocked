import P.ExistsJointModularModel_M34108

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private theorem infinite_place_apply_le_house_1 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem house_le_of_forall_le {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem log_height_le_log_add_log {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : lie_hom_of_commutator x ≤ c := by
  unfold lie_hom_of_commutator
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (house_le_of_forall_le h)

private theorem place_le_exp_of_log_bound {x : 𝓞 F} {c : ℝ} (h : lie_hom_of_commutator x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold lie_hom_of_commutator at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (infinite_place_apply_le_house_1 v _).trans ((le_max_right _ _).trans h)

private theorem ring_condition_of_mem_ideal (hT : vanishing_differential_condition_1) (hL : has_prime_decomposition) {x : 𝓞 F} (hx : x ∈ distinguished_ideal_1 F) :
    ring_element_condition_1 2 x := by
  refine hT _ x (hL F x fun v e hd _ => ?_)
  have wed_100 : v.asIdeal ^ (e - 1) ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have hN : 0 < Ideal.absNorm (v.asIdeal ^ (e - 1)) := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 wed_100)
  refine ⟨0, Ideal.absNorm (v.asIdeal ^ (e - 1)), Ideal.absNorm_mem _, hN, ?_⟩
  rw [zero_pow hN.ne', sub_zero]
  exact Ideal.le_of_dvd hd hx

private theorem one_le_abs_discr_1 : 1 ≤ |(discr F : ℝ)| := by
  have := Int.one_le_abs (discr_ne_zero F); exact_mod_cast this

private theorem abs_norm_ideal_le_discr_sq : (Ideal.absNorm (distinguished_ideal_1 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := by
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs := absNorm_differentIdeal F (𝓞 F)
  have eva_108 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [hD]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have h_loc_1568 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero eva_108) (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h : Ideal.absNorm (distinguished_ideal_1 F) ≤ (discr F).natAbs ^ 2 := by
    rw [distinguished_ideal_1, map_mul, ← hD, sq]; exact Nat.mul_le_mul_left _ h_loc_1568
  calc (Ideal.absNorm (distinguished_ideal_1 F) : ℝ) ≤ (((discr F).natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ = |(discr F : ℝ)| ^ 2 := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl

private theorem distinguished_ideal_ne_bot : distinguished_ideal_1 F ≠ ⊥ := by
  intro h
  have := abs_norm_ideal_le_discr_sq (F := F)
  have h0 : Ideal.absNorm (distinguished_ideal_1 F) = 0 := Ideal.absNorm_eq_zero_iff.2 h
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [absNorm_differentIdeal F (𝓞 F)]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h' =>
    hD (Ideal.absNorm_eq_zero_iff.2 (le_bot_iff.1 (h' ▸ Ideal.le_radical)))
  have hD' : differentIdeal ℤ (𝓞 F) ≠ ⊥ := fun h' => hD (Ideal.absNorm_eq_zero_iff.2 h')
  exact mul_ne_zero hD' hR h

private theorem log_terms_le_fractional_powers {θ : ℝ} (hθ : number_field_bound_1 2 F ≤ θ) :
    2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * degree_exponential_bound F) ≤ finrank ℚ F * (θ / 2) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_6383 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg exists_normalized_moment_derivative
  have hR : 0 ≤ log_discriminant F := div_nonneg (Real.log_nonneg one_le_abs_discr_1) hd.le
  have hc : Real.log (3 * degree_exponential_bound F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + log_discriminant F := by
    unfold degree_exponential_bound
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_exp]
    push_cast; ring
  have abv_100 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
  have exh_100 : Real.log |(discr F : ℝ)| = finrank ℚ F * log_discriminant F := by
    unfold log_discriminant; field_simp
  unfold number_field_bound_1 at hθ
  push_cast at hθ
  have key : 3 * log_discriminant F + Real.log 6 + 2 * Real.log (finrank ℚ F) ≤ θ / 2 := by nlinarith
  rw [hc, exh_100]
  nlinarith [mul_le_mul_of_nonneg_left key hd.le]

private theorem finite_embedding_card_bound (hB : integral_basis_linear_independence_condition) (T : InfinitePlace F → ℝ) (hT : ∀ v, 0 < T v)
    (hsum : 2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * degree_exponential_bound F) ≤
      ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, u ∈ distinguished_ideal_1 F ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < degree_exponential_bound F := by unfold degree_exponential_bound; positivity
  have h3μ : (0 : ℝ) < 3 * degree_exponential_bound F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * degree_exponential_bound F) with h_loc_22791
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have h_loc_2456 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have height_bound_prod : ((Ideal.absNorm (distinguished_ideal_1 F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * degree_exponential_bound F) := by
      simp only [h_loc_22791, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_2456]
    push_cast
    calc (Ideal.absNorm (distinguished_ideal_1 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := abs_norm_ideal_le_discr_sq
      _ ≤ _ := by
        rw [h1, h2, ← Real.exp_log (pow_pos (one_pos.trans_le one_le_abs_discr_1) 2), Real.log_pow]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((distinguished_ideal_1 F : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 distinguished_ideal_ne_bot) hN (by rw [FractionalIdeal.coeIdeal_absNorm]; exact height_bound_prod)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have wed_100 := hw v
    have e1 : degree_exponential_bound F * N v = T v / 3 := by simp only [h_loc_22791]; field_simp
    have e2 : 3 * degree_exponential_bound F * N v = T v := by simp only [h_loc_22791]; field_simp
    exact ⟨e1 ▸ wed_100.1, e2 ▸ wed_100.2⟩
  refine ⟨y, hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem coe_ne_zero_of_image_ne_zero_1 {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by exact_mod_cast hx

private theorem infinite_place_pos_of_ne_zero {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (coe_ne_zero_of_image_ne_zero_1 hx)

private theorem height_le_of_log_place_le {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : lie_hom_of_commutator x ≤ c :=
  log_height_le_log_add_log hc fun v => (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero hx v)).1 (h v)

private theorem log_abs_mul_integers (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (infinite_place_pos_of_ne_zero hx v).ne' (infinite_place_pos_of_ne_zero hy v).ne']

private theorem log_place_pow (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem log_bounds_of_exp_bounds {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

private theorem right_family_weight_vector (r : ℕ) (j : Fin 3) : AdmissiblePolynomialFamily.weighted_norm_mul_le (.inr j : AdmissiblePolynomialFamily r) = ![1, 2, r + 2, 7, 7] := rfl

private theorem coordinate_growth_inr (r : ℕ) (j : Fin 3) :
    AdmissiblePolynomialFamily.coordinate_growth_bound (.inr j : AdmissiblePolynomialFamily r) = ![1, 1, 1, 1, 2, r + 2] := by
  ext s; fin_cases s <;> rfl

private theorem combined_theta_values_eval (a b : 𝓞 F) (r : ℕ) (j : Fin 3) (t : Fin 5 → 𝓞 F) :
    (∀ s, aeval (combined_theta_values a b t) (AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum (.inr j : AdmissiblePolynomialFamily r) s) =
      ![![a, b, a + b] j, ![b, a, a] j, ![a, b, a + b] j, t 0, t 1, t 2] s) ∧
    aeval (combined_theta_values a b t) (AdmissiblePolynomialFamily.rational_shadow_estimate (.inr j : AdmissiblePolynomialFamily r)) = t 2 * ![a, b, a + b] j - t 0 ^ r * (t 1 * ![b, a, a] j) := by
  constructor
  · intro s
    fin_cases s <;> fin_cases j <;>
      simp [AdmissiblePolynomialFamily.gram_form_eq_quadratic_of_sum, AdmissiblePolynomialFamily.exists_level_three_translate, AdmissiblePolynomialFamily.snd, AdmissiblePolynomialFamily.top, AdmissiblePolynomialFamily.shift, AdmissiblePolynomialFamily.valuation_comparison_of_linear_forms, AdmissiblePolynomialFamily.thr_101, combined_theta_values]
  · fin_cases j <;> simp [AdmissiblePolynomialFamily.rational_shadow_estimate, AdmissiblePolynomialFamily.exists_level_three_translate, AdmissiblePolynomialFamily.snd, AdmissiblePolynomialFamily.top, AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover, AdmissiblePolynomialFamily.shift, AdmissiblePolynomialFamily.valuation_comparison_of_linear_forms,
      AdmissiblePolynomialFamily.thr_101, AdmissiblePolynomialFamily.e, AdmissiblePolynomialFamily.k, combined_theta_values]

private theorem pair_height_valuation_bounds {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : TrivialPolynomialReduction x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ lie_hom_of_commutator (![a, b, a + b] j) ≤ θ ∧ lie_hom_of_commutator (![b, a, a] j) ≤ θ ∧
    ![a, b, a + b] j ∈ distinguished_ideal_1 F ∧ ![b, a, a] j ∈ distinguished_ideal_1 F ∧
    ∀ v : InfinitePlace F, (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
      v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![b, a, a] j : 𝓞 F) : F) ∧
      Real.exp (θ - 4) ≤ v ((![b, a, a] j : 𝓞 F) : F) := by
  obtain ⟨⟨_, eva_108⟩, ⟨ha, hb'⟩, ⟨hla, hlb, outside_exceptional_primes, _⟩, has_independent_restrictions⟩ := hb
  have ha0 : a ≠ 0 := fun h => eva_108 (by rw [h]; ring)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h => eva_108 (by rw [h]; ring)
  have h_loc_2765 : a + b ≠ 0 := fun h => eva_108 (by rw [h]; ring)
  have h_mem_1942 : a + b ∈ distinguished_ideal_1 F := Ideal.add_mem _ ha hb'
  have spe_100 : Real.exp (θ - 4) ≤ Real.exp (θ - 3) := Real.exp_le_exp.2 (by linarith)
  fin_cases j
  · refine ⟨ha0, analytic_polynomial_condition_of_special_linear, hla, hlb, ha, hb', fun v wed_100 => ?_⟩
    have h1 : v (a : F) ≤ v (b : F) := wed_100 1
    exact ⟨h1, spe_100.trans ((has_independent_restrictions v).trans (max_eq_right h1).le)⟩
  · refine ⟨analytic_polynomial_condition_of_special_linear, ha0, hlb, hla, hb', ha, fun v wed_100 => ?_⟩
    have h1 : v (b : F) ≤ v (a : F) := wed_100 0
    exact ⟨h1, spe_100.trans ((has_independent_restrictions v).trans (max_eq_left h1).le)⟩
  · refine ⟨h_loc_2765, ha0, outside_exceptional_primes, hla, h_mem_1942, ha, fun v wed_100 => ?_⟩
    have h0 : v ((a + b : 𝓞 F) : F) ≤ v (a : F) := wed_100 0
    have h_loc_16003 : v (b : F) ≤ v ((a + b : 𝓞 F) : F) + v (a : F) := by
      have h := v.1.add_le ((a + b : 𝓞 F) : F) (-(a : F))
      have e : ((a + b : 𝓞 F) : F) + -(a : F) = (b : F) := by push_cast; ring
      rw [e, AbsoluteValue.map_neg] at h
      exact h
    have he : 2 * Real.exp (θ - 4) ≤ Real.exp (θ - 3) := by
      rw [show θ - 3 = (θ - 4) + 1 by ring, Real.exp_add]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (θ - 4)]
    have hmax : max (v (a : F)) (v (b : F)) ≤ 2 * v (a : F) := max_le (by linarith [apply_nonneg v (a : F)])
      (by linarith)
    refine ⟨h0, ?_⟩
    have := (has_independent_restrictions v).trans hmax
    show Real.exp (θ - 4) ≤ v (a : F)
    linarith

private theorem normalized_log_norm_sum_nonneg {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (infinite_place_pos_of_ne_zero hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

theorem dedekind_ring_of_decomposition_and_independence : dedekind_ring_of_linear_independence := by
  intro hR hT hL hB F _ _ x θ a b r j hr h_le_2273 hb
  obtain ⟨hlo_200, h_ne_89, hll, hll', hlm, h_loc_2077, stable_subspace_of_commuting_span⟩ := pair_height_valuation_bounds hb j
  have h_loc_20848 : number_field_bound_1 2 F ≤ θ := hb.le.2.2.2
  have complex_function_pairing := fun t => (combined_theta_values_eval (F := F) a b r j t).1
  have hrel := fun t => (combined_theta_values_eval (F := F) a b r j t).2
  set l : 𝓞 F := ![a, b, a + b] j
  set l' : 𝓞 F := ![b, a, a] j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have rea_104 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_ne_zero_1249 : 0 ≤ θ := by linarith
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_2456 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∀ v : InfinitePlace F, Real.log (v (l : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero hlo_200 v)).2 (place_le_exp_of_log_bound hll v)
  have hA' : ∀ v : InfinitePlace F, Real.log (v (l' : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero h_ne_89 v)).2 (place_le_exp_of_log_bound hll' v)
  have h_le_3349 : θ / r ≤ θ / 2 := div_le_div_of_nonneg_left h_ne_zero_1249 (by norm_num) rea_104
  have h_loc_15213 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (θ - (θ - Real.log (v (l : F))) / r)) := by
    simp only [Real.log_exp]
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - (θ - Real.log (v (l : F))) / r) =
        finrank ℚ F * (θ - θ / r) + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r := by
      rw [Finset.sum_div, ← h_loc_2456, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      field_simp
      ring
    rw [e]
    have h2 : 0 ≤ (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r :=
      div_nonneg (normalized_log_norm_sum_nonneg hlo_200) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (show θ / 2 ≤ θ - θ / r by linarith) hd.le
    linarith
  have h_le_3189 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (2 * θ - Real.log (v (l : F)))) := by
    simp only [Real.log_exp]
    calc finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * θ := by
          rw [← Finset.sum_mul, h_loc_2456]; nlinarith
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (by linarith [hA v]) (Nat.cast_nonneg _)
  obtain ⟨t0, h_lt_265, h_ne_zero_45, exc_101⟩ := finite_embedding_card_bound hB (fun v => Real.exp (θ - (θ - Real.log (v (l : F))) / r))
    (fun v => Real.exp_pos _) ((log_terms_le_fractional_powers h_loc_20848).trans h_loc_15213)
  obtain ⟨μ, hμm, h_ne_zero_465, hμ⟩ := finite_embedding_card_bound hB (fun v => Real.exp (2 * θ - Real.log (v (l : F))))
    (fun v => Real.exp_pos _) ((log_terms_le_fractional_powers h_loc_20848).trans h_le_3189)
  have hτ : ∀ v : InfinitePlace F, θ - (θ - Real.log (v (l : F))) / r - Real.log 3 ≤ Real.log (v (t0 : F)) ∧
      Real.log (v (t0 : F)) ≤ θ - (θ - Real.log (v (l : F))) / r := fun v =>
    log_bounds_of_exp_bounds (infinite_place_pos_of_ne_zero h_ne_zero_45 v) (exc_101 v)
  have hm : ∀ v : InfinitePlace F, 2 * θ - Real.log (v (l : F)) - Real.log 3 ≤ Real.log (v (μ : F)) ∧
      Real.log (v (μ : F)) ≤ 2 * θ - Real.log (v (l : F)) := fun v => log_bounds_of_exp_bounds (infinite_place_pos_of_ne_zero h_ne_zero_465 v) (hμ v)
  have hq : ∀ v : InfinitePlace F, 0 ≤ (θ - Real.log (v (l : F))) / r := fun v =>
    div_nonneg (by linarith [hA v]) hr0.le
  have hqr : ∀ v : InfinitePlace F, (r : ℝ) * ((θ - Real.log (v (l : F))) / r) = θ - Real.log (v (l : F)) :=
    fun v => mul_div_cancel₀ _ hr0.ne'
  have h_loc_1940 : μ * l ≠ 0 := mul_ne_zero h_ne_zero_465 hlo_200
  have form_nonneg_of_mem : μ * t0 ^ r * l' ≠ 0 := mul_ne_zero (mul_ne_zero h_ne_zero_465 (pow_ne_zero _ h_ne_zero_45)) h_ne_89
  have h_le_1207 : ∀ v : InfinitePlace F,
      Real.log (v ((μ * l : 𝓞 F) : F)) = Real.log (v (μ : F)) + Real.log (v (l : F)) := fun v =>
    log_abs_mul_integers v h_ne_zero_465 hlo_200
  have h_le_4945 : ∀ v : InfinitePlace F, Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
      Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)) := fun v => by
    rw [log_abs_mul_integers v (mul_ne_zero h_ne_zero_465 (pow_ne_zero _ h_ne_zero_45)) h_ne_89, log_abs_mul_integers v h_ne_zero_465 (pow_ne_zero _ h_ne_zero_45),
      log_place_pow]
  have h_loc_1626 : ∀ v : InfinitePlace F, (r : ℝ) * Real.log (v (t0 : F)) ≤ r * θ - (θ - Real.log (v (l : F))) ∧
      r * θ - (θ - Real.log (v (l : F))) - r * Real.log 3 ≤ r * Real.log (v (t0 : F)) := by
    intro v
    have h1 := mul_le_mul_of_nonneg_left (hτ v).2 hr0.le
    have h2 := mul_le_mul_of_nonneg_left (hτ v).1 hr0.le
    rw [mul_sub, hqr v] at h1
    rw [mul_sub, mul_sub, hqr v] at h2
    exact ⟨h1, h2⟩
  have h_loc_6654 : lie_hom_of_commutator t0 ≤ θ := height_le_of_log_place_le h_ne_zero_45 h_ne_zero_1249 fun v => by linarith [(hτ v).2, hq v]
  have h_loc_1640 : lie_hom_of_commutator (μ * l) ≤ 2 * θ := height_le_of_log_place_le h_loc_1940 (by linarith) fun v => by
    rw [h_le_1207]; linarith [(hm v).2]
  have hln : lie_hom_of_commutator (μ * t0 ^ r * l') ≤ (r + 2) * θ := height_le_of_log_place_le form_nonneg_of_mem (mul_nonneg (by positivity) h_ne_zero_1249) fun v => by
    rw [h_le_4945]; nlinarith [(hm v).2, (h_loc_1626 v).1, hA' v]
  have bounded_field_representation_one : ∀ v : InfinitePlace F, v ((1 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((1 : 𝓞 F) : F) = 1 := by norm_cast
    rw [e, map_one]; exact Real.one_le_exp (by positivity)
  have house_zero_2 : ∀ v : InfinitePlace F, v ((0 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((0 : 𝓞 F) : F) = 0 := by norm_cast
    rw [e, map_zero]; exact (Real.exp_pos _).le
  refine ⟨![t0, μ * l, μ * t0 ^ r * l', 1, 0], ⟨⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [right_family_weight_vector]
    fin_cases i
    · show ring_element_condition_1 2 t0 ∧ lie_hom_of_commutator t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨ring_condition_of_mem_ideal hT hL h_lt_265, by rw [Nat.cast_one, one_mul]; exact h_loc_6654⟩
    · show ring_element_condition_1 2 (μ * l) ∧ lie_hom_of_commutator (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨ring_condition_of_mem_ideal hT hL (Ideal.mul_mem_left _ _ hlm), by push_cast; exact h_loc_1640⟩
    · show ring_element_condition_1 2 (μ * t0 ^ r * l') ∧ lie_hom_of_commutator (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨ring_condition_of_mem_ideal hT hL (Ideal.mul_mem_left _ _ h_loc_2077), by push_cast; exact hln⟩
    · show ring_element_condition_1 2 (1 : 𝓞 F) ∧ lie_hom_of_commutator (1 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨by simpa using (hR (𝓞 F) 2).1 1, log_height_le_log_add_log (by positivity) bounded_field_representation_one⟩
    · show ring_element_condition_1 2 (0 : 𝓞 F) ∧ lie_hom_of_commutator (0 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨ring_condition_of_mem_ideal hT hL (Ideal.zero_mem _), log_height_le_log_add_log (by positivity) house_zero_2⟩
  · rw [hrel]
    show μ * t0 ^ r * l' * l - t0 ^ r * (μ * l * l') = 0
    ring
  · intro s
    rw [complex_function_pairing, coordinate_growth_inr]
    fin_cases s
    · show l ≠ 0 ∧ lie_hom_of_commutator l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hlo_200, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show l' ≠ 0 ∧ lie_hom_of_commutator l' ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_ne_89, by rw [Nat.cast_one, one_mul]; exact hll'⟩
    · show l ≠ 0 ∧ lie_hom_of_commutator l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hlo_200, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show t0 ≠ 0 ∧ lie_hom_of_commutator t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_ne_zero_45, by rw [Nat.cast_one, one_mul]; exact h_loc_6654⟩
    · show μ * l ≠ 0 ∧ lie_hom_of_commutator (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨h_loc_1940, by push_cast; exact h_loc_1640⟩
    · show μ * t0 ^ r * l' ≠ 0 ∧ lie_hom_of_commutator (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨form_nonneg_of_mem, by push_cast; exact hln⟩
  · intro v wed_100 o
    obtain ⟨h_arg_2962, h_le_755⟩ := stable_subspace_of_commuting_span v wed_100
    have hAB : Real.log (v (l : F)) ≤ Real.log (v (l' : F)) := Real.log_le_log (infinite_place_pos_of_ne_zero hlo_200 v) h_arg_2962
    have finsupp_identity : θ - 4 ≤ Real.log (v (l' : F)) := (Real.le_log_iff_exp_le (infinite_place_pos_of_ne_zero h_ne_89 v)).2 h_le_755
    have h_le_2791 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h_le_4553 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h_loc_14562 : (r : ℝ) * Real.log 3 ≤ 2 * r := by nlinarith
    have h_le_7927 : (θ - Real.log (v (l : F))) / r ≤ θ - Real.log (v (l : F)) := by
      nlinarith [hqr v, hq v, mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith) (hq v)]
    have ho : ∀ s, o s = ![θ - Real.log (v (l : F)), θ - Real.log (v (l' : F)), θ - Real.log (v (l : F)),
        θ - Real.log (v (t0 : F)), 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))),
        (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))] s := by
      intro s
      show archimedean_form_value (.inr j : AdmissiblePolynomialFamily r) θ a b ![t0, μ * l, μ * t0 ^ r * l', 1, 0] v s = _
      unfold archimedean_form_value
      rw [complex_function_pairing, coordinate_growth_inr]
      fin_cases s
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l' : F)) = θ - Real.log (v (l' : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (t0 : F)) = θ - Real.log (v (t0 : F)); push_cast; ring
      · show ((2 : ℕ) : ℝ) * θ - Real.log (v ((μ * l : 𝓞 F) : F)) =
          2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F)))
        rw [h_le_1207]; push_cast; ring
      · show ((r + 2 : ℕ) : ℝ) * θ - Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
          (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))
        rw [h_le_4945]; push_cast; ring
    have h0 : o 0 = θ - Real.log (v (l : F)) := ho 0
    have h1 : o 1 = θ - Real.log (v (l' : F)) := ho 1
    have h2 : o 2 = θ - Real.log (v (l : F)) := ho 2
    have h3 : o 3 = θ - Real.log (v (t0 : F)) := ho 3
    have h4 : o 4 = 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))) := ho 4
    have h5 : o 5 = (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F))) := ho 5
    have h_loc_12933 := hτ v
    have h_cont_63 := hm v
    have h_loc_5514 := h_loc_1626 v
    have hqv := hq v
    have hAv := hA v
    have h_loc_23904 := hA' v
    refine ⟨⟨fun s => ?_, ⟨?_, ?_, fun _ => ?_⟩, ?_, ⟨?_, ?_, ?_, fun h => (Bool.false_ne_true h).elim⟩⟩, ?_, ?_⟩
    · fin_cases s
      · show 0 ≤ o 0; rw [h0]; linarith
      · show 0 ≤ o 1; rw [h1]; linarith
      · show 0 ≤ o 2; rw [h2]; linarith
      · show 0 ≤ o 3; rw [h3]; linarith
      · show 0 ≤ o 4; rw [h4]; linarith
      · show 0 ≤ o 5; rw [h5]; linarith
    · rw [h0, h1]; linarith
    · rw [h1, h2]; linarith
    · rw [h0, h2]
    · show ((1 : ℕ) : ℝ) * (o 5 + o 2) = ((r : ℕ) : ℝ) * o 3 + ((1 : ℕ) : ℝ) * (o 4 + o 1)
      rw [h5, h2, h3, h4, h1]; push_cast; ring
    · rw [h0, h1, h2, h3]; linarith
    · rw [h0, h1, h2, h4]; linarith
    · rw [h0, h1, h2, h5]; linarith
    · rw [h1]; linarith
    · rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; linarith

end w_arith.Flat.LieFactorIsomorphism
