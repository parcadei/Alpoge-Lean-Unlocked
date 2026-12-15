import P.Szpiro_M14091
import P.HeightOnePlaceBound_M25446

namespace w_arith.ValuedFieldExtensions_5.wit_100

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve_1

variable {F : Type} [Field F] [NumberField F] {C : SmoothCurve_1 F}

theorem mono {h h' : ℝ} (H : number_field_height_threshold C h) (e : h ≤ h') : number_field_height_threshold C h' :=
  fun E _ _ _ C' p S n hp hS => (H E C' p S n hp hS).trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))

theorem scaled_ball_mean_le_integral (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem finsum_over_fiber_eq_base_add_ite {g : ℕ} (hg : 2 ≤ g) : ∃ c : ℝ, (2 * g + 1) / (g - 1) = c ∧ 0 < c ∧ c ≤ 5 ∧ c * (g - 1) = 2 * g + 1 := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h : (0 : ℝ) < g - 1 := by linarith
  exact ⟨_, rfl, by positivity, by rw [div_le_iff₀ h]; linarith, div_mul_cancel₀ _ h.ne'⟩

theorem both {p q r : ℕ → ∀ (F : Type) [Field F] [NumberField F], SmoothCurve_1 F → ℝ → ℝ → Prop} (hp : smooth_curve_bound_criterion p)
    (hq : smooth_curve_bound_criterion q) (h : ∀ g, 2 ≤ g → ∃ u > (0 : ℝ), ∃ v > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F]
      (C : SmoothCurve_1 F) N e e', p g F C N e → q g F C N e' → r g F C N (u * e + v * e')) : smooth_curve_bound_criterion r := by
  intro g d ε hg hε
  obtain ⟨u, u0, v, v0, h⟩ := h g hg
  obtain ⟨A, hA⟩ := hp g d (ε / (2 * u)) hg (by positivity)
  obtain ⟨B, hB⟩ := hq g d (ε / (2 * v)) hg (by positivity)
  refine ⟨u * A + v * B, fun F _ _ C S N hd hC hS hN => ?_⟩
  convert h F C N _ _ (hA F C S N hd hC hS hN) (hB F C S N hd hC hS hN) using 1
  field_simp
  ring

theorem compare_local_measure_profiles (hD : weighted_log_norm_discriminant_estimate) :
    smooth_curve_bound_criterion fun g _ _ _ C N e => residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1 ≤ (2 * g - 2) * N + e := fun g d ε hg hε => by
  obtain ⟨B, hB⟩ := hD g d 2 ε hg le_rfl hε
  refine ⟨B, fun F _ _ C S N hd hC hS hN => ?_⟩
  have h1 := hB F C S (fun _ => 2 * g - 2) hd hC hS fun _ _ => Or.inl le_rfl
  rw [← Finset.mul_sum, ← mul_add, ← hN] at h1
  push_cast at h1
  linarith

theorem prime_log_norm_estimate (hE : dedekind_field_hypothesis_1) (f : finite_support_and_local_vanishing) : smooth_curve_bound_criterion fun g F _ _ C _ e => residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1 ≤
    (2 * g - 2) * Real.log |(discr F : ℝ)| +
      ∑ᶠ (l) (_ : filtration_data_of_injective_cast C l ≠ 0), number_field_constant_2 C l * Real.log (Ideal.absNorm l.asIdeal) + e := fun g d ε hg hε => by
  obtain ⟨B, hB⟩ := hE g d ε hg hε
  refine ⟨B, fun F _ _ C S N hd hC hS hN => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  have h1 := hB F C hd hC
  change _ ≤ _ + ∑ᶠ l ∈ {l | filtration_data_of_injective_cast C l ≠ 0}, _ + _ at h1 ⊢
  rw [finsum_mem_eq_finite_toFinset_sum _ f1] at h1 ⊢
  simp only [add_mul _ ε, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 : ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by_contra fun h => f1.mem_toFinset.1 hl ((f2 l).2 (hS l h)))
      fun _ _ _ => Real.log_natCast_nonneg _
  rw [hN]
  linarith [mul_le_mul_of_nonneg_left h2 hε.le]

theorem OverField_1 (hL : valuation_coefficient_bound) (hD : weighted_log_norm_discriminant_estimate) : Szpiro_1 := both hL (compare_local_measure_profiles hD) fun g hg => by
  obtain ⟨c, e, c0, -, c1⟩ := finsum_over_fiber_eq_base_add_ite hg
  refine ⟨1, one_pos, c, c0, fun F _ _ C N _ _ h1 h2 => mono h1 ?_⟩
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h2 c0.le, congrArg (· * N) c1]

theorem ideal_norm_of_number_field_data (hL : valuation_coefficient_bound) (hE : dedekind_field_hypothesis_1) (f : finite_support_and_local_vanishing) : ideal_norm_condition_2 :=
  both hL (prime_log_norm_estimate hE f) fun g hg => by
    obtain ⟨c, e, c0, -, c1⟩ := finsum_over_fiber_eq_base_add_ite hg
    refine ⟨1, one_pos, c, c0, fun F _ _ C N _ _ h1 h2 => mono h1 ?_⟩
    rw [e]
    linarith [mul_le_mul_of_nonneg_left h2 c0.le, congrArg (· * Real.log |(discr F : ℝ)|) c1]

theorem linear_height_estimate {g : ℝ} (hg : 2 ≤ g) {x y D T e e' : ℝ} (h1 : 4 * (g - 1) * x ≤ g * y + e)
    (h2 : y ≤ (2 * g - 2) * D + T + e') :
    x ≤ g / 2 * D + g / (4 * (g - 1)) * T + (1 / (4 * (g - 1)) * e + g / (4 * (g - 1)) * e') := by
  have h : 0 < 4 * (g - 1) := by linarith
  have h' : g - 1 ≠ 0 := by linarith
  refine le_of_mul_le_mul_left
    (h1.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h2 (by linarith)) e).trans_eq ?_)) h
  field_simp
  ring

theorem dedekind_bound_of_height_one (hL : matrix_family_valuation_condition) (hD : weighted_log_norm_discriminant_estimate) : smooth_curve_linear_bound := both hL (compare_local_measure_profiles hD) fun g hg => by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h : (0 : ℝ) < g - 1 := by linarith
  refine ⟨1 / (4 * (g - 1)), by positivity, g / (4 * (g - 1)), by positivity, fun F _ _ C N _ _ h1 h2 => ?_⟩
  simpa only [mul_zero, add_zero] using linear_height_estimate g2 (T := 0) h1 (by rwa [add_zero])

theorem ideal_norm_bound_of_field_bound (hL : matrix_family_valuation_condition) (hE : dedekind_field_hypothesis_1) (f : finite_support_and_local_vanishing) : smooth_curve_discr_prime_sum_bound :=
  both hL (prime_log_norm_estimate hE f) fun g hg => by
    have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    have h : (0 : ℝ) < g - 1 := by linarith
    exact ⟨_, by positivity, _, by positivity, fun F _ _ C N _ _ h1 h2 => linear_height_estimate g2 h1 h2⟩

omit [NumberField F] in
theorem scheme_bound_of_valuation_threshold {O : ValuationSubring F} (h : valuation_threshold_condition C O 0) : exists_integral_model_at_level C O 0 := by
  obtain ⟨ν, 𝒳, _, t, i, m, h, hm, -, hT⟩ := h
  refine ⟨𝒳, _, t, i, h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k _ o => ?_⟩
  rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro p hp
  have := hT k o {p} (by simpa using hp)
  rw [Finset.sum_singleton] at this
  exact this.not_gt (one_div_pos.2 (Nat.cast_pos.2 (hm _)))

omit [NumberField F] in
theorem self : SmoothCurve_1.is_curve_cover (𝟙 C.X) := by
  have e : Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 _ := Spec.map_id _
  unfold SmoothCurve_1.is_curve_cover
  rw [e]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem field_bound_of_ideal_norm (hL : ideal_norm_condition_2) (f : finite_support_and_local_vanishing) (hS : uniform_mordell_bound_statement) : finite_uniform_curve_bound_family := by
  intro F _ _ g η hg hη
  obtain ⟨c, e, c0, -, c1⟩ := finsum_over_fiber_eq_base_add_ite hg
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  obtain ⟨ε, ε0, rfl⟩ : ∃ ε > (0 : ℝ), η = (g - 1) * (2 * ε) := ⟨η / (2 * (g - 1)), by positivity, by field_simp⟩
  obtain ⟨A, hA⟩ := hL g (finrank ℚ F) ε hg ε0
  set D := Real.log |(discr F : ℝ)|
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (((4 * g + 2 + ε) * D + A) / ε))
  have fin : {l : HeightOneSpectrum (𝓞 F) | Ideal.absNorm l.asIdeal ≤ M}.Finite :=
    (Ideal.finite_setOf_absNorm_le M).preimage fun _ _ _ _ h => HeightOneSpectrum.ext h
  obtain ⟨n, T, hT⟩ := hS F fin.toFinset g hg
  refine ⟨n, T, fun C hC hν => hT C hC fun l hl => (f F C).2 l |>.1 (by_contra fun hb => hl ?_)⟩
  obtain ⟨f1, f2⟩ := f F C
  choose! k h1 h2 using hν
  have good : C.uniform_mordell_bound_1 f1.toFinset := fun l hl => (f2 l).1 (by simpa using hl)
  have a1 := hA F C _ _ le_rfl hC good rfl F C (𝟙 _) f1.toFinset k self fun l hl => h1 l (f1.mem_toFinset.1 hl)
  change _ ≤ _ * (_ + _ * ∑ᶠ l ∈ {l | filtration_data_of_injective_cast C l ≠ 0}, _ + _) at a1
  rw [finsum_mem_eq_finite_toFinset_sum _ f1, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : 2 * ε * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) + c * ∑ l ∈ f1.toFinset,
      number_field_constant_2 C l * Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left ?_ g1) (Real.log_natCast_nonneg _)
    linarith [h2 l (f1.mem_toFinset.1 hl), congrArg (· * number_field_constant_2 C l) c1]
  have le_one_sub_inv_mul := Finset.single_le_sum (f := fun l : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm l.asIdeal))
    (fun _ _ => Real.log_natCast_nonneg _) (f1.mem_toFinset.2 hb)
  rw [fin.mem_toFinset, Set.mem_setOf, ← Nat.cast_le (α := ℝ)]
  refine (Real.le_exp_of_log_le (le_one_sub_inv_mul.trans ?_)).trans hM
  rw [le_div_iff₀ ε0]
  linarith

theorem field_bound_of_arithmetic_estimate (hD : finite_uniform_curve_bound_family) : prime_ideal_height_condition := by
  intro F _ _ g m hg hm
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have eta_pos : (0 : ℝ) < (g - 1) * m - (2 * g + 1) * 3 / m := by
    have := (Nat.cast_lt (α := ℝ)).2 hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
    rw [sub_pos, div_lt_iff₀ m0]
    linarith
  obtain ⟨n, T, hT⟩ := hD F g _ hg eta_pos
  refine ⟨n, T, fun C hC hν => hT C hC fun l hl => ?_⟩
  obtain ⟨ν, h1, h2⟩ := hν l hl
  have denominator_ne_zero_and_spec : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
    (le_antisymm (iInf₂_le 0 (scheme_bound_of_valuation_threshold (by simpa [h] using h1))) bot_le))
  have a1 := ((subgroup_growth_condition.height_one_place_bound_2 F C l (hC ▸ hg)).2.2 _ h1).trans (subgroup_growth_condition.weighted_product_bounds (hC ▸ hg) (by positivity)).2
  have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
  have a3 := mul_le_mul_of_nonneg_left denominator_ne_zero_and_spec eta_pos.le
  refine ⟨_, h2, ?_⟩
  rw [div_eq_mul_inv] at a2 a3 ⊢
  push_cast
  linarith

end w_arith.ValuedFieldExtensions_5.wit_100
