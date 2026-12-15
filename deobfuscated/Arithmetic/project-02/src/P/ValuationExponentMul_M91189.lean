import P.ExistsJointModularModel_M34108
import P.ModularSizeMulLe_M89165
import P.NumberFieldDegreeConditionHolds_M52525

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace admissible_family_bound

variable {F : Type} [Field F] [NumberField F]

theorem finite_multiplicity_span_singleton (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) :
    FiniteMultiplicity v.asIdeal (Ideal.span {x}) :=
  FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])

theorem valuation_exponent_mul (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le v (x * y) = valuation_pow_degree_le_of_total_degree_le v x + valuation_pow_degree_le_of_total_degree_le v y := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (by rw [Ideal.span_singleton_mul_span_singleton]; exact finite_multiplicity_span_singleton v (mul_ne_zero hx hy))

theorem valuation_exponent_pow (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (j : ℕ) : valuation_pow_degree_le_of_total_degree_le v (x ^ j) = j * valuation_pow_degree_le_of_total_degree_le v x := by
  induction j with
  | zero =>
    rw [pow_zero, zero_mul]
    unfold valuation_pow_degree_le_of_total_degree_le
    exact (multiplicity_eq_zero (finite_multiplicity_span_singleton v one_ne_zero)).2 (by
      rw [Ideal.dvd_span_singleton]
      exact fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h))
  | succ j ih => rw [pow_succ, valuation_exponent_mul v (pow_ne_zero _ hx) hx, ih]; ring

theorem mem_ideal_pow_iff_le_valuation (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (j : ℕ) :
    x ∈ v.asIdeal ^ j ↔ j ≤ valuation_pow_degree_le_of_total_degree_le v x := by
  rw [← Ideal.dvd_span_singleton]
  exact (finite_multiplicity_span_singleton v hx).pow_dvd_iff_le_multiplicity

theorem exists_pos_nat_mem_prime_power (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    ∃ N : ℕ, (N : 𝓞 F) ∈ v.asIdeal ^ j ∧ 0 < N := by
  refine ⟨Ideal.absNorm v.asIdeal ^ j, ?_, ?_⟩
  · push_cast
    exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) j
  · exact pow_pos (Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)) j

theorem ring_condition_of_prime_powers (hT : vanishing_differential_condition_1) (hL : has_prime_decomposition) (x : 𝓞 F)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ distinguished_ideal_1 F →
      ¬ v.asIdeal ^ (e + 1) ∣ distinguished_ideal_1 F → x ∈ v.asIdeal ^ e) : ring_element_condition_1 2 x :=
  hT _ x (hL F x fun v e h1 h2 => by
    obtain ⟨N, hN, lie_103⟩ := exists_pos_nat_mem_prime_power v (e - 1)
    exact ⟨0, N, hN, lie_103, by rw [zero_pow lie_103.ne', sub_zero]; exact hx v e h1 h2⟩)

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)

theorem translated_modular_norm_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by simp [lie_hom_of_commutator, NumberField.house]

theorem height_pow_le_mul (x : 𝓞 F) (j : ℕ) : lie_hom_of_commutator (x ^ j) ≤ j * lie_hom_of_commutator x := by
  induction j with
  | zero => simp [translated_modular_norm_one]
  | succ j ih =>
    rw [pow_succ]
    have := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F (x ^ j) x).1
    push_cast
    linarith

theorem pair_height_valuation_bounds {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : TrivialPolynomialReduction x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ lie_hom_of_commutator (![a, b, a + b] j) ≤ θ ∧ lie_hom_of_commutator (![b, a, a] j) ≤ θ ∧
      ∀ v : HeightOneSpectrum (𝓞 F), valuation_pow_degree_le_of_total_degree_le v (![a, b, a + b] j) + valuation_pow_degree_le_of_total_degree_le v (![b, a, a] j) ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc : a + b ≠ 0 := right_ne_zero_of_mul h0
  obtain ⟨la, lb, lc, -⟩ := hB.le
  have h_loc_11950 : ∀ v, valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) = valuation_pow_degree_le_of_total_degree_le v a + valuation_pow_degree_le_of_total_degree_le v b + valuation_pow_degree_le_of_total_degree_le v (a + b) := fun v => by
    rw [valuation_exponent_mul v (mul_ne_zero ha hb) hc, valuation_exponent_mul v ha hb]
  fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> refine ⟨by assumption, by assumption, by assumption, by assumption,
      fun v => by rw [h_loc_11950 v]; omega⟩

theorem finite_norm_le_valuation_product {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : TrivialPolynomialReduction x θ a b) (v : HeightOneSpectrum (𝓞 F)) :
    3 * finite_place_norm_1 v ≤ valuation_pow_degree_le_of_total_degree_le v (a * b * (a + b)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hc : a + b ≠ 0 := right_ne_zero_of_mul h0
  have hD : distinguished_ideal_1 F ≤ v.asIdeal ^ finite_place_norm_1 v :=
    le_trans Ideal.mul_le_left (Ideal.le_of_dvd (pow_multiplicity_dvd v.asIdeal (differentIdeal ℤ (𝓞 F))))
  have hm : ∀ z ∈ distinguished_ideal_1 F, z ≠ 0 → finite_place_norm_1 v ≤ valuation_pow_degree_le_of_total_degree_le v z := fun z hz h_loc_8439 => (mem_ideal_pow_iff_le_valuation v h_loc_8439 _).1 (hD hz)
  rw [valuation_exponent_mul v (mul_ne_zero ha hb) hc, valuation_exponent_mul v ha hb]
  have h1 := hm a hB.mem.1 ha
  have h2 := hm b hB.mem.2 hb
  have h3 := hm (a + b) (Ideal.add_mem _ hB.mem.1 hB.mem.2) hc
  omega

theorem threshold_nonneg {x : F} {θ : ℝ} {a b : 𝓞 F} (hB : TrivialPolynomialReduction x θ a b) : 0 ≤ θ := by
  have h1 := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).1
  refine le_trans ?_ hB.le.2.2.2
  unfold number_field_bound_1
  exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))])

theorem exists_power_congruent_mod_prime_pow (hT : vanishing_differential_condition_1) (hL : has_prime_decomposition) (x : 𝓞 F)
    (hx : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ distinguished_ideal_1 F →
      ¬ v.asIdeal ^ (e + 1) ∣ distinguished_ideal_1 F → ∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧
        x - z ^ N ∈ v.asIdeal ^ e) : ring_element_condition_1 2 x :=
  hT _ x (hL F x hx)

theorem lie_hom_map_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by simp [lie_hom_of_commutator, NumberField.house]

theorem admissible_exponent_pos {r : ℕ} (f : AdmissiblePolynomialFamily r) : 0 < f.e := by
  rcases f with f | f <;> simp [AdmissiblePolynomialFamily.e]

theorem exponent_le_finite_norm_add_one (v : HeightOneSpectrum (𝓞 F)) (e : ℕ) (he : v.asIdeal ^ e ∣ distinguished_ideal_1 F) :
    e ≤ finite_place_norm_1 v + 1 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = δ := ⟨_, rfl⟩
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hlo_118 : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD0 (le_bot_iff.1 (h ▸ Ideal.le_radical))
  have h_loc_14659 : ¬ IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  have hP0 : v.asIdeal ≠ 0 := v.ne_bot
  have hPp : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
  have fin : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → FiniteMultiplicity v.asIdeal I := fun I hI =>
    FiniteMultiplicity.of_not_isUnit h_loc_14659 hI
  obtain ⟨D', hD'⟩ := pow_multiplicity_dvd v.asIdeal (differentIdeal ℤ (𝓞 F))
  rw [hδ] at hD'
  have h_loc_1061 : ¬ v.asIdeal ∣ D' := by
    intro h
    have h1 : v.asIdeal ^ (δ + 1) ∣ differentIdeal ℤ (𝓞 F) := by
      rw [pow_succ, hD']
      exact mul_dvd_mul_left _ h
    have := ((fin _ hD0).pow_dvd_iff_le_multiplicity).1 h1
    omega
  have hle : v.asIdeal * D' ≤ (differentIdeal ℤ (𝓞 F)).radical := by
    intro z hz
    refine ⟨δ + 1, ?_⟩
    rw [hD']
    have h1 := Ideal.pow_mem_pow hz (δ + 1)
    rw [mul_pow] at h1
    exact Ideal.mul_mono (Ideal.pow_le_pow_right (Nat.le_succ _)) (Ideal.pow_le_self (Nat.succ_ne_zero _)) h1
  have h_le_389 : ¬ v.asIdeal ^ 2 ∣ (differentIdeal ℤ (𝓞 F)).radical := by
    intro h
    have h2 : v.asIdeal ^ 2 ∣ v.asIdeal * D' := Ideal.dvd_iff_le.2 (le_trans hle (Ideal.le_of_dvd h))
    rw [pow_two] at h2
    exact h_loc_1061 ((mul_dvd_mul_iff_left hP0).1 h2)
  have h_loc_23855 : multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)).radical ≤ 1 := by
    by_contra h
    exact h_le_389 (((fin _ hlo_118).pow_dvd_iff_le_multiplicity).2 (by omega))
  have hmul := multiplicity_mul hPp (fin _ (mul_ne_zero hD0 hlo_118))
  have := ((fin _ (mul_ne_zero hD0 hlo_118)).pow_dvd_iff_le_multiplicity).1 he
  unfold distinguished_ideal_1 at this
  unfold finite_place_norm_1
  omega

theorem valuation_power_cofinality (v : HeightOneSpectrum (𝓞 F)) : ∃ ϖ : 𝓞 F, ϖ ≠ 0 ∧ valuation_pow_degree_le_of_total_degree_le v ϖ = 1 := by
  have eva_108 : v.asIdeal ^ 2 ≠ v.asIdeal := by
    intro h
    have h1 : v.asIdeal * v.asIdeal = v.asIdeal * 1 := by rw [mul_one, ← pow_two, h]
    have := mul_left_cancel₀ (show v.asIdeal ≠ 0 from v.ne_bot) h1
    exact v.isPrime.ne_top (by rw [this, Ideal.one_eq_top])
  obtain ⟨ϖ, hϖ, h_lt_115⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) eva_108)
  have h0 : ϖ ≠ 0 := fun h => h_lt_115 (h ▸ Submodule.zero_mem _)
  refine ⟨ϖ, h0, le_antisymm ?_ ?_⟩
  · by_contra h
    exact h_lt_115 ((mem_ideal_pow_iff_le_valuation v h0 2).2 (by omega))
  · exact (mem_ideal_pow_iff_le_valuation v h0 1).1 (by rwa [pow_one])

theorem order_eq_of_congr_pow (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} (hc : c ≠ 0)
    (hz : z - c ∈ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v c + 1)) : z ≠ 0 ∧ valuation_pow_degree_le_of_total_degree_le v z = valuation_pow_degree_le_of_total_degree_le v c := by
  have hc1 : c ∉ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v c + 1) := fun h => by
    have := (mem_ideal_pow_iff_le_valuation v hc _).1 h
    omega
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    rw [zero_sub, Ideal.neg_mem_iff] at hz
    exact hc1 hz
  refine ⟨h_loc_8439, le_antisymm ?_ ?_⟩
  · by_contra h
    have := Ideal.sub_mem _ ((mem_ideal_pow_iff_le_valuation v h_loc_8439 _).2 (by omega : valuation_pow_degree_le_of_total_degree_le v c + 1 ≤ valuation_pow_degree_le_of_total_degree_le v z)) hz
    rw [sub_sub_cancel] at this
    exact hc1 this
  · refine (mem_ideal_pow_iff_le_valuation v h_loc_8439 _).1 ?_
    have := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) hz) ((mem_ideal_pow_iff_le_valuation v hc _).2 le_rfl)
    rwa [sub_add_cancel] at this

theorem log_height_le_log_add_log {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    lie_hom_of_commutator z ≤ Real.log B := by
  unfold lie_hom_of_commutator
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB ?_)
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  rw [NumberField.canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

theorem weighted_log_le_log_abs_norm {x : 𝓞 F} (hx : x ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v x : ℝ) * paired_integrals_eq_diagonal v ≤ Real.log (Ideal.absNorm (Ideal.span {x})) := by
  have hdvd : ∏ v ∈ S, v.asIdeal ^ valuation_pow_degree_le_of_total_degree_le v x ∣ Ideal.span {x} := by
    refine Finset.prod_dvd_of_coprime ?_ fun v _ => pow_multiplicity_dvd _ _
    intro v _ w _ hvw
    exact IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun h => hvw (HeightOneSpectrum.ext h)))
  have lie_103 : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero lie_103) (map_dvd Ideal.absNorm hdvd)
  rw [map_prod] at hle
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), 0 < Ideal.absNorm v.asIdeal := fun v =>
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (valuation_pow_degree_le_of_total_degree_le v x : ℝ) * paired_integrals_eq_diagonal v
      = Real.log (∏ v ∈ S, ((Ideal.absNorm (v.asIdeal ^ valuation_pow_degree_le_of_total_degree_le v x) : ℕ) : ℝ)) := by
        rw [Real.log_prod]
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_pow, Nat.cast_pow, Real.log_pow]
          rfl
        · intro v _
          have := hpos v
          rw [map_pow, Nat.cast_pow]
          positivity
    _ ≤ _ := by
        refine Real.log_le_log ?_ (by exact_mod_cast hle)
        refine Finset.prod_pos fun v _ => ?_
        have := hpos v
        rw [map_pow, Nat.cast_pow]
        positivity

theorem log_norm_le_of_bad_reduction {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) ≤ finrank ℚ F * lie_hom_of_commutator x := by
  have h := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F x x).2
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm derivation_finset_prod at h
  rw [div_le_iff₀ hd] at h
  rw [Ideal.absNorm_span_singleton]
  calc Real.log ((Algebra.norm ℤ x).natAbs : ℝ) ≤ Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|) := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact Real.log_le_log (by
          have : (Algebra.norm ℤ x) ≠ 0 := by
            rwa [Ne, Algebra.norm_eq_zero_iff]
          positivity) (le_max_right _ _)
    _ ≤ _ := by linarith

theorem log_norm_le_twice_rank_mul_discriminant :
    Real.log (Ideal.absNorm (distinguished_ideal_1 F)) ≤ 2 * (finrank ℚ F * log_discriminant F) := by
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have h_loc_9999 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hdvd : (differentIdeal ℤ (𝓞 F)).radical ∣ differentIdeal ℤ (𝓞 F) := Ideal.dvd_iff_le.2 Ideal.le_radical
  have hR := Nat.le_of_dvd h_loc_9999 (map_dvd Ideal.absNorm hdvd)
  have h_lt_205 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical := Nat.pos_of_ne_zero fun h => by
    rw [Ideal.absNorm_eq_zero_iff] at h
    exact hD0 (le_bot_iff.1 (h ▸ Ideal.le_radical))
  have has_matrix_derivative_at_ratio : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hd : (finrank ℚ F : ℝ) * log_discriminant F = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := by
    unfold log_discriminant
    rw [NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F), Nat.cast_natAbs, Int.cast_abs]
    field_simp
  unfold distinguished_ideal_1
  rw [map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), hd]
  have := Real.log_le_log (by exact_mod_cast h_lt_205) (by exact_mod_cast hR :
    ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical : ℕ)  : ℝ) ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)))
  linarith

theorem dvd_of_valuation_exponents_le {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), valuation_pow_degree_le_of_total_degree_le v x ≤ valuation_pow_degree_le_of_total_degree_le v z) : x ∣ z := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.dvd_iff_le]
  have hx' : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hz' : Ideal.span {z} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hx' hz', Multiset.le_iff_count]
  intro P
  by_cases hP : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})
  · have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have wed_100 := h ⟨P, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
    unfold valuation_pow_degree_le_of_total_degree_le at wed_100
    rwa [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible hx',
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible hz', normalize_eq] at wed_100
  · rw [Multiset.count_eq_zero.2 hP]
    exact Nat.zero_le _

theorem pos_log_embedding_le_height (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ lie_hom_of_commutator z := by
  have hwz : w (z : F) ≤ house (z : F) := by
    rw [← InfinitePlace.norm_embedding_eq w, NumberField.house, ← NumberField.canonicalEmbedding.apply_at]
    exact norm_le_pi_norm _ _
  rw [Real.posLog_def]
  refine max_le (integer_invariant_nonneg z) ?_
  beta_reduce
  unfold lie_hom_of_commutator
  rcases (apply_nonneg w (z : F)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (le_max_left _ _)
  · exact Real.log_le_log h (le_trans hwz (le_max_right _ _))

theorem log_abs_norm_span_le {Q L : 𝓞 F} (hQ : Q ≠ 0) :
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) + Real.log (Ideal.absNorm (Ideal.span {Q})) ≤
      finrank ℚ F * (lie_hom_of_commutator L + lie_hom_of_commutator Q) := by
  have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hQ
  have hw : ∀ w : InfinitePlace F, 0 < w (Q : F) := fun w => InfinitePlace.pos_iff.2 hQF
  have height_bound_prod : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Q : F)) =
      Real.log (Ideal.absNorm (Ideal.span {Q})) := by
    have h1 := InfinitePlace.prod_eq_abs_norm (Q : F)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    have h2 : ((Algebra.norm ℤ Q : ℤ) : ℝ) = ((Algebra.norm ℚ (Q : F) : ℚ) : ℝ) := by
      rw [← Algebra.coe_norm_int, Rat.cast_intCast]
    rw [h2, ← Rat.cast_abs, ← h1, Real.log_prod]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Real.log_pow]
    · intro w _
      exact pow_ne_zero _ (hw w).ne'
  have h_loc_5629 : ∀ w : InfinitePlace F, Real.posLog (w ((L : F) / Q)) + Real.log (w (Q : F)) ≤
      Real.posLog (w (L : F)) + Real.posLog (w (Q : F)) := fun w => by
    rw [map_div₀, div_eq_mul_inv]
    have h1 := Real.posLog_mul (x := w (L : F)) (y := (w (Q : F))⁻¹)
    have h2 := Real.posLog_sub_posLog_inv (x := w (Q : F))
    linarith
  calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w ((L : F) / Q)) +
        Real.log (Ideal.absNorm (Ideal.span {Q}))
      = ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.posLog (w ((L : F) / Q)) + Real.log (w (Q : F))) := by
        rw [← height_bound_prod, ← Finset.sum_add_distrib]
        simp only [mul_add]
    _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (lie_hom_of_commutator L + lie_hom_of_commutator Q) := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := h_loc_5629 w
        have := pos_log_embedding_le_height w L
        have := pos_log_embedding_le_height w Q
        linarith
    _ = finrank ℚ F * (lie_hom_of_commutator L + lie_hom_of_commutator Q) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem pow_norm_pow_sub_mem_prime (v : HeightOneSpectrum (𝓞 F)) (t : 𝓞 F) (j : ℕ) :
    t ^ (Ideal.absNorm v.asIdeal ^ j) - t ∈ v.asIdeal := by
  haveI := v.isMaximal
  letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  have eva_108 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by
    rwa [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply])
  letI := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hcard : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hcard, FiniteField.pow_card_pow, sub_self]

theorem valuation_neg (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : valuation_pow_degree_le_of_total_degree_le v (-z) = valuation_pow_degree_le_of_total_degree_le v z := by
  unfold valuation_pow_degree_le_of_total_degree_le
  rw [Ideal.span_singleton_neg]

theorem exists_common_number_field (v : HeightOneSpectrum (𝓞 F)) {l l' : 𝓞 F} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (h : valuation_pow_degree_le_of_total_degree_le v l = valuation_pow_degree_le_of_total_degree_le v l') : ∃ t : 𝓞 F, l - t * l' ∈ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v l' + 1) := by
  have blo_104 : Ideal.span {l'} ⊔ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v l' + 1) ∣ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v l' + 1) :=
    Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, h_loc_24711⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime v.ne_bot v.isPrime) _).1 blo_104
  rw [associated_iff_eq] at h_loc_24711
  have hiu : i ≤ valuation_pow_degree_le_of_total_degree_le v l' := by
    by_contra hc
    have hi' : i = valuation_pow_degree_le_of_total_degree_le v l' + 1 := by omega
    have h1 : Ideal.span {l'} ≤ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v l' + 1) := by
      rw [← hi', ← h_loc_24711]
      exact le_sup_left
    have := (mem_ideal_pow_iff_le_valuation v hl' _).1 (h1 (Ideal.mem_span_singleton_self l'))
    omega
  have h_mem_1720 : l ∈ Ideal.span {l'} ⊔ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v l' + 1) := by
    rw [h_loc_24711]
    exact Ideal.pow_le_pow_right hiu ((mem_ideal_pow_iff_le_valuation v hl _).2 (by omega))
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h_mem_1720
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact ⟨t, by rw [← hyz, add_sub_cancel_left]; exact hz⟩

theorem exists_integral_power_approximation (v : HeightOneSpectrum (𝓞 F)) (δ : ℕ) {l l' : 𝓞 F} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (h : valuation_pow_degree_le_of_total_degree_le v l = valuation_pow_degree_le_of_total_degree_le v l') : ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ δ ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (δ + 1)) ∧ l - c * l' ≠ 0 ∧ valuation_pow_degree_le_of_total_degree_le v l' + 1 ≤ valuation_pow_degree_le_of_total_degree_le v (l - c * l') ∧
      valuation_pow_degree_le_of_total_degree_le v (l - c * l') ≤ valuation_pow_degree_le_of_total_degree_le v l' + δ + 1 := by
  obtain ⟨t, ht⟩ := exists_common_number_field v hl hl' h
  have hq : 0 < Ideal.absNorm v.asIdeal := Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  have hN : ((Ideal.absNorm v.asIdeal ^ δ : ℕ) : 𝓞 F) ∈ v.asIdeal ^ δ := by
    push_cast
    exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) δ
  have lie_103 : 0 < Ideal.absNorm v.asIdeal ^ δ := pow_pos hq δ
  have hs : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ∈ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v l' + 1) := by
    have h1 : (t ^ (Ideal.absNorm v.asIdeal ^ δ) - t) * l' ∈ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v l' + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (pow_norm_pow_sub_mem_prime v t δ) ((mem_ideal_pow_iff_le_valuation v hl' _).2 le_rfl)
    have := Ideal.sub_mem _ ht h1
    rw [show l - t * l' - (t ^ (Ideal.absNorm v.asIdeal ^ δ) - t) * l' =
      l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' by ring] at this
    exact this
  obtain ⟨ϖ, h_ne_zero_1094, hϖ⟩ := valuation_power_cofinality v
  by_cases hc : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ∈ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v l' + δ + 2)
  · refine ⟨t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1), ⟨t, _, hN, lie_103, ?_⟩, ?_⟩
    · rw [add_sub_cancel_left]
      exact (mem_ideal_pow_iff_le_valuation v (pow_ne_zero _ h_ne_zero_1094) _).2 (by rw [valuation_exponent_pow v h_ne_zero_1094, hϖ, mul_one])
    · have has_matrix_derivative_at_ratio : -(ϖ ^ (δ + 1) * l') ≠ 0 := neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ h_ne_zero_1094) hl')
      have finite_criterion_of_specialization : valuation_pow_degree_le_of_total_degree_le v (-(ϖ ^ (δ + 1) * l')) = valuation_pow_degree_le_of_total_degree_le v l' + δ + 1 := by
        rw [valuation_neg, valuation_exponent_mul v (pow_ne_zero _ h_ne_zero_1094) hl', valuation_exponent_pow v h_ne_zero_1094, hϖ]
        ring
      have := order_eq_of_congr_pow v has_matrix_derivative_at_ratio (z := l - (t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1)) * l') (by
        rw [finite_criterion_of_specialization, show l - (t ^ (Ideal.absNorm v.asIdeal ^ δ) + ϖ ^ (δ + 1)) * l' - -(ϖ ^ (δ + 1) * l') =
          l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' by ring]
        exact hc)
      refine ⟨this.1, ?_, ?_⟩ <;> rw [this.2, finite_criterion_of_specialization] <;> omega
  · have eva_108 : l - t ^ (Ideal.absNorm v.asIdeal ^ δ) * l' ≠ 0 := fun h0 => hc (h0 ▸ Submodule.zero_mem _)
    refine ⟨t ^ (Ideal.absNorm v.asIdeal ^ δ), ⟨t, _, hN, lie_103, by rw [sub_self]; exact Submodule.zero_mem _⟩,
      eva_108, (mem_ideal_pow_iff_le_valuation v eva_108 _).1 hs, ?_⟩
    by_contra h2
    exact hc ((mem_ideal_pow_iff_le_valuation v eva_108 _).2 (by omega))

theorem log_height_sub_mul_log_le (x y : 𝓞 F) : lie_hom_of_commutator (x - y) ≤ Real.log 2 + max (lie_hom_of_commutator x) (lie_hom_of_commutator y) := by
  have h1 : house ((x - y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    push_cast
    unfold NumberField.house
    rw [map_sub]
    exact norm_sub_le _ _
  unfold lie_hom_of_commutator
  have hX : 1 ≤ max 1 (house (x : F)) := le_max_left _ _
  have hY : 1 ≤ max 1 (house (y : F)) := le_max_left _ _
  have hx' : house (x : F) ≤ max 1 (house (x : F)) := le_max_right _ _
  have hy' : house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
  rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h | h
  · have h2 : max 1 (house ((x - y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := max_le (by linarith) (by linarith)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have h4 := Real.log_le_log (by positivity) h
    have := le_max_right (Real.log (max 1 (house (x : F)))) (Real.log (max 1 (house (y : F))))
    linarith
  · have h2 : max 1 (house ((x - y : 𝓞 F) : F)) ≤ 2 * max 1 (house (x : F)) := max_le (by linarith) (by linarith)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have := le_max_left (Real.log (max 1 (house (x : F)))) (Real.log (max 1 (house (y : F))))
    linarith

end admissible_family_bound

end w_arith.Flat.LieFactorIsomorphism
