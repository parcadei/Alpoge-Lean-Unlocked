import P.ExistsGluedResidueData_M36312

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module

private lemma phase_empty_left {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phased_period_coordinate s ∅ J = ∏ i ∈ J, s i := by
  simp [phased_period_coordinate]

private def extend_subset_coefficients {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0

private lemma extend_coeff_map {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : extend_subset_coefficients f c (J.map f) = c J := by
  simp [extend_subset_coefficients, Finset.preimage_map]

private lemma extend_coeff_eq_zero_of_not_image {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (blo_104 : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : extend_subset_coefficients f c J = 0 := by
  unfold extend_subset_coefficients
  split_ifs with h
  · exact absurd ⟨_, h⟩ blo_104
  · rfl

private lemma value_pushforward {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : value_1 s (extend_subset_coefficients f c) = value_1 (s ∘ f) c := by
  unfold value_1
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, extend_coeff_map,
      phase_empty_left, Finset.prod_map, Function.comp_apply]
  · intro J _ blo_104
    rw [extend_coeff_eq_zero_of_not_image f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact blo_104 (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))

private lemma weight_bound_pushforward {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : all_support_weights_le ℓ c B) : all_support_weights_le ℓ (extend_subset_coefficients f c) B := by
  intro J
  by_cases blo_104 : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := blo_104
    rw [extend_coeff_map, Finset.card_map]
    exact h J₀
  · rw [extend_coeff_eq_zero_of_not_image f c J blo_104]
    simpa using hB

private lemma bounded_integral_lifts_mono {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : BoundedIntegralLifts s Λ) (hΛ : Λ ≤ Λ') :
    BoundedIntegralLifts s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.mab_100 x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩

private lemma coe_integer_cast {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]

private lemma coe_add_int_cast {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]

private def integer_coordinate {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉

private lemma add_integer_coordinate_ne {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (integer_coordinate K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - integer_coordinate K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [coe_add_int_cast, coe_integer_cast] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((integer_coordinate K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - integer_coordinate K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [integer_coordinate] at habs hh
  push_cast at habs hh
  linarith

private lemma abs_integer_coordinate_le {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(integer_coordinate K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold integer_coordinate
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma house_add_integer_coordinate_le {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (integer_coordinate K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((integer_coordinate K x : ℤ) : F)
  rw [house_intCast] at h
  have := abs_integer_coordinate_le K x
  rw [coe_add_int_cast]
  push_cast at h
  linarith

private lemma auxiliary_sum_le_double {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]

private lemma log_discriminant_nonneg_3 (F : Type) [Field F] [NumberField F] : 0 ≤ log_discriminant F := by
  unfold log_discriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma one_le_chart_finrank (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)

private lemma one_le_matrix_height_constant (F : Type) [Field F] [NumberField F] :
    1 ≤ matrix_height_constant F := by
  have hl := log_discriminant_nonneg_3 F
  have hn := one_le_chart_finrank F
  have abv_100 : (6 : ℝ) ≤ 3 * degree_exponential_bound F := by
    unfold degree_exponential_bound
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold matrix_height_constant
  linarith [Real.log_le_log (by norm_num) abv_100]

private lemma degree_le_exp (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (matrix_height_constant F) ∧
      degree_exponential_bound F ≤ Real.exp (matrix_height_constant F) := by
  have hl := log_discriminant_nonneg_3 F
  have hn := one_le_chart_finrank F
  have hc : 0 < degree_exponential_bound F := by unfold degree_exponential_bound; positivity
  have he : Real.exp (matrix_height_constant F) = 3 * degree_exponential_bound F * Real.exp (log_discriminant F) := by
    unfold matrix_height_constant
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have uniform_point_valuation_bound : (finrank ℚ F : ℝ) ≤ degree_exponential_bound F := by
    unfold degree_exponential_bound
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith

private lemma one_add_log_rank_le (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ inp_100 F := by
  have hn := one_le_chart_finrank F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold inp_100
  push_cast
  nlinarith

private lemma field_parameters_le_exp (F : Type) [Field F] [NumberField F] :
    8 * inp_100 F * finrank ℚ F * degree_exponential_bound F ≤
      Real.exp (10 * inp_100 F * matrix_height_constant F) := by
  obtain ⟨hn, hc⟩ := degree_le_exp F
  have hD := one_le_matrix_height_constant F
  have hd : (2 : ℝ) ≤ inp_100 F := by
    have : 2 ≤ inp_100 F := Nat.le_add_left 2 _
    exact_mod_cast this
  have h_loc_9582 : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have h_diff_20 : (inp_100 F : ℝ) ≤ Real.exp (inp_100 F * matrix_height_constant F) := by
    have := Real.add_one_le_exp ((inp_100 F : ℝ) * matrix_height_constant F)
    nlinarith
  calc 8 * (inp_100 F : ℝ) * finrank ℚ F * degree_exponential_bound F
      ≤ Real.exp 7 * Real.exp (inp_100 F * matrix_height_constant F) * Real.exp (matrix_height_constant F) *
          Real.exp (matrix_height_constant F) := by
        gcongr
        unfold degree_exponential_bound
        have := log_discriminant_nonneg_3 F
        positivity
    _ = Real.exp (7 + inp_100 F * matrix_height_constant F + matrix_height_constant F + matrix_height_constant F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * inp_100 F * matrix_height_constant F) := by
        apply Real.exp_le_exp.mpr
        nlinarith

private lemma explicit_growth_inequalities {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have abv_100 : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have h_loc_9582 : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_loc_102 : d ^ 2 * L = d * (d * L) := by ring
  have hlo_156 : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h_loc_5274 : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith

theorem arithmetic_poly_condition_holds : polynomial_criterion_of_matrix_derivation_degree := by
  intro h_le_7064 hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, h_arg_8652⟩ := h_le_7064 F
  have has_deriv_at_linear_mul_difference : 2 ≤ inp_100 F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ inp_100 F := by exact_mod_cast has_deriv_at_linear_mul_difference
  have hD := one_le_matrix_height_constant F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := matrix_height_constant F + Real.log ((K : ℝ) + 1) with hL
  have coefficient_norm_4 : 1 ≤ L := by linarith
  obtain ⟨exists_uniform_quadratic_action_bound, h_loc_10522, h_arg_11585, h_arg_7170, h_arg_8539, h_arg_10111, h_arg_10796, h_arg_6631⟩ :=
    explicit_growth_inequalities (d := (inp_100 F : ℝ)) (D := matrix_height_constant F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * inp_100 F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have h_loc_24490 : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_loc_15676 : Real.exp 1 * Real.exp (200 * inp_100 F * matrix_height_constant F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * inp_100 F * matrix_height_constant F) := Real.one_le_exp (by positivity)
  have intertwine_transformed_operator : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * inp_100 F * matrix_height_constant F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ h_loc_15676
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ h_loc_15676
    have h_le_511 : 2 ≤ Real.exp 1 * Real.exp (200 * inp_100 F * matrix_height_constant F) := by
      have := mul_le_mul intertwine_transformed_operator hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right h_le_511 (by linarith)
  have h_loc_8429 : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have h_le_2507 : 8 * inp_100 F * finrank ℚ F * degree_exponential_bound F ≤ (g : ℝ) := by
    refine (field_parameters_le_exp F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, h_loc_17619⟩ := hCF F g h_le_2507
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have h_loc_19755 : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have h_le_7570 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have h_le_4315 : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => integer_coordinate K (s₀ i)
  let s' : Fin (r₀ + (inp_100 F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (integer_coordinate K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (inp_100 F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (inp_100 F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (inp_100 F + 1) ↪ Fin (r₀ + (inp_100 F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (inp_100 F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have h_loc_843 : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have h_loc_16030 : s' (Fin.natAdd (r₀ + (inp_100 F + 1)) 0) = θ + (integer_coordinate K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have h_loc_10794 : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * inp_100 F * matrix_height_constant F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have h_loc_2028 : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * inp_100 F * matrix_height_constant F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := auxiliary_sum_le_double hx hX1 hK1 h_loc_15676
    linarith
  have h_loc_2879 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [h_loc_19755]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (house_add_integer_coordinate_le K (s₀ i)).trans (h_loc_2028 _ (hs₀ i))
      · rw [h_loc_843 j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, h_loc_16030]
      exact (house_add_integer_coordinate_le K θ).trans (h_loc_2028 _ h_loc_10794)
  set Λ₁ : ℝ := 10 ^ 5 * (inp_100 F : ℝ) ^ 2 * L with h_cont_51
  have hr' : ((r₀ + (inp_100 F + 1) + 1 : ℕ) : ℝ) ≤ 9 * inp_100 F := by
    have : r₀ + (inp_100 F + 1) + 1 ≤ 9 * inp_100 F := by omega
    exact_mod_cast this
  have h_loc_7648 : ℓ * ((r₀ + (inp_100 F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (inp_100 F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (inp_100 F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * inp_100 F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, h_cont_51]; exact h_arg_8539
  have h_loc_10815 : BoundedIntegralLifts s₀ Λ₁ := bounded_integral_lifts_mono h_arg_8652 (by rw [h_cont_51]; exact h_arg_10111)
  have h_loc_15670 : BoundedIntegralLifts s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ h_loc_10815 (fun i => hs'₀ i) h_le_7570 h_loc_7648
      (fun i => by
        rw [h_loc_19755]
        have := abs_integer_coordinate_le K (s₀ i)
        have := h_loc_2028 _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      h_loc_2879
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (inp_100 F : ℝ) ^ 2 * L := by rw [h_cont_51]; exact h_arg_10796
  have hG : (0 : ℝ) < (2 * g) ^ inp_100 F * g := by positivity
  refine ⟨r₀ + (inp_100 F + 1) + 1, s', Fin.natAdd (r₀ + (inp_100 F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), integer_coordinate K θ, ℓ, ?_, ?_, h_loc_16030, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact add_integer_coordinate_ne K (s₀ i) u hu
      · rw [h_loc_843 j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, h_loc_16030]
      exact add_integer_coordinate_ne K θ u hu
  · refine ⟨bounded_integral_lifts_mono h_loc_15670 hΛ, h_loc_2879, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := one_add_log_rank_le F
      have analytic_polynomial_condition_of_special_linear : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (inp_100 F : ℝ) ^ 2 := by gcongr
      unfold independence_constant
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => extend_subset_coefficients e₁ (c i), (2 * g) ^ inp_100 F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => value_1 s' (extend_subset_coefficients e₁ (c i))) = fun i => value_1 t (c i) :=
          funext fun i => by rw [value_pushforward, show s' ∘ e₁ = t from funext h_loc_843]
        rw [this]
        exact hframe
      · exact weight_bound_pushforward e₁ (by positivity) (h_loc_17619 i)

theorem arithmetic_polynomial_condition_holds_6 : polynomial_criterion_of_matrix_derivation_degree := arithmetic_poly_condition_holds

end w_arith.AllDegreesForm_1
