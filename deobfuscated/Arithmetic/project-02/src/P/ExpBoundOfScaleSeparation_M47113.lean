import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

private theorem house_le_exp_height {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (lie_hom_of_commutator x) := by
  unfold lie_hom_of_commutator
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem projective_direction_singleton {A : MaskedCoefficientBounds} {C : Type} (ω : C → A.Pol_101) (h : ∃ b, ω b = 1)
    (P : A.IntegralFieldRealization) : projective_direction_relation P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold projective_direction_relation IntegralDifferentialBasis
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

private theorem exp_bound_of_scale_separation {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y + z + f + T + (4 * r + 3) * x ≤ J) (h_loc_9833 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) ≤
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have spe_100 : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have finite_prime_condition_of_max_valuation_diff : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have integral_polynomial_hypothesis_of_aux_conditions : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [integral_polynomial_hypothesis_of_aux_conditions, finite_prime_condition_of_max_valuation_diff]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

private theorem card_bounded_subsets_le (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_bounded_subsets_le r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_multiindices_le (m r : ℕ) : Fintype.card (linear_independence_data m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (linear_independence_data m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_bounded_subsets_le r m

section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ}
  (Φ : AdaptedUnimodularMatrix s m ℓ H T)

private theorem sum_prime_indices_le : ∑ I : arithmetic_growth_condition Φ, prime_index_1 Φ I ≤ m * (r + 1) ^ m := by
  calc ∑ I : arithmetic_growth_condition Φ, prime_index_1 Φ I ≤ ∑ _I : arithmetic_growth_condition Φ, m :=
        Finset.sum_le_sum fun I _ => Nat.sub_le _ _
    _ = Fintype.card (arithmetic_growth_condition Φ) * m := by simp
    _ ≤ (r + 1) ^ m * m :=
        Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (card_multiindices_le m r))
    _ = m * (r + 1) ^ m := mul_comm _ _

private theorem subset_weight_nonneg (z : Finset (Fin r) → ℝ) (hz : ∀ I, 0 ≤ z I) :
    0 ≤ subset_weight Φ z :=
  Finset.sum_nonneg fun I _ => mul_nonneg (Nat.cast_nonneg _) (hz _)

private theorem subset_weight_le_card_mul (z : Finset (Fin r) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ I, z I ≤ b) :
    subset_weight Φ z ≤ ((m * (r + 1) ^ m : ℕ) : ℝ) * b := by
  calc subset_weight Φ z ≤ ∑ I : arithmetic_growth_condition Φ, (prime_index_1 Φ I : ℝ) * b :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hz _) (Nat.cast_nonneg _)
    _ = ((∑ I : arithmetic_growth_condition Φ, prime_index_1 Φ I : ℕ) : ℝ) * b := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sum_prime_indices_le Φ) hb

private theorem coefficient_matrix_empty (I : arithmetic_growth_condition Φ) : square_matrix_of_coefficients Φ I ∅ = 0 := by
  unfold square_matrix_of_coefficients
  refine Finset.sum_eq_zero fun I' _ => ?_
  have h1 : ¬ I'.1 ⊆ ∅ := by
    intro h
    have h2 := I'.2.1
    rw [Finset.subset_empty.mp h] at h2
    simp at h2
  simp [phased_period_coordinate, h1]

private theorem coefficient_matrix_sum_eq_weighted_entry (I : arithmetic_growth_condition Φ) (c : Finset (Fin r) → ℤ) :
    ∑ J, square_matrix_of_coefficients Φ I J * (c J : 𝓞 F) = weighted_matrix_entry s Φ.g I.1 c := by
  unfold square_matrix_of_coefficients weighted_matrix_entry
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private theorem prime_index_extension (j : ℕ) :
    (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (prime_index_1 Φ)) fun _ : Unit => j) ∘
      Equiv.swap (Sum.inl (Sum.inl ()) : (Unit ⊕ arithmetic_growth_condition Φ) ⊕ Unit) (Sum.inr ()) =
      Sum.elim (Sum.elim (fun _ : Unit => j) (prime_index_1 Φ)) fun _ : Unit => j + 1 := by
  funext β
  rcases β with (⟨⟩ | I) | ⟨⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr]

end Flag

private theorem projective_direction_family_bound (h_arg_3385 : log_residue_norm_and_arithmetic_bounds) (h_arg_5375 : prime_place_comparison) {A : MaskedCoefficientBounds} {n : ℕ}
    (L : ArithmeticScaleData A n) (hU : L.ScaleSeparationBounds) {H T : ℝ} (G : BoundedIntegerFamily A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {m : ℕ} (Φ : AdaptedUnimodularMatrix G.s m G.ℓ H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.Pol_101) (z : C → ℝ) (D : ℝ) (c j : ℕ)
    (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (h_loc_15676 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z l)
    (h_loc_11950 : ∀ I, prime_index_1 Φ I ≤ n) (hj : j + 1 ≤ n)
    (hsum : j + ∑ I, prime_index_1 Φ I + (j + 1) + 2 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (blo_104 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (h_le_2650 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (h_loc_16229 : 4 * D ≤ L.U * L.J)
    (h0 : L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z)
      (block_sum_weights (Sum.elim (fun _ : Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j) (prime_index_1 Φ)) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z)
      (block_sum_weights (Sum.elim (fun _ : Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (prime_index_1 Φ)) fun _ : Unit => j + 1)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k) := by
  have h_loc_12705 : lie_hom_of_commutator (1 : A.Pol_101) ≤ L.J := by
    have h1 := (h_arg_3385 (1 : A.Pol_101) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have h_loc_14249 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have h_le_6234 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k h_arg_7169 =>
    intro hk
    have h_loc_23798 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have h_le_6805 : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) h_le_6234
      linarith
    have h_loc_18474 : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) h_le_6234
      linarith
    have h := h_arg_5375 L hU hbase (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z)
      (block_sum_weights (Sum.elim (fun _ : Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (prime_index_1 Φ)) fun _ : Unit => j + 1)
      (.inl (.inl ())) 1 (L.J - 5 * L.x) (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [h_loc_14249]; omega, h_loc_15676, by
        rintro ((⟨⟩ | I) | ⟨⟩)
        · simp only [Sum.elim_inl]
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact h_loc_11950 I
        · simp only [Sum.elim_inr]
          omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg h_le_6805]; linarith, by omega⟩
      (by rw [h_loc_14249]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero h_loc_12705 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (h_arg_7169 (by omega))
    · have h_loc_12675 : Function.update
          (Sum.elim (Sum.elim (fun _ : Unit => j - k) (prime_index_1 Φ)) fun _ : Unit => j + 1)
          (.inl (.inl ()))
          ((Sum.elim (Sum.elim (fun _ : Unit => j - k) (prime_index_1 Φ)) fun _ : Unit => j + 1)
            (.inl (.inl ())) - 1) =
          Sum.elim (Sum.elim (fun _ : Unit => j - (k + 1)) (prime_index_1 Φ)) fun _ : Unit => j + 1
              := by
        funext β
        rcases β with (⟨⟩ | I) | ⟨⟩
        · simp [Function.update] <;> omega
        · simp [Function.update]
        · simp [Function.update]
      rw [h_loc_12675] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [eventually_filtration_succ_eq] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with (⟨⟩ | I) | ⟨⟩
      · simp [gram_form_eq_quadratic_of_sum, block_sum_weights, Pi.single_apply, phased_period_coordinate]
      · simp [gram_form_eq_quadratic_of_sum, block_sum_weights, Pi.single_apply, coefficient_matrix_empty]
      · simp [gram_form_eq_quadratic_of_sum, block_sum_weights, Pi.single_apply]

private theorem adapted_matrix_coefficient_bound (h_arg_12437 : prime_number_field_hypothesis) {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n)
    (hU : L.ScaleSeparationBounds) {H T : ℝ} (G : BoundedIntegerFamily A.F n (L.U ^ 13) H T) {m : ℕ}
    (Φ : AdaptedUnimodularMatrix G.s m G.ℓ H T) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.Pol_101) (z : C → ℝ)
    (D : ℝ) (c j : ℕ)
    (h0 : L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z)
      (block_sum_weights (Sum.elim (fun _ : Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - j) (prime_index_1 Φ)) fun _ : Unit => j + 1) D c) :
    L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z) (block_sum_weights (square_matrix_of_coefficients Φ) fun _ : Unit => ω)
      (Sum.elim (prime_index_1 Φ) fun _ : Unit => j + 1) D c := by
  have h := ((h_arg_12437 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := arithmetic_growth_condition Φ ⊕ Unit)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) ?_ ?_
  · convert h using 1
    · funext β l
      rcases β with I | ⟨⟩ <;> rcases l with J | b <;> rfl
    · funext β
      rcases β with I | ⟨⟩ <;> rfl
  · intro a b hab
    rcases a with I | ⟨⟩ <;> rcases b with I' | ⟨⟩ <;> simp_all
  · rintro ((⟨⟩ | I) | ⟨⟩) h
    · simp
    · exact absurd ⟨Sum.inl I, rfl⟩ h
    · exact absurd ⟨Sum.inr (), rfl⟩ h

private theorem four_mul_sub_le_of_small {a b c : ℝ} (h1 : a ≤ c / 25) (h2 : 0 ≤ b) (h3 : 0 ≤ c) :
    4 * (a - b) ≤ c := by
  linarith

private theorem four_mul_abs_le_of_small {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ c / 25) (h3 : 0 ≤ c) : 4 * |a| ≤ c :=
    by
  rw [abs_of_nonneg h0]
  linarith

private theorem scale_parameter_bounds {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n) (hU : L.ScaleSeparationBounds) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have h_loc_270 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.hundred_le_u_of_scale_separation.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have abv_100 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨h_loc_270, by exact_mod_cast hU.hundred_le_u_of_scale_separation.2.1, by exact_mod_cast hU.hundred_le_u_of_scale_separation.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0

set_option maxHeartbeats 1000000 in
theorem finite_number_field_bound_2 : auxiliary_condition_28 := by
  intro h_loc_8418 h_arg_3385 h_loc_14840 h_arg_10992 h_loc_24042 h_arg_5375 h_arg_4340 h_arg_12187 h_arg_12437 A n L hU H T G c₀ h_loc_5702 C _ _
    ω z z₀ bounded_field_representation_one hω hxz hcard hzJ
  obtain ⟨h_loc_270, hn1, h_ne_zero_562, hUx, hJx, h_loc_7566⟩ := scale_parameter_bounds L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hx1 : 1 ≤ L.x := by linarith
  have h_le_1735 : 0 ≤ (L.U : ℝ) ^ 15 * L.x := mul_nonneg (by positivity) hx0
  have h_le_2650 : L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hx0
    linarith
  have h_loc_16021 : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have h_loc_12807 : 4 * H ≤ L.J := h_loc_5702.size.1
  have adj_101 : 0 ≤ T := h_loc_5702.size.2.1
  have h_loc_20097 : 8 * T ≤ L.J := h_loc_5702.size.2.2
  have form_nonneg_of_mem : 0 < n := hU.hundred_le_u_of_scale_separation.2.1
  have h_le_6098 : ∀ b, 0 ≤ lie_hom_of_commutator (ω b) := fun b => (h_arg_3385 (ω b) 1).1.trans (h_arg_3385 (ω b) 1).2.1
  obtain ⟨b₀, hb₀⟩ := bounded_field_representation_one
  have hz₀ : L.x ≤ z₀ := by linarith [(hxz b₀).1, (hxz b₀).2, h_le_6098 b₀]
  obtain ⟨P, hP⟩ : ∃ P, (G.r + 1) ^ n = P := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * P = M := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by omega)
  have h_le_7450 : n * P ≤ M := by
    rw [← hM, mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h_loc_1734 : n ≤ n * P := Nat.le_mul_of_pos_right n hP1
  have h_le_8155 : P ≤ n * P := Nat.le_mul_of_pos_left P form_nonneg_of_mem
  have h_le_5926 : M ≤ n * M := Nat.le_mul_of_pos_left M form_nonneg_of_mem
  have hMU : 100 * (n * M) ≤ L.U := by
    calc 100 * (n * M) = 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by rw [← hM, ← hP]; ring
      _ ≤ L.U := h_loc_5702.count.2
  have h_loc_13194 : G.r + 1 ≤ P := by
    rw [← hP]
    exact Nat.le_self_pow (by omega) _
  have h_loc_18621 : 35 * n * (c₀ + 1) * (G.r + 1) ^ n = 35 * M := by rw [← hM, ← hP]; ring
  have h_loc_20796 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM, ← hP]; ring
  have frame_sub_ne_zero : 10 * n * (G.r + 1) ^ n = 10 * (n * P) := by rw [← hP]; ring
  have h_loc_24931 : 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n = 40 * (n * M) := by rw [← hM, ← hP]; ring
  have h_loc_25140 : 100 * ((n * P : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 100 * (n * P) ≤ L.U)
  have h_loc_16944 : (n : ℝ) ≤ ((n * P : ℕ) : ℝ) := by exact_mod_cast h_loc_1734
  have hrx : (4 * (G.r : ℝ) + 3) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 : 4 * (G.r : ℝ) + 3 ≤ L.U := by exact_mod_cast (by omega : 4 * G.r + 3 ≤ L.U)
    have h2 := mul_le_mul_of_nonneg_right h1 hx0
    linarith
  have h_le_5442 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := mul_nonneg (by positivity) hx0
  have h_loc_6784 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast (by omega : 100 * (G.r + 1) ≤ L.U)
  have h_loc_14249 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  have h_loc_8869 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have h_loc_16777 : ∀ I : Finset (Fin G.r), L.x ≤ eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (h_loc_8869 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (h_loc_8869 I) hx0
    unfold eventually_filtration_succ_eq
    nlinarith
  have h_loc_5624 : ∀ I : Finset (Fin G.r), eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have a1 : 0 ≤ (G.ℓ + 4 * L.x) * I.card := mul_nonneg (by linarith) (by positivity)
    unfold eventually_filtration_succ_eq
    linarith
  have h_loc_15676 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z l := by
    rintro (I | b)
    exacts [h_loc_16777 I, (hxz b).1]
  have h_loc_12204 : ∀ b, (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + z b + lie_hom_of_commutator (ω b) + T + (4 * (G.r : ℝ)
      + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2]
  have h_loc_9833 : ∀ b, H + z b + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2, h_le_6098 b]
  have h_le_591 : (L.U : ℝ) ^ 15 * L.x ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := by linarith
  have h_le_570 : (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) ≤ 2 * L.J := by linarith
  rw [h_loc_18621]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (h_arg_12437 L hU z (fun _ : Unit => ω) 0 0 0).1 (projective_direction_singleton ω ⟨b₀, hb₀⟩)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hj' : j < n := hj
    have h_lt_840 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hY := ih (by omega)
    have hX := h_arg_4340 L hU G c₀ h_loc_5702 j hj'
    rw [h_loc_20796] at hX
    have h_le_7419 : j * (35 * M) + 35 * M ≤ 35 * (n * M) := by
      calc j * (35 * M) + 35 * M = (j + 1) * (35 * M) := by ring
        _ ≤ n * (35 * M) := Nat.mul_le_mul_right _ hj
        _ = 35 * (n * M) := by ring
    have h_mem_1740 : ∑ I : arithmetic_growth_condition (G.flag j hj'), prime_index_1 (G.flag j hj') I ≤ n * P := by
      refine (sum_prime_indices_le (G.flag j hj')).trans ?_
      rw [← hP]
      exact Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have h_le_4348 : ∀ I, prime_index_1 (G.flag j hj') I ≤ n := fun I => (Nat.sub_le _ _).trans hj
    have h_le_608 : 0 ≤ subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) := subset_weight_nonneg
        _ _ fun I => hx0.trans (h_loc_16777 I)
    have h_le_2073 : subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) ≤ ((n * P : ℕ) : ℝ) * L.J
        := by
      refine (subset_weight_le_card_mul _ _ h_loc_16021 h_loc_5624).trans (mul_le_mul_of_nonneg_right ?_ h_loc_16021)
      rw [← hP]
      exact_mod_cast Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have h_le_6 : 0 ≤ (((j : ℝ) + 1) * L.J + subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) h_loc_16021) h_le_608) (mul_nonneg hj0 (by linarith))
    have analytic_norm_bound_eq : (((j : ℝ) + 1) * L.J + subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) ≤ L.U * L.J / 25 := by
      have a1 := mul_le_mul_of_nonneg_right h_lt_840 h_loc_16021
      have a2 : (j : ℝ) * (z₀ + T) ≤ n * L.J := by
        have h1 := mul_le_mul_of_nonneg_left (show z₀ + T ≤ L.J by linarith) hj0
        have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by linarith) h_loc_16021
        linarith
      have a3 := mul_le_mul_of_nonneg_right h_loc_16944 h_loc_16021
      have le_one_sub_inv_mul := mul_le_mul_of_nonneg_right h_loc_25140 h_loc_16021
      linarith
    have hsum : L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z) (block_sum_weights (Sum.elim (fun _ :
        Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients (G.flag j hj'))) fun _ : Unit => ω)
        (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (prime_index_1 (G.flag j hj'))) fun _ : Unit => j)
        (((j : ℝ) + 1) * L.J + subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) + (j : ℝ) *
            (z₀ + T)) (12 * M + j * (35 * M) + 2) := by
      refine ((h_arg_12437 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨by rw [h_loc_14249]; omega, h_loc_15676, ?_, ?_, by omega⟩
      · refine ((h_loc_14840 L.S (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (prime_index_1 (G.flag j hj')))
          fun _ : Unit => j) ?_).2.1).trans ?_
        · rintro ((⟨⟩ | I) | ⟨⟩)
          · simp only [Sum.elim_inl]
            omega
          · simp only [Sum.elim_inl, Sum.elim_inr]
            exact h_le_4348 I
          · simp only [Sum.elim_inr]
            omega
        · have h1 : (∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (prime_index_1 (G.flag j hj')))
              (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
            simp [Fintype.sum_sum_type]
            omega
          exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hcR : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) ≤ L.U := by
          exact_mod_cast (by omega : 12 * M + j * (35 * M) + 1 ≤ L.U)
        have h_loc_7893 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) * L.local_log_height ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
          unfold ArithmeticScaleData.local_log_height
          calc _ ≤ (L.U : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hcR (div_nonneg hΛ h_loc_7893.le)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ h_le_6
        have hk' := mul_le_mul_of_nonneg_left analytic_norm_bound_eq (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have dedekind_valuation := mul_le_mul_of_nonneg_right h_loc_270 hΛ
        unfold ArithmeticScaleData.top
        linarith
    have h_loc_1323 : ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ n * L.J := by
      have a1 := mul_le_mul h_lt_840 (show z₀ + T ≤ L.J / 2 by linarith) (by linarith) (by linarith)
      have a2 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ L.J / 2 := by
        have h1 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
          have : 100 * ((G.r : ℝ) + 1) ≤ L.U := h_loc_6784
          linarith
        have := mul_le_mul_of_nonneg_right h1 hx0
        linarith
      have a3 := mul_le_mul_of_nonneg_right hn1 h_loc_16021
      linarith
    have h_le_2989 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j ≤ 40 * (n * M) := by omega
    have h_le_299 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 * (n * P) + 1 ≤
        j * (35 * M) + 35 * M := by omega
    have h_le_1990 : (((j : ℝ) + 1) * L.J + subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x) =
        subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) + (((j : ℝ) + 1) * (z₀ + T) + (4 *
            (G.r : ℝ) + 3 + 5 * j) * L.x) := by ring
    have h_loc_1940 : 0 ≤ ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hs1 : j + ∑ I, prime_index_1 (G.flag j hj') I + (j + 1) + 2 * n ≤ L.U := by omega
    have det_eq_weight_two_minor : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 ≤ L.U := by omega
    have h_loc_12488 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J := by linarith
    have h_le_7408 : 0 ≤ (((j : ℝ) + 1) * L.J + subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x)
        := by
      rw [h_le_1990]
      exact add_nonneg h_le_608 h_loc_1940
    have h_loc_11351 : 4 * ((((j : ℝ) + 1) * L.J + subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 *
        L.x)) + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ≤ L.U * L.J :=
      four_mul_sub_le_of_small analytic_norm_bound_eq (h_le_1735.trans h_le_591) (mul_nonneg (by positivity) h_loc_16021)
    have hR1 : Fintype.card (Finset (Fin G.r) ⊕ C) + 1 ≤ L.N := by rw [h_loc_14249]; omega
    have h_loc_21996 : ∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (prime_index_1 (G.flag j hj')))
        (fun _ : Unit => j) α) + n ≤ L.U := by
      simp [Fintype.sum_sum_type]
      omega
    have h_le_7490 : 4 * |(((j : ℝ) + 1) * L.J + subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T))| ≤ L.U * L.J :=
      four_mul_abs_le_of_small h_le_6 analytic_norm_bound_eq (mul_nonneg (by positivity) h_loc_16021)
    have h_loc_20317 : 12 * M + j * (35 * M) + 2 - 5 + 10 ≤ L.U := by omega
    have h_loc_24773 : ∀ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (prime_index_1 (G.flag j hj')))
        (fun _ : Unit => j) α) ≤ n := by
      rintro ((⟨⟩ | I) | ⟨⟩)
      · simp only [Sum.elim_inl]
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr]
        exact h_le_4348 I
      · simp only [Sum.elim_inr]
        omega
    have h_le_1342 : Fintype.card (Finset (Fin G.r)) + Fintype.card C ≤ L.N := by
      simp only [Fintype.card_finset, Fintype.card_fin]
      omega
    have h_loc_24619 := h_arg_10992 L hU (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z (Sum.elim (fun _ : Unit => phased_period_coordinate G.s
        ∅) (square_matrix_of_coefficients (G.flag j hj')))
      (fun _ : Unit => ω) (fun _ : Unit => (Sum.inl () : Unit ⊕ arithmetic_growth_condition (G.flag j hj'))) (fun _ :
          Unit => ())
      (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) h_le_1342 (by
        intro N hN b
        have hfl : ring_element_condition_1 (j + 1) ((N : A.Pol_101) * ω b) :=
          (h_loc_8418 A.Pol_101 n).2.2 (j + 1) _ hj ((h_loc_8418 A.Pol_101 n).2.1 _ _ ((h_loc_8418 A.Pol_101 n).1 N) (hω b)).2.2
        obtain ⟨c, com_102, height_linear_forms_le, hwt⟩ := (G.flag j hj').flat _ hfl
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : lie_hom_of_commutator ((N : A.Pol_101) * ω b) ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + lie_hom_of_commutator (ω b)
            := by
            have h1 := (h_arg_3385 (N : A.Pol_101) (ω b)).2.2.1
            have h2 := (h_arg_3385 (1 : A.Pol_101) 1).2.2.2.2.2.2.1 N _ (h_le_1735.trans h_le_591) hN
            exact h1.trans (add_le_add h2 le_rfl)
          exact exp_bound_of_scale_separation (hwt I) ((house_le_exp_height _).trans (Real.exp_le_exp.mpr hlh)) (h_loc_12204 b)
            (h_loc_9833 b) hx1 (h_loc_8869 I)
        · rcases α with ⟨⟩ | I
          · have h1 : gram_form_eq_quadratic_of_sum (Sum.elim (fun _ : Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients (G.flag j hj')))
              (.inl ()) c =
                (N : A.Pol_101) * ω b := by
              rw [← com_102]
              exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            rw [h1]
            simp
          · have h1 : gram_form_eq_quadratic_of_sum (Sum.elim (fun _ : Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients (G.flag j hj')))
              (.inr I) c = 0 := by
              rw [← height_linear_forms_le I.1 I.2]
              exact coefficient_matrix_sum_eq_weighted_entry _ I c
            rw [h1]
            simp)
    have h_ne_zero_940 : (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (prime_index_1 (G.flag j hj'))) fun _ :
        Unit => j) (Sum.inr ()) + 1 = (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (prime_index_1
        (G.flag j hj'))) fun _ : Unit => j) (Sum.inl (Sum.inl ())) := rfl
    have h_loc_5836 : L.TranslatedFrame (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z) (block_sum_weights (Sum.elim (fun _ :
        Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients (G.flag j hj'))) fun _ : Unit => ω)
        (fun _ : Unit => (Sum.inl (Sum.inl ()) : (Unit ⊕ arithmetic_growth_condition (G.flag j hj')) ⊕ Unit))
        (fun _ : Unit => (Sum.inr () : (Unit ⊕ arithmetic_growth_condition (G.flag j hj')) ⊕ Unit))
        (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := h_loc_24619
    have h_loc_4271 := h_loc_24042 L hU (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) z) (block_sum_weights (Sum.elim (fun _
        : Unit => phased_period_coordinate G.s ∅) (square_matrix_of_coefficients (G.flag j hj'))) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (prime_index_1 (G.flag j hj'))) fun _ : Unit => j)
      (.inl (.inl ())) (.inr ()) (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) (((j : ℝ) + 1) * L.J +
          subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) (12 * M +
          j * (35 * M) + 2)
      ⟨hR1, h_loc_15676, h_loc_24773, h_loc_21996, h_le_7490, h_loc_20317⟩
      h_ne_zero_940 h_loc_5836 h_le_591 h_le_570 hsum
    rw [prime_index_extension (G.flag j hj') j] at h_loc_4271
    have hei_109 := projective_direction_family_bound h_arg_3385 h_arg_5375 L hU G h_loc_5702.base.1 (G.flag j hj') ω z ((((j : ℝ) + 1) *
        L.J + subset_weight (G.flag j hj') (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) - (L.J
        - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ((12 * M + j * (35 * M) + 2) + 1) j
      hcard h_loc_15676 h_le_4348 hj hs1 det_eq_weight_two_minor h_loc_12488 hx0 h_le_2650 h_le_7408 h_loc_11351 h_loc_4271 j le_rfl
    have h_loc_14014 := adapted_matrix_coefficient_bound h_arg_12437 L hU G (G.flag j hj') ω z _ _ j hei_109
    have h_loc_17654 := h_arg_12187 L hU G c₀ h_loc_5702 j hj' ω z (j + 1) (12 * M + j * (35 * M) + 2 + 1 + 7 * j)
      (((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x) hcard (fun b => (hxz b).1) hj
      (by rw [abs_of_nonneg h_loc_1940]; exact h_loc_1323) (by rw [h_loc_24931]; exact h_le_2989) (by
        convert h_loc_14014 using 2
        rw [h_le_1990]
        ring)
    clear h_loc_14014 hei_109 h_loc_4271 hsum h_loc_24619 h_loc_5836 hX hY
    rw [frame_sub_ne_zero] at h_loc_17654
    have h_le_6153 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    have hsub := ((h_arg_12437 L hU _ _ _ _ _).2 h_loc_17654).2.1
    refine ((h_arg_12437 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ ?_
    · push_cast
      linarith
    · rw [show (j + 1) * (35 * M) = j * (35 * M) + 35 * M by ring]
      exact h_le_299

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
