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
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (h_loc_9833 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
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

private theorem projective_direction_family_bound (h_arg_3385 : log_residue_norm_and_arithmetic_bounds) (h_arg_5375 : prime_place_comparison) {A : MaskedCoefficientBounds} {n : ℕ}
    (L : ArithmeticScaleData A n) (hU : L.ScaleSeparationBounds) {H T : ℝ} (G : BoundedIntegerFamily A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.Pol_101) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (h_loc_15676 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (blo_104 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (h_le_2650 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (h_loc_16229 : 4 * D ≤ L.U * L.J)
    (h0 : L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (block_sum_weights (fun _ : Unit => phased_period_coordinate G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (block_sum_weights (fun _ : Unit => phased_period_coordinate G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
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
    have h := h_arg_5375 L hU hbase (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (block_sum_weights (fun _ : Unit => phased_period_coordinate G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [h_loc_14249]; omega, h_loc_15676, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg h_le_6805]; linarith, by omega⟩
      (by rw [h_loc_14249]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero h_loc_12705 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (h_arg_7169 (by omega))
    · have h_loc_12675 : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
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
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [gram_form_eq_quadratic_of_sum, block_sum_weights, Pi.single_apply, phased_period_coordinate]

private theorem atlas_cardinality_estimate (h_arg_12437 : prime_number_field_hypothesis) {A : MaskedCoefficientBounds} {n : ℕ} (L : ArithmeticScaleData A n)
    (hU : L.ScaleSeparationBounds) {H T : ℝ} (G : BoundedIntegerFamily A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.Pol_101) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (h_loc_15676 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (block_sum_weights (fun _ : Unit => phased_period_coordinate G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.weighted_order_bound (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have h_loc_14249 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have height_bihomogeneous_le := ((h_arg_12437 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((h_arg_12437 L hU _ _ _ _ _).2 height_bihomogeneous_le).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, block_sum_weights])
    h_loc_15676 (by rw [h_loc_14249]; omega) (by intro; simp; omega) (by simp; omega)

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

theorem finite_number_field_bound_2 : auxiliary_condition_28 := by
  intro h_arg_3385 h_loc_14840 h_arg_10992 h_loc_24042 h_arg_5375 h_arg_4340 h_arg_12437 A n L hU H T G c₀ h_loc_5702 C _ _ ω z bounded_field_representation_one
    hω hcard hxz hzJ
  obtain ⟨h_loc_270, hn1, h_ne_zero_562, hUx, hJx, h_loc_7566⟩ := scale_parameter_bounds L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have h_loc_16021 : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have h_le_4646 : 0 ≤ number_field_prime_constant A.F := (h_arg_3385 (1 : A.Pol_101) 1).2.2.2.2.2.2.2.1
  have h_loc_12807 : 4 * H ≤ L.J := h_loc_5702.size.1
  have adj_101 : 0 ≤ T := h_loc_5702.size.2.1
  have submodule_criterion_eq : 4 * ((n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * T) ≤ L.J :=
    h_loc_5702.size.2.2.1
  have h_mem_842 : 0 ≤ (n : ℝ) ^ 5 * matrix_height_constant A.F := mul_nonneg (by positivity) h_loc_5702.size.2.2.2
  have form_nonneg_of_mem : 0 < n := hU.hundred_le_u_of_scale_separation.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := h_loc_5702.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have h_loc_12930 : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [h_loc_5702.count.2]
  have h_loc_6294 : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have h_loc_20796 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have h_loc_14249 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have h_loc_8869 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have h_loc_16777 : ∀ I : Finset (Fin G.r), L.x ≤ eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (h_loc_8869 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (h_loc_8869 I) hx0
    unfold eventually_filtration_succ_eq
    nlinarith
  have h_loc_15676 : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [h_loc_16777 I, hxz]
  have h_loc_12705 : lie_hom_of_commutator (1 : A.Pol_101) ≤ L.J := by
    have h1 := (h_arg_3385 (1 : A.Pol_101) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [h_loc_6294]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (h_arg_12437 L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (projective_direction_singleton ω bounded_field_representation_one)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have h_lt_840 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := h_arg_4340 L hU G c₀ h_loc_5702 (j + 1) hj
    rw [h_loc_20796] at hX
    have h_loc_12511 : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * T with hE
    set h_loc_14369 := L.J - z - number_field_prime_constant A.F - T - (4 * (G.r : ℝ) + 3) * L.x with h_loc_7352
    have h_le_5442 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have h_le_591 : L.U ^ 15 * L.x ≤ h_loc_14369 := by linarith
    have h_le_570 : h_loc_14369 ≤ 2 * L.J := by linarith
    have h_loc_9833 : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have h_loc_24619 := h_arg_10992 L hU (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => phased_period_coordinate G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      h_loc_14369 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.Pol_101) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : lie_hom_of_commutator ((N : A.Pol_101) * ω b) ≤ h_loc_14369 + number_field_prime_constant A.F := by
            have h1 := (h_arg_3385 (N : A.Pol_101) (ω b)).2.2.1
            have h2 := (h_arg_3385 (1 : A.Pol_101) 1).2.2.2.2.2.2.1 N h_loc_14369 (by linarith [h_le_591]) hN
            linarith [hω b]
          exact exp_bound_of_scale_separation (hwt I) ((house_le_exp_height _).trans (Real.exp_le_exp.mpr hlh)) h_loc_7352 h_loc_9833
            (by linarith) (h_loc_8869 I)
        · have h1 : gram_form_eq_quadratic_of_sum (fun _ : Unit => phased_period_coordinate G.s ∅) α c = (N : A.Pol_101) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have h_mem_733 := mul_le_mul_of_nonneg_right h_ne_zero_562 h_loc_16021
    have h_loc_14397 := mul_le_mul_of_nonneg_right hn1 h_loc_16021
    have h_le_5832 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * matrix_height_constant A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * matrix_height_constant A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right h_lt_840 h_loc_16021]
    have h_loc_8389 : z + E ≤ L.J / 2 := by linarith
    have h_le_1848 : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have h_loc_1524 : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) h_loc_8389 (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * matrix_height_constant A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.weighted_order_bound (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (block_sum_weights (fun _ : Unit => phased_period_coordinate G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * matrix_height_constant A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((h_arg_12437 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, h_loc_15676, ?_, ?_, ?_⟩
      · rw [h_loc_14249]
        omega
      · refine ((h_loc_14840 L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have h_loc_7893 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.local_log_height ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold ArithmeticScaleData.local_log_height
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg h_le_5832 h_le_1848)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have dedekind_valuation := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold ArithmeticScaleData.top
        linarith
      · omega
    have h_le_1415 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * matrix_height_constant A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg h_le_5832 h_le_1848
    have h_loc_4271 := h_loc_24042 L hU (Sum.elim (eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (block_sum_weights (fun _ : Unit => phased_period_coordinate G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) h_loc_14369
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * matrix_height_constant A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [h_loc_14249]; omega, h_loc_15676,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg h_le_1415]; exact hDs, by omega⟩ rfl h_loc_24619 h_le_591 h_le_570 hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at h_loc_4271
    have h_le_2821 : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * matrix_height_constant A.F + T) +
        (j : ℝ) * (z + E) - h_loc_14369 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [h_loc_7352, hE]
      push_cast
      ring
    have h_le_4097 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hei_109 := projective_direction_family_bound h_arg_3385 h_arg_5375 L hU G h_loc_5702.base.1 ω z _ _ j (by omega) h_loc_15676 hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [h_le_2821]; exact h_le_4097)
      (by linarith) h_loc_4271 j le_rfl
    have h_loc_8305 := atlas_cardinality_estimate h_arg_12437 L hU G ω z _ _ j (by omega) h_loc_15676 hj (by omega) hei_109
    have hsub := ((h_arg_12437 L hU _ _ _ _ _).2 h_loc_8305).2.1
    refine ((h_arg_12437 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have h_le_6153 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at h_le_2821 ⊢
    linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
