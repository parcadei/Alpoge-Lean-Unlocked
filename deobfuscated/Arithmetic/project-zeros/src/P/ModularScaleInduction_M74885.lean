module

public import P.SquareCornerBounds_M67794
public import P.ExistsAnnihilatorModPrincipal_M27961
public import P.PrimePowerScaleEstimate_M89895
public import P.FamilyEqIffEqOnBiunion_M25329
public import P.PrimeFamilyUniformBound_M57989
public import P.LinearIndependentOfLocalMatrix_M73545
public import P.ConjugateDifferenceIsUnit_M21420
public import P.FrameMatrixMulApplyMono_M37913
public import P.PowerSeriesLiftZero_M08619
public import P.CoordinateWeightEstimate_M12788
public import P.RationalScaleSumEstimate_M43166
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.CardCoordinateExtension_M32419
public import P.EvalWeightedHomogeneousScale_M55214
public import P.EntropyLeLogCardOfLoc_M03106
public import P.JointResidueFamilyEstimate_M63118
public import P.PadicProximityOfDistLe_M31605

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem modular_scale_induction (w₀ : FlatUltrafilterModel L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : FlatUltrafilterModel L, w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds →
    ∀ {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ}, w.UltrafilterScale ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, NumberFieldApproximationData ω n k f β₀ h η →
    ∀ {q₁ q₂ m : ℕ} [NeZero q₁] [NeZero q₂], q₂ = q₁ * m → C ^ r * S ^ 30 ≤ m → ContainsSpecialLinear_1 ω S n q₁ →
    w.EncodingSizeBounds ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₁) →
    w.EncodingSizeBounds ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    prime_family_estimate ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • indexed_sign_order (n := k) f h η r h ν.1.1 ν.1.2) →
    ∀ {R B e δ : ℝ}, R ≤ S ^ 6 → B + S ^ 40 ≤ G → 0 ≤ e → e ≤ 1 → δ ≤ S⁻¹ ^ 10 →
    ∀ τ : L ≃ₐ[ℚ] L,
    SquareCornerBounds w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • indexed_sign_order (n := k) f h η r h β i) (fun P _ => w.pow_100 P n (τ • ϖ)) R B e δ →
    prime_weight_family_condition w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • indexed_sign_order (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁) (B + S ^ 40) (e + 1 / S) := by
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨C₁, hC₁, hfr⟩ := ArithmeticDistribution_2.linear_independent_of_local_matrix w₀ ϖ
  obtain ⟨C₂, hC₂, h_loc_23147⟩ := ArithmeticDistribution_2.conjugate_difference_is_unit ϖ hconj
  refine ⟨max (max C₁ C₂) 8, by positivity, ?_⟩
  intro w hw ω S G hreg h_loc_13446 n N k M r f h η c₀ hc₀ h_loc_8933 hcard h_loc_13194 β₀ h_mem_156 q₁ q₂ m _ _ hq hm h_loc_15676 h_loc_18101 h_arg_432
    hst R B e δ hR h_lt_646 he0 he1 hδ τ h_loc_19040
  subst hq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have h_loc_2861 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have ten_101 : ∀ a b : ℕ, a ≤ b → S⁻¹ ^ b ≤ S⁻¹ ^ a := fun a b hab =>
    pow_le_pow_of_le_one h_loc_2861 (by linarith) hab
  have h_mem_1862 : ∀ a : ℕ, S * S⁻¹ ^ (a + 1) = S⁻¹ ^ a := fun a => by
    rw [pow_succ, mul_comm (S⁻¹ ^ a), ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hω : w.GeneratedFunctionAlgebra ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.elliptic_relation_descent
  have h_loc_22745 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_loc_4179 : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have e1 : Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) =
        Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod]; ring
    rw [e1]; exact hcard
  have h_le_1908 : (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) ≤ S := by
    refine le_trans ?_ h_loc_4179
    rw [Fintype.card_prod (Fin (r + 1) × (Fin N × Fin k × Fin M))]
    exact_mod_cast Nat.le_mul_of_pos_right _ h_loc_22745
  set C := max (max C₁ C₂) 8 with h_loc_13171
  have integral_finset : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have finite_group_eq : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h_loc_1703 : (8 : ℝ) ≤ C := le_max_right _ _
  have h_loc_1261 : (1 : ℝ) ≤ C ^ r := one_le_pow₀ (by linarith)
  have mem_of_coeff_mem : C ^ r * S ^ 30 ≤ (m : ℝ) := hm
  have h_loc_23704 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  haveI : NeZero m := ⟨by intro h0; rw [h0] at hm1; norm_num at hm1⟩
  have hrS : ∀ _ : (Fin N × Fin k × Fin M), ((r : ℝ) + 1) ≤ S := by
    intro infinite_place_bounds_1
    have hf := (h_arg_432 (infinite_place_bounds_1, 0)).1
    have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
      have : Nonempty w.D := (w.is_transcendence_basis_sum_elim 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
    have parabolic_lie_automorphism_iff_real : (m : ℝ) ≤ ((q₁ * m : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_left (by positivity) tangent_size_one_of_height_axioms
    have h_loc_3603 : Real.log m ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_le_log (by linarith) parabolic_lie_automorphism_iff_real
    have hle_124 : 0 ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have h_le_6265 : Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := le_trans (le_mul_of_one_le_left hle_124 hD1) hf
    have h_le_4931 : (8 : ℝ) ^ r ≤ m := by
      have h1 : (8 : ℝ) ^ r ≤ C ^ r := pow_le_pow_left₀ (by norm_num) h_loc_1703 r
      exact h1.trans (le_trans (le_mul_of_one_le_right (by positivity) h_loc_23704) mem_of_coeff_mem)
    have h_le_4430 : (r : ℝ) * Real.log 8 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_le_4931
    have h_loc_9582 : (2 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he := Real.exp_one_lt_d9
      have he0 := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h_le_4404 : (r : ℝ) * 2 ≤ (r : ℝ) * Real.log 8 := mul_le_mul_of_nonneg_left h_loc_9582.le hr0
    linarith
  obtain ⟨X₀, T, matrix_reindex_condition, J, -, -, hU, -, h_arg_8363, hoff⟩ :=
    filtered_generator_sum_bound (r := r) (ν := (Fin N × Fin k × Fin M)) (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → mem_of_coordinate_extension w.D m) (Γ := mem_of_coordinate_extension w.D q₁) ∅
  set a'' : Nat.Primes → (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ x => c₀ • indexed_sign_order (n := k) f h η r h x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1) with ha''
  have h_loc_154 : prime_family_estimate ω S n a'' := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, h_loc_4179, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2)
    · exact (hst.1 P hP).2 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2) j μ
  have hXs : siegel_uniformization_1 fun o (y : (Fin N × Fin k × Fin M) × Fin (r + 1)) => X₀ (y.2, y.1) o :=
    siegel_uniformization_1.exists_integral_reindexing (E := fun x o => X₀ x o) hU.exists_level_three_translate (i := fun y : (Fin N × Fin k × Fin M) × Fin (r + 1) => (y.2, y.1))
      (fun y y' h_loc_7969 => by
        simp only [Prod.mk.injEq] at h_loc_7969
        exact Prod.ext h_loc_7969.2 h_loc_7969.1)
  have h_loc_934 : prime_family_estimate ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • indexed_sign_order (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)) := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, hcard, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2)
    · exact (hst.1 P hP).2 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2) j μ
  refine ArithmeticDistribution_2.prime_family_uniform_bound (X := fun y => X₀ (y.2, y.1)) h_loc_934 hω hXs ?_
  let eqv : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) ≃ ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodComm _ _).prodCongr (Equiv.refl _)
  suffices h_loc_3471 : w.prime_weight_estimate_1 ω S n a'' (conjugate_coordinates w X₀) (B + S ^ 40) (e + 1 / S) by
    exact FlatUltrafilterModel.prime_weight_estimate_1.exists_integral_reindexing h_loc_154 h_loc_3471 eqv
  obtain ⟨Z, c, h_loc_8499, h_arg_11638⟩ := hfr w hw X₀ T hU
  obtain ⟨y, hy, nonvanishing_on_closed_ball_of_frequently⟩ := h_loc_19040 Z (by convert h_loc_8499)
  have hH : H (exi_114 (fun o x => X₀ x o) T) ≤ S ^ 2 := by
    have tan_101 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hm0 : (0 : ℝ) < m := by linarith
    have hqm : (1 : ℝ) ≤ (q₁ : ℝ) * m := by
      have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
      nlinarith
    have hcd : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M) → mem_of_coordinate_extension w.D q₁) ×
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → mem_of_coordinate_extension w.D m)) : ℝ) =
        (((q₁ : ℝ) * m) ^ Fintype.card w.D) ^ Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, w.card_coordinate_extension_1]
      push_cast
      rw [mul_pow, mul_pow]
    rw [siegel_uniformization_1.H hU, hcd, Real.log_pow, Real.log_pow]
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M))) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · obtain ⟨x₀⟩ : Nonempty (Fin (r + 1) × (Fin N × Fin k × Fin M)) := Fintype.card_pos_iff.1 hpos
      have hf : (Fintype.card w.D : ℝ) * Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := (h_arg_432 (x₀.2, 0)).1
      rw [Nat.cast_mul] at hf
      have hlo_200 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hqm)
      calc (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) *
            ((Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m)) ≤ S * S := mul_le_mul h_le_1908 hf hlo_200 hS0.le
        _ = S ^ 2 := by ring
  have h_loc_1282 : ∀ P : Nat.Primes, ∃ F : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      P ∈ ω.S →
      w.prime_power_approximation_1 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.conjugate_integer_family 1 (X₀ x)) ∧
      Indep (fun o i => F i o) T ∧
      ∀ (A : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, nonnegative_function_family_bound n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (Fin (r + 1) × (Fin N × Fin k × Fin M) → mem_of_coordinate_extension w.D m) →
          ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') →
        dist (filtered_field_element (w.A.res P) matrix_reindex_condition ϱ (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o)))
          (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
    intro P
    by_cases hP : P ∈ ω.S
    · haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨F, Q, hF, h_loc_3372, h_loc_6021⟩ := prime_power_scale_estimate w (hω hP) (ω.seven_le_mem P hP) (n := n) (r := r) (ν := (Fin N × Fin k × Fin M))
        (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → mem_of_coordinate_extension w.D m) (S := S) hS (q₁ := q₁) (h_loc_15676 P hP) h_loc_4179 X₀ (T := T) hU hH matrix_reindex_condition h_arg_8363 hoff
      refine ⟨F, fun _ => ⟨hF, ?_, fun A hA ϱ h_loc_1054 h_ne_zero_861 u φ hφ => ?_⟩⟩
      · exact h_loc_3372.alg_100.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one _ _) (FiniteMeasureModels.random_variable_relation_refl T)
      · exact h_loc_6021 A hA ϱ h_loc_1054 h_ne_zero_861 u (fun i t Y _ => φ i t Y)
          (fun i t Y Y' _ _ hY _ => hφ i t Y Y' hY)
    · exact ⟨fun _ _ => 0, fun h => absurd h hP⟩
  choose F hF using h_loc_1282
  have hε₁ : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ S⁻¹ ^ 30 := by
    intro P hP
    have hb := h_loc_15676 P hP
    have h_mem_1963 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have tan_101 : (0 : ℝ) < q₁ := lt_of_lt_of_le (by positivity) hb
    rw [div_le_iff₀ tan_101]
    push_cast
    have h31 : S ^ 31 ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
    have hs : S⁻¹ ^ 30 * S ^ 31 = S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := by gcongr
      _ = S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) := by
          rw [show S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) = (S⁻¹ ^ 30 * S ^ 31) * ((P : ℕ) : ℝ) ^ n by ring, hs]
      _ ≤ S⁻¹ ^ 30 * q₁ := by
          gcongr
          exact (mul_le_mul_of_nonneg_left h31 h_mem_1963.le).trans hb
  have hε₂ : 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r / m ≤ 4 * S⁻¹ ^ 28 := by
    have hm0 : (0 : ℝ) < m := by linarith
    rw [div_le_iff₀ hm0]
    have h_le_2455 : C₁ ^ r ≤ C ^ r := pow_le_pow_left₀ (by linarith) integral_finset r
    have hs : S⁻¹ ^ 28 * S ^ 30 = S * S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r
        ≤ 4 * (S * S) * C ^ r := by gcongr
      _ = 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) := by
          rw [show 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) = 4 * (S⁻¹ ^ 28 * S ^ 30) * C ^ r by ring, hs]
      _ ≤ 4 * S⁻¹ ^ 28 * m := by gcongr
  have h_loc_13119 : ∀ P ∈ ω.S, w.prime_power_approximation_1 P n (com_125.local_component_lifting S)
      (fun y o => PrimeMeasureTheory.exists_unique_power_series_lift (-w.pow_100 P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.pow_100 P n (y.2 • ((q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      (fun ν => w.conjugate_integer_family 1 (Z ν)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have dimension_eq : siegel_uniformization_1 (fun o i => F P i o) := by convert (hF P hP).1.1
    have h_le_5388 := uniform_pair_iff.2 ⟨dimension_eq, hU.snd, (hF P hP).2.1⟩
    have h1 := ArithmeticDistribution_2.prime_power_coordinate_transfer w (hω hP) ϖ X₀ T Z c h_arg_11638 (F P) (hF P hP).1 h_le_5388
    refine ⟨h1.1, fun α τ' => (h1.2 α τ').trans ?_⟩
    have hr : ((r : ℝ) + 1) ≤ S := hrS α.1
    have e1 := hε₁ P hP
    have e2 : ((r : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁) ≤ S⁻¹ ^ 29 := by
      rw [← h_mem_1862 29]
      exact mul_le_mul hr e1 (by positivity) hS0.le
    have spe_100 : S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 * (1 / 100) := by
      rw [show (28 : ℕ) = 20 + 8 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left ((ten_101 1 8 (by norm_num)).trans (by rw [pow_one]; exact hinv))
        (by positivity)
    have finite_prime_condition_of_max_valuation_diff : S⁻¹ ^ 29 ≤ S⁻¹ ^ 28 := ten_101 28 29 (by norm_num)
    have integral_polynomial_hypothesis_of_aux_conditions := hε₂
    refine le_trans (add_le_add integral_polynomial_hypothesis_of_aux_conditions e2) ?_
    have eval_zero_combination_eq_sq : (0 : ℝ) ≤ S⁻¹ ^ 20 := by positivity
    unfold com_125.local_component_lifting
    linarith
  obtain ⟨inverse_matrix_relations, h_loc_1940⟩ : ∃ inverse_matrix_relations : ∀ P : Nat.Primes, ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → characteristic_locus →
      ZMod ((P : ℕ) ^ n), ∀ P, inverse_matrix_relations P = fun y o => PrimeMeasureTheory.exists_unique_power_series_lift (-w.pow_100 P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.pow_100 P n (y.2 • ((q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2 := ⟨_, fun _ => rfl⟩
  have hc0 := nonvanishing_on_closed_ball_of_frequently inverse_matrix_relations (fun P hP => by rw [h_loc_1940 P]; exact h_loc_13119 P hP)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ P ∈ ω.S, ∃ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) →
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → mem_of_coordinate_extension w.D m) →
        ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      galois_residue_profile w P n (fun β i => c₀ • indexed_sign_order (n := k) f h η r h β i) (fun _ => w.pow_100 P n (τ • ϖ)) (inverse_matrix_relations P) =
        w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a'' P) (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have dimension_eq : siegel_uniformization_1 (fun o i => F P i o) := by convert (hF P hP).1.1
    have h_le_5388 := uniform_pair_iff.2 ⟨dimension_eq, hU.snd, (hF P hP).2.1⟩
    rw [h_loc_1940 P]
    exact ArithmeticDistribution_2.prime_sign_family_bound w (ω.seven_le_mem P hP) (fun β i => c₀ • indexed_sign_order (n := k) f h η r h β i)
      (fun κ i => (hst.1 P hP).1 ((κ, i), τ)) (fun κ => ArithmeticDistribution_2.denominator_growth_of_scaled_sign_order h_mem_156 c₀ r κ P)
      (fun τ' => w.pow_100 P n (τ' • ϖ)) τ
      (fun τ' eva_108 => h_loc_23147 w P (hω hP) (finite_group_eq.trans (h_loc_13446 P hP)) n τ τ' (Ne.symm eva_108)) (F P) T
      (fun y t => w.pow_100 P n (y.2 • ((q₁ : 𝓞 L) * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (t y.1) - ((q₁ * m : ℕ) : 𝓞 L) * c t y.1))) h_le_5388
  have hlo_156 : S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 * (1 / 100) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have h_loc_5274 := ten_101 10 11 (by norm_num)
  have h_loc_102 : (0 : ℝ) ≤ S⁻¹ ^ 9 := by positivity
  have h12 := ten_101 10 12 (by norm_num)
  have h_loc_15204 := ten_101 2 9 (by norm_num)
  have h_le_309 : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0.le]
  have h_le_2247 : (0 : ℝ) ≤ S ^ 40 := by positivity
  have h_le_8351 : S ^ 6 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  obtain ⟨y₂, hy₂, hc₂⟩ : ∃ y₂ : w.W.M.F, w.IsRat y₂ (S ^ 7) (B + S ^ 40) ∧
      PadicPointProximity w ω y₂ (fun P => w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a'' P) (F P)) e (S⁻¹ ^ 9) := by
    rcases isEmpty_or_nonempty (Fin N × Fin k × Fin M) with hν | ⟨⟨infinite_place_bounds_1⟩⟩
    · refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono (hR.trans h_le_8351), hy.ht.trans (le_add_of_nonneg_right h_le_2247)⟩,
        DiscreteFieldScales.padic_proximity_of_dist_le (η := 0) hc0 (fun P hP => ?_) le_rfl (by linarith)⟩
      obtain ⟨u, φ, -, heq⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings P hP
      have hfe : (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) = F P :=
        funext fun x => isEmptyElim x.1.2
      dsimp only
      rw [heq, hfe]
      exact (dist_self _).le
    · have hr1 : ((r : ℝ) + 1) ≤ S := hrS infinite_place_bounds_1
      have h_ne_57 : ∀ j, isi_100 ((matrix_reindex_condition j).top w.W) ^ 2 ≤ S ^ 2 := fun j =>
        AdelicVolume.joint_residue_family_estimate w X₀ T hU hH (matrix_reindex_condition j) j (h_arg_8363 j)
      have h_le_3745 : ∀ b ∈ (List.finRange (r + 1)).map (fun j => (matrix_reindex_condition j, S.toNNReal)),
          isi_100 (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S := by
        intro b hb
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
        exact ⟨h_ne_57 j, h_le_309⟩
      have hlen : (((List.finRange (r + 1)).map fun j => (matrix_reindex_condition j, S.toNNReal)).length : ℝ) = (r : ℝ) + 1 := by
        simp
      have h31 : ((r : ℝ) + 1) * S ^ 30 ≤ S ^ 40 :=
        calc ((r : ℝ) + 1) * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 31 := by ring
          _ ≤ S ^ 40 := pow_le_pow_right₀ hS1 (by norm_num)
      have h5 : ((r : ℝ) + 1) * S ^ 4 ≤ S ^ 5 :=
        calc ((r : ℝ) + 1) * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 5 := by ring
      have h_le_210 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_le_2604 : S ^ 6 + S ^ 6 ≤ S ^ 7 := by
        have : S ^ 7 = S * S ^ 6 := by ring
        have abv_100 : 0 ≤ S ^ 6 := by positivity
        have h2 : 2 * S ^ 6 ≤ S * S ^ 6 := mul_le_mul_of_nonneg_right (by linarith) abv_100
        linarith
      obtain ⟨y', hy', hc'⟩ := PadicPointProximity.padic_proximity_coordinate hreg hy hR (by linarith) hc0
        ((List.finRange (r + 1)).map fun j => (matrix_reindex_condition j, S.toNNReal)) (by rw [hlen]; exact hr1) h_le_3745
        (by rw [hlen]; linarith)
      have h13 : S ^ (-13 : ℝ) = S⁻¹ ^ 13 := by
        rw [Real.rpow_neg hS0.le, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      have h_ne_zero_861 : ∀ P ∈ ω.S, ∀ i, ∀ μ ∈ Ari_102.Pri_101.ima_100 (P : ℕ), a'' P i 0 μ ≤ S.toNNReal :=
        fun P hP i μ _ => by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0.le]
          exact (h_loc_154.1 P hP).2 i 0 μ
      have h_loc_6021 : ∀ P ∈ ω.S, dist (((List.finRange (r + 1)).map fun j => (matrix_reindex_condition j, S.toNNReal)).foldr
            (fun b z => ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_annihilator_mod_principal (w.A.res P) b.1 b.2 z)
            (galois_residue_profile w P n (fun β i => c₀ • indexed_sign_order (n := k) f h η r h β i) (fun _ => w.pow_100 P n (τ • ϖ)) (inverse_matrix_relations P)))
          (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a'' P) (F P)) ≤ 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 := by
        intro P hP
        obtain ⟨u, φ, hφ, heq⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings P hP
        rw [heq]
        have h1 := (hF P hP).2.2 (a'' P) (fun i => (h_loc_154.1 P hP).1 i) S.toNNReal h_le_309 (h_ne_zero_861 P hP) u φ hφ
        have h2 : ∀ z, ((List.finRange (r + 1)).map fun j => (matrix_reindex_condition j, S.toNNReal)).foldr
            (fun b z => ExtendedRiemannHypothesis_1.DiscreteScaleBounds.exists_annihilator_mod_principal (w.A.res P) b.1 b.2 z) z = filtered_field_element (w.A.res P) matrix_reindex_condition S.toNNReal z := by
          intro z
          simp only [filtered_field_element, List.foldl_reverse, List.foldr_map]
        have h3 := h2 (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a'' P) fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o)
        refine (le_of_eq (congrArg (fun z => dist z (w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (a'' P) (F P))) h3)).trans ?_
        refine h1.trans (le_of_eq ?_)
        rw [h13]
      have h_le_8346 : 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 ≤ 6 * S⁻¹ ^ 12 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 13 by positivity)
        rw [h_mem_1862 12] at this
        linarith
      have h_loc_22034 : ((r : ℝ) + 1) * S⁻¹ ^ 12 ≤ S⁻¹ ^ 11 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 12 by positivity)
        rw [h_mem_1862 11] at this
        exact this
      have h_le_5560 : w.IsRat y' (S ^ 7) (B + S ^ 40) := ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩
      · refine ⟨y', h_le_5560, DiscreteFieldScales.padic_proximity_of_dist_le hc' h_loc_6021 (by positivity) ?_⟩
        rw [hlen]; linarith
      · rw [hlen]; linarith
      · rw [hlen]; linarith
  obtain ⟨g, hg0, has_independent_restrictions, hm⟩ := hc₂
  have hε : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ com_125.local_component_lifting S := fun P hP => by
    unfold com_125.local_component_lifting; exact (hε₁ P hP).trans (ten_101 20 30 (by norm_num))
  have h_loc_20694 : ∀ α, Loc (conjugate_coordinates w X₀ α) := fun α => (hU.exists_level_three_translate).1.smooth_curve_pair_function (fun o o' h_loc_22284 => by
    have h' : X₀ α.1 o = X₀ α.1 o' := congrFun h_loc_22284 α.1
    simp only [conjugate_coordinates, FlatUltrafilterModel.conjugate_integer_family, h'])
  have h_ne_zero_976 : ∀ P ∈ ω.S, ∃ E : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      w.prime_power_residue_condition_1 P n (com_125.local_component_lifting S) E (conjugate_coordinates w X₀) := fun P hP =>
    ⟨F P, by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans (hε P hP)⟩
  have submodule_criterion_eq : ∀ P ∈ ω.S, w.prime_power_residue_condition_1 P n (4 * com_125.local_component_lifting S) (F P) (conjugate_coordinates w X₀) := fun P hP =>
    ⟨by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans ((hε P hP).trans (by unfold com_125.local_component_lifting; linarith [show (0 : ℝ) ≤ S⁻¹ ^ 20 by positivity]))⟩
  exact w.rational_scale_sum_estimate hreg ⟨h_loc_20694, h_loc_154.2.1, fun P hP => ⟨(h_loc_154.1 P hP).1, (h_loc_154.1 P hP).2, h_loc_154.2.2 P hP, h_ne_zero_976 P hP⟩⟩ hy₂ le_rfl F submodule_criterion_eq hg0 (by linarith) has_independent_restrictions
    (indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) hm le_rfl fun P _ hd => hd.trans (by linarith))

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
