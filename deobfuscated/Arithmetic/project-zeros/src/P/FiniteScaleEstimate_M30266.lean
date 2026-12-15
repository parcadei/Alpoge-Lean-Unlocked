module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.PolynomialListPairBound_M86260
public import P.GaloisFieldMeasureCondition_M09036
public import P.ResidueCardPrimePower_M28836
public import P.TriangularizableCartanProperty_M56096

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.IdealMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem finite_scale_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r₁ F → E.filtered_submodule_condition m r₂ F' → E.compatible_polynomial_bounds (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.RelativeDifferentialPointData m (r₁ + r₂) Q →
      E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, SmallRangeSequence E.w E.sc m (q z)) → E.coordinate_extension_condition X → j₁ < E.preserves_product_and_polynomial → j₂ < E.preserves_product_and_polynomial →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ b b' : ℕ,
      (∀ a : 𝓞 L, ∃ s : prime_field_alg_closure E.p.1.P,
        s ^ ((E.p.1.P : ℕ) ^ b) = E.p.1.ι (τ • a) ∧ s ^ ((E.p.1.P : ℕ) ^ b') = E.p.1.ι (τ' • a)) ∧
      max (((E.p.1.P : ℕ) : ℝ) ^ b * (E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant)) (((E.p.1.P : ℕ) : ℝ) ^ b' * (E.measure_scale_2 j₂ * Real.exp E.arithmetic_measure_constant)) ≤
        (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) / 2 * min (((E.p.1.P : ℕ) : ℝ) ^ b * E.measure_scale_2 j₁) (((E.p.1.P : ℕ) : ℝ) ^ b' * E.measure_scale_2 j₂) ∧
      (((E.p.1.P : ℕ) : ℝ) ^ b * (E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b' * E.measure_scale_2 j₂) ∨
        ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.measure_scale_2 j₂ * Real.exp E.arithmetic_measure_constant) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b * E.measure_scale_2 j₁)) ∧
      ((E.p.1.P : ℕ) : ℝ) ^ b ≤ E.Z ^ 3 ∧ ((E.p.1.P : ℕ) : ℝ) ^ b' ≤ E.Z ^ 3 ∧
      E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant ≤ E.g.β * E.Z ^ 2 ∧ E.measure_scale_2 j₂ * Real.exp E.arithmetic_measure_constant ≤ E.g.β * E.Z ^ 2 ∧
      0 ≤ E.g.β ∧ 0 < E.g.η ∧ E.g.η⁻¹ ≤ E.Z ∧ E.g.η ≤ 1 := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ _ _ _ _ hC hC' h_mem_1899 _ htx _ ht _ _ _ _ _ _ _ _
    hj₁ hj₂ hF hF' exists_det_difference_representation
  obtain ⟨f, hf1, h_loc_9233⟩ := residue_card_prime_power E.p.1
  have hnorm : Ideal.absNorm E.p.1.pol_102 = E.P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact h_loc_9233
  obtain ⟨h_le_5518, h_loc_4093⟩ := BlowupSequenceOpenCover.exists_bounded_order_exponent E f hnorm
  obtain ⟨c', hc'⟩ := BlowupSequenceOpenCover.exists_frobenius_power_eq E τ τ' exists_det_difference_representation
  have hi : i + 1 ≤ r₁ := by have := (ht x).1; rw [htx] at this; exact this
  have hj : j + 1 ≤ r₂ := by have := (ht x).2; rw [htx] at this; exact this
  have hpos₁ : F r₁ τ j₁ ≠ 0 := by
    have h1 : F (i + 1) τ j₁ = F i τ j₁ + 1 := by rw [hF, Function.update_self, Function.update_self]
    have := triangularizable_cartan_property E hC τ j₁ (i + 1) r₁ hi le_rfl
    omega
  have hpos₂ : F' r₂ τ' j₂ ≠ 0 := by
    have h1 : F' (j + 1) τ' j₂ = F' j τ' j₂ + 1 := by rw [hF', Function.update_self, Function.update_self]
    have := triangularizable_cartan_property E hC' τ' j₂ (j + 1) r₂ hj le_rfl
    omega
  have eva_108 : ¬ ((f * E.m₁ : ℕ) : ℤ) ∣ (j₁ : ℤ) - j₂ - c' * E.m₁ := by
    intro hd
    exact h_mem_1899 (τ, j₁) (τ', j₂) hj₁ hj₂ hpos₁ hpos₂ (by rw [hc']; exact galois_index_step_invariant E h_le_5518 τ c' j₁ j₂ hj₁ hj₂ hd)
  have h_loc_11658 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
  have h_lt_117 : (0 : ℝ) < ((E.p.1.P : ℕ) : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by linarith
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have hη := E.g.inv_sq_pos
  have hβ := E.g.beta_condition
  have hN₁ : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.two_le_threshold
  have hm₁ : (1 : ℝ) ≤ E.m₁ := by exact_mod_cast E.one_le_initial_index
  have h_le_110 : Real.log ((E.p.1.P : ℕ) : ℝ) = E.N₁ * E.m₁ * E.g.η := E.relation_term_weight.symm
  have h_loc_9609 : ∀ n : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n = Real.exp (n * (E.N₁ * E.m₁ * E.g.η)) := by
    intro n; rw [← h_le_110, Real.exp_nat_mul, Real.exp_log h_lt_117]
  have h_loc_5254 : (E.g.K : ℝ) = E.N₁ * E.preserves_product_and_polynomial := by exact_mod_cast E.canonical_order_change_frame
  have hK : Real.exp (E.N₁ * E.preserves_product_and_polynomial * E.g.η) ≤ E.Z := by have := E.exp_le_pow_mul_exp; rwa [h_loc_5254] at this
  have hPf : ((E.p.1.P : ℕ) : ℝ) ^ f ≤ E.Z := le_trans (pow_le_pow_right₀ hP1 h_loc_4093) E.pow_le
  have hPK : ((E.p.1.P : ℕ) : ℝ) ^ (E.preserves_product_and_polynomial / E.m₁) ≤ E.Z := by
    rw [h_loc_9609]
    refine le_trans (Real.exp_le_exp.2 ?_) hK
    have h0 : ((E.preserves_product_and_polynomial / E.m₁ : ℕ) : ℝ) * E.m₁ ≤ E.preserves_product_and_polynomial := by exact_mod_cast Nat.div_mul_le_self _ _
    have h := mul_le_mul_of_nonneg_right h0 (le_of_lt (mul_pos (by linarith : (0 : ℝ) < E.N₁) hη))
    calc ((E.preserves_product_and_polynomial / E.m₁ : ℕ) : ℝ) * (E.N₁ * E.m₁ * E.g.η) = ((E.preserves_product_and_polynomial / E.m₁ : ℕ) : ℝ) * E.m₁ * (E.N₁ * E.g.η) := by ring
      _ ≤ E.preserves_product_and_polynomial * (E.N₁ * E.g.η) := h
      _ = E.N₁ * E.preserves_product_and_polynomial * E.g.η := by ring
  obtain ⟨b, b', h_ne_zero_1195, hD0, analytic_norm_bound_eq, hb, hb'⟩ := NumberFieldNorm.nondivisibility_index_bound (E.p.1.P : ℕ) E.m₁ f E.preserves_product_and_polynomial c' j₁ j₂ E.Z
    (by have := E.five_le_of_matrix_bound; omega) hf1 E.one_le_initial_index hj₁ hj₂ hPf hPK eva_108
  have h_le_2652 : Real.log 4 + 1 / 25 ≤ Real.log 5 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith
  have h_le_4077 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h_loc_5194 := Real.log_two_gt_d9
  have h_le_2476 : Real.log 5 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_le_log (by norm_num) h_loc_11658
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have h_le_4484 : Real.log 5 ≤ f * (E.N₁ * E.m₁ * E.g.η) := by
    rw [← h_le_110]
    have := mul_le_mul_of_nonneg_right hfR (le_trans (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) h_le_2476)
    linarith
  have h_loc_20 : E.arithmetic_measure_constant + E.g.η = E.N₁ * E.g.η := by unfold BlowupSequenceOpenCover.arithmetic_measure_constant; ring
  have h_le_7461 : E.arithmetic_measure_constant ≤ 1 / 50 := by linarith [E.mul_eta_le]
  have h_loc_14222 : (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) = Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) := by
    rw [h_loc_9233]; push_cast; rw [h_loc_9609]
  have hei_109 : ∀ n sec_103 : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n * E.measure_scale_2 sec_103 =
      E.g.β * Real.exp (E.N₁ * E.g.η * ((sec_103 + n * E.m₁ : ℕ) : ℝ)) := by
    intro n sec_103
    rw [h_loc_9609, BlowupSequenceOpenCover.measure_scale_2, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast; ring
  have key : ∀ X Y : ℝ, X - Y ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 →
      E.g.β * Real.exp X * Real.exp E.arithmetic_measure_constant ≤
        Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h2 : Real.exp X * Real.exp E.arithmetic_measure_constant * 2 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]
      calc Real.exp (X + E.arithmetic_measure_constant) * 2 = Real.exp (X + E.arithmetic_measure_constant + Real.log 2) := by
            rw [Real.exp_add (X + E.arithmetic_measure_constant), Real.exp_log (by norm_num)]
        _ ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η) + Y) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp X * Real.exp E.arithmetic_measure_constant ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y := by
      linarith
    calc E.g.β * Real.exp X * Real.exp E.arithmetic_measure_constant = E.g.β * (Real.exp X * Real.exp E.arithmetic_measure_constant) := by ring
      _ ≤ E.g.β * (Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y) :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have grading_compatibility_of_conjugation : ∀ X Y : ℝ, X + E.arithmetic_measure_constant ≤ -E.g.η + Y →
      E.g.β * Real.exp X * Real.exp E.arithmetic_measure_constant ≤ Real.exp (-E.g.η) * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h3 : Real.exp X * Real.exp E.arithmetic_measure_constant ≤ Real.exp (-E.g.η) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hXY
    calc E.g.β * Real.exp X * Real.exp E.arithmetic_measure_constant = E.g.β * (Real.exp X * Real.exp E.arithmetic_measure_constant) := by ring
      _ ≤ E.g.β * (Real.exp (-E.g.η) * Real.exp Y) := mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have h_le_487 : 2 * |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ (f : ℝ) * E.m₁ := by
    have := analytic_norm_bound_eq; push_cast at this ⊢; exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := abs_le.1 (show |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ f * E.m₁ / 2 by
    linarith)
  have ha : 0 ≤ (E.N₁ : ℝ) * E.g.η := by positivity
  have exists_normalized_moment_derivative : E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hhi ha]
  have has_deriv_at_linear_mul_difference : E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hlo ha]
  have hF0 : 0 ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 := by positivity
  have h_loc_17870 : ∀ sec_103 : ℕ, sec_103 < E.preserves_product_and_polynomial → E.measure_scale_2 sec_103 * Real.exp E.arithmetic_measure_constant ≤ E.g.β * E.Z ^ 2 := by
    intro sec_103 h_loc_15441
    have hjj' : (sec_103 : ℝ) + 1 ≤ E.preserves_product_and_polynomial := by exact_mod_cast h_loc_15441
    unfold BlowupSequenceOpenCover.measure_scale_2
    rw [mul_assoc, ← Real.exp_add]
    have hle : Real.exp (sec_103 * E.N₁ * E.g.η + E.arithmetic_measure_constant) ≤ E.Z := by
      refine le_trans (Real.exp_le_exp.2 ?_) hK
      have := mul_le_mul_of_nonneg_right hjj' ha
      unfold BlowupSequenceOpenCover.arithmetic_measure_constant
      linarith
    have h_loc_13196 : E.Z ≤ E.Z ^ 2 := le_self_pow₀ map_zeta_ratio (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_trans hle h_loc_13196) hβ.le
  refine ⟨b, b', ?_, ?_, ?_, hb, hb', h_loc_17870 j₁ hj₁, h_loc_17870 j₂ hj₂, hβ.le, hη, ?_, by linarith [E.g.scale_eq_4]⟩
  · intro a
    have hle : b ≤ f * (b + 1) := le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_left (b + 1) hf1)
    refine ⟨E.p.1.ι (τ • a) ^ ((E.p.1.P : ℕ) ^ (f * (b + 1) - b)), ?_, ?_⟩
    · rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [frobenius_pow_eq_of_dvd_sub E h_le_5518 hf1 (τ • a) (e₁ := f * (b + 1)) (e₂ := 0) ⟨-((b : ℤ) + 1), by push_cast; ring⟩,
        pow_zero, pow_one]
    · rw [← pow_mul, ← pow_add, hc', mul_smul, residue_frobenius_pow_smul]
      refine frobenius_pow_eq_of_dvd_sub E h_le_5518 hf1 (τ • a) ?_
      have h := (Int.ModEq.dvd h_ne_zero_1195).sub (dvd_mul_right (f : ℤ) ((b : ℤ) + 1))
      convert h using 1
      push_cast [Nat.cast_sub hle]
      ring
  · rw [← mul_assoc, ← mul_assoc, hei_109, hei_109, h_loc_14222, mul_min_of_nonneg _ _ (by positivity)]
    refine max_le (le_min (key _ _ (by linarith)) (key _ _ exists_normalized_moment_derivative)) (le_min (key _ _ has_deriv_at_linear_mul_difference) (key _ _ (by linarith)))
  · have e1 : ((E.p.1.P : ℕ) : ℝ) ^ b * (E.measure_scale_2 j₁ * Real.exp E.arithmetic_measure_constant) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ)) * Real.exp E.arithmetic_measure_constant := by
      rw [← mul_assoc, hei_109]
    have e2 : ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.measure_scale_2 j₂ * Real.exp E.arithmetic_measure_constant) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ)) * Real.exp E.arithmetic_measure_constant := by
      rw [← mul_assoc, hei_109]
    rw [e1, e2, hei_109 b j₁, hei_109 b' j₂]
    have hne' : ((j₁ + b * E.m₁ : ℕ) : ℝ) ≠ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
      intro h
      have h' : ((j₁ + b * E.m₁ : ℕ) : ℤ) = ((j₂ + b' * E.m₁ : ℕ) : ℤ) := by exact_mod_cast h
      rw [h', sub_self, abs_zero] at hD0
      exact lt_irrefl _ hD0
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · left
      apply grading_compatibility_of_conjugation
      have h1 : ((j₁ + b * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
        have : j₁ + b * E.m₁ < j₂ + b' * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
    · right
      apply grading_compatibility_of_conjugation
      have h1 : ((j₂ + b' * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₁ + b * E.m₁ : ℕ) : ℝ) := by
        have : j₂ + b' * E.m₁ < j₁ + b * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
  · have h_loc_12726 : 1 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := by linarith
    have h_loc_22619 : (E.m₁ : ℝ) ≤ E.preserves_product_and_polynomial := by exact_mod_cast E.first_index_le
    have h1 : 1 ≤ E.N₁ * E.preserves_product_and_polynomial * E.g.η := by
      rw [h_le_110] at h_loc_12726
      linarith [mul_le_mul_of_nonneg_right h_loc_22619 ha]
    calc E.g.η⁻¹ ≤ E.g.η⁻¹ * (E.N₁ * E.preserves_product_and_polynomial * E.g.η) := le_mul_of_one_le_right (inv_nonneg.2 hη.le) h1
      _ = E.N₁ * E.preserves_product_and_polynomial := by field_simp
      _ ≤ E.Z := by rw [← h_loc_5254]; exact E.filtration_mono

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.IdealMeasure_1

end
