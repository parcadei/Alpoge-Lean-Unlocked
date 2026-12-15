module
public import P.MapPolynomialFamilyComp_M57794
public import P.SubmoduleMapSmul_M11413
public import P.EvalSumElimEqAlgebraMapMul_M21259
public import P.EvalSumElimEqAlgebraMapMul_M26018
public import P.HouseCoeffMulLinearLe_M34293
public import P.GeneratedSubspacesHeightComparison_M93467
public import P.DomainMul_M02695
public import P.CardCarryPairsLe_M43925

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone

namespace FieldExtensionMeasures

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem injective_mul_vec_of_fraction_field {κ ι : Type} [Fintype ι] {t : Matrix κ ι (𝓞 L)}
    (ht : Function.Injective (toF t : Matrix κ ι L).mulVec) : Function.Injective t.mulVec := by
  intro x y hxy
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective (𝓞 L) L
  have key : ∀ w : ι → 𝓞 L, (toF t : Matrix κ ι L).mulVec (fun i => algebraMap (𝓞 L) L (w i)) =
      fun j => algebraMap (𝓞 L) L (t.mulVec w j) := by
    intro w
    funext j
    exact (RingHom.map_mulVec (algebraMap (𝓞 L) L) t w j).symm
  have h2 : (fun j => algebraMap (𝓞 L) L (t.mulVec x j)) = fun j => algebraMap (𝓞 L) L (t.mulVec y j) := by
    rw [hxy]
  have h1 := ht ((key x).trans (h2.trans (key y).symm))
  funext i
  exact hinj (congrFun h1 i)

theorem derivation_frame_matrix_action : ∃ A : ℝ, 1 ≤ A ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (g : Matrix κ' κ (𝓞 L))
    (X : ℝ), (∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ X) → rational_matrix_height_bound (cast_int_matrix ℚ (derivation_frame_base_change h.ω g)) (A * X) := by
  obtain ⟨c0, hc0, h_loc_18213⟩ := exists_repr_le_house h.ω
  set S : ℝ := ∑ d, NumberField.house ((h.ω d : 𝓞 L) : L) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun d _ => NumberField.house_nonneg _
  refine ⟨c0 * S + 1, by nlinarith [mul_nonneg hc0 hS0], ?_⟩
  intro κ κ' _ _ g X hX p q
  show |(((h.ω.repr (g p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
  rw [Rat.cast_intCast]
  refine (h_loc_18213 _ _).trans ?_
  have h_loc_24386 : 0 ≤ X := (NumberField.house_nonneg _).trans (hX p.1 q.1)
  have hw : NumberField.house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
    Finset.single_le_sum (f := fun d => NumberField.house ((h.ω d : 𝓞 L) : L))
      (fun d _ => NumberField.house_nonneg _) (Finset.mem_univ q.2)
  have hm : NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ X * S := by
    have hmul : (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) = ((g p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by
      push_cast; rfl
    rw [hmul]
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul (hX p.1 q.1) hw (NumberField.house_nonneg _) h_loc_24386)
  calc c0 * NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ c0 * (X * S) :=
        mul_le_mul_of_nonneg_left hm hc0
    _ ≤ (c0 * S + 1) * X := by nlinarith [mul_nonneg hc0 hS0]

theorem rational_matrix_height_bound_mono {κ κ' : Type} {t : Matrix κ' κ ℚ} {N N' : ℝ} (ht : rational_matrix_height_bound t N) (hN : N ≤ N') :
    rational_matrix_height_bound t N' := fun i j => (ht i j).trans hN

theorem log_ceil_pow_le {A K : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (k b : ℕ) (hb : 1 ≤ b) :
    1 ≤ ⌈A * K ^ antilinear_part_eq k b⌉₊ ∧
      Real.log (⌈A * K ^ antilinear_part_eq k b⌉₊ : ℝ) ≤ (Real.log (2 * A) + 2 * k * Real.log K) * b := by
  have h_loc_8746 : 1 ≤ K ^ antilinear_part_eq k b := one_le_pow₀ hK
  have hY : 1 ≤ A * K ^ antilinear_part_eq k b := by nlinarith
  have hc : A * K ^ antilinear_part_eq k b ≤ (⌈A * K ^ antilinear_part_eq k b⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp (hY.trans hc), ?_⟩
  have hlt : (⌈A * K ^ antilinear_part_eq k b⌉₊ : ℝ) < A * K ^ antilinear_part_eq k b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : Real.log (⌈A * K ^ antilinear_part_eq k b⌉₊ : ℝ) ≤ Real.log (2 * A * K ^ antilinear_part_eq k b) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have h_loc_19195 : ((antilinear_part_eq k b : ℕ) : ℝ) = 2 * k * b := by simp [antilinear_part_eq]
  rw [h_loc_19195] at h1
  have h_loc_10252 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have h_loc_4966 : 0 ≤ Real.log K := Real.log_nonneg hK
  have h3 := mul_le_mul_of_nonneg_left hb' h_loc_10252
  nlinarith

theorem logarithmic_rank_bound {k b n1 power_growth_estimate_of_le_pow d : ℕ} (hn : n1 + 2 * power_growth_estimate_of_le_pow = 6 * k * b) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    3 * scaled_observable_preserves_invariant_tensors (n1 + 2 * power_growth_estimate_of_le_pow) + 3 * ((n1 : ℝ) + 2 * (power_growth_estimate_of_le_pow : ℝ)) * Real.log d ≤
      18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log d) / Real.log 2) * b * Real.log (2 * b) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have exc_100 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_le_8673 : Real.log 2 ≤ Real.log (2 * b) := Real.log_le_log (by norm_num) (by linarith)
  have h_diff_61 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlk : 0 ≤ Real.log (6 * (k + 1)) := Real.log_nonneg (by linarith)
  have hnR : ((n1 : ℝ) + 2 * (power_growth_estimate_of_le_pow : ℝ)) = 6 * k * b := by exact_mod_cast hn
  set S := Real.log (6 * (k + 1)) + Real.log d with h_loc_17124
  have hS : 0 ≤ S := add_nonneg hlk h_diff_61
  have h0 : (0 : ℝ) ≤ 6 * k * b := by positivity
  have exists_homogeneous_specialization : scaled_observable_preserves_invariant_tensors (n1 + 2 * power_growth_estimate_of_le_pow) ≤ 6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1))) := by
    unfold scaled_observable_preserves_invariant_tensors
    rw [hn]
    push_cast
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : Real.log (2 * (6 * k    * b)) ≤ Real.log (2 * b) + Real.log (6 * (k + 1)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left   h1 h0
  have h_loc_19293 : S ≤ S / Real.log 2 * Real.log (2 * b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ exc_100]
    exact mul_le_mul_of_nonneg_left h_le_8673 hS
  calc 3 * scaled_observable_preserves_invariant_tensors (n1 + 2 * power_growth_estimate_of_le_pow) + 3 * ((n1 : ℝ) + 2 * (power_growth_estimate_of_le_pow : ℝ)) * Real.log d
      ≤ 3 * (6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1)))) + 3 * (6 * k * b) * Real.log d := by
        rw [hnR]; linarith
    _ = 18 * k * b * (Real.log (2 * b) + S) := by rw [h_loc_17124]; ring
    _ ≤ 18 * k * b * (Real.log (2 * b) + S / Real.log 2 * Real.log (2 * b)) := by
        have : (0 : ℝ) ≤ 18 * k * b := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

theorem submodule_map_smul {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (X : h.W.M.Sub ι) : int_102.Sub.map (c • t) X = int_102.Sub.map t X := by
  apply Subtype.ext
  ext y
  rw [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, X.1.smul_mem c hx, by rw [Ari_102.matrix_action_smul, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, X.1.smul_mem _ hx, ?_⟩
    rw [Ari_102.matrix_action_smul, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

end FieldExtensionMeasures

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem coordinate_derivative_lower_bound (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.IntegralUnimodularLifts k), E.H ≤ H → E.uniform_polynomial_criterion (0, 1) → ∀ b : ℕ, 1 ≤ b →
    ∀ z u : Fin k → h.W.M.F, h.W.GeneratedSublattice (siegel_geometry_of_analytic_data h z b) → h.W.GeneratedSublattice (siegel_geometry_of_analytic_data h u b) →
      det_linear_evaluations_eq_det_mul_det h E u b - C * b * ((Fin_101.eta_100 (siegel_geometry_of_analytic_data h z b) - Fin_101.eta_100 (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b)) +
          (Fin_101.eta_100 (siegel_geometry_of_analytic_data h u b) - Fin_101.eta_100 (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b))) - C * b * Real.log (2 * b) ≤
        det_linear_evaluations_eq_det_mul_det h E z b := by
  classical
  obtain ⟨CartierOperator, h_le_745, hpp⟩ := composition_matrix_action (h := h) k H
  obtain ⟨Cb, h_loc_3918, h_ne_zero_1195⟩ := NumberFieldPolynomialBounds.house_map_polynomial_family_le h k H
  obtain ⟨A, hA, hnorm⟩ := FieldExtensionMeasures.derivation_frame_matrix_action h
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_ne_zero_173 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hK2 : 1 ≤ 2 * (2 * (H : ℝ) + 1) * Cb := by nlinarith
  obtain ⟨c1, hc1, level_ne_one⟩ : ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * CartierOperator ^ antilinear_part_eq k b⌉₊ ∧ Real.log (⌈A * CartierOperator ^ antilinear_part_eq k b⌉₊ : ℝ) ≤ c1 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log CartierOperator,
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg h_le_745)),
      fun b hb => FieldExtensionMeasures.log_ceil_pow_le hA h_le_745 k b hb⟩
  obtain ⟨c2, nor_101, exc_100⟩ : ∃ c2 : ℝ, 0 ≤ c2 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ antilinear_part_eq k b⌉₊ ∧
        Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ antilinear_part_eq k b⌉₊ : ℝ) ≤ c2 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log (2 * (2 * (H : ℝ) + 1) * Cb),
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg hK2)),
      fun b hb => FieldExtensionMeasures.log_ceil_pow_le hA hK2 k b hb⟩
  have hd : 1 ≤ Fintype.card h.D := by
    have eva_108 : Nonempty h.D := h.ω.index_nonempty
    exact Fintype.card_pos
  obtain ⟨FilteredCoefficientConditions, mem_of_coeff_mem, hm⟩ : ∃ FilteredCoefficientConditions : ℝ, 0 ≤ FilteredCoefficientConditions ∧ ∀ b n1 power_growth_estimate_of_le_pow : ℕ, n1 + 2 * power_growth_estimate_of_le_pow = 6 * k * b → 1 ≤ b →
      3 * scaled_observable_preserves_invariant_tensors (n1 + 2 * power_growth_estimate_of_le_pow) + 3 * ((n1 : ℝ) + 2 * (power_growth_estimate_of_le_pow : ℝ)) * Real.log (Fintype.card h.D) ≤
        FilteredCoefficientConditions * b * Real.log (2 * b) := by
    have exc_100 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hS : 0 ≤ (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2 :=
      div_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by exact_mod_cast hd))) exc_100.le
    exact ⟨18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2),
      by positivity, fun b n1 power_growth_estimate_of_le_pow hn hb => FieldExtensionMeasures.logarithmic_rank_bound hn hd hb⟩
  refine ⟨c1 + c2 + 2 * FilteredCoefficientConditions, by positivity, ?_⟩
  intro E h_loc_6884 h₀ b hb z u hz hu
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := by linarith
  obtain ⟨Q, hQ, h_loc_6632⟩ := hpp E h_loc_6884 h₀ b
  have hc : ((((exists_germ_action_hom E).coeff 0 : 𝓞 L) : L) ^ antilinear_part_eq k b) ≠ 0 := pow_ne_zero _ (NumberRingArithmetic.constant_coeff_map_ne_zero E h₀)
  have h_loc_6248 : Function.Injective (Matrix.mulVec (((toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) * (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L))) := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact NumberRingArithmetic.det_realization_ne_zero E b
  have h_loc_11698 : (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) * (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) * (toF Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) =
      ((((exists_germ_action_hom E).coeff 0 : 𝓞 L) : L) ^ antilinear_part_eq k b) • ((toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) *
        (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L)) := by
    rw [Matrix.mul_assoc, show (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) *
        (toF Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) =
        ((((exists_germ_action_hom E).coeff 0 : 𝓞 L) : L) ^ antilinear_part_eq k b) • (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) from hQ,
      Matrix.mul_smul]
  have h_inj_136 : Function.Injective (toF Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L).mulVec := by
    intro x y hxy
    apply h_loc_6248
    have h1 := congrArg (fun w => Matrix.mulVec (((toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) * (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L)) w) hxy
    simp only [Matrix.mulVec_mulVec, h_loc_11698, Matrix.smul_mulVec] at h1
    exact smul_right_injective _ hc h1
  have h_inj_19 : Function.Injective (Matrix.mulVec (((toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) * (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L))) := by
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact composition_mul_vec (h := h) E h₀ b (coefficient_matrix_mul_vec_1 (h := h) E b hxy)
  have h_loc_24522 : (toF (transcendence_under_algebraic_extension E b * map_polynomial_family_comp E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) =
      (toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) * (toF (map_polynomial_family_comp E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin (antilinear_part_eq k b)) L) := Matrix.map_mul
  have h_inj_9 := base_change_mul_vec_injective h.ω (FieldExtensionMeasures.injective_mul_vec_of_fraction_field h_inj_136)
  have h_inj_109 := base_change_mul_vec_injective h.ω
    (FieldExtensionMeasures.injective_mul_vec_of_fraction_field (t := transcendence_under_algebraic_extension E b * map_polynomial_family_comp E b) (by rw [h_loc_24522]; exact h_inj_19))
  obtain ⟨hN1, h_loc_12726⟩ := level_ne_one b hb
  have h_mem_2169 : rational_matrix_height_bound (cast_int_matrix ℚ (derivation_frame_base_change h.ω Q)) ((⌈A * CartierOperator ^ antilinear_part_eq k b⌉₊ : ℕ) : ℝ) :=
    FieldExtensionMeasures.rational_matrix_height_bound_mono (hnorm Q (CartierOperator ^ antilinear_part_eq k b) h_loc_6632) (Nat.le_ceil _)
  have h_loc_921 : ∀ i j, NumberField.house (((transcendence_under_algebraic_extension E b * map_polynomial_family_comp E b) i j : 𝓞 L) : L) ≤
      (2 * (2 * (H : ℝ) + 1) * Cb) ^ antilinear_part_eq k b := by
    intro i j
    rw [Matrix.mul_apply]
    push_cast
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    have h_loc_5629 : ∀ m, NumberField.house (((transcendence_under_algebraic_extension E b i m : 𝓞 L) : L) * ((map_polynomial_family_comp E b m j : 𝓞 L) : L)) ≤
        (2 * (H : ℝ) + 1) ^ antilinear_part_eq k b * Cb ^ antilinear_part_eq k b := by
      intro m
      refine (NumberField.house_mul_le _ _).trans (mul_le_mul ?_ (h_ne_zero_1195 E h_loc_6884 b m j) (NumberField.house_nonneg _)
        (by positivity))
      refine (extension_coefficient_norm_le (h := h) E b i m).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (E.H : ℝ) ≤ H := by exact_mod_cast h_loc_6884
      linarith
    refine (Finset.sum_le_sum fun m _ => h_loc_5629 m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((antilinear_part_eq k b : ℕ) : ℝ) ≤ 2 ^ antilinear_part_eq k b := by exact_mod_cast (Nat.lt_two_pow_self (n := antilinear_part_eq k b)).le
    have h_le_3693 : 0 ≤ Cb ^ antilinear_part_eq k b := pow_nonneg (by linarith) _
    calc ((antilinear_part_eq k b : ℕ) : ℝ) * ((2 * (H : ℝ) + 1) ^ antilinear_part_eq k b * Cb ^ antilinear_part_eq k b)
        ≤ 2 ^ antilinear_part_eq k b * ((2 * (H : ℝ) + 1) ^ antilinear_part_eq k b * Cb ^ antilinear_part_eq k b) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) h_le_3693)
      _ = (2 * (2 * (H : ℝ) + 1) * Cb) ^ antilinear_part_eq k b := by rw [mul_pow, mul_pow]; ring
  obtain ⟨hN2, h_loc_5194⟩ := exc_100 b hb
  have h_loc_22737 : rational_matrix_height_bound (cast_int_matrix ℚ (derivation_frame_base_change h.ω (transcendence_under_algebraic_extension E b * map_polynomial_family_comp E b)))
      ((⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ antilinear_part_eq k b⌉₊ : ℕ) : ℝ) :=
    FieldExtensionMeasures.rational_matrix_height_bound_mono (hnorm _ _ h_loc_921) (Nat.le_ceil _)
  have h_loc_21970 : h.W.GeneratedSublattice (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b) := int_102.GeneratedSublattice.inf hz hu
  have h_loc_21294 := polynomial_family_nondegeneracy (h := h) E h₀ z b Q hc hQ
  have h_loc_8866 := polynomial_family_nondegeneracy (h := h) E h₀ u b Q hc hQ
  have h_loc_17460 : h.W.GeneratedSublattice (lift_subspace_1 h E u b) := by rw [← h_loc_8866]; exact int_102.GeneratedSublattice.map _ hu
  have h_le_1633 : h.W.GeneratedSublattice (int_102.Sub.map (toF Q) (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b)) := int_102.GeneratedSublattice.map _ h_loc_21970
  have h_loc_10168 : int_102.Sub.map (toF Q) (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b) ≤ lift_subspace_1 h E u b := by
    rw [← h_loc_8866]; exact int_102.Sub.map_monomial_1 _ inf_le_right
  have s1 := Ext.generated_subspaces_height_comparison h.toExt hz h_loc_21970 inf_le_left Q h_inj_9 hN1 h_mem_2169
  have s2 := Ext.generated_subspaces_height_comparison h.toExt h_loc_17460 h_le_1633 h_loc_10168 (transcendence_under_algebraic_extension E b * map_polynomial_family_comp E b) h_inj_109 hN2 h_loc_22737
  have hlo_102 : ∀ X : h.W.M.Sub (Fin k × Fin (2 * b)),
      int_102.Sub.map ((toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) *
        (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L)) X ≤ X →
      (int_102.Sub.map (toF Q) X).map (toF (transcendence_under_algebraic_extension E b * map_polynomial_family_comp E b)) = X := by
    intro X hX
    rw [int_102.Sub.ring_map_comp_compatible, h_loc_24522, h_loc_11698, FieldExtensionMeasures.submodule_map_smul h hc]
    exact NumberRingArithmetic.map_eq_of_map_le (NumberRingArithmetic.det_realization_ne_zero E b) hX
  have h_loc_11114 : int_102.Sub.map ((toF (transcendence_under_algebraic_extension E b) : Matrix (Fin k × Fin (2 * b)) (Fin (antilinear_part_eq k b)) L) *
      (toF (exists_simple_lie_algebra_realization E b) : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L)) (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b) ≤
        siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b :=
    le_inf ((int_102.Sub.map_monomial_1 _ inf_le_left).trans (NumberRingArithmetic.coordinate_matrix_product E z b))
      ((int_102.Sub.map_monomial_1 _ inf_le_right).trans (NumberRingArithmetic.coordinate_matrix_product E u b))
  rw [← h_loc_8866, hlo_102 _ (NumberRingArithmetic.coordinate_matrix_product E u b), hlo_102 _ h_loc_11114] at s2
  have hmono := (Fin_101.subspace_measure_strict_mono (M := h.W.M) (ι := Fin k × Fin (2 * b))).monotone
  have harnack_imaginary_part : 0 ≤ Fin_101.eta_100 (siegel_geometry_of_analytic_data h z b) - Fin_101.eta_100 (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b) := sub_nonneg.2 (hmono inf_le_left)
  have polynomial_differentiation : 0 ≤ Fin_101.eta_100 (siegel_geometry_of_analytic_data h u b) - Fin_101.eta_100 (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b) := sub_nonneg.2 (hmono inf_le_right)
  have h_loc_5946 := (Fin_101.subspace_measure_strict_mono (M := h.W.M) (ι := Fin (antilinear_part_eq k b))).monotone
  have h_loc_25168 : 0 ≤ Fin_101.eta_100 (int_102.Sub.map (toF Q) (siegel_geometry_of_analytic_data h u b)) - Fin_101.eta_100 (int_102.Sub.map (toF Q) (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b)) :=
    sub_nonneg.2 (h_loc_5946 (int_102.Sub.map_monomial_1 _ inf_le_right))
  have h_le_6629 : Fin_101.eta_100 (int_102.Sub.map (toF Q) (siegel_geometry_of_analytic_data h u b)) - Fin_101.eta_100 (int_102.Sub.map (toF Q) (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b)) ≤
      Fin_101.eta_100 (siegel_geometry_of_analytic_data h u b) - Fin_101.eta_100 (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b) := by
    have e1 := Fin_101.weight_eq_map_add_inf_ker (toF Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) (siegel_geometry_of_analytic_data h u b)
    have e2 := Fin_101.weight_eq_map_add_inf_ker (toF Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) (siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b)
    have spe_100 := hmono (inf_le_inf_right (int_102.Sub.exi_108 (toF Q : Matrix (Fin (antilinear_part_eq k b)) (Fin k × Fin (2 * b)) L) ⊥)
      (inf_le_right : siegel_geometry_of_analytic_data h z b ⊓ siegel_geometry_of_analytic_data h u b ≤ siegel_geometry_of_analytic_data h u b))
    linarith
  have hn1 : Fintype.card (Fin k × Fin (2 * b)) + 2 * Fintype.card (Fin (antilinear_part_eq k b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, antilinear_part_eq]; ring
  have hn2 : Fintype.card (Fin (antilinear_part_eq k b)) + 2 * Fintype.card (Fin k × Fin (2 * b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, antilinear_part_eq]; ring
  have m1 := hm b _ _ hn1 hb
  have dot_product_singleton_words := hm b _ _ hn2 hb
  have hL : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have h_le_3386 : 0 ≤ Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ antilinear_part_eq k b⌉₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN2)
  have p1 := mul_le_mul_of_nonneg_left h_loc_12726 harnack_imaginary_part
  have p2 := mul_le_mul_of_nonneg_right h_le_6629 h_le_3386
  have projection_eq_of_bracket_eq_zero := mul_le_mul_of_nonneg_left h_loc_5194 polynomial_differentiation
  have bracket_quadratic_form_le := mul_nonneg (mul_nonneg hc1 analytic_polynomial_condition_of_special_linear) polynomial_differentiation
  have definable_formula_exists_arrays := mul_nonneg (mul_nonneg nor_101 analytic_polynomial_condition_of_special_linear) harnack_imaginary_part
  have eva_104 := mul_nonneg (mul_nonneg mem_of_coeff_mem analytic_polynomial_condition_of_special_linear) harnack_imaginary_part
  have definable_exists_finite_coefficient_data := mul_nonneg (mul_nonneg mem_of_coeff_mem analytic_polynomial_condition_of_special_linear) polynomial_differentiation
  have normal_level_polynomial_bound := mul_nonneg (mul_nonneg hc1 analytic_polynomial_condition_of_special_linear) hL
  have definable_determinant_product_equations := mul_nonneg (mul_nonneg nor_101 analytic_polynomial_condition_of_special_linear) hL
  unfold det_linear_evaluations_eq_det_mul_det
  rw [← h_loc_21294, ← h_loc_8866]
  linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
