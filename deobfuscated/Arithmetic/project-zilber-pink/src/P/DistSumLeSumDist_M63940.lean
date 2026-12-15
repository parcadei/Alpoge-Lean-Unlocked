module
public import P.ExtendCoordinateFamily_M91243
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasure_13
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_sum_le_sum_dist_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (s : Finset σ)
    (u v : σ → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ k ∈ s, dist (u k) (v k) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem size_sum_le_sum_size {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ k ∈ s, isi_100 (u k) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hb := dist_translate_scaled_sum (u i) (List.foldr (· ⊞₂ ·) 0 (List.map u l)) (0 : X) 0
    rw [show (0 : X) ⊞₂ 0 = 0 from MetricCone.box_zero_eq_top 0] at hb
    exact hb.trans (add_le_add le_rfl ih)

theorem entropy_le_log_of_range_ncard_le {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H Z ≤ Real.log N := by
  haveI : Fintype (Set.range Z) := int_109.finite_range_of_map_mem_finset.fintype
  obtain ⟨I, hI⟩ := int_109
  let Z₁ : characteristic_locus → Set.range Z := fun o => ⟨Z o, o, rfl⟩
  have hI₁ : DependsOn Z₁ (I : Set prime_measure_index) := fun x y hxy => Subtype.ext (hI hxy)
  have hmono : H Z ≤ H Z₁ := entropy_le_of_observable ⟨I, hI₁⟩ fun ω ω' h => congrArg Subtype.val h
  have hcard : H Z₁ ≤ Real.log (Fintype.card (Set.range Z)) := by
    rw [FiniteMeasureModels.entropy_eq_finite_restriction hI₁]
    exact complex_function_condition_2.entropy_le_log_card_of_loc _
  have hc : Fintype.card (Set.range Z) = (Set.range Z).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hc] at hcard
  refine hmono.trans (hcard.trans ?_)
  rcases Nat.eq_zero_or_pos (Set.range Z).ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)

theorem dist_iterate_le {h : MaskedCoefficientBounds L} {κ : Type} [Fintype κ] {Γ : Type} (Z Z' : κ → characteristic_locus → Γ) (int_109 : ∀ α, Loc (Z α))
    (hZ' : ∀ α, Loc (Z' α)) {N : ℕ} (hN : ∀ α, (Set.range (Z α)).ncard ≤ N)
    (hN' : ∀ α, (Set.range (Z' α)).ncard ≤ N) {τ' : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ 1)
    (hτ : ∀ α, thi_100 (fun o => Z α o ≠ Z' α o) ≤ τ') (t : κ → ℝ≥0) :
    dist (exists_iterate_close_to_constant h.W Z t) (exists_iterate_close_to_constant h.W Z' t) ≤ ∑ α, (t α : ℝ) * (2 * int_to_lex_product τ' (Real.log N)) := by
  unfold exists_iterate_close_to_constant
  refine (dist_sum_le_sum_dist_1 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (normalized_action_comparison h.W (int_109 α) (hZ' α) (hN α) (hN' α) h0 h1 (hτ α))
    (NNReal.coe_nonneg _)

theorem norm_iterate_le_sum {h : MaskedCoefficientBounds L} {κ : Type} [Fintype κ] {Γ : Type} (Z : κ → characteristic_locus → Γ) (int_109 : ∀ α, Loc (Z α)) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ∀ α, (Set.range (Z α)).ncard ≤ N) (t : κ → ℝ≥0) :
    isi_100 (exists_iterate_close_to_constant h.W Z t) ≤ ∑ α, (t α : ℝ) * Real.sqrt (Real.log N) := by
  unfold exists_iterate_close_to_constant
  refine (size_sum_le_sum_size _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [gauss_valuation_smul]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have h2 := local_value_sq_eq (W := h.W) (int_109 α)
  calc isi_100 (witt_lift_matrix_condition h.W (Z α)) = Real.sqrt (H (Z α)) := by rw [← h2, Real.sqrt_sq (matrix_norm_nonneg _)]
    _ ≤ Real.sqrt (Real.log N) := Real.sqrt_le_sqrt (entropy_le_log_of_range_ncard_le    (int_109 α) (hN α))

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasure_13
