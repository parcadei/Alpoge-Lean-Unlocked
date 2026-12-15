module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.DomainWeightFiberBound_M34272

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.MatrixMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter


private theorem abs_interpolation_coefficient_le {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (int_109 : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |exists_unique_power_series_lift a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have h_loc_5629 : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (int_109 j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : exists_unique_power_series_lift a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => h_loc_5629 j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem abs_restrict_initial_coordinates_le {Φ : Type} {m : ℕ} (v : marked_geometric_fiber) (wed_100 : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) (F₀ : ℤ) (hF₀ : 0 ≤ F₀) (hx : ∀ α, |x α| ≤ F₀)
    (p : Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) :
    |restrict_initial_coordinates v i x p| ≤ (m + 1) * 4 ^ m * F₀ := by
  rcases wed_100 with rfl | rfl | rfl
  · exact abs_interpolation_coefficient_le (-1) (by norm_num) _ F₀ (fun j => hx _) _
  · exact abs_interpolation_coefficient_le (-2) (by norm_num) _ F₀ (fun j => hx _) _
  · have h1 : F₀ ≤ (m + 1) * 4 ^ m * F₀ := by
      have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    exact (hx _).trans h1

private theorem exceptional_fiber_estimate {κ m N : ℕ} [NeZero N] {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {valuation_range : ℝ} (h1 : 1 ≤ valuation_range)
    (hR : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (v : marked_geometric_fiber) (wed_100 : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (hX : siegel_uniformization_1 X) :
    H (fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o))) ≤
      Real.log 2 + κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * valuation_range)) := by
  classical
  set F₀ : ℤ := ⌊valuation_range⌋ with h_arg_1555
  have h_le_1111 : 1 ≤ F₀ := Int.le_floor.mpr (by simpa using h1)
  have h_loc_884 : (F₀ : ℝ) ≤ valuation_range := Int.floor_le valuation_range
  have hx : ∀ x α, |domain_weight_vector 𝓔 N x α| ≤ F₀ := fun x α =>
    Int.le_floor.mpr (by rw [Int.cast_abs]; exact hR x α)
  set F : ℤ := (m + 1) * 4 ^ m * F₀ with h_loc_13165
  have hmem : ∀ x p, restrict_initial_coordinates v i (domain_weight_vector 𝓔 N x) p ∈ Finset.Icc (-F) F := by
    intro x p
    have h := abs_restrict_initial_coordinates_le v wed_100 i (domain_weight_vector 𝓔 N x) F₀ (by omega) (hx x) p
    rw [abs_le] at h
    exact Finset.mem_Icc.mpr h
  let g : EquivariantDomainMap 𝓔 N → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) :=
    fun x p => ⟨restrict_initial_coordinates v i (domain_weight_vector 𝓔 N x) p, hmem x p⟩
  have h_loc_20694 : Loc (fun o => g (X o)) := Loc.comp hX.1 g
  have h_loc_24996 : H (fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o))) ≤ H (fun o => g (X o)) := by
    refine entropy_le_of_observable h_loc_20694 fun ω ω' h => ?_
    funext p
    have := congrArg Subtype.val (congrFun h p)
    simpa [g] using this
  have dimension_eq : 1 ≤ F := by
    have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have h_loc_14752 : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  have h_loc_4328 : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by exact_mod_cast h_loc_14752
  have hdom : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) ≤ κ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) =
      (Finset.Icc (-F) F).card ^ Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) := by
    rw [Fintype.card_fun, Fintype.card_coe]
  have hne_107 : (F : ℝ) ≤ (m + 1) * 4 ^ m * valuation_range := by
    rw [h_loc_13165]; push_cast
    exact mul_le_mul_of_nonneg_left h_loc_884 (by positivity)
  have h_loc_18514 : (1 : ℝ) ≤ F := by exact_mod_cast dimension_eq
  have hle : 2 * (F : ℝ) + 1 ≤ 3 * ((m + 1) * 4 ^ m * valuation_range) := by linarith
  have hlo_200 : 0 ≤ Real.log (2 * (F : ℝ) + 1) := Real.log_nonneg (by linarith)
  have exh_100 := Real.log_le_log (by linarith) hle
  have h_loc_7961 : (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) ≤ κ * (m + 1) := by
    exact_mod_cast hdom
  have hlc : Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) ≤
      κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * valuation_range)) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, h_loc_4328]
    calc (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) * Real.log (2 * (F : ℝ) + 1)
        ≤ (κ * (m + 1)) * Real.log (2 * (F : ℝ) + 1) := mul_le_mul_of_nonneg_right h_loc_7961 hlo_200
      _ ≤ κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * valuation_range)) :=
          mul_le_mul_of_nonneg_left exh_100 (by positivity)
  have hc0 : 0 ≤ Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, h_loc_4328]
    positivity
  have h_loc_11946 := entropy_le_bin_entropy_add_mul_log h_loc_20694 (fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have tan_101 := FiniteMeasureModels.frame_weight_nonneg (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have tangent_size_one_of_height_axioms := FiniteMeasureModels.event_weight_le_one (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hb := Real.binEntropy_le_log_two (p := thi_100 (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
  have hqc := mul_le_of_le_one_left hc0 tangent_size_one_of_height_axioms
  linarith

theorem matrix_log_range_estimate : ∃ C : ℕ, ∀ (w : com_125.FlatUltrafilterModel) {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (Θ valuation_range : ℝ),
    100 ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ o : ℝ, 0 < o → o ≤ 1 → ∀ R : ℝ, Θ ^ C * (1 + Real.log o⁻¹) ≤ R →
    ∀ v : marked_geometric_fiber, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) R o := by
  refine ⟨8, ?_⟩
  intro w κ m N _ 𝓔 Θ valuation_range hΘ h_loc_6687 h_loc_10017 h_loc_7091 h_loc_15062 o ho h_le_1058 R hR v wed_100
  set h_loc_22878 : ℝ := max valuation_range 1 with h_loc_16804
  have h1 : 1 ≤ h_loc_22878 := le_max_right _ _
  have hR' : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ h_loc_22878 := fun x α => (h_loc_7091 x α).trans (le_max_left _ _)
  have h_loc_10335 : Real.log h_loc_22878 ≤ Θ ^ 2 := by
    rcases le_total valuation_range 1 with h | h
    · rw [h_loc_16804, max_eq_right h, Real.log_one]; positivity
    · rw [h_loc_16804, max_eq_left h]; exact h_loc_15062
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  set σ : ℝ := 3 * Θ ^ 2 with h_arg_14565
  have hσ : 1 ≤ σ := by nlinarith
  have hL : Real.log (3 * ((m + 1) * 4 ^ m * h_loc_22878)) ≤ 2 * Θ ^ 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have a1 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log ((m : ℝ) + 1) ≤ (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have a3 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have le_one_sub_inv_mul : (m : ℝ) * Real.log 4 ≤ m * 3 := mul_le_mul_of_nonneg_left (by linarith) hm0
    nlinarith
  have h_lt_325 : 0 ≤ Real.log (3 * ((m + 1) * 4 ^ m * h_loc_22878)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have hH : ∀ X : characteristic_locus → EquivariantDomainMap 𝓔 N, siegel_uniformization_1 X → ∀ i < m,
      H (fun o => restrict_initial_coordinates v i (domain_weight_vector 𝓔 N (X o))) ≤ σ ^ 2 := by
    intro X hX i _
    refine (exceptional_fiber_estimate h1 hR' v wed_100 i X hX).trans ?_
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_loc_6687 (by linarith) (by positivity) (by linarith)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * h_loc_22878)) ≤ Θ * (Θ + 1) * (2 * Θ ^ 2) :=
      mul_le_mul e1 hL h_lt_325 (by positivity)
    have exists_square_decomposition_of_quartic : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have spe_100 : Θ * (Θ + 1) * (2 * Θ ^ 2) + 1 ≤ σ ^ 2 := by
      rw [h_arg_14565]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    linarith
  set δ : ℝ := o / (4 * (m + 1)) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have h_loc_5982 : δ * (4 * (m + 1)) = o := by rw [h_arg_13908]; field_simp
  have hδ₁ : δ ≤ 1 := by nlinarith
  have h := ExtendedRiemannHypothesis_1.rooted_direction_relation.matrix_log_range_estimate (w := w) v (domain_weight_vector 𝓔 N) (bounded_weighted_family_estimate v) hσ hδ hδ₁ hH
  have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [bounded_weighted_family_estimate]
  have h_loc_24998 : (0 : ℝ) ≤ ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) := (bounded_weighted_family_estimate v).2
  have hlo_101 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * δ) ≤ o := by
    have : (m : ℝ) * δ ≤ o / 4 := by nlinarith
    have h0 : 0 ≤ (m : ℝ) * δ := by positivity
    nlinarith
  have h_le_5421 : 0 ≤ Real.log o⁻¹ := Real.log_nonneg (one_le_inv₀ ho |>.mpr h_le_1058)
  have h_loc_11943 : Real.log (σ / δ) = Real.log σ + Real.log (4 * (m + 1)) + Real.log o⁻¹ := by
    have : σ / δ = σ * (4 * (m + 1)) * o⁻¹ := by rw [h_arg_13908]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have h_loc_9039 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_lt_43 : Real.log (4 * ((m : ℝ) + 1)) ≤ 4 * (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_le_1332 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_le_6344 : 0 ≤ Real.log (4 * ((m : ℝ) + 1)) := Real.log_nonneg (by linarith)
  have h_ne_zero_861 : 0 ≤ 1 + Real.log (σ / δ) := by rw [h_loc_11943]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 4 * Θ ^ 2 * (1 + Real.log o⁻¹) := by
    rw [h_loc_11943]; rw [h_arg_14565] at h_loc_9039
    have : (1 : ℝ) ≤ 4 * Θ ^ 2 := by nlinarith
    nlinarith
  have hrange : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ R := by
    have shifted_commutator_sandwich_eq_zero : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have mul_106 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹))) :=
      mul_le_mul h_loc_10017 shifted_commutator_sandwich_eq_zero (by positivity) (by linarith)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) :=
      mul_le_mul h_loc_8932 mul_106 (by positivity) (by norm_num)
    have scaled_product_le_scaled_sq : 4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) = 960 * Θ ^ 5 * (1 + Real.log o⁻¹) := by
      rw [h_arg_14565]; ring
    have connected_invariant_open_comparison : 960 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (960 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 960 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have card_orthogonal_set_le : 960 * Θ ^ 5 * (1 + Real.log o⁻¹) ≤ Θ ^ 8 * (1 + Real.log o⁻¹) :=
      mul_le_mul_of_nonneg_right connected_invariant_open_comparison (by positivity)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, filtration_level_condition.mono hu hrange, hd.trans hlo_101⟩

end ExtendedRiemannHypothesis_1.Filter.MatrixMeasure_2
