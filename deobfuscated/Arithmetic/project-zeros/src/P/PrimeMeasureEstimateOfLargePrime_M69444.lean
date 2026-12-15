module
public import P.ProjectiveResidueClass_M50558
public import P.BoundedParameterSetZero_M18810
public import P.EquivariantFamilyEstimate_M35106
public import P.EvalEqQuadraticRemainder_M11484
public import P.IndicatorTransformAtSix_M67382
public import P.UniformizationErrorBound_M99622
public import P.NonnegativeFamilyBoundZero_M44270

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}

def residue_array_element {κ : ℕ} (norm_kronecker_eq_mul : ℝ≥0) (𝒥 : Set ℝ) (Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  real_place_factor p (projective_residues_1 p) (fun x => prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ =>
    optional_residue_weight S n ((norm_kronecker_eq_mul * (exists_bounded_projective_scaling (projective_residue_class p x)).toNNReal) • sign_order_data r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (faithful_killing_representation (projective_residue_class p x))) (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some 0))

theorem prime_measure_estimate_of_large_prime (hW : com_125.pri_102) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : characteristic_locus → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_lt_1030 : 20 / ε < p) {norm_kronecker_eq_mul : ℝ≥0} (h_loc_9611 : 1 ≤ norm_kronecker_eq_mul)
    {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * norm_kronecker_eq_mul) (norm_kronecker_eq_mul : ℝ) ⊆ 𝒥) (h_loc_18809 : 𝒥 ⊆ ima_100 p)
    {sg : SignOrderData r} (hsg : sign_order_condition_1 n sg) (hei_103 : ∀ i j μ, sg i j μ = 0 ∨ sg i j μ = 1)
    (hhi : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc ((norm_kronecker_eq_mul : ℝ) / 2) norm_kronecker_eq_mul → (i : ℕ) + j < r →
      1 ≤ sg i j μ)
    (hlo : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (ε * norm_kronecker_eq_mul) ((norm_kronecker_eq_mul : ℝ) / 2) → j < r →
      1 ≤ sg i j μ)
    {x' : W.M.F} (hfix : bou_100 Z x')
    (hx' : ∀ t : SignOrderData r, sign_order_condition_1 n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : marked_geometric_fiber,
      matrix_family_bilinear_form (residue_array_element S norm_kronecker_eq_mul 𝒥 Z) (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => optional_residue_weight S n t (fun ω => Z ω k) u) -
               norm_kronecker_eq_mul * r * κ * sign_weight p n t ≤
        matrix_family_bilinear_form x' (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => optional_residue_weight S n t (fun ω => Z ω k) u)) :
    κ * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * (recursive_weight_bound - ε) ≤
      matrix_family_bilinear_form x' (prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin κ => optional_residue_weight S n sg (fun ω => Z ω k) (some 0)) := by
  classical
  have h_loc_23608 : (1 : ℝ) ≤ norm_kronecker_eq_mul := by exact_mod_cast h_loc_9611
  have h_loc_24525 : (0 : ℝ) < norm_kronecker_eq_mul := by linarith
  obtain ⟨E, hmeas, hsum⟩ := NormalizedActionData.scaled_sum_eq_interval_integral hε h_loc_24525
  let one : Fin 3 → ℤ := fun _ => 1
  let T : (Fin 3 → ℤ) → SignOrderData r := fun e =>
    if e = one then NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e) else NormalizedActionData.sign_order_data_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)
  have hH : ∀ U : Set ℝ, MeasurableSet U → sign_order_condition_1 n (NormalizedActionData.sign_order_of_set r U) := fun U hU i =>
    NormalizedActionData.family_bound_component (by omega) hU
  have hL : ∀ U : Set ℝ, MeasurableSet U → sign_order_condition_1 n (NormalizedActionData.sign_order_data_of_set r U) := fun U hU _ =>
    NormalizedActionData.family_bound_component hrn hU
  have h_loc_19488 : ∀ e, sign_order_condition_1 n (T e) := by
    intro e
    by_cases he : e = one
    · have hT : T e = NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e) := if_pos he
      rw [hT]; exact hH _ (hmeas e)
    · have hT : T e = NormalizedActionData.sign_order_data_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e) := if_neg he
      rw [hT]; exact hL _ (hmeas e)
  have h_loc_19966 : ∀ e, (κ : ℝ) * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * (∫ μ in NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ) ≤
      matrix_family_bilinear_form x' (NormalizedActionData.marked_fiber_measure S n (T e) Z (some 0)) := by
    intro e
    have h_le_3549 : ∀ i j μ, NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e) i j μ ≤ 1 := fun i j μ =>
      NormalizedActionData.balanced_indices_estimate_le_one_1 _ _ j μ
    by_cases he : e = one
    · have hT : T e = NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e) := if_pos he
      rw [hT]
      have h_subset_40 : NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e ⊆ Set.Ioc ((norm_kronecker_eq_mul : ℝ) / 2) norm_kronecker_eq_mul := by
        rw [he]; exact NormalizedActionData.constant_indicator_subset_upper_half h_loc_24525
      have h1 : (norm_kronecker_eq_mul : ℝ) * r * κ * sign_weight p n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) +
          κ * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * (∫ μ in NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ) ≤
          matrix_family_bilinear_form (residue_array_element S norm_kronecker_eq_mul 𝒥 Z) (NormalizedActionData.marked_fiber_measure S n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) Z (some 0)) :=
        NormalizedActionData.prime_measure_uniform_estimate S hW hp hrp hn hrn int_109 hε hε' h_lt_1030 h_loc_9611 h_arg_1708 hsub h_loc_18809 (hmeas e) h_subset_40
          (fun μ hμ => hμ.2.2)
      have h2 : matrix_family_bilinear_form (residue_array_element S norm_kronecker_eq_mul 𝒥 Z) (NormalizedActionData.marked_fiber_measure S n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) Z (some 0)) -
          (norm_kronecker_eq_mul : ℝ) * r * κ * sign_weight p n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) ≤
          matrix_family_bilinear_form x' (NormalizedActionData.marked_fiber_measure S n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) Z (some 0)) :=
        hx' _ (hH _ (hmeas e)) h_le_3549 (some 0)
      linarith
    · have hT : T e = NormalizedActionData.sign_order_data_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e) := if_neg he
      rw [hT]
      have h_lt_124 : NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e ⊆ Set.Ioc (ε * norm_kronecker_eq_mul) (2 / 5 * norm_kronecker_eq_mul) := NormalizedActionData.indicator_subset_scaled_interval h_loc_24525 he
      obtain ⟨t, ht⟩ := NormalizedActionData.prime_measure_uniform_approximation S hW hp hrp hn hrn int_109 hε hε' h_lt_1030 h_loc_9611 h_arg_1708 hsub h_loc_18809
        (hmeas e) h_lt_124 (fun μ hμ => hμ.2.1) (fun μ hμ => hμ.2.2)
      have h1 : (norm_kronecker_eq_mul : ℝ) * r * κ * sign_weight p n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) +
          κ * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * (∫ μ in NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ) ≤
          matrix_family_bilinear_form (residue_array_element S norm_kronecker_eq_mul 𝒥 Z) (NormalizedActionData.marked_fiber_measure S n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) Z t) := ht
      have h2 : matrix_family_bilinear_form (residue_array_element S norm_kronecker_eq_mul 𝒥 Z) (NormalizedActionData.marked_fiber_measure S n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) Z t) -
          (norm_kronecker_eq_mul : ℝ) * r * κ * sign_weight p n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) ≤
          matrix_family_bilinear_form x' (NormalizedActionData.marked_fiber_measure S n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) Z t) :=
        hx' _ (hH _ (hmeas e)) h_le_3549 t
      have hle : ∀ i j μ, NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e) i j μ ≤ com_125.bal_100 r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e) j μ := by
        intro i j μ
        by_cases h1 : j < r - (i : ℕ)
        · have h2 : j < r := lt_of_lt_of_le h1 (Nat.sub_le _ _)
          simp [NormalizedActionData.sign_order_of_set, com_125.bal_100, ite_apply, h1, h2]
        · simp [NormalizedActionData.sign_order_of_set, com_125.bal_100, ite_apply, h1]
      have h3 : matrix_family_bilinear_form x' (NormalizedActionData.marked_fiber_measure S n (NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) Z t) ≤
          matrix_family_bilinear_form x' (NormalizedActionData.marked_fiber_measure S n (NormalizedActionData.sign_order_data_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e)) Z (some 0)) :=
        NormalizedActionData.marked_fiber_weight_bound S int_109 (hH _ (hmeas e)) (NormalizedActionData.family_bound_component hrn (hmeas e)) hle t int_109.1 hfix
      linarith
  have hab : ∀ i j, ∀ μ ∈ ima_100 p, (∑ e ∈ E, T e) i j μ ≤ sg i j μ := by
    intro i j μ _
    simp only [Finset.sum_apply]
    have house_zero_2 : ∀ e, e ≠ ev (μ / norm_kronecker_eq_mul) → T e i j μ = 0 := by
      intro e he
      have hm : μ ∉ NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e := fun h => he h.2.1.symm
      dsimp only [T]
      split_ifs <;> simp [NormalizedActionData.sign_order_of_set, NormalizedActionData.sign_order_data_of_set, com_125.bal_100, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    have h_loc_5548 : T (ev (μ / norm_kronecker_eq_mul)) i j μ ≤ sg i j μ := by
      by_cases hm : μ ∈ NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul (ev (μ / norm_kronecker_eq_mul))
      · by_cases he : ev (μ / norm_kronecker_eq_mul) = one
        · have hT : T (ev (μ / norm_kronecker_eq_mul)) = NormalizedActionData.sign_order_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul (ev (μ / norm_kronecker_eq_mul))) := if_pos he
          rw [hT]
          have hs : NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul (ev (μ / norm_kronecker_eq_mul)) ⊆ Set.Ioc ((norm_kronecker_eq_mul : ℝ) / 2) norm_kronecker_eq_mul := by
            rw [he]; exact NormalizedActionData.constant_indicator_subset_upper_half h_loc_24525
          have hμ := hs hm
          simp only [NormalizedActionData.sign_order_of_set, com_125.bal_100, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hhi i j μ hμ (by omega)
          · exact zero_le
        · have hT : T (ev (μ / norm_kronecker_eq_mul)) = NormalizedActionData.sign_order_data_of_set r (NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul (ev (μ / norm_kronecker_eq_mul))) := if_neg he
          rw [hT]
          have hs := NormalizedActionData.indicator_subset_scaled_interval (ε := ε) h_loc_24525 he hm
          have hμ : μ ∈ Set.Ioc (ε * norm_kronecker_eq_mul) ((norm_kronecker_eq_mul : ℝ) / 2) := ⟨hs.1, by linarith [hs.2]⟩
          simp only [NormalizedActionData.sign_order_data_of_set, com_125.bal_100, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hlo i j μ hμ hj
          · exact zero_le
      · dsimp only [T]
        split_ifs <;> simp [NormalizedActionData.sign_order_of_set, NormalizedActionData.sign_order_data_of_set, com_125.bal_100, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    calc ∑ e ∈ E, T e i j μ ≤ ∑ e ∈ insert (ev (μ / norm_kronecker_eq_mul)) E, T e i j μ :=
          Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
      _ = T (ev (μ / norm_kronecker_eq_mul)) i j μ :=
          Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _) (fun e _ he => house_zero_2 e he)
      _ ≤ sg i j μ := h_loc_5548
  have hsup := NormalizedActionData.sum_marked_fiber_pairing S int_109 E (t := T) (fun e _ => h_loc_19488 e) (some 0) x'
  have hmono := NormalizedActionData.uniform_weight_comparison S int_109 (NormalizedActionData.sign_order_condition_sum E (fun e _ => h_loc_19488 e)) hsg hab int_109.1 hfix
  have hI := constant_sub_le_integral_tuple hε
  have hc : (0 : ℝ) ≤ κ * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul := by positivity
  have h_loc_3525 : ∑ e ∈ E, (κ : ℝ) * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * (∫ μ in NormalizedActionData.indicator_transform_at_six ε norm_kronecker_eq_mul e, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ) ≤
      ∑ e ∈ E, matrix_family_bilinear_form x' (NormalizedActionData.marked_fiber_measure S n (T e) Z (some 0)) := Finset.sum_le_sum fun e _ => h_loc_19966 e
  rw [← Finset.mul_sum, hsum] at h_loc_3525
  show _ ≤ matrix_family_bilinear_form x' (NormalizedActionData.marked_fiber_measure S n sg Z (some 0))
  calc (κ : ℝ) * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * (recursive_weight_bound - ε) ≤ κ * (rational_matrix_point_condition r : ℝ) * norm_kronecker_eq_mul * ∫ x in Set.Ioc ε 1, ideal_tuple_condition x / x :=
        mul_le_mul_of_nonneg_left hI hc
    _ ≤ _ := h_loc_3525
    _ ≤ _ := hsup
    _ ≤ _ := hmono

end ExtendedRiemannHypothesis_1.Filter
