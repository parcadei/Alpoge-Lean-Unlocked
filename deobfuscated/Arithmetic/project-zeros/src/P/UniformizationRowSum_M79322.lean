module

public import P.BilinearOperationBound_M26065
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

private theorem uniformization_row_sum {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {F : characteristic_locus → σ → ZMod (p ^ n)}
    (hF : siegel_uniformization_1 F) (α : σ) : siegel_uniformization_1 fun ω => F ω α :=
  ((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 α

theorem family_bound_smul_of_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (t : ℝ≥0) : com_125.nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem projection_bound_of_measurable (n : ℕ) : com_125.nonnegative_function_family_bound n (com_125.Cone.pri_103 n 1) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold com_125.Cone.pri_103; split_ifs <;> exact measurable_const
  · unfold com_125.Cone.pri_103; split_ifs <;> simp
  · unfold com_125.Cone.pri_103; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold com_125.Cone.pri_103; rw [if_neg (by omega)]

theorem projection_constant_cutoff (n : ℕ) (c : ℝ≥0) :
    (fun j (_ : ℝ) => if j < n then c else 0) = c • com_125.Cone.pri_103 n 1 := by
  funext j μ
  simp only [com_125.Cone.pri_103, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem finite_ball_weight_bound (g : FiniteSetWithZeroAndFinset) {m n : ℕ} (hmn : m ≤ n) (i₀ kl linear_approximation_filter : ℕ) (α : NormalizedWeightCoordinates 1 m) :
    com_125.nonnegative_function_family_bound n (SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold SignedPairingIdentities.finite_ball_weight_3
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold SignedPairingIdentities.finite_ball_weight_3
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.tendsto_centered_value_log i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold SignedPairingIdentities.finite_ball_weight_3
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold SignedPairingIdentities.finite_ball_weight_3
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem siegel_uniformization_unit {w : com_125.FlatUltrafilterModel} (r m k n : ℕ) (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 fun o (i : Fin (m + 1)) => E o ((), i)) :
    prime_power_coordinate_1 (w := w) r m k n g i₀ kl linear_approximation_filter P E =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun i : Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • witt_lift_matrix_condition (w.core P).W' fun o => E o ((), i)) ⊞₂
      com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  have hA : ∀ i : Fin (m + 1), com_125.nonnegative_function_family_bound n (((5 * r - k : ℕ) : ℝ≥0) • com_125.Cone.pri_103 n 1) := fun _ =>
    family_bound_smul_of_le (projection_bound_of_measurable n) _
  have hB : ∀ i : Fin (m + 1), com_125.nonnegative_function_family_bound n ((5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i)) := fun i =>
    family_bound_smul_of_le (finite_ball_weight_bound g hmn i₀ kl linear_approximation_filter _) _
  have hsplit : bilinear_operation_bound r m k n g i₀ kl linear_approximation_filter = (fun _ => ((5 * r - k : ℕ) : ℝ≥0) • com_125.Cone.pri_103 n 1) +
      fun i => (5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i) := by
    funext i j μ
    simp only [bilinear_operation_bound, Pi.add_apply, Pi.smul_apply, smul_eq_mul, com_125.Cone.pri_103]
    split_ifs <;> simp
  unfold prime_power_coordinate_1
  rw [dif_pos hP, hsplit, com_125.Cone.weighted_construction_add _ hA hB hE]
  congr 1
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
  refine finset_sum_character_congr_1 fun i _ => ?_
  beta_reduce
  rw [com_125.Cone.sum_filtration_increments_smul _ (projection_bound_of_measurable n) _ (uniformization_row_sum hE i), com_125.Cone.rare_error_matrix_condition _ w.exists_int_of_linear_tests le_rfl (uniformization_row_sum hE i)]
  congr 2
  funext o
  exact ZMod.natCast_zmod_val _

theorem uniformization_residue_vector {w : com_125.FlatUltrafilterModel} (r m k n : ℕ) (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : siegel_uniformization_1 fun o (i : Fin (m + 1)) => E o ((), i)) :
    prime_power_coordinate_1 (w := w) r m k n g i₀ kl linear_approximation_filter P E =
      prime_power_fiber_scaling_finset_sum Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • witt_lift_matrix_condition (w.core P).W' fun o => E o α) ⊞₂
      com_125.Cone.homogeneous_mem_span_of_degree_gt (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ kl linear_approximation_filter ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  rw [siegel_uniformization_unit r m k n g i₀ kl linear_approximation_filter P hP hmn E hE]
  congr 1
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := (w.sys P hP).exists_additive_pairing_cone_2 (E := fun (i : Fin (m + 1)) ω => E ω ((), i)) hE
  let f : Fin (m + 1) ↪ Unit × Fin (m + 1) := ⟨fun i => ((), i), fun a b h => (Prod.mk.inj h).2⟩
  have huniv : Finset.map f Finset.univ = Finset.univ := by
    ext ⟨u, i⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, rfl⟩
  rw [← huniv, h_arg_13434.sum_character_map f]
  · rfl
  · intro i _
    have h1 := com_125.Cone.rare_error_matrix_condition (w.sys P hP) w.exists_int_of_linear_tests (le_refl n) (uniformization_row_sum hE i)
    have h2 := com_125.Cone.sum_filtration_increments_smul (w.sys P hP) (projection_bound_of_measurable n) ((5 * r - k : ℕ) : ℝ≥0) (uniformization_row_sum hE i)
    have hx : ((5 * r - k : ℕ) : ℝ≥0) • witt_lift_matrix_condition (w.core P).W' (fun o => E o (f i)) =
        sum_filtration_increments (w.sys P hP) n (((5 * r - k : ℕ) : ℝ≥0) • com_125.Cone.pri_103 n 1) (fun ω => E ω ((), i)) := by
      rw [h2, h1]
      congr 2
      funext o
      exact (ZMod.natCast_zmod_val _).symm
    rw [hx]
    exact hmem i _ (com_125.Cone.cone_of_nonnegative_family _ (family_bound_smul_of_le (projection_bound_of_measurable n) _))

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
