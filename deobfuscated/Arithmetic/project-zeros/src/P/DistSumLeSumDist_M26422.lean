module
public import P.SquareCornerBounds_M08298
public import P.DistReductionZeroLeZero_M58125

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteListMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

variable {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ]

theorem dist_sum_le_sum_dist_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

theorem finite_measure_family_estimate {S S₁ δ : ℝ} (hS : 100 ≤ S) (hS₁ : 10 ^ 9 ≤ S₁) (h_loc_16387 : S₁ ≤ S) (hδ : 1 / S₁ ≤ δ)
    (hδ₁ : δ ≤ 1) (ω : indexed_polynomial_family_parameter_condition) (hΛ : S ^ 140 ≤ ω.Λ) {N : ℕ} (hN : 1 ≤ N) {y : Inv_100 w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : cartier_image_condition y R D o) :
    cartier_image_condition (Inv_100.wei_100 fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  have hS0 : (0 : ℝ) < S := by linarith
  have h_loc_20382 : (0 : ℝ) < S₁ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have prime_bound_le : 0 ≤ δ := le_trans (by positivity) hδ
  have exh_100 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  intro X hX
  have h_loc_15161 : ∀ i : Fin N, siegel_uniformization_1 fun o => X o i := fun i =>
    ((joint_iff_marginals_and_independence (E := fun i o => X o i)).1 hX).1 i
  have h' : ∀ i : Fin N, ∃ v, IsRat w.d v R D ∧ dist v (y.Y fun o => X o i) ≤ o := fun i => h _ (h_loc_15161 i)
  choose u hu hdu using h'
  have hlo_118 : 0 ≤ R := (hu ⟨0, by omega⟩).range.nonneg_of_filtration_level (paired_integrals_unit w.A)
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) ≤ S := by
    rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  have hRS : R ≤ S := by nlinarith
  have h_mem_2232 : D ≤ S := by
    have abv_100 : 0 ≤ (N : ℝ) * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have h_le_3439 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_loc_20382 h_loc_16387) hδ
  have h_loc_20888 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, wed_100, h_loc_17015, -⟩ := simultaneous_rational_approximation w.exists_bihomogeneous_coordinates ω hS h_le_3439 hδ₁ Finset.univ hcard (u := u)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_mem_2232) h_loc_20888
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at wed_100 h_loc_17015
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have h_loc_19003 : (N : ℝ) * R + 1 ≤ S₁ := by nlinarith
  have h_loc_19600 : 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 h_loc_19003 (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨v, wed_100.mono ?_ ?_, ?_⟩
  · nlinarith
  · have := mul_le_mul_of_nonneg_left h_loc_19600 (mul_nonneg (by positivity : (0 : ℝ) ≤ N) exh_100)
    nlinarith
  · have hsum : dist (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * o := by
      refine (dist_sum_le_sum_dist_1 _ _ _).trans ?_
      calc ∑ i : Fin N, dist (u i) (y.Y fun o => X o i) ≤ ∑ _i : Fin N, o :=
            Finset.sum_le_sum fun i _ => hdu i
        _ = N * o := by simp
    have h_loc_16003 := dist_triangle v (prime_power_fiber_scaling_finset_sum Finset.univ u) (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin N => y.Y fun o => X o i)
    show dist v (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * (o + δ)
    nlinarith

end ExtendedRiemannHypothesis_1.FiniteIndexData.FiniteListMeasure
