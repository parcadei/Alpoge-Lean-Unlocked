import P.PrimeResidueOfResidueMeasure_M44110

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.FiniteFamilies_3
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

lemma inner_product_bound_transport (κ : ℝ) (x y : σ × Fin n) : sum_100 σ n κ x y = sum_100 σ n κ y x := by
  unfold sum_100
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma degree_pairing_symmetric (S : ThresholdIndexedPath d n) (a b : σ × Fin n → ℝ) : map_111 S a b = map_111 S b a := by
  unfold map_111
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [inner_product_bound_transport]; ring

lemma degree_pairing_sub_self (S : ThresholdIndexedPath d n) (a b : σ × Fin n → ℝ) :
    map_111 S (fun x => a x - b x) (fun x => a x - b x) = map_111 S a a + map_111 S b b - 2 * map_111 S a b := by
  have h : map_111 S (fun x => a x - b x) (fun x => a x - b x) =
      map_111 S a a - map_111 S a b - map_111 S b a + map_111 S b b := by
    simp only [map_111, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, degree_pairing_symmetric S b a]; ring

lemma pairing_self_eq_norm_sq {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : MetricCone.matrix_family_bilinear_form x x = MetricCone.isi_100 x ^ 2 := by
  unfold MetricCone.matrix_family_bilinear_form; rw [dist_self]; ring

theorem prime_modular_theorem : zeta_distance_and_bilinear_identities := by
  intro A d n S σ _ _ P E a b hP hU
  have int_109 := S.moment_bounds_of_normalization P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      MetricCone.matrix_family_bilinear_form (S.ζ P E u) (S.ζ P E v) = map_111 S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => int_109.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      MetricCone.isi_100 (S.ζ P E u) ^ 2 = map_111 S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, pairing_self_eq_norm_sq]
  have hs := degree_pairing_sub_self S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = map_111 S (fun x => (a x : ℝ) - b x) fun x =>
      (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold MetricCone.matrix_family_bilinear_form; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold g_of_lefschetz_and_symmetric_operators; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold g_of_lefschetz_and_symmetric_operators
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold MetricCone.isi_100; exact dist_nonneg)]

lemma row (S : ThresholdIndexedPath d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
        n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

lemma weight_le_of_valuation_le (S : ThresholdIndexedPath d n) (c : σ × Fin n → ℝ) :
    map_111 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.parameter_nonneg_4
  have step : map_111 S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold map_111
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold sum_100
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_le_472 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
          mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_le_472 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_le_472 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem prime_congruence_condition_holds_4 : valued_derivation_sq_bound := by
  intro A d n S σ _ _ a b
  have key := weight_le_of_valuation_le S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.parameter_nonneg_4; positivity
  unfold g_of_lefschetz_and_symmetric_operators
  by_cases h0 : 0 ≤ map_111 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

theorem finite_family_theorem : initial_hypothesis_1 := fun _ _ => prime_modular_theorem
theorem finite_index_theorem_3 : standing_hypothesis := fun _ _ => prime_congruence_condition_holds_4

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.FiniteFamilies_3
