import P.ResidueDistLeSqrt_M44601

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace modular_combination_estimate

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem row_transform_preserves_basis {A : Type} (t : witt_vector_ring p) {w : Matrix Bool A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) :
    IntegralDifferentialBasis (witt_row_transform t w) := by
  unfold IntegralDifferentialBasis at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (witt_row_transform t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [witt_row_transform, paired_row_transform, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have exists_local_modular_solution := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := exists_local_modular_solution false
  have h1 := exists_local_modular_solution true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem signed_coordinate_partial_sum {n : ℕ} (j : Fin n) (l : ℕ) :
    norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold norm_kronecker_eq_mul signed_coordinate_weight_1
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem signed_weight_prefix_eq_indicator {n : ℕ} (j : Fin n) (l : ℕ) :
    norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold norm_kronecker_eq_mul signed_coordinate_weight_1
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have eva_108 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [eva_108]

theorem signed_coordinate_pair_condition {n : ℕ} (j : Fin n) :
    weight_vector_condition (fun i => signed_coordinate_weight_1 j (false, i)) fun i => signed_coordinate_weight_1 j (true, i) := by
  intro l
  rw [signed_coordinate_partial_sum, signed_coordinate_partial_sum, signed_weight_prefix_eq_indicator]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem paired_integrals_signed_weight {n : ℕ} (j : Fin n) (κ : ℝ) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (false, i)) - number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (true, i)) = κ := by
  have hX : number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold number_field_zeta_condition.paired_integrals_eq_diagonal signed_coordinate_weight_1
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (true, i)) = (j : ℕ) * κ := by
    unfold number_field_zeta_condition.paired_integrals_eq_diagonal signed_coordinate_weight_1
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have eva_108 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [eva_108]
  rw [hX, hY]; ring

theorem independent_sum_witt_matrix_comparison {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}
    (hR : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n))
    {w w' : Matrix Bool A (witt_vector_ring p)} (j : Fin n) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w) (hw' : IntegralDifferentialBasis w') :
    isi_100 (ξ Z w (signed_coordinate_weight_1 j)) = isi_100 (ξ Z w' (signed_coordinate_weight_1 j)) := by
  have h := hR.gram Z w (signed_coordinate_weight_1 j) (signed_coordinate_weight_1 j) int_109 hw
  have h' := hR.gram Z w' (signed_coordinate_weight_1 j) (signed_coordinate_weight_1 j) int_109 hw'
  rw [ContinuousWeights.pairing_self_eq_norm_sq] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ContinuousWeights.matrix_norm_nonneg _) (ContinuousWeights.matrix_norm_nonneg _) two_ne_zero).1 h

theorem dist_smul_self {X : Type*} [MetricSpace X] [MetricCone X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * isi_100 x := by
  have h := MetricCone.measure_lower_bound c 1 x
  rw [one_smul] at h
  rw [h, MetricCone.isi_100, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end modular_combination_estimate

open modular_combination_estimate in
theorem modular_combination_estimate_holds : modular_combination_estimate := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s int_109 hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (signed_coordinate_weight_1 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j)) s int_109 hw inj
    (fun _ => signed_coordinate_pair_condition j) hN hs
  have exists_uniform_affine_relation_bound : ∀ t : witt_vector_ring p, isi_100 (ξ Z (witt_row_transform t w) (signed_coordinate_weight_1 j)) = isi_100 (ξ Z w (signed_coordinate_weight_1 j)) :=
    fun t => independent_sum_witt_matrix_comparison hR Z j int_109 (row_transform_preserves_basis t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, paired_integrals_signed_weight]
  change _ = ∑ v, isi_100 (ξ Z w (signed_coordinate_weight_1 j)) * (isi_100 (ξ Z w (signed_coordinate_weight_1 j)) -
    dist (c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j)) (ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j))) - κ
  simp only [dist_smul_self (hc _), exists_uniform_affine_relation_bound, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
