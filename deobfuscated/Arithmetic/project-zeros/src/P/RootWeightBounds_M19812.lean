module
public import P.BoundedAnalyticChartOfPrime_M45973

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteEntropy_1 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1


namespace FiniteSetMeasure_4

theorem sum_exp_sub_exp (η : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) = Real.exp (T * η) - 1 := by
  have hI : Finset.Ico (0 : ℤ) T = (Finset.range T).map Nat.castEmbedding := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Int.toNat_of_nonneg h1
      exact ⟨k.toNat, by omega, h3⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hI, Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]
  have h := Finset.sum_range_sub (fun i : ℕ => Real.exp (i * η)) T
  push_cast at h
  simpa using h

theorem integer_scale_nonneg {η : ℝ} (hη : 0 < η) : 0 ≤ integer_scale η := by
  unfold integer_scale
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem exp_integer_scale_mul_le_two_1 {η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 100) : Real.exp (integer_scale η * η) ≤ 2 := by
  have hc : ((integer_scale η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold integer_scale
    exact Int.ceil_lt_add_one _
  have h1 : (integer_scale η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h2 : Real.log 1.8 = Real.log 2 + Real.log (9 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h3 : Real.log (9 / 10) ≤ 9 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : (integer_scale η : ℝ) * η ≤ Real.log 2 := by linarith
  calc Real.exp (integer_scale η * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h4
    _ = 2 := Real.exp_log (by norm_num)

theorem root_weight_nonneg_1 (P : RootEnumerationCertificate) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold RootEnumerationCertificate.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem refined_approximation_le_one (d : ℤ → ℕ) : ∀ j k, RootEnumerationCertificate.exists_refined_invariant_approximation d j k ≤ 1 := by
  intro j k
  unfold RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

theorem root_weight_bounds (P : RootEnumerationCertificate) {η : ℝ} (hη : 0 < η) (h_le_3447 : η ≤ 1 / 100) (m : ℕ) (hP : ∀ j k, P j k ≤ 1) :
    P.wt η m 0 (integer_scale η) ≤ m := by
  have hlen : ∀ k : ℤ, 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) := fun k =>
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have h1 : P.wt η m 0 (integer_scale η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (integer_scale η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold RootEnumerationCertificate.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (hlen k) h'
  have h2 : ∑ k ∈ Finset.Ico (0 : ℤ) (integer_scale η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 1 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, integer_scale η = T := ⟨_, (Int.toNat_of_nonneg (integer_scale_nonneg hη)).symm⟩
    have he := exp_integer_scale_mul_le_two_1 hη h_le_3447
    rw [hT] at he ⊢
    rw [sum_exp_sub_exp]
    push_cast at he
    linarith
  calc P.wt η m 0 (integer_scale η) ≤ _ := h1
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => h2
    _ = m := by simp

theorem sum_eq_sum_multiplicity_weight (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (g : ℕ → ℝ) :
    ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * g α.2 =
      ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * g s := by
  have h1 : ∀ i : Fin (m + 1), ∑ ℓ : Λ, RootEnumerationCertificate.wt (indexed_root_certificate m f (ℓ, i)) η m 0 (integer_scale η) * g (ℓ, i).2 =
      multiplicity_weight η m f i * g i := by
    intro i
    rw [multiplicity_weight, Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  exact Fin.sum_univ_eq_sum_range (fun s => multiplicity_weight η m f s * g s) (m + 1)

end FiniteSetMeasure_4

theorem filtration_estimate_mono_exponents {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {E Θ : ℝ}
    (hh : 0 ≤ h) (hη : 0 < η) (h_le_3447 : η ≤ 1 / 100) (h_mem_156 : NumberFieldApproximationData η f) (hf : ∀ ℓ k, f ℓ k ≤ m)
    (hee : ∀ s ≤ m, e s ≤ e' s) (lie_bracket_eq_zero_of_ne : ∀ s ≤ m, (e' s : ℝ) ≤ Θ) (h_loc_1940 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 1 ≤ Θ)
    (h_loc_10017 : (m : ℝ) ≤ Θ) :
    weighted_count_estimate h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((e' s : ℝ) - e s) =
      weighted_count_estimate h η m f e' E ∧
    0 ≤ weighted_count_estimate h η m f e E ∧
    weighted_count_estimate h η m f e' E ≤ 2 * h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ∧
    (∀ s, 0 ≤ multiplicity_weight η m f s) ∧ ∀ s, multiplicity_weight η m f s ≤ (Fintype.card Λ : ℝ) * m := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) := fun α =>
    FiniteSetMeasure_4.root_weight_nonneg_1 _ hη m 0 (integer_scale η)
  have hw1 : ∀ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) ≤ m := fun α =>
    FiniteSetMeasure_4.root_weight_bounds _ hη h_le_3447 m (FiniteSetMeasure_4.refined_approximation_le_one _)
  have exc_100 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlo_200 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have key : ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((e' s : ℝ) - e s) =
        ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * ((e' α.2 : ℝ) - e α.2) :=
      (FiniteSetMeasure_4.sum_eq_sum_multiplicity_weight η m f fun s => (e' s : ℝ) - e s).symm
    have split : ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (e' α.2 : ℝ) * Real.log 2 =
        ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (e α.2 : ℝ) * Real.log 2 +
          Real.log 2 * ∑ α : Λ × Fin (m + 1),
            RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * ((e' α.2 : ℝ) - e α.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [key]
    unfold weighted_count_estimate
    rw [split]
    ring
  · have hs : 0 ≤ ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (e α.2 : ℝ) * Real.log 2 :=
      Finset.sum_nonneg fun α _ => mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) hlo_200
    unfold weighted_count_estimate
    have h1 := mul_nonneg hh hs
    have h2 := mul_nonneg (mul_nonneg hh hc) h_loc_1940
    linarith
  · have h_loc_5629 : ∀ α : Λ × Fin (m + 1),
        RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (e' α.2 : ℝ) * Real.log 2 ≤ Θ ^ 2 := by
      intro α
      have hα : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
      have h1 : RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (e' α.2 : ℝ) ≤ Θ * Θ :=
        mul_le_mul ((hw1 α).trans h_loc_10017) (lie_bracket_eq_zero_of_ne _ hα) (Nat.cast_nonneg _) (by linarith)
      have h2 : 0 ≤ RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (e' α.2 : ℝ) :=
        mul_nonneg (hw α) (Nat.cast_nonneg _)
      nlinarith
    have hsum : ∑ α : Λ × Fin (m + 1), RootEnumerationCertificate.wt (indexed_root_certificate m f α) η m 0 (integer_scale η) * (e' α.2 : ℝ) * Real.log 2 ≤
        (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 := by
      calc _ ≤ ∑ _α : Λ × Fin (m + 1), Θ ^ 2 := Finset.sum_le_sum fun α _ => h_loc_5629 α
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have double_block_equiv_1 : E ≤ Θ ^ 2 := by nlinarith
    have h3 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left double_block_equiv_1 (mul_nonneg hh hc)
    have h4 := mul_le_mul_of_nonneg_left hsum hh
    unfold weighted_count_estimate
    linarith
  · intro s
    exact Finset.sum_nonneg fun ℓ _ => FiniteSetMeasure_4.root_weight_nonneg_1 _ hη m 0 (integer_scale η)
  · intro s
    calc multiplicity_weight η m f s ≤ ∑ h_arg_8084 : Λ, (m : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => FiniteSetMeasure_4.root_weight_bounds _ hη h_le_3447 m (FiniteSetMeasure_4.refined_approximation_le_one _)
      _ = (Fintype.card Λ : ℝ) * m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.LogarithmicEstimates_1
