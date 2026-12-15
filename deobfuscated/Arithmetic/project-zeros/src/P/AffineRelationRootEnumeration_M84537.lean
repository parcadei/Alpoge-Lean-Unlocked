module
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.UltrascaleParameterBounds_M71440
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

theorem residue_family_support_bounds {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : residue_family_bound η m g) :
    ∀ α k, g α k ≠ 0 → 0 ≤ k ∧ k < integer_scale η := by
  intro α k hk
  obtain ⟨h1, h2⟩ := hg.2 α k hk
  have h_loc_16506 : (1.33 : ℝ) = 133 / 100 := by norm_num
  have h_loc_17678 : (1.47 : ℝ) = 147 / 100 := by norm_num
  have h_le_5742 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [h_loc_16506] at h1
  rw [h_loc_17678] at h2
  have matrix_comparison_of_local_data : 0 < (k : ℝ) * η := by
    by_contra h
    push_neg at h
    have := Real.exp_le_exp.mpr h
    rw [Real.exp_zero] at this
    linarith
  have h_lt_380 : (0 : ℝ) < k := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨by exact_mod_cast h_lt_380.le, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 1.8 := by
    have := Real.log_lt_log (Real.exp_pos _) (show Real.exp (((k : ℝ) + 1) * η) < 1.8 by rw [h_le_5742]; linarith)
    rwa [Real.log_exp] at this
  unfold integer_scale
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem affine_relation_root_enumeration {η : ℝ} {r m : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hg : ∀ k, g k ≤ m)
    (hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < integer_scale η) (l : ℕ) : (root_enumeration_certificate_of_multiplicities r g l).AffineRelationSystem m 0 (integer_scale η) := by
  have key : ∀ n : ℕ, n ≤ 10 * r → (n : ℝ≥0) / (10 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [root_enumeration_certificate_of_multiplicities]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [root_enumeration_certificate_of_multiplicities]
    split_ifs
    · exact key _ (by omega)
    · exact zero_le_one
  · intro j k hj
    simp only [root_enumeration_certificate_of_multiplicities]
    rw [if_neg (by have := hg k; omega)]
  · intro j k eva_108
    simp only [root_enumeration_certificate_of_multiplicities] at eva_108
    split_ifs at eva_108 with h
    · exact hs k (by omega)
    · exact absurd rfl eva_108

theorem root_enumeration_affine {η : ℝ} {r : ℕ} (hη : 0 < η) (hr : 1 ≤ r) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (root_enumeration_1 r η k₀ i).AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉ := by
  have key : ∀ n : ℕ, n ≤ 5 * r → (n : ℝ≥0) / (5 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  have hC : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos (by norm_num)) hη)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [root_enumeration_1]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [root_enumeration_1]
    split_ifs <;> first
      | exact le_refl _
      | exact zero_le_one
      | exact _root_.zero_le
      | exact key _ (by omega)
  · intro j k hj
    simp only [root_enumeration_1]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [show r - (i + j) = 0 by omega]; simp)
  · intro j k eva_108
    simp only [root_enumeration_1] at eva_108
    split_ifs at eva_108 <;> first
      | exact absurd rfl eva_108
      | exact ⟨by omega, by omega⟩

theorem induced_profile_family_bound {cp η : ℝ} {m r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hP : integer_family_growth_condition cp m η f)
    (hf : ∀ ℓ k, f ℓ k ≤ m) : residue_family_bound η m (fun α : indexed_configuration m r Λ => induced_integer_profile f α) := by
  refine ⟨fun α k => ?_, fun α k eva_108 => ?_⟩
  · simp only [induced_integer_profile]
    have := hf α.1.1 k
    have := α.1.2.isLt
    omega
  · simp only [induced_integer_profile] at eva_108
    have eq_zero_of_rat_mul_integral : f α.1.1 k ≠ 0 := by
      have := α.1.2.isLt
      omega
    exact hP.2 _ _ eq_zero_of_rat_mul_integral

theorem induced_profile_exponential_bound {cp η β : ℝ} {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hcp : 0 < cp) (hη : 0 < η)
    (h_le_3447 : η ≤ 1 / 10000) (hβ : 0 < β) (h_le_1699 : β ≤ 1 / 500) (hP : integer_family_growth_condition cp m η f) :
    ∀ (α : indexed_configuration m ⌊cp * m / 2⌋₊ Λ) (k : ℤ), scale_index_condition η β k → ⌊cp * m / 2⌋₊ ≤ induced_integer_profile f α k := by
  intro α k hk
  obtain ⟨hlo, hhi⟩ := hk
  have h_le_3817 : (1.4 : ℝ) = 7 / 5 := by norm_num
  have e1 : Real.exp (((k : ℝ) + 1) * η) = Real.exp ((k : ℝ) * η) * Real.exp η := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((k : ℝ) * η) = Real.exp (((k : ℝ) + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have height_linear_forms_le : Real.exp η ≤ 1 + 2 * η := by
    have h1 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp η * (1 - η) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hneg (Real.exp_pos _).le).trans h1.le
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 - η)
    nlinarith
  have hL : 1.4 * (1 - 1 / 400) ≤ Real.exp ((k : ℝ) * η) := by
    have ha : 7 / 5 * (1 - 1 / 500) ≤ Real.exp (((k : ℝ) + 1) * η) := by nlinarith
    have hb : (1 : ℝ) - 1 / 10000 ≤ Real.exp (-η) := by linarith
    have height_bound_prod := mul_le_mul ha hb (by norm_num) (Real.exp_pos _).le
    rw [e2, h_le_3817]
    linarith
  have hU : Real.exp (((k : ℝ) + 1) * η) ≤ 1.4 * (1 + 1 / 400) := by
    have hb : Real.exp ((k : ℝ) * η) ≤ 7 / 5 * (1 + 1 / 500) := by nlinarith
    have hc : Real.exp η ≤ 1 + 2 / 10000 := by linarith
    have height_bound_prod := mul_le_mul hb hc (Real.exp_pos _).le (by norm_num)
    rw [e1, h_le_3817]
    linarith
  have hf := hP.1 α.1.1 k hL hU
  have hr : (⌊cp * m / 2⌋₊ : ℝ) ≤ cp * m / 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hcp.le (Nat.cast_nonneg _)) (by norm_num))
  have h_le_4404 : 2 * ⌊cp * m / 2⌋₊ ≤ f α.1.1 k := by
    have : ((2 * ⌊cp * m / 2⌋₊ : ℕ) : ℝ) ≤ (f α.1.1 k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h_le_267 := α.2
  simp only [induced_integer_profile]
  omega

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights
