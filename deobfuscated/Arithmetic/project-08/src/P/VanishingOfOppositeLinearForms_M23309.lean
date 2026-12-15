module
public import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

@[expose] public section

noncomputable section
namespace w_arith
open translated_modular_norm

theorem FiniteVariableData.PolynomialTraceRealization.mono {T : FiniteVariableData} {J₀ Q J₁ Q₁ : ℕ} (h : T.PolynomialTraceRealization J₀ Q) (blo_104 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.PolynomialTraceRealization J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 blo_104) hJ') y ⟨hy.zero, hy.adm, fun v wed_100 l => le_trans ?_ (hy.small v wed_100 l), hy.wt, hy.height_data_reindex⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

def constant_size_condition (constantSizeC_1 : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List FiniteVariableData, (∀ T ∈ 𝒯, T.AdmissibleHeightParameters ∧ T.k ≤ constantSizeC_1 k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.PolynomialTraceRealization J₀ Q) → DifferentialHypotheses ι κ φ n s k ((J₀ + Q + 1) * constantSizeC_1 k) ((Q + 1) * constantSizeC_1 k)

def block_size_condition (blockSize_1 : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSize_1 k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → DifferentialHypotheses (ι × Fin d) (κ × Fin d) Unit n s (blockSize_1 k) J₀ Q →
    uniform_parameter_bounds d ι κ n s k J₀ ((Q + 1) * blockSize_1 k)

def finite_arithmetic_family_condition_1 : Prop := ∃ (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ), Computable matrix_coordinate_polynomial_of_nondegenerate ∧ Computable kf ∧ ∀ l, polynomial_list_bound s l (matrix_coordinate_polynomial_of_nondegenerate l) (kf l)

theorem exists_uniform_polynomial_list_bound : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, polynomial_list_bound s l m κ :=
  Ari_102.Pri_101.PolynomialElimination_2.exists_nonzero_homogeneous_auxiliary

theorem successors_le_common_bound {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (IntegralLieBracketBasis r) ≤ pow_mul_unit_identity d r s l m κ ∧ 7 ≤ pow_mul_unit_identity d r s l m κ ∧ d + 1 ≤ pow_mul_unit_identity d r s l m κ ∧ m + 1 ≤ pow_mul_unit_identity d r s l m κ := by
  have h1 : m + 1 ≤ cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1) := by
    have : m + 1 ≤ cross_ratios_in_subfield m := by unfold cross_ratios_in_subfield; nlinarith
    nlinarith [Nat.zero_le (configuration_permutation_subgroup d κ (d + 1)), Nat.zero_le (cross_ratios_in_subfield m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (IntegralLieBracketBasis r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [pow_mul_unit_identity, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have abv_100 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h_loc_9582 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h_loc_102 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem two_le_height_degree_bound (d t : ℕ) : 2 ≤ height_degree_bound_3 d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold height_degree_bound_3
  nlinarith

theorem exists_list_of_polynomial_bound {constantSizeC_1 blockSize_1 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : constant_size_condition constantSizeC_1) (hO : block_size_condition blockSize_1) (hF : is_field_bound cF)
    (hA : number_field_polynomial_condition_17) (hG : PoleBoundData) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : polynomial_list_bound s (height_one_prime_weight s d t) m κ) :
    ∃ 𝒯 : List FiniteVariableData, (∀ T ∈ 𝒯, T.AdmissibleHeightParameters ∧ T.k ≤ constantSizeC_1 (blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.PolynomialTraceRealization J₀ Q) → AbcStatement_1.EtaleSolution d (1 / (t + 1)) (theta_conjugation_inverse_matrix cF d t
        ((J₀ + Q + 1) * constantSizeC_1 (blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ)))
        (((Q + 1) * constantSizeC_1 (blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ)) + 1) * blockSize_1 (pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := successors_le_common_bound s (height_one_prime_weight s d t) m κ hd (two_le_height_degree_bound d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have h_le_515 : k ≤ blockSize_1 k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (IntegralLieBracketBasis (height_degree_bound_3 d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (blockSize_1 k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans h_le_515) (h3.trans h_le_515)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)

theorem logarithmic_radical_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement_1.logarithmicRadical_1 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem vanishing_of_opposite_linear_forms (ε A : ℝ) : AbcStatement_1.EtaleSolution 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

theorem etale_solution_mono_1 {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement_1.EtaleSolution d ε A) : AbcStatement_1.EtaleSolution d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (logarithmic_radical_nonneg x)
  linarith

theorem exists_uniform_polynomial_trace_realization (hM : exists_polynomial_trace_realization_2) (𝒯 : List FiniteVariableData) (h : ∀ T ∈ 𝒯, T.AdmissibleHeightParameters) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.PolynomialTraceRealization J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)

theorem valuation_descent_of_reduction {constantSizeC_1 blockSize_1 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) (hO : block_size_condition blockSize_1)
    (hF : is_field_bound cF) (hA : number_field_polynomial_condition_17) (hG : PoleBoundData) : AbcStatement_1.Uniform_1 := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, vanishing_of_opposite_linear_forms _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := exists_uniform_polynomial_list_bound
  obtain ⟨m, κ, hc⟩ := hs (height_one_prime_weight s d t)
  obtain ⟨𝒯, hT, h⟩ := exists_list_of_polynomial_bound hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := exists_uniform_polynomial_trace_realization hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, etale_solution_mono_1 ht.le (h J₀ Q hH)⟩

end w_arith
