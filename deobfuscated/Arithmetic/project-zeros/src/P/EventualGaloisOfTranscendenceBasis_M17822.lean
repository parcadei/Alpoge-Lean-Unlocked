module

public import P.FlatTensorRepresentation_M30288
public import P.FinitePlaceLeOneOfMem_M86421
import P.HomogeneousGradientEstimate_M96105
import P.ExistsDivisibleLogCutoff_M63383

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegralPairing
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

theorem eventually_scale_and_card_le : ∀ᶠ p in model_lifting_principles_1, (2 : ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [model_lifting_principles_1, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩

theorem tendsto_model_first_at_top : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) model_lifting_principles_1 atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_fst).mono_left curry_le_prod

theorem pair_ultrafilter_le_lifting : (pair_ultrafilter : Filter (ℕ × ℕ)) ≤ model_lifting_principles_1 := Ultrafilter.of_le _

theorem tendsto_const_div_fst (K : ℝ) :
    Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) pair_ultrafilter (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_model_first_at_top.mono_left pair_ultrafilter_le_lifting)

omit [Fintype ρ] [Fintype κ] in
theorem normalized_gap_basis_reweight {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {Q : configuration_space indexed_three_by_three_matrix → Prop} (hs : s.theta_value_entry_nonvanishing Q) (β : κ → ℝ) :
    (s.reweight_theta_relations β).theta_value_entry_nonvanishing Q := hs

theorem integral_weighted_fibre_sum {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ)
    (τ : ∀ v, Λ v → ℕ) : Integral (weighted_sum_on_count_fibre c T n τ) := fun z => by
  choose f hf using fun i => hT fun v => z v i
  unfold weighted_sum_on_count_fibre; split_ifs
  exacts [⟨∏ i, f i, by simp [exists_uniform_valuation_bound_of_is_algebraic, hf]⟩, ⟨0, by simp⟩]

omit [DecidableEq ρ] in
theorem theta_tensor_bound_zero [IsEmpty ρ] (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ)
    (L : ℝ) : theta_tensor_bound φ s I j L = 0 := by
  simp [theta_tensor_bound]

theorem tensor_functional_ext_integral {φ ψ : BoundedTensorFunctional (real_matrix_index E)} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {Q : configuration_space indexed_three_by_three_matrix → Prop}
    (hs : s.theta_value_entry_nonvanishing Q) {j : ℕ} (hj : #I ≤ j) (L : ℝ)
    (h : ∀ {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : theta_tensor_bound φ s I j L ≤ theta_tensor_bound ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [theta_tensor_bound]
  unfold theta_tensor_bound
  gcongr
  exact φ.weighted_tensor_size_comparison ψ (centered_value_ne_zero hs hj) _ fun n τ hp =>
    h _ (integral_weighted_fibre_sum _ (integral_centered_log_value s j) n τ) hp

omit [DecidableEq ρ] in
theorem weighted_degree_transport (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) :
    weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix s I E j) τ =
      ∑ i, left_exponent_1 τ i * s.β i - ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j := by
  simp [weighted_degree_sum, statistic_error_matrix, Fintype.sum_sum_type, mul_sub, sum_sub_distrib, mul_comm]

def tensor_functional_estimate (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : real_matrix_index E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (rational_configuration_weight_1 s I E j n τ) - ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + CompatibleLieEmbedding I j)

theorem tensor_functional_weighted_bound (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) {j n : ℕ} (L : ℝ)
    {τ : real_matrix_index E → κ ⊕ ρ → ℕ} (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (tensor_functional_estimate φ s I j L n τ + ∑ i, left_exponent_1 τ i / n * β i) ≤
      theta_tensor_bound φ (s.reweight_theta_relations β) I j L := by
  replace h : rational_configuration_weight_1 (s.reweight_theta_relations β) I E j n τ ≠ 0 := h
  show (Fintype.card ρ : ℝ) * (tensor_functional_estimate φ (s.reweight_theta_relations β) I j L n τ +
    ∑ i, (left_exponent_1 τ i : ℝ) / n * (s.reweight_theta_relations β).β i) ≤ _
  generalize s.reweight_theta_relations β = t at h ⊢
  have key := φ.weighted_degree_sum_le _ (statistic_error_matrix t I E j) _ n τ h
  rw [weighted_degree_transport] at key
  unfold theta_tensor_bound tensor_functional_estimate
  rw [theta_error_entry_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
    div_le_iff₀' (by exact_mod_cast hn)]
  linarith

structure NonvanishingThetaIndex (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : real_matrix_index E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : rational_configuration_weight_1 s I E j n τ ≠ 0
  top : theta_tensor_bound φ s I j L ≤
    Fintype.card ρ * (tensor_functional_estimate φ s I j L n τ + ∑ i, left_exponent_1 τ i / n * s.β i + 1 / L)

theorem exists_large_nonvanishing_theta_index [Nonempty ρ] (φ : BoundedTensorFunctional (real_matrix_index E)) {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    {Q : configuration_space indexed_three_by_three_matrix → Prop} (hs : s.theta_value_entry_nonvanishing Q) {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, NonvanishingThetaIndex φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  obtain ⟨n, -, hn, -, hl⟩ := IntegralPrimeSums.exists_divisible_log_cutoff
    (max C (φ.G * ∑ _v : real_matrix_index E, (Fintype.card (κ ⊕ ρ) : ℝ))) (one_div_pos.2 hL) one_pos 0
  obtain ⟨τ, eva_108, ht⟩ := φ.exists_nonzero_weighted_fiber (fun _ a => a.1) (statistic_error_matrix s I E j) (centered_value_ne_zero hs hj) n
  rw [weighted_degree_transport] at ht
  have hlo_200 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by simp)
  have hm := hl n le_rfl
  refine ⟨n, τ, ⟨hn, eva_108, ?_⟩, ?_⟩
  · unfold theta_tensor_bound tensor_functional_estimate
    rw [theta_error_entry_apply]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_sub_iff_right, ← add_div,
      ← sub_le_iff_le_add, le_div_iff₀' (by exact_mod_cast hn)]
    linarith [(mul_le_mul_of_nonneg_right (le_max_right _ _) hlo_200).trans hm]
  · rw [div_eq_mul_one_div]
    linarith [(mul_le_mul_of_nonneg_right (le_max_left _ _) hlo_200).trans hm]

structure SupportedTransportMatrix (v : Matrix ρ κ ℤ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = right_coordinate_count τ r
  col : ∀ i, ∑ r, π r i = left_exponent_1 τ i

theorem exists_supported_transport_of_weight_ne_zero {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {j n : ℕ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}
    (h : rational_configuration_weight_1 s I E j n τ ≠ 0) : ∃ π, SupportedTransportMatrix s.v τ π := by
  obtain ⟨r, i, -, ho⟩ := FiniteAverages_2.exists_theta_index_pattern h
  exact ⟨FiniteAverages_2.mem_and_valuation_lt_one_of_specialization r i, fun a c h0 =>
    FiniteAverages_2.pair_count_eq_zero_iff.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]),
    fun a => (FiniteAverages_2.sum_multiplicity_eq_fiber_card r i a).trans (congrFun ho.row a),
    fun c => (FiniteAverages_2.sum_pair_count_eq_count r i c).trans (congrFun ho.homogeneous_gradient_estimate c)⟩

def eventual_galois_of_transcendence_basis (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section eventual_galois_of_transcendence_basis
variable {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {j n : ℕ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem SupportedTransportMatrix.transport_entry_eq_count_div (h : SupportedTransportMatrix s.v τ π) (r : ρ) :
    ∑ i, eventual_galois_of_transcendence_basis π n r i = right_coordinate_count τ r / n := by
  simp only [eventual_galois_of_transcendence_basis, ← sum_div, ← Nat.cast_sum, h.row]

omit [DecidableEq ρ] in
theorem SupportedTransportMatrix.sum_transport_eq_left_frequency (h : SupportedTransportMatrix s.v τ π) (i : κ) :
    ∑ r, eventual_galois_of_transcendence_basis π n r i = left_exponent_1 τ i / n := by
  simp only [eventual_galois_of_transcendence_basis, ← sum_div, ← Nat.cast_sum, h.col]

omit [DecidableEq ρ] in
theorem SupportedTransportMatrix.transport_entropy_eq_right_entropy (h : SupportedTransportMatrix s.v τ π) :
    matrix_size (eventual_galois_of_transcendence_basis π n) = ∑ r, Real.negMulLog (right_coordinate_count τ r / n) := by
  simp only [matrix_size, h.transport_entry_eq_count_div]

theorem SupportedTransportMatrix.supported_probability_matrix (h : SupportedTransportMatrix s.v τ π) (hn : 0 < n)
    (h0 : rational_configuration_weight_1 s I E j n τ ≠ 0) : SupportedProbabilityMatrix s.v (eventual_galois_of_transcendence_basis π n) where
  nonneg r i := by unfold eventual_galois_of_transcendence_basis; positivity
  supp r i wed_100 := by simp [eventual_galois_of_transcendence_basis, h.supp r i wed_100]
  total := by
    classical
    simp only [h.transport_entry_eq_count_div, ← sum_div, ← Nat.cast_sum, (nonzero_term_has_balanced_counts h0).2]
    exact div_self (Nat.cast_pos.2 hn).ne'
end eventual_galois_of_transcendence_basis

end Ari_102.FiniteConfigurations.IntegralPairing
