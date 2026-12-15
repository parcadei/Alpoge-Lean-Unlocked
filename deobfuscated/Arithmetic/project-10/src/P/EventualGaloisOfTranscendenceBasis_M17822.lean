module

public import P.FlatTensorRepresentation_M30288
public import P.FinitePlaceLeOneOfMem_M86421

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

theorem tendsto_model_first_at_top : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) model_lifting_principles_1 atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [model_lifting_principles_1, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL

theorem pair_ultrafilter_le_lifting : (pair_ultrafilter : Filter (ℕ × ℕ)) ≤ model_lifting_principles_1 := Ultrafilter.of_le _

theorem tendsto_const_div_fst (K : ℝ) : Tendsto (fun p : ℕ × ℕ => K / (p.1 : ℝ)) pair_ultrafilter (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_model_first_at_top.mono_left pair_ultrafilter_le_lifting)

omit [Fintype ρ] [Fintype κ] in
theorem normalized_gap_basis_reweight {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {Q : configuration_space indexed_three_by_three_matrix → Prop} (hs : s.theta_value_entry_nonvanishing Q) (β : κ → ℝ) :
    (s.reweight_theta_relations β).theta_value_entry_nonvanishing Q := hs

theorem integral_weighted_fibre_sum {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c : ∀ v, X v → Λ v) {T : (∀ v, X v) → ℚ} (hT : Integral T) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    Integral (weighted_sum_on_count_fibre c T n τ) := by
  intro z
  unfold weighted_sum_on_count_fibre
  split_ifs
  · exact hT.exists_uniform_valuation_bound_of_is_algebraic n z
  · exact ⟨0, by simp⟩

omit [DecidableEq ρ] in
theorem theta_tensor_bound_zero [IsEmpty ρ] (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ) (L : ℝ) :
    theta_tensor_bound φ s I j L = 0 := by simp [theta_tensor_bound]

theorem tensor_functional_ext_integral {φ ψ : BoundedTensorFunctional (real_matrix_index E)} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {Q : configuration_space indexed_three_by_three_matrix → Prop} (hs : s.theta_value_entry_nonvanishing Q) {j : ℕ}
    (hj : #I ≤ j) (L : ℝ) (h : ∀ {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T) : theta_tensor_bound φ s I j L ≤ theta_tensor_bound ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [theta_tensor_bound_zero]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.weighted_tensor_size_comparison ψ (centered_value_ne_zero hs hj) _ fun n τ hτ =>
    h _ (integral_weighted_fibre_sum _ (integral_centered_log_value s j) n τ) hτ

omit [DecidableEq ρ] in
theorem weighted_degree_transport (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) :
    weighted_degree_sum (Λ := fun _ => κ ⊕ ρ) (statistic_error_matrix s I E j) τ =
      ∑ i, left_exponent_1 τ i * s.β i - ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j := by
  simp [weighted_degree_sum, Fintype.sum_sum_type, statistic_error_matrix, ← sum_sub_distrib, mul_sub, mul_comm]

def tensor_functional_estimate (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : real_matrix_index E → κ ⊕ ρ → ℕ) : ℝ :=
  (φ.val (rational_configuration_weight_1 s I E j n τ) - ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j) / n -
    L * (Real.log (Fintype.card ρ) + CompatibleLieEmbedding I j)

theorem tensor_functional_weighted_bound (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) {j n : ℕ} (L : ℝ) {τ : real_matrix_index E → κ ⊕ ρ → ℕ} (hn : 0 < n)
    (h : rational_configuration_weight_1 s I E j n τ ≠ 0) (β : κ → ℝ) :
    Fintype.card ρ * (tensor_functional_estimate φ s I j L n τ + ∑ i, left_exponent_1 τ i / n * β i) ≤ theta_tensor_bound φ (s.reweight_theta_relations β) I j L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := φ.weighted_degree_sum_le (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (statistic_error_matrix (s.reweight_theta_relations β) I E j) (tendsto_centered_value_log s I E j) n τ h
  rw [weighted_degree_transport, ← theta_error_entry_apply, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [tensor_functional_estimate, div_mul_eq_mul_div, ← sum_div]
  change (_ + (∑ i, left_exponent_1 τ i * β i - ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j)) / _ ≤
    φ.weighted_tensor_size (tendsto_centered_value_log (s.reweight_theta_relations β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith

theorem exists_log_le_linear (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧ C * Real.log (n + 1) ≤ η * n := by
  have h1 : Tendsto (fun n : ℕ => C * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C ?_
    have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 1 / (1 * ((n : ℝ) + 1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, form_nonneg_of_mem⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, form_nonneg_of_mem, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast form_nonneg_of_mem)] at hn
  exact hn.le

structure NonvanishingThetaIndex (φ : BoundedTensorFunctional (real_matrix_index E)) (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (I : Finset indexed_three_by_three_matrix) (j : ℕ) (L : ℝ) (n : ℕ)
    (τ : real_matrix_index E → κ ⊕ ρ → ℕ) : Prop where
  pos : 0 < n
  ne : rational_configuration_weight_1 s I E j n τ ≠ 0
  top : theta_tensor_bound φ s I j L ≤ Fintype.card ρ * (tensor_functional_estimate φ s I j L n τ + ∑ i, left_exponent_1 τ i / n * s.β i + 1 / L)

theorem exists_large_nonvanishing_theta_index [Nonempty ρ] (φ : BoundedTensorFunctional (real_matrix_index E)) {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {Q : configuration_space indexed_three_by_three_matrix → Prop} (hs : s.theta_value_entry_nonvanishing Q)
    {j : ℕ} (hj : #I ≤ j) {L : ℝ} (hL : 0 < L) (C : ℝ) :
    ∃ n τ, NonvanishingThetaIndex φ s I j L n τ ∧ C * Real.log (n + 1) ≤ n / L := by
  classical
  set G := φ.G * ∑ _v : real_matrix_index E, (Fintype.card (κ ⊕ ρ) : ℝ)
  obtain ⟨n, hn, exh_100⟩ := exists_log_le_linear (max C G) (one_div_pos.2 hL)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.exists_nonzero_weighted_fiber (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (statistic_error_matrix s I E j) (centered_value_ne_zero hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [weighted_degree_transport, ← theta_error_entry_apply, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans exh_100) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [tensor_functional_estimate, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans exh_100

structure SupportedTransportMatrix (v : Matrix ρ κ ℤ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) (π : ρ → κ → ℕ) : Prop where
  supp : ∀ r i, v r i = 0 → π r i = 0
  row : ∀ r, ∑ i, π r i = right_coordinate_count τ r
  col : ∀ i, ∑ r, π r i = left_exponent_1 τ i

theorem exists_supported_transport_of_weight_ne_zero {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {j n : ℕ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ} (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    ∃ π, SupportedTransportMatrix s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [weighted_sum_on_count_fibre, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m : Fin n) : ∃ r i ω, (fun v => z v m) = theta_pair_index_map s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω h_arg_6936 wed_100 using hm
  have hr (m : Fin n) : (z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (h_arg_6936 m) _)
  have hi (m : Fin n) : (z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (h_arg_6936 m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => wed_100 m ?_)
    rw [hm.1, hm.2, h0]
  · rw [right_coordinate_count, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [left_exponent_1, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])

def eventual_galois_of_transcendence_basis (π : ρ → κ → ℕ) (n : ℕ) : ρ → κ → ℝ := fun r i => π r i / n

section eventual_galois_of_transcendence_basis
variable {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {j n : ℕ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ} {π : ρ → κ → ℕ}

omit [DecidableEq ρ] in
theorem SupportedTransportMatrix.transport_entry_eq_count_div (h : SupportedTransportMatrix s.v τ π) (r : ρ) : ∑ i, eventual_galois_of_transcendence_basis π n r i = right_coordinate_count τ r / n := by
  simp only [eventual_galois_of_transcendence_basis, ← sum_div, ← h.row, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem SupportedTransportMatrix.sum_transport_eq_left_frequency (h : SupportedTransportMatrix s.v τ π) (i : κ) : ∑ r, eventual_galois_of_transcendence_basis π n r i = left_exponent_1 τ i / n := by
  simp only [eventual_galois_of_transcendence_basis, ← sum_div, ← h.col, Nat.cast_sum]

omit [DecidableEq ρ] in
theorem SupportedTransportMatrix.transport_entropy_eq_right_entropy (h : SupportedTransportMatrix s.v τ π) :
    matrix_size (eventual_galois_of_transcendence_basis π n) = ∑ r, Real.negMulLog (right_coordinate_count τ r / n) := by
  simp only [matrix_size, h.transport_entry_eq_count_div]

theorem SupportedTransportMatrix.supported_probability_matrix (h : SupportedTransportMatrix s.v τ π) (hn : 0 < n) (h0 : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    SupportedProbabilityMatrix s.v (eventual_galois_of_transcendence_basis π n) := by
  classical
  refine ⟨fun r i => by unfold eventual_galois_of_transcendence_basis; positivity, fun r i wed_100 => by simp [eventual_galois_of_transcendence_basis, h.supp r i wed_100], ?_⟩
  simp only [h.transport_entry_eq_count_div, ← sum_div]
  rw [← Nat.cast_sum, (nonzero_term_has_balanced_counts h0).2, div_self (by exact_mod_cast hn.ne')]
end eventual_galois_of_transcendence_basis

end Ari_102.FiniteConfigurations.IntegralPairing
