module

public import P.FlatTensorRepresentation_M30288
import P.ExistsPairwiseDisjointPrimeSets_M13137

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open IntegralPairing
variable {F : Flat} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

private theorem FlatTensorRepresentation.exists_supported_stochastic_matrix_1 (Φ : FlatTensorRepresentation F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : ∃ sh w, SupportedStochasticMatrix s.v sh w ∧ shifted_theta_relation_condition Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : Φ.q (s.reweight_theta_relations β) = 0 :=
      tendsto_nhds_unique (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_reweight hs β)) (by simp only [theta_tensor_bound_zero, tendsto_const_nhds])
    have hs0 : Φ.q s = 0 := h0 s.β
    exact ⟨0, 0, ⟨by simp, by simp, by simp, by simp⟩, fun β => by simp [h0, hs0]⟩
  have h : ∀ᶠ p in pair_ultrafilter, ∃ x : ℕ × (real_matrix_index E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      NonvanishingThetaIndex (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ SupportedTransportMatrix s.v x.2.1 x.2.2 := by
    filter_upwards [pair_ultrafilter_le_lifting (eventually_scale_and_card_le (I := I))] with p ⟨hL, hj⟩
    obtain ⟨n, τ, ht, -⟩ := exists_large_nonvanishing_theta_index (Φ.Φ p) hs hj (L := p.1) (by linarith) 0
    obtain ⟨π, hπ⟩ := exists_supported_transport_of_weight_ne_zero ht.ne
    exact ⟨(n, τ, π), ht, hπ⟩
  obtain ⟨x, hx⟩ := h.choice
  obtain ⟨w, hw, h_loc_20222, -⟩ := exists_pairwise_disjoint_prime_sets F hs Φ.Φ Φ.le Φ.q (fun β => Φ.tendsto_normalized_gap_expression (normalized_gap_basis_reweight hs β)) hx
  exact ⟨_, w, hw, h_loc_20222⟩

private theorem normalized_gap_basis_sum_1 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : configuration_space indexed_three_by_three_matrix → Prop}
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.theta_value_entry_nonvanishing Q) (hs' : s'.theta_value_entry_nonvanishing Q) : (s.pol_100 s').theta_value_entry_nonvanishing Q := by
  refine ⟨by rintro (i | i); exacts [hs.1 i, hs'.1 i], ?_⟩
  rintro (r | r)
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩

private theorem stochastic_left_sum_eq_card {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {sh w} (h : SupportedStochasticMatrix (s.pol_100 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 (r : ρ') (i : κ) : w (.inr r) (.inl i) = 0 := h.supp _ _ rfl
  have h2 (r : ρ) (i : κ') : w (.inl r) (.inr i) = 0 := h.supp _ _ rfl
  have h3 (r : ρ) : ∑ i, w (.inl r) (.inl i) = 1 := by simpa [h2] using h.row (.inl r)
  simp only [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  simp [h3]

private theorem FlatTensorRepresentation.q_add_card_mul_le_q_reweight_left (Φ : FlatTensorRepresentation F I E) {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (c : ℝ)
    (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) :
    Φ.q (s.pol_100 s') + Fintype.card ρ * c ≤ Φ.q ((s.reweight_theta_relations fun i => s.β i + c).pol_100 s') := by
  obtain ⟨sh, w, hw, h_loc_20222⟩ := Φ.exists_supported_stochastic_matrix_1 (normalized_gap_basis_sum_1 hs hs')
  refine le_of_eq_of_le ?_ (h_loc_20222 (Sum.elim (fun i => s.β i + c) s'.β))
  simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, ← sum_mul, stochastic_left_sum_eq_card hw]

theorem FlatTensorRepresentation.flat_tensor_coordinate_condition (Φ : FlatTensorRepresentation F I E) : matrix_integrability_hypothesis I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' c hs hs'
  refine le_antisymm ?_ (Φ.q_add_card_mul_le_q_reweight_left c hs hs')
  have h := Φ.q_add_card_mul_le_q_reweight_left (-c) (normalized_gap_basis_reweight hs fun i => s.β i + c) hs'
  have e : ((s.reweight_theta_relations fun i => s.β i + c).reweight_theta_relations fun i => (s.reweight_theta_relations fun i => s.β i + c).β i + -c) = s := by
    simp [DerivationEmbeddingInvariance.reweight_theta_relations]
  rw [e] at h
  linarith

theorem FlatTensorRepresentation.conjugate_diagonal_quadratic_le (Φ : FlatTensorRepresentation F I E) (Z : NormalizedConfigurationModel F) : matrix_family_integrability I E Φ.q (configuration_measure Z.F) := by
  intro ρ κ _ _ _ s hs
  refine le_of_tendsto_of_tendsto (Φ.tendsto_normalized_gap_expression hs) ((Z.link s I E hs).mono_left pair_ultrafilter_le_lifting) ?_
  filter_upwards [pair_ultrafilter_le_lifting (eventually_scale_and_card_le (I := I))] with p hp
  exact tensor_functional_ext_integral hs hp.2 _ (Φ.le p)

variable (C : ClosedFlatFamily) {ℓ : ℕ} (hℓ : ℓ.Prime)

def prime_tensor_functional (E : Finset ℝ) (p : ℕ × ℕ) : BoundedTensorFunctional (real_matrix_index E) :=
  if h : 0 < Flat.half_support_integral (planar_configuration E p.2 p.1) then C.normalized_flat_functional hℓ _ h else canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)

theorem prime_tensor_total_weight (p : ℕ × ℕ) : (prime_tensor_functional C hℓ E p).G = Flat.half_support_integral (planar_configuration E p.2 p.1) := by
  unfold prime_tensor_functional; split_ifs
  · rfl
  · exact C.F.eval_eq_half_support_integral _

theorem prime_tensor_subset_weight (p : ℕ × ℕ) (S : Finset (real_matrix_index E)) :
    (prime_tensor_functional C hℓ E p).g S = C.F.g fun v : S => planar_configuration E p.2 p.1 v := by
  unfold prime_tensor_functional; split_ifs <;> rfl

theorem prime_tensor_value_le_section_value (p : ℕ × ℕ) {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (hT : Integral T)
    (h0 : T ≠ 0) : (prime_tensor_functional C hℓ E p).val T ≤ C.F.val (is_term_eval_section T (planar_configuration E p.2 p.1)) := by
  unfold prime_tensor_functional; split_ifs with h
  · exact tensor_functional_le_section hℓ (C.F.eval_eq_half_support_integral _).le h (inertia_action_of_finite_order C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem planar_half_support_integral_pos (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) : 0 < Flat.half_support_integral (planar_configuration E j L) := by
  have h1 : F.g ![(0 : double_block_equiv), !₂[0, L]] ≤ F.g (planar_configuration E j L) := F.growth_subalgebra_mono_1 <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, rfl⟩, ⟨.inl true, rfl⟩]
  have h2 : 0 < dist (0 : double_block_equiv) !₂[0, L] := dist_pos.2 fun h => hL.ne (by simpa using congrArg (· 1) h)
  exact (F.distance_eq_dist _ _ ▸ h2).trans_le (h1.trans_eq (F.eval_eq_half_support_integral _))

private theorem prime_tensor_evaluation (p : ℕ × ℕ) (hp : 0 < p.1) {X : real_matrix_index E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) : (prime_tensor_functional C hℓ E p).val T =
      tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ (Flat.half_support_integral (planar_configuration E p.2 p.1)) T (planar_configuration E p.2 p.1) := by
  rw [prime_tensor_functional, dite_eq_left (planar_half_support_integral_pos C.F p.2 (Nat.cast_pos.2 hp))]
  rfl

theorem prime_tensor_value_smul_prime (p : ℕ × ℕ) (hp : 0 < p.1) {X : real_matrix_index E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (prime_tensor_functional C hℓ E p).val ((ℓ : ℚ) • T) = (prime_tensor_functional C hℓ E p).val T - 1 := by
  have h := planar_half_support_integral_pos (E := E) C.F p.2 (L := p.1) (Nat.cast_pos.2 hp)
  rw [prime_tensor_evaluation C hℓ p hp, prime_tensor_evaluation C hℓ p hp]
  exact tensor_functional_prime_smul hℓ (C.F.eval_eq_half_support_integral _).le h (inertia_action_of_finite_order C hℓ _ le_rfl h) h0

private theorem prime_tensor_family_estimate (Z : NormalizedConfigurationModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Nonempty ρ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) {P : Finset ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (ψ : ℕ → ℕ × ℕ → BoundedTensorFunctional (real_matrix_index E)) (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = prime_tensor_functional C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in model_lifting_principles_1, ∃ x : ℕ × (real_matrix_index E → κ ⊕ ρ → ℕ) × (ρ → κ → ℕ),
      (NonvanishingThetaIndex (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧ SupportedTransportMatrix s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (theta_tensor_bound (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)) s I p.2 p.1 -
          theta_tensor_bound (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (int_real_matrix_pairing s.v (eventual_galois_of_transcendence_basis x.2.2 x.1) - matrix_size (eventual_galois_of_transcendence_basis x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := exists_nonvanishing_theta_index C hs (1 - configuration_measure Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [eventually_scale_and_card_le (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))]
    with p ⟨hL, hj⟩ hei_109
  obtain ⟨n, τ, π, ht, hπ, h⟩ := hK p.2 p.1 hj hL (by linarith)
  refine ⟨(n, τ, π), ⟨ht, hπ⟩, h P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  rw [hψ ℓ hℓ, prime_tensor_evaluation C _ p (Nat.cast_pos.1 (zero_lt_two.trans_le hL))]

theorem theta_tensor_abs_bound (Z : NormalizedConfigurationModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ)
    (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : ∃ K : ℝ, ∀ᶠ p in model_lifting_principles_1, |theta_tensor_bound (prime_tensor_functional C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, by simp [theta_tensor_bound_zero]⟩
  obtain ⟨K, hK⟩ := prime_tensor_family_estimate C Z hs (P := {ℓ}) (by simpa using hℓ) (fun _ => prime_tensor_functional C hℓ E)
    fun galois_coordinate_eq h => by obtain rfl := mem_singleton.1 h; rfl
  have exh_100 : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  set B : ℝ := Fintype.card ρ * ∑ r, ∑ i, (abs (Real.log |(s.v r i : ℝ)|) + 1) + |K|
  refine ⟨|configuration_measure Z.F s| + 1 + |B / Real.log ℓ|, ?_⟩
  filter_upwards [hK, eventually_scale_and_card_le (I := I), (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _)),
    (Z.link s I E hs).eventually (gt_mem_nhds (lt_add_one _))] with p ⟨x, ⟨ht, hπ⟩, h⟩ ⟨hL, hj⟩ hei_109 height_linear_forms_le
  have h1 := tensor_functional_ext_integral (ψ := canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)) hs hj p.1 (prime_tensor_value_le_section_value C hℓ p)
  have h2 := mul_le_mul_of_nonneg_left (hπ.supported_probability_matrix ht.pos ht.ne).sum_sq_window_le (Nat.cast_nonneg (Fintype.card ρ))
  have h3 : K / p.1 ≤ |K| :=
    (div_le_div_of_nonneg_right (le_abs_self K) (by linarith)).trans (div_le_self (abs_nonneg K) (by linarith))
  rw [sum_singleton] at h
  have h4 := (le_div_iff₀' exh_100).2 (h.trans (add_le_add h2 h3))
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self (B / Real.log ℓ), abs_nonneg (B / Real.log ℓ), le_abs_self (configuration_measure Z.F s),
      neg_abs_le (configuration_measure Z.F s)]

def flat_tensor_of_configuration (Z : NormalizedConfigurationModel C.F) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) : FlatTensorRepresentation C.F I E where
  Φ := prime_tensor_functional C hℓ E
  kernel_eq_sum p _ := prime_tensor_total_weight C hℓ p
  prod_scaled_conjugates_eq_minpoly := prime_tensor_subset_weight C hℓ
  le := prime_tensor_value_le_section_value C hℓ
  bdd := theta_tensor_abs_bound C hℓ Z

open Classical in
def prime_measure_approximation (Z : NormalizedConfigurationModel C.F) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (ℓ : ℕ) : prime_measure_space_type indexed_three_by_three_matrix :=
  if h : ℓ.Prime then (flat_tensor_of_configuration C h Z I E).q else fun _ => 0

theorem normalized_configuration_parameter_eq (Z : NormalizedConfigurationModel C.F) : @prime_measure_approximation C Z I E ℓ = @FlatTensorRepresentation.q _ _ _ (flat_tensor_of_configuration C hℓ Z I E) := by
  funext ρ κ s
  simp only [prime_measure_approximation, hℓ, dite_true]

theorem configuration_measure_finite_test (Z : NormalizedConfigurationModel C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    prime_matrix_family_condition I E (configuration_measure Z.F) P (prime_measure_approximation C Z I E) := by
  classical
  intro ρ κ _ _ _ s hs ε hε
  set ψ : ℕ → ℕ × ℕ → BoundedTensorFunctional (real_matrix_index E) := fun ℓ p =>
    if h : ℓ.Prime then prime_tensor_functional C h E p else canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)
  have hψ (ℓ : ℕ) (h : ℓ ∈ P) : ψ ℓ = prime_tensor_functional C (hP ℓ h) E := funext fun p => dite_eq_left (hP ℓ h)
  have blo_104 (β : κ → ℝ) := (Z.link _ I E (normalized_gap_basis_reweight hs β)).mono_left pair_ultrafilter_le_lifting
  have hlim : Tendsto (fun p : ℕ × ℕ => ∑ ℓ ∈ P, Real.log ℓ *
      (theta_tensor_bound (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)) s I p.2 p.1 - theta_tensor_bound (ψ ℓ p) s I p.2 p.1)) pair_ultrafilter
      (𝓝 (∑ ℓ ∈ P, Real.log ℓ * (configuration_measure Z.F s - prime_measure_approximation C Z I E ℓ s))) := by
    refine tendsto_finsetSum _ fun ℓ h => ((blo_104 s.β).sub ?_).const_mul _
    rw [hψ ℓ h, normalized_configuration_parameter_eq C (hP ℓ h)]
    exact (flat_tensor_of_configuration C (hP ℓ h) Z I E).tendsto_normalized_gap_expression hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 (β : κ → ℝ) : configuration_measure Z.F (s.reweight_theta_relations β) = 0 :=
      tendsto_nhds_unique (blo_104 β) (by simp only [theta_tensor_bound_zero, tendsto_const_nhds])
    have hs0 : configuration_measure Z.F s = 0 := h0 s.β
    refine ⟨0, 0, fun β => by simp [h0, hs0], ⟨by simp, by simp, by simp, by simp⟩, ?_⟩
    rw [tendsto_nhds_unique hlim (b := 0) (by simp [theta_tensor_bound_zero])]
    simpa [int_real_matrix_pairing] using hε.le
  obtain ⟨K, hK⟩ := prime_tensor_family_estimate C Z hs hP ψ hψ
  obtain ⟨x, hx⟩ := (hK.filter_mono pair_ultrafilter_le_lifting).choice
  obtain ⟨w, hw, h_loc_20222, h_loc_3226⟩ := exists_pairwise_disjoint_prime_sets C.F hs (fun p => canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1))
    (fun _ _ _ _ _ _ => le_rfl) (configuration_measure Z.F) blo_104 (hx.mono fun _ h => h.1)
  refine ⟨_, w, h_loc_20222, hw, ?_⟩
  have h := le_of_tendsto_of_tendsto hlim (h_loc_3226.add (tendsto_const_div_fst K)) (hx.mono fun _ h => h.2)
  linarith

end Ari_102.FiniteConfigurations
