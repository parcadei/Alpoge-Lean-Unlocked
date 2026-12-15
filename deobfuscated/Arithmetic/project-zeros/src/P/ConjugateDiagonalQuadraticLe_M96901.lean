module

public import P.FlatTensorRepresentation_M30288
import P.ExistsPairwiseDisjointPrimeSets_M13137

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open IntegralPairing
variable {F : Flat} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

private theorem theta_tensor_limit_eq_zero {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {l : Filter (ℕ × ℕ)}
    [l.NeBot] {φ : ℕ × ℕ → BoundedTensorFunctional (real_matrix_index E)} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {a : ℝ}
    (h : Tendsto (fun p => theta_tensor_bound (φ p) s I p.2 p.1) l (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique h (by simp only [theta_tensor_bound_zero]; exact tendsto_const_nhds)

private theorem supported_stochastic_matrix_zero {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    {J : prime_measure_space_type indexed_three_by_three_matrix} (blo_104 : ∀ β, J (s.reweight_theta_relations β) = J s) : SupportedStochasticMatrix s.v 0 0 ∧ shifted_theta_relation_condition J s 0 :=
  ⟨⟨fun _ _ => le_rfl, fun _ _ _ => rfl, isEmptyElim, fun _ => by simp⟩, fun β => by simp [blo_104]⟩

private theorem FlatTensorRepresentation.exists_supported_stochastic_matrix_1 (Φ : FlatTensorRepresentation F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) :
    ∃ sh w, SupportedStochasticMatrix s.v sh w ∧ shifted_theta_relation_condition Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, 0, supported_stochastic_matrix_zero fun β =>
      (theta_tensor_limit_eq_zero (Φ.tendsto_normalized_gap_expression (normalized_gap_basis_reweight hs β))).trans (theta_tensor_limit_eq_zero (Φ.tendsto_normalized_gap_expression hs)).symm⟩
  have h : ∀ᶠ p in model_lifting_principles_1, ∃ x : ℕ × _ × _,
      NonvanishingThetaIndex (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ SupportedTransportMatrix s.v x.2.1 x.2.2 :=
    (eventually_scale_and_card_le (I := I)).mono fun p hp => by
      obtain ⟨n, τ, h1, -⟩ := exists_large_nonvanishing_theta_index (Φ.Φ p) hs hp.2 (L := p.1) (by linarith [hp.1]) 0
      obtain ⟨π, h2⟩ := exists_supported_transport_of_weight_ne_zero h1.ne
      exact ⟨(n, τ, π), h1, h2⟩
  obtain ⟨f, hf⟩ := h.choice
  obtain ⟨w, hw, h_loc_20222, -⟩ := exists_pairwise_disjoint_prime_sets (π := fun p => (f p).2.2) F hs Φ.Φ
    Φ.le Φ.q (fun β => Φ.tendsto_normalized_gap_expression (normalized_gap_basis_reweight hs β))
    (hf.filter_mono pair_ultrafilter_le_lifting)
  exact ⟨_, w, hw, h_loc_20222⟩

private theorem normalized_gap_basis_sum_1 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ']
    {Q : configuration_space indexed_three_by_three_matrix → Prop} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.theta_value_entry_nonvanishing Q)
    (hs' : s'.theta_value_entry_nonvanishing Q) : (s.pol_100 s').theta_value_entry_nonvanishing Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hs.1 _, hs'.1 _]
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := hs.2 j
      exact ⟨.inl i, fun j' => by cases j' <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 j
      exact ⟨.inr i, fun j' => by cases j' <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩

private theorem stochastic_left_sum_eq_card {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {sh w} (h : SupportedStochasticMatrix (s.pol_100 s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ (by simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100])
  have h2 : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ (by simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100])
  simp_rw [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  have h3 := fun j => h.row (.inl j)
  simp only [Fintype.sum_sum_type, h2, sum_const_zero, add_zero] at h3
  simp [h3]

private theorem FlatTensorRepresentation.q_add_card_mul_le_q_reweight_left (Φ : FlatTensorRepresentation F I E) {ρ κ ρ' κ' : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (c : ℝ) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) :
    Φ.q (s.pol_100 s') + Fintype.card ρ * c ≤ Φ.q ((s.reweight_theta_relations fun i => s.β i + c).pol_100 s') := by
  obtain ⟨sh, w, hw, h_loc_20222⟩ := Φ.exists_supported_stochastic_matrix_1 (normalized_gap_basis_sum_1 hs hs')
  have h : ∑ i, sh i * (Sum.elim (fun i => s.β i + c) s'.β i - (s.pol_100 s').β i) =
      Fintype.card ρ * c := by
    rw [Fintype.sum_sum_type, ← stochastic_left_sum_eq_card hw, sum_mul]
    simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100]
  rw [← h]
  exact h_loc_20222 _

theorem FlatTensorRepresentation.flat_tensor_coordinate_condition (Φ : FlatTensorRepresentation F I E) : matrix_integrability_hypothesis I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ ⟨v, x, β⟩ s' c hs hs'
  have h := Φ.q_add_card_mul_le_q_reweight_left (s := ⟨v, x, fun i => β i + c⟩) (-c) hs hs'
  have := Φ.q_add_card_mul_le_q_reweight_left c hs hs'
  simp only [DerivationEmbeddingInvariance.reweight_theta_relations, add_neg_cancel_right] at h this ⊢
  linarith

theorem FlatTensorRepresentation.conjugate_diagonal_quadratic_le (Φ : FlatTensorRepresentation F I E) (Z : NormalizedConfigurationModel F) : matrix_family_integrability I E Φ.q (configuration_measure Z.F) := by
  intro ρ κ _ _ _ s hs
  exact le_of_tendsto_of_tendsto (Φ.tendsto_normalized_gap_expression hs) ((Z.link s I E hs).mono_left pair_ultrafilter_le_lifting)
    (((eventually_scale_and_card_le (I := I)).filter_mono pair_ultrafilter_le_lifting).mono fun p hp =>
      tensor_functional_ext_integral hs hp.2 _ (Φ.le p))

variable (C : ClosedFlatFamily) {ℓ : ℕ} (hℓ : ℓ.Prime)

def prime_tensor_functional (E : Finset ℝ) (p : ℕ × ℕ) : BoundedTensorFunctional (real_matrix_index E) :=
  if h : 0 < Flat.half_support_integral (planar_configuration E p.2 p.1) then C.normalized_flat_functional hℓ _ h
  else canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)

theorem prime_tensor_total_weight (p : ℕ × ℕ) : (prime_tensor_functional C hℓ E p).G = Flat.half_support_integral (planar_configuration E p.2 p.1) := by
  unfold prime_tensor_functional
  split_ifs
  · rfl
  · exact C.F.eval_eq_half_support_integral _

theorem prime_tensor_subset_weight (p : ℕ × ℕ) (S : Finset (real_matrix_index E)) :
    (prime_tensor_functional C hℓ E p).g S = C.F.g fun v : S => planar_configuration E p.2 p.1 v := by
  unfold prime_tensor_functional
  split_ifs <;> rfl

theorem prime_tensor_value_le_section_value (p : ℕ × ℕ) {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (prime_tensor_functional C hℓ E p).val T ≤ C.F.val (is_term_eval_section T (planar_configuration E p.2 p.1)) := by
  unfold prime_tensor_functional
  split_ifs with h
  · exact tensor_functional_le_section hℓ (C.F.eval_eq_half_support_integral _).le h (inertia_action_of_finite_order C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem planar_half_support_integral_pos (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < Flat.half_support_integral (planar_configuration E j L) := by
  rw [← F.eval_eq_half_support_integral]
  refine lt_of_lt_of_le ?_
    (F.growth_subalgebra_mono_1 (y := ![0, !₂[0, L]]) ?_)
  · change 0 < F.toMonotoneTensorFunctional.d _ _
    rw [F.distance_eq_dist]
    simp [planar_configuration, EuclideanSpace.dist_eq, abs_of_pos hL, hL]
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, by simp [planar_configuration]⟩, ⟨.inl true, by simp [planar_configuration]⟩]

theorem prime_tensor_value_smul_prime (p : ℕ × ℕ) (hp : 0 < p.1) {X : real_matrix_index E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (prime_tensor_functional C hℓ E p).val ((ℓ : ℚ) • T) = (prime_tensor_functional C hℓ E p).val T - 1 := by
  have h := planar_half_support_integral_pos (E := E) C.F p.2 (Nat.cast_pos.2 hp)
  rw [prime_tensor_functional, dif_pos h]
  exact tensor_functional_prime_smul hℓ (C.F.eval_eq_half_support_integral _).le h (inertia_action_of_finite_order C hℓ _ le_rfl h) h0

private theorem prime_tensor_family_estimate (Z : NormalizedConfigurationModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [Nonempty ρ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) {P : Finset ℕ}
    (hP : ∀ ℓ ∈ P, ℓ.Prime) (ψ : ℕ → ℕ × ℕ → BoundedTensorFunctional (real_matrix_index E))
    (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = prime_tensor_functional C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in model_lifting_principles_1, ∃ x : ℕ × _ × _,
      (NonvanishingThetaIndex (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧
        SupportedTransportMatrix s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (theta_tensor_bound (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)) s I p.2 p.1 -
          theta_tensor_bound (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (int_real_matrix_pairing s.v (eventual_galois_of_transcendence_basis x.2.2 x.1) - matrix_size (eventual_galois_of_transcendence_basis x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := exists_nonvanishing_theta_index C hs (1 - configuration_measure Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [eventually_scale_and_card_le (I := I),
    (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))] with p hp hlt
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 ((neg_sub _ _).le.trans hlt.le)
  refine ⟨(n, τ, π), ⟨h1, h2⟩, h3 P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  show (ψ ℓ p).val T = _
  rw [hψ ℓ hℓ, prime_tensor_functional, dif_pos (planar_half_support_integral_pos C.F _ (L := p.1) (by linarith [hp.1]))]
  rfl

theorem theta_tensor_abs_bound (Z : NormalizedConfigurationModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) :
    ∃ K : ℝ, ∀ᶠ p in model_lifting_principles_1, |theta_tensor_bound (prime_tensor_functional C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, Eventually.of_forall fun p => by simp [theta_tensor_bound_zero]⟩
  obtain ⟨K, hK⟩ := prime_tensor_family_estimate C Z hs (P := {ℓ}) (fun _ h => mem_singleton.1 h ▸ hℓ)
    (fun _ => prime_tensor_functional C hℓ E) fun _ h => by obtain rfl := mem_singleton.1 h; rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ π (a : ℝ), SupportedProbabilityMatrix s.v π →
      Real.log ℓ * a ≤ Fintype.card ρ * (int_real_matrix_pairing s.v π - matrix_size π) + 1 → a ≤ M :=
    ⟨_, fun π a hπ h => (le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))).2
      (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hπ.sum_sq_window_le (Nat.cast_nonneg _)) 1))⟩
  refine ⟨|configuration_measure Z.F s| + 1 + |M|, ?_⟩
  filter_upwards [hK, eventually_scale_and_card_le (I := I),
    (Tendsto.div_atTop (a := K) tendsto_const_nhds tendsto_model_first_at_top).eventually (gt_mem_nhds one_pos),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
    with p ⟨x, ⟨h1, h2⟩, h3⟩ hp hK1 ⟨hd, hu⟩
  simp only [sum_singleton] at h3
  have h4 := hM _ _ (h2.supported_probability_matrix h1.pos h1.ne) (h3.trans (by linarith))
  have := tensor_functional_ext_integral (φ := prime_tensor_functional C hℓ E p) (ψ := canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1))
    hs hp.2 p.1 (prime_tensor_value_le_section_value C hℓ p)
  exact abs_le.2 ⟨by linarith [le_abs_self M, neg_abs_le (configuration_measure Z.F s)],
    by linarith [le_abs_self (configuration_measure Z.F s), abs_nonneg M]⟩

def flat_tensor_of_configuration (Z : NormalizedConfigurationModel C.F) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) : FlatTensorRepresentation C.F I E where
  Φ := prime_tensor_functional C hℓ E
  kernel_eq_sum p _ := prime_tensor_total_weight C hℓ p
  prod_scaled_conjugates_eq_minpoly := prime_tensor_subset_weight C hℓ
  le := prime_tensor_value_le_section_value C hℓ
  bdd := theta_tensor_abs_bound C hℓ Z

open Classical in
def prime_measure_approximation (Z : NormalizedConfigurationModel C.F) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (ℓ : ℕ) : prime_measure_space_type indexed_three_by_three_matrix :=
  if h : ℓ.Prime then (flat_tensor_of_configuration C h Z I E).q else fun _ => 0

theorem normalized_configuration_parameter_eq (Z : NormalizedConfigurationModel C.F) :
    @prime_measure_approximation C Z I E ℓ = @FlatTensorRepresentation.q _ _ _ (flat_tensor_of_configuration C hℓ Z I E) := by
  delta prime_measure_approximation
  simp [hℓ]

theorem configuration_measure_finite_test (Z : NormalizedConfigurationModel C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    prime_matrix_family_condition I E (configuration_measure Z.F) P (prime_measure_approximation C Z I E) := by
  intro ρ κ _ _ _ s hs ε hε
  beta_reduce
  let ψ := fun ℓ => if h : Nat.Prime ℓ then prime_tensor_functional C h E else prime_tensor_functional C Nat.prime_two E
  have hq : ∀ ℓ ∈ P, Tendsto (fun p => theta_tensor_bound (ψ ℓ p) s I p.2 p.1) pair_ultrafilter
      (𝓝 (prime_measure_approximation C Z I E ℓ s)) := fun ℓ h => by
    rw [normalized_configuration_parameter_eq C (hP ℓ h)]
    simpa [ψ, dif_pos (hP ℓ h), flat_tensor_of_configuration] using (flat_tensor_of_configuration C (hP ℓ h) Z I E).tendsto_normalized_gap_expression hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 := theta_tensor_limit_eq_zero (Z.link s I E hs)
    obtain ⟨h1, h2⟩ := supported_stochastic_matrix_zero (s := s) (J := configuration_measure Z.F) fun β =>
      (theta_tensor_limit_eq_zero (Z.link _ I E (normalized_gap_basis_reweight hs β))).trans h0.symm
    refine ⟨0, 0, h2, h1, ?_⟩
    refine (sum_eq_zero fun ℓ h => ?_).trans_le (by simp [int_real_matrix_pairing, hε.le])
    simp [theta_tensor_limit_eq_zero (hq ℓ h), h0]
  obtain ⟨K, hK⟩ := prime_tensor_family_estimate C Z hs hP ψ fun ℓ h => dif_pos (hP ℓ h)
  obtain ⟨f, hf⟩ := hK.choice
  obtain ⟨w, hw, h_loc_20222, hc⟩ := exists_pairwise_disjoint_prime_sets (π := fun p => (f p).2.2) C.F hs
    (fun p => canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)) (fun _ _ _ _ _ _ => le_rfl) (configuration_measure Z.F)
    (fun β => (Z.link _ I E (normalized_gap_basis_reweight hs β)).mono_left pair_ultrafilter_le_lifting)
    ((hf.filter_mono pair_ultrafilter_le_lifting).mono fun _ h => h.1)
  refine ⟨_, w, h_loc_20222, hw, ?_⟩
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum P fun ℓ h =>
    (((Z.link s I E hs).mono_left pair_ultrafilter_le_lifting).sub (hq ℓ h)).const_mul (Real.log ℓ))
    (hc.add (tendsto_const_div_fst K)) ((hf.filter_mono pair_ultrafilter_le_lifting).mono fun _ h => h.2)
  linarith

end Ari_102.FiniteConfigurations
