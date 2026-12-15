module

public import P.EventualGaloisOfTranscendenceBasis_M17822

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegralPairing
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}

theorem NonvanishingThetaIndex.tensor_functional_lower_bound [Nonempty ρ] {φ : BoundedTensorFunctional (real_matrix_index E)} {j n : ℕ} {L K : ℝ}
    {τ : real_matrix_index E → κ ⊕ ρ → ℕ}
    (h : NonvanishingThetaIndex φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ theta_tensor_bound φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ tensor_functional_estimate φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exists_supported_transport_of_weight_ne_zero h.ne
  have hβ := (hπ.supported_probability_matrix h.pos h.ne).weighted_column_sum_le_abs s.β
  simp only [hπ.sum_transport_eq_left_frequency] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ tensor_functional_estimate φ s I j L n τ + ∑ i, left_exponent_1 τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

theorem theta_configuration_estimate (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) :
    ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → rational_configuration_weight_1 s I E j n τ ≠ 0 → SupportedTransportMatrix s.v τ π →
    tensor_functional_estimate (canonical_tensor_functional F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - matrix_size (eventual_galois_of_transcendence_basis π n)) := by
  classical
  obtain ⟨K, hK⟩ := rational_configuration_log_bound hs
  refine ⟨K, fun F j n L τ π hj hL hn h hπ => ?_⟩
  rw [tensor_functional_estimate, section_value_1, hπ.transport_entropy_eq_right_entropy, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.2 hn)]
  linarith [hK F j n L τ hj hL hn h]

theorem exists_pairwise_disjoint_prime_sets [Nonempty ρ] (F : Flat) (hs : s.theta_value_entry_nonvanishing (Local_1 I E))
    (Φ : ℕ × ℕ → BoundedTensorFunctional (real_matrix_index E))
    (hΦ : ∀ p {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (is_term_eval_section T (planar_configuration E p.2 p.1)))
    (J : prime_measure_space_type indexed_three_by_three_matrix)
    (blo_104 : ∀ β, Tendsto (fun p => theta_tensor_bound (Φ p) (s.reweight_theta_relations β) I p.2 p.1) pair_ultrafilter (𝓝 (J (s.reweight_theta_relations β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → real_matrix_index E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in pair_ultrafilter, NonvanishingThetaIndex (Φ p) s I p.2 p.1 (n p) (τ p) ∧ SupportedTransportMatrix s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, SupportedStochasticMatrix s.v (fun i => ∑ r, w r i) w ∧ shifted_theta_relation_condition J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (int_real_matrix_pairing s.v (eventual_galois_of_transcendence_basis (π p) (n p)) -
        matrix_size (eventual_galois_of_transcendence_basis (π p) (n p)))) pair_ultrafilter
        (𝓝 (int_real_matrix_pairing s.v w)) := by
  classical
  obtain ⟨K, hK⟩ := theta_configuration_estimate hs
  have hs0 : Tendsto (fun p => theta_tensor_bound (Φ p) s I p.2 p.1) pair_ultrafilter (𝓝 (J s)) := blo_104 s.β
  have exi_115 : ∀ᶠ p in pair_ultrafilter, SupportedProbabilityMatrix s.v (eventual_galois_of_transcendence_basis (π p) (n p)) ∧ (p.1 : ℝ) *
      (Real.log (Fintype.card ρ) - matrix_size (eventual_galois_of_transcendence_basis (π p) (n p))) ≤
        K + |1 - J s| + ∑ i, |s.β i| + 1 := by
    filter_upwards [h, pair_ultrafilter_le_lifting (eventually_scale_and_card_le (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ h_prime_5
    have h1 := ht.tensor_functional_lower_bound (K := |1 - J s|) (by linarith) (by linarith [le_abs_self (1 - J s)])
    rw [abs_abs] at h1
    exact ⟨hπ.supported_probability_matrix ht.pos ht.ne, by linarith [h1.trans (le_trans (by
      unfold tensor_functional_estimate; gcongr; exact hΦ p _ (integral_weighted_fibre_sum _ (integral_centered_log_value s p.2) _ _) ht.ne)
      (hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ))]⟩
  obtain ⟨w, hw, hcol, h_loc_3226⟩ := exists_supported_stochastic_matrix pair_ultrafilter (tendsto_model_first_at_top.mono_left pair_ultrafilter_le_lifting) exi_115
  refine ⟨w, hw, fun β => ?_, h_loc_3226⟩
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    (tendsto_const_div_fst (Fintype.card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (blo_104 β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp only [hπ.sum_transport_eq_left_frequency, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith [tensor_functional_weighted_bound (Φ p) s p.1 ht.pos ht.ne β, ht.top, mul_one_div (Fintype.card ρ : ℝ) p.1]

theorem exists_nonvanishing_theta_index [Nonempty ρ] (C : ClosedFlatFamily) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L →
      -K₀ ≤ theta_tensor_bound (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L →
      ∃ n τ π, NonvanishingThetaIndex (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L n τ ∧ SupportedTransportMatrix s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → BoundedTensorFunctional (real_matrix_index E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (real_matrix_index E → Fin n → matrix_family_index ρ κ I j) → ℚ,
            (ψ ℓ).val T = tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ (Flat.half_support_integral (planar_configuration E j L)) T (planar_configuration E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (theta_tensor_bound (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L -
            theta_tensor_bound (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (int_real_matrix_pairing s.v (eventual_galois_of_transcendence_basis π n) - matrix_size (eventual_galois_of_transcendence_basis π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := configuration_weight_inequality C hs
  refine ⟨1 + K * (|K₀| + ∑ i, |s.β i| + 2), fun j L hj hL h0 => ?_⟩
  obtain ⟨n, τ, ht, exh_100⟩ := exists_large_nonvanishing_theta_index (L := L) (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) hs hj
    (by linarith) K
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 ht.pos
  have hD := ht.tensor_functional_lower_bound (by linarith) h0
  rw [tensor_functional_estimate, section_value_1, le_sub_iff_add_le, le_div_iff₀ hn] at hD
  obtain ⟨π, hsupp, height_bihomogeneous_le, hcol, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  have hπ : SupportedTransportMatrix s.v τ π := ⟨hsupp, height_bihomogeneous_le, hcol⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  specialize hd P hP
  rw [← hπ.transport_entropy_eq_right_entropy] at hd
  change _ ≤ n * (int_real_matrix_pairing s.v (eventual_galois_of_transcendence_basis π n) - matrix_size (eventual_galois_of_transcendence_basis π n)) + _ + _ at hd
  have hper : ∀ ℓ ∈ P, Real.log ℓ * (theta_tensor_bound (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L -
      theta_tensor_bound (ψ ℓ) s I j L) ≤
      Fintype.card ρ / n * (Real.log ℓ * (C.F.val (is_term_eval_section (rational_configuration_weight_1 s I E j n τ) (planar_configuration E j L)) -
        tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ (Flat.half_support_integral (planar_configuration E j L)) (rational_configuration_weight_1 s I E j n τ) (planar_configuration E j L))) +
        Fintype.card ρ / L * Real.log ℓ := by
    intro ℓ hℓ
    have h1 : _ ≤ theta_tensor_bound (ψ ℓ) s I j L := tensor_functional_weighted_bound (ψ ℓ) s L ht.pos ht.ne s.β
    calc _ ≤ Real.log ℓ * (Fintype.card ρ *
          (tensor_functional_estimate (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L n τ -
          tensor_functional_estimate (ψ ℓ) s I j L n τ + 1 / L)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.top]) (Real.log_natCast_nonneg ℓ)
      _ = _ := by simp only [tensor_functional_estimate, section_value_1, hψ ℓ hℓ]; ring
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  calc _ ≤ _ := hsum
    _ ≤ Fintype.card ρ / n * (n * (int_real_matrix_pairing s.v (eventual_galois_of_transcendence_basis π n) - matrix_size (eventual_galois_of_transcendence_basis π n)) + n / L +
          K * (n * (|K₀| + ∑ i, |s.β i| + 1) + n) / L) +
          Fintype.card ρ / L * ∑ ℓ ∈ P, Real.log ℓ := by
      gcongr; linarith
    _ = _ := by field_simp; ring

end Ari_102.FiniteConfigurations.IntegralPairing
