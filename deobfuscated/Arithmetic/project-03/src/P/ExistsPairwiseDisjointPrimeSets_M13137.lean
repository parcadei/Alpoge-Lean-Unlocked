module

public import P.EventualGaloisOfTranscendenceBasis_M17822

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegralPairing
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}

theorem NonvanishingThetaIndex.tensor_functional_lower_bound [Nonempty ρ] {φ : BoundedTensorFunctional (real_matrix_index E)} {j n : ℕ} {L K : ℝ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}
    (h : NonvanishingThetaIndex φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ theta_tensor_bound φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ tensor_functional_estimate φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exists_supported_transport_of_weight_ne_zero h.ne
  have h1 := (hπ.supported_probability_matrix h.pos h.ne).weighted_column_sum_le_abs s.β
  simp only [hπ.sum_transport_eq_left_frequency] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (tensor_functional_estimate φ s I j L n τ + ∑ i, left_exponent_1 τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem theta_configuration_estimate (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → rational_configuration_weight_1 s I E j n τ ≠ 0 → SupportedTransportMatrix s.v τ π →
    tensor_functional_estimate (canonical_tensor_functional F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - matrix_size (eventual_galois_of_transcendence_basis π n)) := by
  classical
  obtain ⟨K, hK⟩ := rational_configuration_log_bound hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tensor_functional_estimate, hπ.transport_entropy_eq_right_entropy, sub_le_iff_le_add, div_le_iff₀' hn', section_value_1]
  linarith [hK F j n L τ hj hL hn h0]

theorem exists_pairwise_disjoint_prime_sets [Nonempty ρ] (F : Flat) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (Φ : ℕ × ℕ → BoundedTensorFunctional (real_matrix_index E))
    (hΦ : ∀ p {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (is_term_eval_section T (planar_configuration E p.2 p.1)))
    (J : prime_measure_space_type indexed_three_by_three_matrix)
    (blo_104 : ∀ β, Tendsto (fun p => theta_tensor_bound (Φ p) (s.reweight_theta_relations β) I p.2 p.1) pair_ultrafilter (𝓝 (J (s.reweight_theta_relations β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → real_matrix_index E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in pair_ultrafilter, NonvanishingThetaIndex (Φ p) s I p.2 p.1 (n p) (τ p) ∧ SupportedTransportMatrix s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, SupportedStochasticMatrix s.v (fun i => ∑ r, w r i) w ∧ shifted_theta_relation_condition J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (int_real_matrix_pairing s.v (eventual_galois_of_transcendence_basis (π p) (n p)) - matrix_size (eventual_galois_of_transcendence_basis (π p) (n p)))) pair_ultrafilter
        (𝓝 (int_real_matrix_pairing s.v w)) := by
  obtain ⟨K, hK⟩ := theta_configuration_estimate hs
  have hJs : Tendsto (fun p => theta_tensor_bound (Φ p) s I p.2 p.1) pair_ultrafilter (𝓝 (J s)) := blo_104 s.β
  obtain ⟨w, hw, hcol, h_loc_3226⟩ := exists_supported_stochastic_matrix (v := s.v) pair_ultrafilter (π := fun p => eventual_galois_of_transcendence_basis (π p) (n p))
    (tendsto_model_first_at_top.mono_left pair_ultrafilter_le_lifting) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, pair_ultrafilter_le_lifting (eventually_scale_and_card_le (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hei_109
      refine ⟨hπ.supported_probability_matrix ht.pos ht.ne, ?_⟩
      have h1 := ht.tensor_functional_lower_bound (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : tensor_functional_estimate (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          tensor_functional_estimate (canonical_tensor_functional F.toMonotoneTensorFunctional (planar_configuration E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (integral_weighted_fibre_sum _ (integral_centered_log_value s p.2) (n p) (τ p)) ht.ne
        simp only [tensor_functional_estimate, section_value_1]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, h_loc_3226⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((tendsto_const_div_fst 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (blo_104 β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := tensor_functional_weighted_bound (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.sum_transport_eq_left_frequency, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem exists_nonvanishing_theta_index [Nonempty ρ] (C : ClosedFlatFamily) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ theta_tensor_bound (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L →
      ∃ n τ π, NonvanishingThetaIndex (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L n τ ∧ SupportedTransportMatrix s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → BoundedTensorFunctional (real_matrix_index E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (real_matrix_index E → Fin n → matrix_family_index ρ κ I j) → ℚ,
            (ψ ℓ).val T = tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ (Flat.half_support_integral (planar_configuration E j L)) T (planar_configuration E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (theta_tensor_bound (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L - theta_tensor_bound (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (int_real_matrix_pairing s.v (eventual_galois_of_transcendence_basis π n) - matrix_size (eventual_galois_of_transcendence_basis π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := configuration_weight_inequality C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL hei_109 => ?_⟩
  have h_lt_325 : 0 < L := by linarith
  obtain ⟨n, τ, ht, exh_100⟩ := exists_large_nonvanishing_theta_index (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) hs hj h_lt_325 K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have shear_error_le_max := ht.tensor_functional_lower_bound (by linarith) hei_109
  rw [tensor_functional_estimate, le_sub_iff_add_le, le_div_iff₀' hn, section_value_1] at shear_error_le_max
  obtain ⟨π, h1, h2, h3, h_loc_20176⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : SupportedTransportMatrix s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := rational_configuration_weight_1 s I E j n τ
  have bounded_field_representation_one (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      theta_tensor_bound (canonical_tensor_functional C.F.toMonotoneTensorFunctional (planar_configuration E j L)) s I j L - theta_tensor_bound (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (is_term_eval_section x (planar_configuration E j L)) -
          tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ (Flat.half_support_integral (planar_configuration E j L)) x (planar_configuration E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ theta_tensor_bound (ψ ℓ) s I j L := tensor_functional_weighted_bound (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [tensor_functional_estimate, section_value_1, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((h_loc_20176 P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right exh_100 _) _)
    (c := n * (int_real_matrix_pairing s.v (eventual_galois_of_transcendence_basis π n) - matrix_size (eventual_galois_of_transcendence_basis π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.transport_entropy_eq_right_entropy]
      simp only [int_real_matrix_pairing, eventual_galois_of_transcendence_basis]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (bounded_field_representation_one ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end Ari_102.FiniteConfigurations.IntegralPairing
