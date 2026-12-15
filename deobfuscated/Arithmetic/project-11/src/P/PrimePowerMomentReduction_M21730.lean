import P.ExistsPrimeSumParameters_M69332

noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone Ari_102.Pri_101.PrimeResidues_6

open Classical in
def normalized_moment_condition_3 {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      PrimeLocalAnalysis.NormalizedMomentBounds (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
  ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' →
      PrimeLocalAnalysis.specialize_at_vanishing_parameter ((Real.log J)⁻¹ ^ 2) l ≤ PrimeLocalAnalysis.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        PrimeLocalAnalysis.NormalizedMomentBounds (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').normalized_moment_condition_1 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : characteristic_locus → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J →
        PrimeLocalAnalysis.locus_weight_bound J z L →
        ∃ (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ), A.type_a_weight_parity_condition y ∧ y.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * PrimeLocalAnalysis.lo ((Real.log J)⁻¹ ^ 2) l *
            PrimeLocalAnalysis.det_scaled_evaluations_eq_smul ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (reduction_of_canonical_height_hypotheses.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ reduction_of_canonical_height_hypotheses → ∀ (E : characteristic_locus → ZMod ((p : ℕ) ^ n)) (I : Finset prime_measure_index),
            siegel_uniformization_1 E → RelationTerm.power_series_evaluation_condition (Setoid.ker E) I → RelationTerm.power_series_evaluation_condition (Setoid.ker L) I →
            PrimeLocalAnalysis.finite_event_weight I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.map_105 p y)
                ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem SubspaceScaleData.prime_power_moment_reduction {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ)
    (hd : d.UniformBoxBounds c₀) (blo_104 : PrimeSumParameters_2 n b C c₀ J (Real.log J))
    (hL : normalized_moment_condition_3 d (fun p _ _ _ 𝒥 => Pri_101.moment_admissibility (p := p) 𝒥) n 10 2 b C J) :
    ∃ W : SubspaceScaleData d n, W.scale = J ∧ W.index_2 = b ∧ W.prime_index = C ∧
      W.combined_degree_bound_4 = c₀ := by
  classical
  have ht : (20 : ℝ) ≤ Real.log J :=
    (le_add_of_nonneg_left (by positivity)).trans blo_104.parameter_bounds_1.2.1
  have hb : 2 ≤ b := le_trans (by norm_num) blo_104.twenty_le_base
  obtain ⟨hη, complex_coordinates⟩ := weight_pairing_bounds (by linarith : (3 : ℝ) ≤ Real.log J)
  have hθ : (1 : ℝ) / 2 < 1 := by norm_num
  have h_lt_31 : 3 * weight_pairing_of_twisted_conjugacy J < 1 - 1 / 2 := by
    have : weight_pairing_of_twisted_conjugacy J ≤ 1 / 400 := by
      rw [weight_pairing_of_twisted_conjugacy, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hpos : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy J) (Real.log J ^ b)
  have mem := evaluation_index_bounds le_rfl hθ hη complex_coordinates hpos
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hpos).trans_le (mem l hl).1
  obtain ⟨𝒥, h_arg_1708, lifts⟩ := hL Λ (fun l hl => ⟨(mem l hl).1,
    (le_mul_of_one_le_right (pos l hl).le (by linarith)).trans (mem l hl).2⟩)
    (specialization_le_lower_endpoint le_rfl hη complex_coordinates hpos)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith [blo_104.twenty_le_index]) (by norm_num)
    nlinarith [blo_104.scale_pow_le_3, blo_104.twenty_le_index]
  choose ζ' extend_valuation_transfer using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    spectrum_bound_of_card_le (h_arg_1708 P h.1 h.2).2 hη.le (finite_evaluation_bound_nonempty le_rfl hθ hη complex_coordinates hpos h_lt_31)
      (evaluation_sets_subset le_rfl hθ hη complex_coordinates low (high.trans h.1)) (card_mul_weight_le_two le_rfl hθ hη complex_coordinates)
      (lam := scale_index_1 b J) fun l hl => (mem l hl).2.trans pow_le_majorant
  let ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tendsto_centered_value_log (𝒥 P h.1 h.2) else fun _ _ => 0
  let ξ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have residue_weight_bounds_2 : PrimeSumParameters_1 d b C J Λ ζ := by
    refine ⟨by linarith, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
      (evaluation_card_le le_rfl hθ hη complex_coordinates).trans_eq ?_, 𝒥, fun P h h' => ⟨(h_arg_1708 P h h').1, ?_⟩, lifts⟩
    · rw [weight_pairing_of_twisted_conjugacy, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩
  refine ⟨⟨b, C, c₀, J, hd, blo_104, ζ, ξ, residue_weight_bounds_2, fun P h h' => ?_⟩, rfl, rfl, rfl, rfl⟩
  exact (extend_valuation_transfer P ⟨h, h'⟩).congr (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)
    (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)

end ExplicitBounds_1
