module

public import P.UniformCriterionOfAvoidance_M41175
public import P.GeodesicFunctionalEstimate_M40626
public import P.CoeWeightEq_M84941

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
open MetricCone AverageEstimates

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}

structure DiscreteScaleBounds (d : SubspaceDegree A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.exists_rational_intertwiner_of_weight_vanishing 16
  high : (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ R + 3 * s.lam * s.t + s.inu_100 16
  fin : A.type_a_weight_parity_condition z₀
  relation_term_weight : scale_radius_condition z₀ (s.exists_rational_intertwiner_of_weight_vanishing 16) (r * s.exists_rational_intertwiner_of_weight_vanishing 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * s.inu_100 16
  mab_100 : dist z₀ (y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • G) ≤ 3 * s.inu_100 16
  red : hol_101 (s.inu_100 16) fun p : TupleClosureAxioms C₀ s.J =>
    dist (A.map_105 p.1 z₀) (A.map_105 p.1 y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 G) ≤ 3 * s.inu_100 16

theorem IsRat.radius_nonneg_of_is_rat {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R :=
  (matrix_norm_nonneg y).trans (h.range.exists_uniform_weight_power_bound A.mass).1

theorem eventually_exists_uniform_filtration_bound (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C₁ : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, DiscreteScaleBounds d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', box⟩ := eventually_exists_rat_combination hA h₀ 16
  refine ⟨c + C' + 2, ?_⟩
  filter_upwards [box, eval_threshold_atom 5, aeval_bind_of_aeval_eq 2 1, eventually_le_scale_parameter 4, eventually_mul_pow_le_scale 2 (c + 1), eventually_le_scale 1, eventually_pos_and_antitone]
    with s box ht hl h_arg_13924 blo_104 hJ₁ anti y G R D hy hG hR hD
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := twisted_pairing_le (zero_le_one.trans l₁) (by linarith)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have finite_index_family_1 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) * (s.t + 1) ≤ 2 * s.lam * (s.t + 1) := by gcongr
  have mem_of_coordinate_extension : 2 * s.lam * (s.t + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * (s.t + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, mab_100, red⟩ := box y _ R _ D _ hy (hG.smul hA (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam)) (hR.trans (exists_uniform_valuation_bound_of_is_algebraic (by norm_num)))
    (range.trans (mem_of_coordinate_extension.trans (exists_uniform_valuation_bound_of_is_algebraic (by norm_num)))) (hD.trans finite_index_family_1) (height.trans (blo_104.trans finite_index_family_1))
  have pos : 0 < s.inu_100 16 := anti.2.2.1 16
  have one : s.inu_100 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.radius_nonneg_of_is_rat hy
  have top : 0 ≤ R + 3 * s.lam * s.t := by positivity
  set r := ⌈(R + 3 * s.lam * s.t) / s.inu_100 16⌉₊
  have low : R + 3 * s.lam * s.t ≤ r * s.inu_100 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.inu_100 16 ≤ R + 3 * s.lam * s.t + s.inu_100 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, relation_term_weight, ht', derivation_eq_on_transcendence_basis, mean⟩ := hw.modular_transition hA pos (R' := r * s.inu_100 16) (by nlinarith)
  rw [← coe_weight_eq (zero_le_one.trans l₁)] at low relation_term_weight
  refine ⟨r, z₀, low, (coe_weight_eq (zero_le_one.trans l₁) 16).symm ▸ high, fin, relation_term_weight, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [exists_uniform_valuation_bound_of_is_algebraic (show c + 1 ≤ c + C' + 1 by omega), exists_uniform_valuation_bound_of_is_algebraic (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • G)]
  · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2] at hp
    linarith [dist_triangle (A.map_105 p.1 z₀) (A.map_105 p.1 w) (A.map_105 p.1 y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 G),
      dist_map_to_residue_field_le p.1 z₀ w]

theorem residue_coordinate_scale_bound (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.scale_cutoff_1 C₀ + 1) → residue_coordinate_space) (σ : Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)), A.type_a_weight_parity_condition z₀ →
    scale_radius_condition z₀ (s.exists_rational_intertwiner_of_weight_vanishing 16) (r * s.exists_rational_intertwiner_of_weight_vanishing 16) → (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (field_sample_point ℚ ∘ σ) →
    A.type_a_weight_parity_condition (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    hol_101 (s.inu_100 21) fun p : TupleClosureAxioms C₀ s.J => Function.Injective (field_sample_point (prime_field_alg_closure p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : prime_field_alg_closure p.1) ≠ field_sample_point _ (σ v)) →
      dist (A.map_105 p.1 (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => g i • z₀) σ x))
        (paired_integral_term (A.res p.1).mass (field_sample_point _) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => g i • A.map_105 p.1 z₀) σ x) ≤ s.inu_100 21 := by
  filter_upwards [eventually_tuple_exception_bound hA h₀ 21, eventually_scale_cutoff_bounds h₀, eventually_le_scale_parameter 2, eventually_le_scale_parameter (4 * C), eventually_mul_pow_le_scale 1 16, eventually_le_scale 1, eventually_pos_and_antitone]
    with s fib sizes hl hC blo_104 hJ₁ anti r z₀ g σ fin relation_term_weight hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.exists_rational_intertwiner_of_weight_vanishing 16 := by rw [← NNReal.coe_pos, coe_weight_eq l₀.le]; exact anti.2.2.1 16
  have one : (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) ≤ 1 := by rw [coe_weight_eq l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨arithmetic_matrix_domain_of_action, ht⟩ := paired_integral_constraints g hA pos fin relation_term_weight h
  refine ⟨arithmetic_matrix_domain_of_action, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.exists_rational_intertwiner_of_weight_vanishing 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := scaled_sum_residual_independence g (σ := σ) hA pos fin relation_term_weight
  obtain ⟨E, hE, hH, hg⟩ := exists_weighted_modular_tuple h h₁
  have arithmetic_compatibility_of_three_comparisons : E.arithmetic_compatibility_of_three_comparisons = 2 * r := by simp [hE, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, weighted_transform_data_1]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) * s.lam ^ 16 = 1 := by rw [coe_weight_eq l₀.le]; exact inverse_scale_add_mul_pow l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (scaled_pair_transform_estimate g p.1 h h' hE hg hp x hx).trans ?_
  · rw [arithmetic_compatibility_of_three_comparisons, pow_succ']
    push_cast
    gcongr
  · rw [arithmetic_compatibility_of_three_comparisons, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one

theorem even_moment_orbit_estimate {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι] {W : NormalizedMeasureAction K} (ν : ι → K)
    (ϑ : ℝ≥0) (r : ℕ) (g : ι → residue_coordinate_space) (z₀ : W.M.F) (σ : Fin (2 * r) → ι) :
    let ξ := paired_integral_term W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      isi_100 z₀ ^ 2 - isi_100 (ξ 0) ^ 2 + 2 * (isi_100 (ξ 0) ^ 2 - 𝔼 i, matrix_family_bilinear_form (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have term : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 = isi_100 z₀ ^ 2 + isi_100 (ξ 0) ^ 2 - 2 * matrix_family_bilinear_form (g i • z₀) (ξ (ν i)) :=
    fun i => by rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq (g i • z₀), bilinear_form_smul_invariant_1, pairing_self_eq_norm_sq, paired_integral_norm_independent W.mass σ (ν i) 0]
  simp only [term, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  ring

theorem multiplicative_character_specialization (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1) {g : ℕ → residue_coordinate_space}
    (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F) (coordinate_values : prime_field_alg_closure P → (A.res P).M.F)
    (c : Fin k → prime_field_alg_closure P) {δ : ℝ} (h : ∀ x : ℕ, (∀ v, (x : prime_field_alg_closure P) ≠ c v) → dist (A.map_105 P (ξ x)) (coordinate_values x) ≤ δ) :
    dist (g P • A.map_105 P z₀) (A.map_105 P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (field_sample_point ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', off, e, sum⟩ := exists_small_pair_avoiding_residues (K := prime_field_alg_closure P) P P.2.pos hk hm c
    fun i => dist (g (i + 1) • z₀) (ξ (field_sample_point ℚ i))
  have sta_101 : (((i' : ℕ) + 1 : ℕ) : prime_field_alg_closure P) = (((i : ℕ) + 1 : ℕ) : prime_field_alg_closure P) := by
    rw [e, add_right_comm, Nat.cast_add _ (P : ℕ), CharP.cast_eq_zero (prime_field_alg_closure P) P, add_zero]
  have h₁ : dist (A.map_105 P (ξ (field_sample_point ℚ i))) (coordinate_values _) ≤ δ := h _ off
  have h₂ : dist (A.map_105 P (ξ (field_sample_point ℚ i'))) (coordinate_values _) ≤ δ := h _ (sta_101 ▸ off)
  have d₁ := dist_map_to_residue_field_le P (ξ (field_sample_point ℚ i)) (g (i + 1) • z₀)
  have d₂ := dist_map_to_residue_field_le P (g (i' + 1) • z₀) (ξ (field_sample_point ℚ i'))
  have shift : dist (g (i' + 1) • A.map_105 P z₀) (g (i + 1) • A.map_105 P z₀) = dist (g P • A.map_105 P z₀) (A.map_105 P z₀) := by
    rw [e, add_right_comm, hg, mul_smul, _root_.dist_smul]
  rw [sta_101] at h₂
  rw [map_to_residue_field_smul, dist_comm (ξ _)] at d₁
  rw [map_to_residue_field_smul] at d₂
  have t₁ := dist_triangle4 (g (i' + 1) • A.map_105 P z₀) (A.map_105 P (ξ (field_sample_point ℚ i'))) (coordinate_values ((i : ℕ) + 1 : ℕ))
    (g (i + 1) • A.map_105 P z₀)
  have t₂ := dist_triangle_left (coordinate_values ((i : ℕ) + 1 : ℕ)) (g (i + 1) • A.map_105 P z₀) (A.map_105 P (ξ (field_sample_point ℚ i)))
  linarith

end Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
