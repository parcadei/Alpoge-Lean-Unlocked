module

public import P.UniformCriterionOfAvoidance_M81181
public import P.GeodesicFunctionalEstimate_M40626
public import P.CoeWeightEq_M49124

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (IsRat hol_101 eventually_pos_and_antitone eventually_scale_bounds eval_threshold_atom paired_integral_norm_independent)
export _root_.Ari_102.PrimeLocalAnalysis (paired_integrals_unit eventually_exists_rat_combination eventually_tuple_exception_bound dist_map_to_residue_field_le)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IsRat
export _root_.Ari_102.PrimeLocalAnalysis.IsRat (modular_transition)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IsRat
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
export _root_.Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep (exists_small_pair_avoiding_residues)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
open MetricCone AverageEstimates

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}

structure DiscreteScaleBounds (d : SubspaceDegree A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ)
    (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.exists_rational_intertwiner_of_weight_vanishing 16
  high : (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ R + 3 * s.lam * s.t + s.inu_100 16
  fin : A.type_a_weight_parity_condition z₀
  relation_term_weight : scale_radius_condition z₀ (s.exists_rational_intertwiner_of_weight_vanishing 16) (r * s.exists_rational_intertwiner_of_weight_vanishing 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * s.inu_100 16
  mab_100 : dist z₀ (y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • G) ≤ 3 * s.inu_100 16
  red : hol_101 (s.inu_100 16) fun p : TupleClosureAxioms C₀ s.J =>
    dist (A.map_105 p.1 z₀) (A.map_105 p.1 y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 G) ≤ 3 * s.inu_100 16

theorem IsRat.radius_nonneg_of_is_rat {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R := by
  by_contra hR
  have h₁ : Con_101.val (⊤ : A.M.Sub Unit) = 1 := paired_integrals_unit A
  rw [h.range.1.symm.trans (h.range.2 _ (by linarith)), CompleteValuedLattice.val_bot] at h₁
  exact zero_ne_one h₁

theorem eventually_exists_uniform_filtration_bound (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C₁ : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, DiscreteScaleBounds d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', hC'⟩ := eventually_exists_rat_combination hA h₀ (c + 16)
  refine ⟨c + C' + 3, ?_⟩
  filter_upwards [hC', eventually_scale_bounds, eval_threshold_atom 4, eventually_le_scale_parameter 4, eventually_pos_and_antitone, eventually_mul_pow_le_scale 1 (c + 2)]
    with s height_bound_scaled_monomial hp ht hl hti blo_104
  intro y G R D hy hG hR hD
  have hN := twisted_pairing_le (s := s) (by linarith) (by linarith)
  have hT := hti.2.2.1 16
  have pol_110 : s.inu_100 16 ≤ 1 := by simpa [Sc.inu_100] using hti.2.2.2 (Nat.zero_le 16)
  have hlo_118 := IsRat.radius_nonneg_of_is_rat hy
  have h0 : (0 : ℝ) ≤ s.lam := by linarith
  have ten_101 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ (by linarith)
  have hc := pow_nonneg h0 c
  have e₁ : nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * (s.t + 1) ≤ s.lam ^ 3 := by
    nlinarith [mul_le_mul hN (show s.t + 1 ≤ 2 * s.lam by linarith) (by linarith) (by linarith)]
  have e₂ : nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * s.lam ^ c ≤ s.lam ^ (c + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hN hc, mul_le_mul_of_nonneg_right hl hc,
      pow_add s.lam c 2]
  have complex_real_data := le_self_pow₀ (by linarith : 1 ≤ s.J) (show 3 ≠ 0 by norm_num)
  obtain ⟨u, hu, hdu, h_loc_22551⟩ := height_bound_scaled_monomial y _ R _ D _ hy (hG.smul hA _) (hR.trans (ten_101 (by omega)))
    (e₁.trans (ten_101 (by omega))) (hD.trans complex_real_data) ((e₂.trans (by simpa using blo_104)).trans complex_real_data)
  have hx : 0 ≤ (R + 3 * s.lam * s.t) / s.inu_100 16 := div_nonneg (by nlinarith) hT.le
  have height_linear_forms_le := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx) hT
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at height_linear_forms_le
  have hei_109 := (div_le_iff₀ hT).1 (Nat.le_ceil ((R + 3 * s.lam * s.t) / s.inu_100 16))
  generalize ⌈(R + 3 * s.lam * s.t) / s.inu_100 16⌉₊ = r at height_linear_forms_le hei_109
  obtain ⟨z₀, hfin, h_loc_2841, hDz, h_lt_573, h_loc_21451⟩ := IsRat.modular_transition hA hu hT (R' := r * s.inu_100 16) (by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ s.t + 1),
      mul_le_mul_of_nonneg_left ht h0])
  have h_loc_3150 := coe_weight_eq (s := s) (by linarith) 16
  have h_lt_382 := hti.2.2.2 (show 16 ≤ c + 16 by omega)
  refine ⟨r, z₀, by rwa [h_loc_3150], by rw [h_loc_3150]; exact height_linear_forms_le.le, hfin, by rwa [h_loc_3150], ?_, h_loc_21451,
    (dist_triangle _ u _).trans (by linarith), h_loc_22551.mono h_lt_382 fun p hq => ?_⟩
  · nlinarith [ten_101 (show c + 2 ≤ c + C' + 2 by omega), ten_101 (show C' ≤ c + C' + 2 by omega),
      pow_succ s.lam (c + C' + 2), mul_le_mul_of_nonneg_right hl (pow_nonneg h0 (c + C' + 2))]
  · rw [show A.map_105 p.1 (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • G) = nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 G from
      Mri_100.filtration_map_smul_1 ..] at hq
    linarith [dist_map_to_residue_field_le p.1 z₀ u, dist_triangle (A.map_105 p.1 z₀) (A.map_105 p.1 u)
      (A.map_105 p.1 y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 G)]

theorem residue_coordinate_scale_bound (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.scale_cutoff_1 C₀ + 1) → residue_coordinate_space) (σ : Fin (2 * r) → Fin (s.scale_cutoff_1 C₀ + 1)), A.type_a_weight_parity_condition z₀ →
    scale_radius_condition z₀ (s.exists_rational_intertwiner_of_weight_vanishing 16) (r * s.exists_rational_intertwiner_of_weight_vanishing 16) → (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (field_sample_point ℚ ∘ σ) →
    A.type_a_weight_parity_condition (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    hol_101 (s.inu_100 21) fun p : TupleClosureAxioms C₀ s.J => Function.Injective (field_sample_point (prime_field_alg_closure p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : prime_field_alg_closure p.1) ≠ field_sample_point _ (σ v)) →
      dist (A.map_105 p.1 (paired_integral_term A.mass (field_sample_point ℚ) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => g i • z₀) σ x))
        (paired_integral_term (A.res p.1).mass (field_sample_point _) (s.exists_rational_intertwiner_of_weight_vanishing 16) r (fun i => g i • A.map_105 p.1 z₀) σ x) ≤
          s.inu_100 21 := by
  filter_upwards [eventually_scale_cutoff_bounds h₀, eventually_tuple_exception_bound hA h₀ 21, eventually_scale_bounds, eventually_le_scale_parameter (4 * C), eventually_pos_and_antitone,
    eventually_mul_pow_le_scale 1 16] with s hs hlo_133 hp h_loc_22351 hti blo_104
  intro r z₀ g σ fin relation_term_weight hr hD hinj
  obtain ⟨h_loc_18927, exh_100, -, -⟩ := hs r hr
  have hl : 0 < s.lam := by linarith
  have h_loc_3150 := coe_weight_eq hl.le 16
  have hT : s.inu_100 16 * s.lam ^ 16 = 1 := by simpa [Sc.inu_100] using inverse_scale_add_mul_pow hl 0 16
  have adj_101 := (hti.2.2.1 16).le
  have pol_110 : s.inu_100 16 ≤ 1 := by simpa [Sc.inu_100] using hti.2.2.2 (Nat.zero_le 16)
  have theta_pos_1 : 0 < s.exists_rational_intertwiner_of_weight_vanishing 16 := by rw [← NNReal.coe_pos, h_loc_3150]; exact hti.2.2.1 16
  obtain ⟨hfin, h_loc_19869⟩ := paired_integral_constraints g hA theta_pos_1 fin relation_term_weight hinj
  refine ⟨hfin, h_loc_19869.trans ?_, ?_⟩
  · have h₁ : C * (2 * r) ^ 2 * Real.log (2 * (s.scale_cutoff_1 C₀ + 1) * (2 * r)) ≤
        C * (2 * s.lam ^ 20) ^ 2 * s.lam :=
      (mul_le_mul_of_nonneg_left exh_100 (mul_nonneg hA.nonneg (sq_nonneg _))).trans
        (by have := hA.nonneg; gcongr)
    rw [h_loc_3150]
    nlinarith [mul_le_mul_of_nonneg_left h₁ adj_101, congrArg (4 * C * s.lam ^ 25 * ·) hT,
      mul_le_mul_of_nonneg_right (h_loc_22351.trans (le_self_pow₀ (by linarith) (by norm_num : 17 ≠ 0)))
        (pow_pos hl 25).le]
  obtain ⟨hU, hsum⟩ := scaled_sum_residual_independence g (σ := σ) hA theta_pos_1 fin relation_term_weight
  obtain ⟨E, hE, hH, h_ne_zero_105⟩ := exists_weighted_modular_tuple hinj hU
  have h_loc_4634 : E.arithmetic_compatibility_of_three_comparisons = 2 * r := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hE, weighted_transform_data_1]
  refine (hlo_133 E ?_ ?_ ?_).mono le_rfl fun p hq h' x hx => ?_
  · rw [h_loc_4634]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ s.lam) (pow_pos hl 20).le,
      pow_succ s.lam 20]
  · rw [h_loc_4634, hH]; push_cast; exact exh_100.trans (le_self_pow₀ (by linarith) (by norm_num))
  · have e : ∑ v, d.D (E.z v) = s.lam ^ 16 * d.D z₀ := by
      rw [← hsum, ← mul_assoc, show s.lam ^ 16 * (s.exists_rational_intertwiner_of_weight_vanishing 16 : ℝ) = 1 by rw [h_loc_3150, mul_comm, hT],
        one_mul]; simp only [hE, weighted_transform_data_1]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hD (pow_pos hl 16).le, pow_le_pow_right₀
      (by linarith : 1 ≤ s.J) (show 3 ≤ 4 by norm_num), mul_le_mul_of_nonneg_right (one_mul
        (s.lam ^ 16) ▸ blo_104) (sq_nonneg s.J)]
  · exact (scaled_pair_transform_estimate g p.1 hinj h' hE h_ne_zero_105 hq x hx).trans
      (by rw [h_loc_3150]; exact mul_le_of_le_one_left (hti.2.2.1 21).le pol_110)

theorem even_moment_orbit_estimate {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι]
    {W : NormalizedMeasureAction K} (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (g : ι → residue_coordinate_space) (z₀ : W.M.F)
    (σ : Fin (2 * r) → ι) :
    let ξ := paired_integral_term W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      isi_100 z₀ ^ 2 - isi_100 (ξ 0) ^ 2 + 2 * (isi_100 (ξ 0) ^ 2 - 𝔼 i, matrix_family_bilinear_form (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have hd : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 =
      isi_100 z₀ ^ 2 + isi_100 (ξ 0) ^ 2 - 2 * matrix_family_bilinear_form (g i • z₀) (ξ (ν i)) := fun i => by
    rw [matrix_family_bilinear_form, paired_integral_norm_independent W.mass σ (ν i) 0, show isi_100 (g i • z₀) = isi_100 z₀ by
      rw [isi_100, isi_100, ← (isometry_smul W.M.F (g i)).dist_eq z₀ 0, pri_109]]; ring
  simp_rw [hd]
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring

theorem multiplicative_character_specialization (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1)
    {g : ℕ → residue_coordinate_space} (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F)
    (coordinate_values : prime_field_alg_closure P → (A.res P).M.F) (c : Fin k → prime_field_alg_closure P) {δ : ℝ}
    (h : ∀ x : ℕ, (∀ v, (x : prime_field_alg_closure P) ≠ c v) → dist (A.map_105 P (ξ x)) (coordinate_values x) ≤ δ) :
    dist (g P • A.map_105 P z₀) (A.map_105 P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (field_sample_point ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', hi, hi', hf⟩ := exists_small_pair_avoiding_residues (K := prime_field_alg_closure P) (P : ℕ) P.2.pos hk hm c
    fun j : Fin (m + 1) => dist (g (j + 1) • z₀) (ξ (field_sample_point ℚ j))
  have hx : field_sample_point (prime_field_alg_closure P) i' = field_sample_point (prime_field_alg_closure P) i := by
    simp only [field_sample_point]; push_cast [hi']; rw [CharP.cast_eq_zero (prime_field_alg_closure P) (P : ℕ)]; ring
  have e₁ : dist (A.map_105 P (ξ (field_sample_point ℚ i))) (coordinate_values (field_sample_point _ i)) ≤ δ := h _ hi
  have e₂ : dist (coordinate_values (field_sample_point _ i)) (A.map_105 P (ξ (field_sample_point ℚ i'))) ≤ δ := by
    rw [dist_comm, ← hx]; exact h _ (show ∀ v, field_sample_point (prime_field_alg_closure P) i' ≠ c v from hx ▸ hi)
  rw [dist_comm, ← (isometry_smul _ (g (i + 1))).dist_eq, ← mul_smul, ← hg, ← add_right_comm, ← hi',
    ← map_to_residue_field_smul, ← map_to_residue_field_smul]
  linarith [dist_triangle4 (A.map_105 P (g (i + 1) • z₀)) (A.map_105 P (ξ (field_sample_point ℚ i)))
    (A.map_105 P (ξ (field_sample_point ℚ i'))) (A.map_105 P (g (i' + 1) • z₀)),
    dist_triangle (A.map_105 P (ξ (field_sample_point ℚ i))) (coordinate_values (field_sample_point _ i)) (A.map_105 P (ξ (field_sample_point ℚ i'))),
    dist_map_to_residue_field_le P (g (i + 1) • z₀) (ξ (field_sample_point ℚ i)),
    dist_map_to_residue_field_le P (ξ (field_sample_point ℚ i')) (g (i' + 1) • z₀), dist_comm (ξ (field_sample_point ℚ i')) (g (i' + 1) • z₀)]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
