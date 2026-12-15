module
public import P.BilinearDifferenceLeNormMulDist_M33987
public import P.UniformFamilyCardEstimate_M48898
public import P.ExistsProjectiveChainExponent_M43376
public import P.ExistsSubsetShiftOfNormLe_M47292
public import P.ScaleYNonneg_M11952
public import P.AuxiliarySizeBoundsStep_M15658
public import P.ScaleErrorEstimate_M69316
public import P.ApproximationExponentLe_M83637
public import P.CharacteristicFamilyPostcomp_M47067
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.PrimePowerLiftConditionReindex_M74183
import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem finset_sum_zero {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (s : Finset σ) :
    prime_power_fiber_scaling_finset_sum s (fun _ => (0 : X)) = 0 := by
  unfold prime_power_fiber_scaling_finset_sum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, MetricCone.box_zero_eq_top]

namespace PrimeBoundParameters

theorem projective_chain_induction_estimate (hR : galois_number_field_condition_4) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc sc' : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (Lp : ℕ)
    (t : Tow_100 g Lp) (L : PrimeBoundParameters) (G₀ e₀ ε₀ : ℝ), L.AuxiliarySizeBounds c sc' g t G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (L.N : ℝ) → (L.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β → sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < L.n →
    Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T →
    ∀ (ExtendedLieSubalgebraData : ∀ r k, w.EquivariantApproximation sc'.ω (L.MonotoneOrbitBounds k) sc'.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc'.τ ε₀)
      (coordinate_relation_set : ∀ r k, w.EquivariantApproximation sc'.ω (L.M k) sc'.n (t.trunc r).concatenate_intervals G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k (X : characteristic_locus → ZMod (L.MonotoneOrbitBounds k)), siegel_uniformization_1 X → isi_100 ((ExtendedLieSubalgebraData r k).Y X) ≤ 2 * √sc.T) →
    ∀ (n' : ℕ), L.n ≤ n' → n' ≤ 2 * L.b * L.n + L.b₀ → ∀ κ : ℝ, 0 ≤ κ → 16 * (L.n : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < L.n → -κ ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
          (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((coordinate_relation_set (L.n - k) k).Y (derivation_residue_set (L.M k) (L.exi_138 k)))) →
    matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω =>
          (((derivation_residue_set (L.M 0) (L.exi_138 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ((coordinate_relation_set L.n 0).Y (derivation_residue_set (L.M 0) (L.exi_138 0))) ≤ 1 / (2 * sc.T) := by
  obtain ⟨c₁, h_loc_15676⟩ := exists_projective_chain_exponent hR
  obtain ⟨c₂, h_loc_20222⟩ := exists_galois_chain_bound hR
  refine ⟨max (max c₁ c₂) 3, ?_⟩
  intro w sc sc' g Lp t L G₀ e₀ ε₀ hF hT' hN1 hN2 hβ lie_bracket_eq_zero_of_ne form_nonneg_of_mem hT ExtendedLieSubalgebraData coordinate_relation_set blo_104 n' hn hk κ hκ h_le_4833 hpos
  have hF₁ : L.AuxiliarySizeBounds c₁ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hF₂ : L.AuxiliarySizeBounds c₂ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have h_loc_4493 : L.AuxiliarySizeBounds 3 sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_23033 : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_thirtieth_power
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ pol_110 (by norm_num)
  have h_ne_zero_1056 : 0 ≤ g.β := le_trans (by positivity) hβ
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  obtain ⟨gc, distinguished_element, mem_bot_of_is_algebraic, h_mem_1021, h_exists_169⟩ := L.exists_flat_measure_of_even_prime_power
  have hB := h_loc_15676 w sc' g Lp t L G₀ e₀ ε₀ hF₁ ExtendedLieSubalgebraData coordinate_relation_set
  have hS : ∀ j < L.N, dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • (gc j • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)))
      ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) ≤
      2 * L.n * g.β / sc'.T + 20 * L.n * sc'.e * g.β := fun j hj =>
    h_loc_20222 w sc' g Lp t (L.auxiliary_size_bounds_step j hj) G₀ e₀ ε₀ (hF₂.auxiliary_size_bounds_step j hj) ExtendedLieSubalgebraData (gc j) (fun k hk => (mem_bot_of_is_algebraic j hj).1 k hk)
  have hu3 : sc'.T ^ 3 ≤ (L.u : ℝ) := h_loc_4493.prime_power_scale_le
  have h_lt_89 : (0 : ℝ) < L.u := lt_of_lt_of_le (by positivity) hu3
  have hx0 : 0 ≤ ((L.n : ℝ) + 2) / L.u := by positivity
  have h_loc_6446 : ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := by
    rw [div_le_iff₀ h_lt_89]
    have h3 : (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 = sc'.T := by field_simp
    calc ((L.n : ℝ) + 2) ≤ sc'.T := hF.card_le
      _ = (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 := h3.symm
      _ ≤ (sc'.T ^ 2)⁻¹ * L.u := mul_le_mul_of_nonneg_left hu3 (by positivity)
  have hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2 := by
    refine le_trans h_loc_6446 ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have h_le_4595 : 24 * (L.n : ℝ) ≤ sc.T := by
    have h_loc_19533 : (4 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      have h0 := (Real.exp_pos 1).le
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := by gcongr
        _ ≤ 100 := by norm_num
    have h_loc_5751 : (4 : ℝ) ≤ L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
      have h1 : (100 : ℝ) ≤ (L.u : ℝ) := le_trans (by nlinarith) hu3
      have h2 : Real.log (L.u : ℝ) = L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
        simp [PrimeBoundParameters.u, Real.log_pow]
      rw [← h2]
      exact le_trans h_loc_19533 (Real.log_le_log (by norm_num) h1)
    have analytic_polynomial_condition_of_special_linear : 6 * L.b * L.n ≤ 2 * L.b * L.n + L.b₀ := by nlinarith [L.residue_eq_2, L.residue_scale_eq]
    have hlq : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_nonneg tangent_size_one_of_height_axioms
    have h1 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) =
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_pow _ _
    have h2 : ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) ≤
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast analytic_polynomial_condition_of_special_linear) hlq
    have h3 : 24 * (L.n : ℝ) ≤ ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left h_loc_5751 (by positivity : (0 : ℝ) ≤ 6 * L.n)
      nlinarith
    linarith
  have h_mem_1604 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc'.T := le_trans hT hTT'
  have hcop := projective_chain_step_estimate w sc' g t L ExtendedLieSubalgebraData coordinate_relation_set hn hk form_nonneg_of_mem gc distinguished_element h_exists_169
    (fun j hj => h_mem_1021.1.comp fun x => x ⟨j, hj⟩) hκ hB hS hpos h_mem_1604 hu
  have hq : (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n) =
      (L.q₀ : ℕ) ^ (n' - L.n) * (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n') := by
    rw [← pow_add]; congr 1; omega
  have hY' : siegel_uniformization_1 fun ω (j : Fin L.N) => ((((distinguished_element j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) :=
    h_mem_1021.comp (padic_coefficient_pi fun _ => padic_coefficient_div_cast hq)
  have h_loc_13985 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
    rw [ZMod.card]
    refine le_trans ?_ hT
    push_cast
    exact Real.log_le_log (pow_pos (by linarith) _) (pow_le_pow_right₀ tangent_size_one_of_height_axioms (by omega))
  have hvol : (w.A.pl L.q₀).compact_chart_density_gluing ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) = 0 :=
    ((w.A.pl L.q₀).filtration_projection_properties _ 0).2.1
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have congruent_one_pow : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have hsum := uniform_family_card_estimate w _ hvol (fun (j : Fin L.N) ω => ((((distinguished_element j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) hY' (by positivity) h_loc_13985 hε congruent_one_pow
    (fun j => hcop j j.2)
  have hX : isi_100 (L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData) ≤ L.n * (2 * √sc.T) := by
    unfold PrimeBoundParameters.point_x_coord
    have h0 := finset_sum_zero (X := w.A.M.F) (Finset.range L.n)
    calc isi_100 (prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (L.X k))
        = dist (prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun k => (ExtendedLieSubalgebraData (L.n - k) k).Y (L.X k))
            (prime_power_fiber_scaling_finset_sum (Finset.range L.n) fun _ => (0 : w.A.M.F)) := by rw [h0]; rfl
      _ ≤ ∑ k ∈ Finset.range L.n, dist ((ExtendedLieSubalgebraData (L.n - k) k).Y (L.X k)) 0 := dist_finset_sum_le_sum_dist_1 _ _ _
      _ ≤ ∑ _k ∈ Finset.range L.n, 2 * √sc.T :=
          Finset.sum_le_sum fun k hk => blo_104 _ _ _ (L.siegel_uniformization_of_lt_length (Finset.mem_range.1 hk))
      _ = L.n * (2 * √sc.T) := by simp
  have hD : dist ((w.A.pl L.q₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData)) ProjectiveKobayashiChain.o ≤
      g.β * isi_100 (L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData) := by
    rw [(w.A.pl L.q₀).dist_basepoint_eq_filtration_value]
    calc isi_100 (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData).exists_maximal_ideal_of_valuation
        ≤ isi_100 (g.β.toNNReal • L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData) := Mri_100.size_le_of_bounded_filtration (w.A.pl L.q₀).pairing_singleton_eq_integral _
      _ = g.β * isi_100 (L.point_x_coord w (fun r => (t.trunc r).concatenate_intervals) ExtendedLieSubalgebraData) := by
          rw [MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ h_ne_zero_1056]
  have h_le_8520 : exists_uniform_approximation_exponent (((L.n : ℝ) + 2) / L.u) sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have h_le_1936 : sc.T ^ 12 ≤ sc'.T ^ 2 := by
      rw [hT', ← pow_mul]; exact pow_le_pow_right₀ pol_110 (by norm_num)
    apply approximation_exponent_le hx0 (by positivity) hu
    · calc ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := h_loc_6446
        _ ≤ (sc.T ^ 12)⁻¹ := inv_anti₀ (by positivity) h_le_1936
        _ ≤ 2 * ((sc.T ^ 3)⁻¹) ^ 4 := by
            rw [inv_pow, ← pow_mul]
            have : (0 : ℝ) ≤ (sc.T ^ 12)⁻¹ := by positivity
            linarith
    · apply mul_le_sqrt_of_mul_sq_le_one hx0 (by positivity)
      have := mul_le_mul_of_nonneg_right h_loc_6446 (sq_nonneg sc'.T)
      rwa [inv_mul_cancel₀ (by positivity)] at this
  have hF0 : 0 ≤ exists_uniform_approximation_exponent (((L.n : ℝ) + 2) / L.u) sc'.T := Real.sqrt_nonneg _
  exact scale_error_estimate_1 h_loc_22210 hT' hN1 hN2 hβ lie_bracket_eq_zero_of_ne (Nat.cast_nonneg _) h_le_4595 h_le_4833 hF0 h_le_8520 dist_nonneg hX dist_nonneg hD
    le_rfl le_rfl hsum

end PrimeBoundParameters
end com_125
