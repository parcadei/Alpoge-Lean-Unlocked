module

public import P.SqrtLePrimeMeasureBound_M37473
public import P.FieldTowerDerivationPropertyOfUniformi_M38292

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

section FixedPairDecomposition
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem filtration_level_of_bounded_integral {z : M.F} {R : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration z R) : filtration_level_condition z R := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨hlo, fun a ha => ?_⟩
  have hR : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by
    have : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this
  rw [hc a, ← le_bot_iff, ← hhi]
  exact z.anti hR

theorem dist_filtration_le (hM : M.paired_integrals_eq_diagonal = 1) (R : ℕ) (z : M.F) :
    dist z (weighted_atlas_transform.filtration_eq_self_of_bounded R z) ≤ dist z (z.prime_weight_bound_of_uniform_estimate R) + 1 := by
  have h_loc_19368 : dist (z.prime_weight_bound_of_uniform_estimate R) (weighted_atlas_transform.filtration_eq_self_of_bounded R z) ≤ 1 := by
    have := Mri_100.dist_discretization_le (θ := 0) one_pos (z.prime_weight_bound_of_uniform_estimate R)
    rwa [show paired_integrals_eq_diagonal (M.Sub Unit) = 1 from hM, Real.sqrt_one, mul_one] at this
  linarith [dist_triangle z (z.prime_weight_bound_of_uniform_estimate R) (weighted_atlas_transform.filtration_eq_self_of_bounded R z)]

def integral_unimodular_tuple {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) :
    weighted_atlas_transform.Data_1 M k where
  g v := weighted_atlas_transform.projective_point_matrix (c v : OnePoint K)
  det v := projective_point_det_ne_zero (c v)
  exists_uniform_weight_relation := pairwise_projective_cross_products_ne_1 h
  z v := weighted_atlas_transform.filtration_eq_self_of_bounded R (z v)
  R _ := R
  int v := weighted_atlas_transform.bounded_integral_filtration_of_element R (z v)

variable [Infinite K] {hM : M.paired_integrals_eq_diagonal = 1}

theorem local_test_quadratic_bound (hM : M.paired_integrals_eq_diagonal = 1) {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) :
    D.exi_107.coefficient_bound_of_algebraic_independence ≤ (D.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 / 4 := by
  have p₀ : ((1, 0) : K × K) ≠ 0 := by simp
  set N := isi_100 (D.exi_107.exi_113 (1, 0))
  have hlo_133 : ∀ p : K × K, p ≠ 0 → isi_100 (D.exi_107.exi_113 p) = N := fun p hp =>
    (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 (by rw [← D.exi_107.invariant_eq_square hp, D.exi_107.invariant_eq_square p₀])
  have hcon : ∀ v, D.exi_107.matrix_action_weight (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have hp : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun h0 => D.det v (by
      simp_all [Matrix.det_fin_two])
    refine (weighted_atlas_transform.matrix_action_weight_le (D.det v) D.exi_107 _ _ (D.int v)).2.trans
      ((le_abs_self _).trans ((abs_bilinear_form_le_1 _ _).trans ?_))
    rw [hlo_133 _ hp]
    exact mul_le_mul_of_nonneg_right ((filtration_level_of_bounded_integral (D.int v)).exists_uniform_weight_power_bound hM).1 (matrix_norm_nonneg _)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hcon v
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons] at hsum
  have exists_weighted_homogeneous_monic_relation := D.measure_constant_eq
  rw [weighted_atlas_transform.Data_1.PolynomialGrowthFiltration, D.exi_107.invariant_eq_square p₀] at exists_weighted_homogeneous_monic_relation
  nlinarith [sq_nonneg ((D.arithmetic_compatibility_of_three_comparisons : ℝ) - 2 * N)]

theorem filtration_mass_finite_and_le_1 (L : RankPreservingEvaluation M hM) {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) : ∃ h : Mri_100 L.S,
    (∀ s, L.eval_bind_1 s h = D.exi_107.exi_113 (s, 1)) ∧ filtration_level_condition h D.arithmetic_compatibility_of_three_comparisons ∧ L.filtration_mass h ≠ ∞ ∧
      (L.filtration_mass h).toReal ≤ (D.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 / 4 := by
  obtain ⟨h, exi_115, con_105, -⟩ := L.hn D
  have hlo_133 : ∀ s, L.eval_bind_1 s h = D.exi_107.exi_113 (s, 1) := fun s => Mri_100.ext (funext (exi_115 s))
  have hle : L.filtration_mass h ≤ ENNReal.ofReal ((D.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 / 4) :=
    con_105.trans (ENNReal.ofReal_le_ofReal (local_test_quadratic_bound hM D))
  refine ⟨h, hlo_133, ?_, (hle.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩
  rw [← L.filtration_level_eval_bind_iff 0, hlo_133]
  exact filtration_level_of_bounded_integral (D.integral_filtration_at_infty (by simp))
end FixedPairDecomposition

theorem perfect_field_injective_family {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {hM : M.paired_integrals_eq_diagonal = 1}
    (L : RankPreservingEvaluation M hM) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ}
    (hk : 0 < k) (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K))
    (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ} (clip : ∀ s, dist (Φ s) ((Φ s).prime_weight_bound_of_uniform_estimate R) ≤ τ)
    (hβ : ∀ s, dist (int_109 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s)
      ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : Mri_100 L.S, filtration_level_condition χ R ∧ L.filtration_mass χ ≠ ∞ ∧ (L.filtration_mass χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.eval_bind_1 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set D := integral_unimodular_tuple _ hc R fun v : Fin k => Φ (v : ℕ)
  have h_loc_4634 : (D.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, D, integral_unimodular_tuple]
  obtain ⟨h, hlo_133, h_mem_236, hfin, con_105⟩ := filtration_mass_finite_and_le_1 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [h_loc_4634, hk'.ne'] using h_mem_236.smul (k : ℝ≥0)⁻¹
  · rw [L.filtration_mass_smul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  · rw [L.filtration_mass_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hk']
    exact con_105.trans_eq (by rw [h_loc_4634]; ring)
  · have outside_exceptional_primes := (dist_interpolate_int_le_sum p hc D.z (fun v => Φ (v : ℕ)) s).trans (Finset.sum_le_sum
      fun v (_ : v ∈ Finset.univ) => (dist_comm _ _).trans_le
        ((dist_filtration_le hM R _).trans (add_le_add_left (clip (v : ℕ)) 1)))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at outside_exceptional_primes
    have hΦ : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_smul]
    rw [L.eval_bind_smul, hlo_133, ← diagonal_fiber_identity p hc hM D (fun _ => rfl) s, hΦ, MetricCone.dist_smul_smul,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    linarith [dist_triangle (int_109 p (fun v : Fin k => (v : ℕ)) D.z s)
      (int_109 p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
