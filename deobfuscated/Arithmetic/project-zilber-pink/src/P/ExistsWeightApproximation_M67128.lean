module
public import P.FlatUltrafilterModel_M04735
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import P.FiltrationLevelOfBoundedIntegral_M13752

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

def homogeneous_polynomial_of_coeffs {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) (x : K × K) : K :=
  (g 0 0 : K) * x.1 + (g 0 1 : K) * x.2

open Classical in
def projective_interpolant {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ} (nd : Fin k → OnePoint K)
    (z : OnePoint K → M.F) (R : ℕ) (s : OnePoint K) : M.F :=
  filtered_interpolant (Finset.univ.image nd) z R s

theorem generators_eq_homogeneous_polynomial {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k)
    {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hg : ∀ v, D.g v = cast_int_matrix K (exists_factorial_unit_threshold_of_std v)) (v : Fin k) (x : K × K) :
    D.polynomial_expression_bound_map_of_monomials v x = homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) x := by
  simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, homogeneous_polynomial_of_coeffs, hg, cast_int_matrix_apply]

def bounded_ratio_data {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hfin : ∀ v, A.type_a_weight_parity_condition (y v)) (Hn : ℕ) (hH : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn) :
    DenseRationalPlaceSystem.IntegralUnimodularTuple A k :=
  { unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy with exists_factorial_unit_threshold_of_std := exists_factorial_unit_threshold_of_std, cast := fun _ => rfl, one := dif_105, fin := hfin, H := Hn, bound := hH }

theorem exists_weight_approximation {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) : ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy).arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by
  simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, unimodular_family_construction]

theorem pair_coprime {k : ℕ} {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z (nd v)) R) {s : OnePoint ℚ} (hs : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * p.2 = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * p.1) :
    projective_interpolant nd z R s = (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p) := by
  classical
  unfold projective_interpolant
  exact coprime_matrix_estimate dif_105 hap hp hoff hnd (fun u => by simp) z hz hs

theorem uniform_box_estimate (hA : d.UniformBoxBounds 2000) {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.type_a_weight_parity_condition (z (nd v))) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * p.2 = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * p.1) :
    A.type_a_weight_parity_condition (projective_interpolant nd z R s) ∧ filtration_level_condition (projective_interpolant nd z R s) (k * R) ∧
      (projective_interpolant nd z R s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average ∧
      ∃ eventually_common_zero_condition : Nat.Primes → ℝ, (∀ P, 0 ≤ eventually_common_zero_condition P) ∧
        (∀ T : Finset Nat.Primes, ∑ P ∈ T, eventually_common_zero_condition P * Real.log P ≤
          2 * k * R * (∑ v, d.D (z (nd v)) + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ P : Nat.Primes,
          (Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0) →
          (∀ v, ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2) →
          ∀ eq_zero_of_pairing_vanishes_1 : Fin k → OnePoint (prime_field_alg_closure P), (∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (eq_zero_of_pairing_vanishes_1 v)) = 0) →
          ∀ z' : OnePoint (prime_field_alg_closure P) → (A.res P).M.F, (∀ v, z' (eq_zero_of_pairing_vanishes_1 v) = A.map_105 P (z (nd v))) →
          ∀ s' : OnePoint (prime_field_alg_closure P), (weighted_atlas_transform.field_range_le_of_ratios_generate s').1 * (p.2 : prime_field_alg_closure P) = (weighted_atlas_transform.field_range_le_of_ratios_generate s').2 * (p.1 : prime_field_alg_closure P) →
            dist (A.map_105 P (projective_interpolant nd z R s)) (projective_interpolant eq_zero_of_pairing_vanishes_1 z' R s') ^ 2 ≤ 4 * k * R * eventually_common_zero_condition P := by
  classical
  set D := unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz with hD
  set E := bounded_ratio_data exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := pair_coprime dif_105 hap hp hoff hnd z hz hs
  have e1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := exists_weight_approximation exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have spe_100 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  have h_loc_6296 : projective_interpolant nd z R s = D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s) := by
    unfold projective_interpolant
    exact interpolation_data_estimate D _ z R nd (fun u => by simp) (fun v => by rw [generators_eq_homogeneous_polynomial D (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact DenseRationalPlaceSystem.weight_parity_transform D hfin (eventually_bounded_family_relation_of_mem_adjoin p)
  · rw [h_loc_6296, ← e1]
    exact filtration_level_of_bounded_integral (weighted_atlas_transform.Data_1.integral_filtration_at_infty D (field_range_ne_zero s))
  · rw [h_loc_6296]
    exact weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 D (field_range_ne_zero s)
  · obtain ⟨eventually_common_zero_condition, h0, hS, h_loc_10644⟩ := hA.goodReduction E
    refine ⟨eventually_common_zero_condition, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, spe_100]
      ring_nf
    · intro P hP h_loc_9373 eq_zero_of_pairing_vanishes_1 h_loc_135 z' hz' s' hs'
      obtain ⟨E', hle_121⟩ := DenseRationalPlaceSystem.IntegralUnimodularTuple.exists_valuation_ring_specialization E P hP
      have hg' : ∀ v, E'.g v = cast_int_matrix (prime_field_alg_closure P) (exists_factorial_unit_threshold_of_std v) := hle_121.1
      have hp' : ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) ≠ 0 := coprime_pair_cast_ne_zero (P : ℕ) P.2.ne_one hp
      have h_loc_8203 : E'.uniform_polynomial_criterion ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) := by
        refine ⟨hp', fun v => ?_⟩
        rw [generators_eq_homogeneous_polynomial E' hg']
        show (exists_factorial_unit_threshold_of_std v 0 0 : prime_field_alg_closure P) * (p.1 : prime_field_alg_closure P) + (exists_factorial_unit_threshold_of_std v 0 1 : prime_field_alg_closure P) * (p.2 : prime_field_alg_closure P) ≠ 0
        have h1 : ((exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 : ℤ) : prime_field_alg_closure P) ≠ 0 := by
          rw [Ne, CharP.intCast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ)]
          exact h_loc_9373 v
        push_cast at h1
        exact h1
      have hb := (h_loc_10644 P E' hle_121).2 p h_loc_8203
      have hF' : projective_interpolant eq_zero_of_pairing_vanishes_1 z' R s' = E'.exi_113 ((p.1 : prime_field_alg_closure P), (p.2 : prime_field_alg_closure P)) := by
        unfold projective_interpolant
        rw [interpolation_data_estimate E' _ z' R eq_zero_of_pairing_vanishes_1 (fun u => by simp) (fun v => by rw [generators_eq_homogeneous_polynomial E' hg']; exact h_loc_135 v)
          (fun v => by rw [hle_121.2.1 v, hz' v]; rfl) (fun v => by rw [hle_121.2.2]; exact le_rfl) s']
        exact finite_fiber_map_eq E' (field_range_ne_zero s') h_loc_8203 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * eventually_common_zero_condition P := hb
        _ = 4 * k * R * eventually_common_zero_condition P := by rw [e1]; ring

theorem uniform_box_matrix_estimate (hA : d.UniformBoxBounds 2000) {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint ℚ) (hnd : ∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hfin : ∀ v, A.type_a_weight_parity_condition (z (nd v))) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z (nd v)) R) (s : OnePoint ℚ)
    (hs : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * p.2 = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * p.1) :
    d.D (projective_interpolant nd z R s) ≤ ∑ v, d.D (z (nd v)) + ((k : ℝ) * R) ^ 2 * ht p +
      2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R) := by
  set E := bounded_ratio_data exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz hfin Hn hH with hE
  have hF := pair_coprime dif_105 hap hp hoff hnd z hz hs
  have e1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := exists_weight_approximation exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have spe_100 : (∑ v, d.D (E.z v)) = ∑ v, d.D (z (nd v)) := rfl
  rw [hF]
  refine (hA.log_bound_5 E p hp (coprime_pair_unimodular_family dif_105 hap hp hoff _ R hz)).trans (le_of_eq ?_)
  rw [e1, e2, spe_100]
  ring_nf

end com_125
