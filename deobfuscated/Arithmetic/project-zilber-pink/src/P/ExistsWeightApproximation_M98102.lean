module
public import P.DistLeOfRareResidueError_M33057
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import P.ExistsWeightApproximation_M67128
public import P.CoprimePairUnimodularFamily_M35124
import P.BoundedFiltrationResidue_M22073
import P.FinitePointModificationCongr_M12300
import P.LocalizedIndicatorWeightSubEq_M07097

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrix_pair_value {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (x : K × K) : K :=
  f (g 0 0) * x.1 + f (g 0 1) * x.2

theorem generators_eq_homogeneous_polynomial {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) (f : 𝓞 L →+* K)
    {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (hg : ∀ v, D.g v = (exists_factorial_unit_threshold_of_std v).map f) (v : Fin k) (x : K × K) :
    D.polynomial_expression_bound_map_of_monomials v x = matrix_pair_value f (exists_factorial_unit_threshold_of_std v) x := by
  simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, matrix_pair_value, hg]

def bounded_ratio_data (w : FlatUltrafilterModel L) {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hfin : ∀ v, w.type_a_weight_parity_condition (y v)) (Hn : ℕ) (h_le_6175 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ Hn) : w.IntegralUnimodularLifts k :=
  { unimodular_family_construction w exists_factorial_unit_threshold_of_std dif_105 hap y R hy with
    exists_factorial_unit_threshold_of_std := exists_factorial_unit_threshold_of_std
    cast := fun _ => rfl
    one := dif_105
    fin := hfin
    H := Hn
    one_le := h_le_6175
    bound := hH }

theorem exists_weight_approximation (w : FlatUltrafilterModel L) {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) (y : Fin k → w.W.M.F) (R : ℕ)
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) : ((unimodular_family_construction w exists_factorial_unit_threshold_of_std dif_105 hap y R hy).arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by
  simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, unimodular_family_construction]

theorem pair_coprime (w : FlatUltrafilterModel L) {k : ℕ} {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)} (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {p : 𝓞 L × 𝓞 L}
    (hp : IsCoprime p.1 p.2) (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint L}
    (hnd : ∀ v, matrix_pair_value (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0) (z : OnePoint L → w.W.M.F) {R : ℕ}
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z (nd v)) R) {s : OnePoint L} (hs : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (p.2 : L) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (p.1 : L)) :
    projective_interpolant nd z R s = (unimodular_family_construction w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz).exi_113 ((p.1 : L), (p.2 : L)) := by
  classical
  unfold projective_interpolant
  exact coprime_matrix_estimate w dif_105 hap hp hoff hnd (fun u => by simp) z hz hs

theorem uniform_box_estimate (w : FlatUltrafilterModel L) {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {Hn : ℕ} (h_le_6175 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ Hn) {p : 𝓞 L × 𝓞 L} (hp : IsCoprime p.1 p.2)
    (hp₁ : NumberField.house (p.1 : L) ≤ Hn) (hp₂ : NumberField.house (p.2 : L) ≤ Hn)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, matrix_pair_value (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.type_a_weight_parity_condition (z (nd v))) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z (nd v)) R)
    (s : OnePoint L) (hs : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (p.2 : L) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (p.1 : L)) :
    w.type_a_weight_parity_condition (projective_interpolant nd z R s) ∧ filtration_level_condition (projective_interpolant nd z R s) (k * R) ∧
      (projective_interpolant nd z R s).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (z (nd v)).mul_volume_ball_le_lintegral_of_circle_average ∧
      ∃ eventually_common_zero_condition : PadicComplexValuation L → ℝ, (∀ q, 0 ≤ eventually_common_zero_condition q) ∧
        (∀ T : Finset (PadicComplexValuation L), ∑ q ∈ T, eventually_common_zero_condition q * w.log_place_weight q ≤
          2 * k * R * (∑ v, w.height_1 (z (nd v)) + w.extension_set_of_finset * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * k * R))) ∧
        ∀ q : PadicComplexValuation L,
          (Pairwise fun v v' => q.1.ι (exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0) ≠ 0) →
          (∀ v, q.1.ι (exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2) ≠ 0) →
          ∀ eq_zero_of_pairing_vanishes_1 : Fin k → OnePoint (prime_field_alg_closure q.1.P), (∀ v, matrix_pair_value q.1.ι (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (eq_zero_of_pairing_vanishes_1 v)) = 0) →
          ∀ z' : OnePoint (prime_field_alg_closure q.1.P) → (w.A.res q.1.P).M.F, (∀ v, z' (eq_zero_of_pairing_vanishes_1 v) = w.map_105 q (z (nd v))) →
          ∀ s' : OnePoint (prime_field_alg_closure q.1.P), (weighted_atlas_transform.field_range_le_of_ratios_generate s').1 * q.1.ι p.2 = (weighted_atlas_transform.field_range_le_of_ratios_generate s').2 * q.1.ι p.1 →
            dist (w.map_105 q (projective_interpolant nd z R s)) (projective_interpolant eq_zero_of_pairing_vanishes_1 z' R s') ^ 2 ≤ 4 * k * R * eventually_common_zero_condition q := by
  classical
  set D := unimodular_family_construction w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz with hD
  set E := bounded_ratio_data w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz hfin Hn h_le_6175 hH with hE
  have hF := pair_coprime w dif_105 hap hp hoff hnd z hz hs
  have e1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := exists_weight_approximation w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have spe_100 : (∑ v, w.height_1 (E.z v)) = ∑ v, w.height_1 (z (nd v)) := rfl
  have h_loc_8000 : D.uniform_polynomial_criterion ((p.1 : L), (p.2 : L)) := coprime_pair_unimodular_family w dif_105 hap hp hoff _ R hz
  have h_loc_6296 : projective_interpolant nd z R s = D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s) := by
    unfold projective_interpolant
    exact interpolation_data_estimate D _ z R nd (fun u => by simp)
      (fun v => by rw [generators_eq_homogeneous_polynomial D (algebraMap (𝓞 L) L) (fun _ => rfl)]; exact hnd v)
      (fun v => rfl) (fun v => le_rfl) s
  have hp0 : p ≠ 0 := fun h0 => by
    have h1 : p.1 = 0 := congrArg Prod.fst h0
    have h2 : p.2 = 0 := congrArg Prod.snd h0
    rw [h1, h2] at hp
    exact not_isCoprime_zero_zero hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hN : w.type_a_weight_parity_condition (D.exi_107.exi_113 ((p.1 : L), (p.2 : L))) := (w.radial_contraction.node E p Hn hp0 h_le_6175 hp₁ hp₂).1
    rwa [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion D h_loc_8000] at hN
  · rw [h_loc_6296, ← e1]
    exact filtration_level_of_bounded_integral (weighted_atlas_transform.Data_1.integral_filtration_at_infty D (field_range_ne_zero s))
  · rw [h_loc_6296]
    exact weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 D (field_range_ne_zero s)
  · obtain ⟨eventually_common_zero_condition, h0, hS, h_loc_10644⟩ := w.radial_contraction.goodReduction E
    refine ⟨eventually_common_zero_condition, h0, fun T => (hS T).trans (le_of_eq ?_), ?_⟩
    · rw [e1, e2, spe_100]
      ring_nf
    · intro q h_arg_13086 h_loc_7688 eq_zero_of_pairing_vanishes_1 h_loc_135 z' hz' s' hs'
      let E' : weighted_atlas_transform.Data_1 (w.A.res q.1.P).M k :=
        { g := fun v => (exists_factorial_unit_threshold_of_std v).map q.1.ι
          det := fun v => by
            rw [det_map_eq_one_1 _ _ (dif_105 v)]
            exact one_ne_zero
          exists_uniform_weight_relation := fun v v' hvv' => weighted_system_of_invariant_form _ (h_arg_13086 hvv')
          z := fun v => w.map_105 q (z (nd v))
          R := fun _ => R
          int := fun v => (w.res q).bounded_filtration_residue (hz v) }
      have hle_121 : E.IsValuationRingSpecialization q E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
      have hp' : (q.1.ι p.1, q.1.ι p.2) ≠ 0 := by
        intro h0
        have hc := hp.map q.1.ι
        rw [show q.1.ι p.1 = 0 from congrArg Prod.fst h0, show q.1.ι p.2 = 0 from congrArg Prod.snd h0] at hc
        exact not_isCoprime_zero_zero hc
      have h_loc_8203 : E'.uniform_polynomial_criterion (q.1.ι p.1, q.1.ι p.2) := by
        refine ⟨hp', fun v => ?_⟩
        rw [generators_eq_homogeneous_polynomial E' q.1.ι (fun _ => rfl)]
        have h1 := h_loc_7688 v
        rw [map_add, map_mul, map_mul] at h1
        exact h1
      have hb := (h_loc_10644 q E' hle_121).2 p h_loc_8203
      have hF' : projective_interpolant eq_zero_of_pairing_vanishes_1 z' R s' = E'.exi_113 (q.1.ι p.1, q.1.ι p.2) := by
        unfold projective_interpolant
        rw [interpolation_data_estimate E' _ z' R eq_zero_of_pairing_vanishes_1 (fun u => by simp)
          (fun v => by rw [generators_eq_homogeneous_polynomial E' q.1.ι (fun _ => rfl)]; exact h_loc_135 v)
          (fun v => (hz' v).symm) (fun v => le_rfl) s']
        exact finite_fiber_map_eq E' (field_range_ne_zero s') h_loc_8203 hs'
      rw [hF, hF']
      calc _ ≤ 4 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * eventually_common_zero_condition q := hb
        _ = 4 * k * R * eventually_common_zero_condition q := by rw [e1]; ring

theorem uniform_box_matrix_estimate (w : FlatUltrafilterModel L) {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {Hn : ℕ} (h_le_6175 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * (p.1 : 𝓞 L) + exists_factorial_unit_threshold_of_std v 0 1 * (p.2 : 𝓞 L) ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, matrix_pair_value (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.type_a_weight_parity_condition (z (nd v))) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z (nd v)) R)
    (s : OnePoint L) (hs : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * (p.2 : L) = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (p.1 : L)) :
    w.height_1 (projective_interpolant nd z R s) ≤ ∑ v, w.height_1 (z (nd v)) +
      w.extension_set_of_finset * ((k : ℝ) * R) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * R + 1)) + ht p) := by
  have hc1 : (((p.1 : 𝓞 L)) : L) = (p.1 : L) := map_intCast (algebraMap (𝓞 L) L) p.1
  have nor_101 : (((p.2 : 𝓞 L)) : L) = (p.2 : L) := map_intCast (algebraMap (𝓞 L) L) p.2
  set E := bounded_ratio_data w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz hfin Hn h_le_6175 hH with hE
  have hF : projective_interpolant nd z R s = E.exi_113 ((p.1 : L), (p.2 : L)) := by
    rw [pair_coprime (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w dif_105 hap hp.intCast hoff hnd z hz
      (by simpa [hc1, nor_101] using hs)]
    simp only [hc1, nor_101]
    rfl
  have h_loc_8000 : E.uniform_polynomial_criterion ((p.1 : L), (p.2 : L)) := by
    have h := coprime_pair_unimodular_family (p := ((p.1 : 𝓞 L), (p.2 : 𝓞 L))) w dif_105 hap hp.intCast hoff (fun v => z (nd v)) R hz
    simp only [hc1, nor_101] at h
    exact h
  have e1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := exists_weight_approximation w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have spe_100 : (∑ v, w.height_1 (E.z v)) = ∑ v, w.height_1 (z (nd v)) := rfl
  rw [hF]
  refine (((w.radial_contraction.ideal_multiplicity_le E).2 p hp h_loc_8000).2).trans (le_of_eq ?_)
  rw [e1, e2, spe_100]

theorem distinct_rows_estimate (w : FlatUltrafilterModel L) {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L))
    (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0) {Hn : ℕ} (h_le_6175 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((exists_factorial_unit_threshold_of_std v i j : 𝓞 L) : L) ≤ Hn) (u : 𝓞 L)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * u + exists_factorial_unit_threshold_of_std v 0 1 ≠ 0)
    (nd : Fin k → OnePoint L) (hnd : ∀ v, matrix_pair_value (algebraMap (𝓞 L) L) (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0)
    (z : OnePoint L → w.W.M.F) {R : ℕ} (hfin : ∀ v, w.type_a_weight_parity_condition (z (nd v))) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z (nd v)) R)
    (s : OnePoint L) (hs : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * (u : L)) :
    w.height_1 (projective_interpolant nd z R s) ≤ ∑ v, w.height_1 (z (nd v)) +
      w.extension_set_of_finset * ((k : ℝ) * R) ^ 2 * Real.log (2 * (Hn + NumberField.house (u : L)) * ((k : ℝ) * R + 1)) := by
  have h1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
  have h_ne_zero_88 : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * u + exists_factorial_unit_threshold_of_std v 0 1 * 1 ≠ 0 := fun v => by simpa using hoff v
  set E := bounded_ratio_data w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz hfin Hn h_le_6175 hH with hE
  have hF : projective_interpolant nd z R s = E.exi_113 ((u : L), 1) := by
    rw [pair_coprime (p := (u, 1)) w dif_105 hap isCoprime_one_right h_ne_zero_88 hnd z hz (by simpa [h1] using hs)]
    simp only [h1]
    rfl
  have h_loc_8000 : E.uniform_polynomial_criterion ((u : L), 1) := by
    have h := coprime_pair_unimodular_family (p := (u, 1)) w dif_105 hap isCoprime_one_right h_ne_zero_88 (fun v => z (nd v)) R hz
    simp only [h1] at h
    exact h
  have e1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := exists_weight_approximation w exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz
  have e2 : (E.H : ℝ) = Hn := rfl
  have spe_100 : (∑ v, w.height_1 (E.z v)) = ∑ v, w.height_1 (z (nd v)) := rfl
  rw [hF]
  refine (((w.radial_contraction.ideal_multiplicity_le E).1 u h_loc_8000).2).trans (le_of_eq ?_)
  rw [e1, e2, spe_100]

end com_125.Field.Quantitative_1
