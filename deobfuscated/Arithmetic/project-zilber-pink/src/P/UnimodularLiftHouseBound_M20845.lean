module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.DataReindexShift_M26028

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace AdelicHeight
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem det_to_field (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    (toF t : Matrix (Fin 2) (Fin 2) L).det = ((t.det : 𝓞 L) : L) := by
  rw [toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem cross_products_ne_of_det_eq_one {a0 a1 exi_122 evr_100 h_le_1706 h_loc_24894 rational_representation_exists polynomial_degree_hypothesis_holds : L} (hc : h_le_1706 * polynomial_degree_hypothesis_holds - h_loc_24894 * rational_representation_exists = 1)
    (hab : a0 * evr_100 ≠ a1 * exi_122) :
    (a0 * h_le_1706 + a1 * rational_representation_exists) * (exi_122 * h_loc_24894 + evr_100 * polynomial_degree_hypothesis_holds) ≠ (a0 * h_loc_24894 + a1 * polynomial_degree_hypothesis_holds) * (exi_122 * h_le_1706 + evr_100 * rational_representation_exists) := by
  intro hq
  apply hab
  linear_combination hq + (a1 * exi_122 - a0 * evr_100) * hc

def move {k : ℕ} (E : h.IntegralUnimodularLifts k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ) (h_le_7456 : 1 ≤ H')
    (hb : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ H') : h.IntegralUnimodularLifts k where
  g v := toF (E.exists_factorial_unit_threshold_of_std v * γ)
  det v := by
    rw [det_to_field, Matrix.det_mul, E.one, hγ, mul_one]
    exact one_ne_zero
  exists_uniform_weight_relation := by
    intro v w hvw
    have h1 := E.exists_uniform_weight_relation hvw
    have hc : (toF γ : Matrix (Fin 2) (Fin 2) L).det = 1 := by
      rw [det_to_field, hγ]; rfl
    rw [Matrix.det_fin_two] at hc
    simp only [E.cast] at h1
    simp only [toF, Matrix.map_mul] at h1 hc ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact cross_products_ne_of_det_eq_one hc h1
  z := E.z
  R := E.R
  int := E.int
  exists_factorial_unit_threshold_of_std v := E.exists_factorial_unit_threshold_of_std v * γ
  cast _ := rfl
  one v := by rw [Matrix.det_mul, E.one, hγ, one_mul]
  fin := E.fin
  H := H'
  one_le := h_le_7456
  bound := hb

variable {h}

theorem move_preserves_valuation_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_le_7456 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_le_7456 hb).arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := rfl

theorem move_z {k : ℕ} (E : h.IntegralUnimodularLifts k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_le_7456 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_le_7456 hb).z = E.z := rfl

theorem move_height_eq {k : ℕ} (E : h.IntegralUnimodularLifts k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_le_7456 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_le_7456 hb).H = H' := rfl

theorem unimodular_lift_house_bound {k : ℕ} (E : h.IntegralUnimodularLifts k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_le_7456 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.uniform_polynomial_criterion (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) : (move h E γ hγ H' h_le_7456 hb).uniform_polynomial_criterion (0, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  have h2 := hp.2 v
  simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast] at h2
  simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, move, toF, Matrix.map_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_zero, zero_add,
    mul_one]
  simpa [Matrix.map_apply] using h2

theorem move_polynomial_criterion {k : ℕ} (E : h.IntegralUnimodularLifts k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_le_7456 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.exists_factorial_unit_threshold_of_std v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.uniform_polynomial_criterion (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) :
    (move h E γ hγ H' h_le_7456 hb).exi_113 (0, 1) = E.exi_113 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by
  have hoff := unimodular_lift_house_bound E γ hγ H' h_le_7456 hb hp
  rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ hoff, ← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ hp]
  have dif_105 : (toF γ : Matrix (Fin 2) (Fin 2) L).det ≠ 0 := by
    rw [det_to_field, hγ]; exact one_ne_zero
  rw [weighted_atlas_transform.matrix_action_on_pair E.toData_1 (move h E γ hγ H' h_le_7456 hb).toData_1 (toF γ) dif_105
    (fun v => by simp only [move, E.cast, toF, Matrix.map_mul]) rfl]
  simp [toF, Matrix.map_apply]

end AdelicHeight
end com_125.Field
