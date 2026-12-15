module

public import P.MapRationalBinaryMonomialRow_M15869
public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.EventuallyCommonZeroCondition_M35098
public import P.DataReindexShift_M26028
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.ExistsThresholdForLogBound_M45441

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone PrimeLocalAnalysis

variable {A : DenseRationalPlaceSystem} {k : ℕ}

def of_integral_unimodular_tuple (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (R : Fin k → ℕ) (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (R v)) :
    weighted_atlas_transform.Data_1 A.M k where
  g := E.g
  det := E.det
  exists_uniform_weight_relation := E.exists_uniform_weight_relation
  z := E.z
  R := R
  int := h

theorem fiber_invariant_at_infinity (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (R : Fin k → ℕ) (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (R v))
    (h₀ : E.uniform_polynomial_criterion (0, 1)) : (of_integral_unimodular_tuple E R h).exi_113 (0, 1) = E.exi_113 (0, 1) := by
  have h₀' : (of_integral_unimodular_tuple E R h).uniform_polynomial_criterion (0, 1) := h₀
  rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ h₀', ← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ h₀]
  have key := weighted_atlas_transform.data_reindex_shift E.toData_1 (of_integral_unimodular_tuple E R h) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [of_integral_unimodular_tuple]⟩) (fun v => by simp [of_integral_unimodular_tuple])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : ℚ), (1 : ℚ)) 1 one_ne_zero
  simpa using key

theorem map_eq_unimodular_tuple_subspace (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (n * s v)) (e : ℕ) :
    (of_integral_unimodular_tuple E (fun v => n * s v) h).map_111 e = unimodular_tuple_subspace E s n e := by
  simp only [weighted_atlas_transform.Data_1.map_111, unimodular_tuple_subspace, unimodular_coordinate_submodule, of_integral_unimodular_tuple]
  push_cast
  rfl


theorem binary_monomial_submodule_map (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (n * s v)) (j : ℕ) :
    (E.exi_113 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      int_102.Sub.map (weighted_atlas_transform.binary_monomial_row ((0 : ℚ), (1 : ℚ)) (j + 1)) (unimodular_tuple_subspace E s n (j + 1)) := by
  have h₀' : (of_integral_unimodular_tuple E (fun v => n * s v) h).uniform_polynomial_criterion (0, 1) := h₀
  have key := PrimeMatrixMethods.filtration_map_binary_row (of_integral_unimodular_tuple E (fun v => n * s v) h) h₀' j
  rw [fiber_invariant_at_infinity E _ h h₀, map_eq_unimodular_tuple_subspace] at key
  have h_loc_4634 : ((of_integral_unimodular_tuple E (fun v => n * s v) h).arithmetic_compatibility_of_three_comparisons : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, of_integral_unimodular_tuple, Finset.mul_sum]
  rw [h_loc_4634] at key
  exact key

theorem unimodular_tuple_degree_bound (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : WeightedLatticeFiltration E s W) {N : ℕ} (hN : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      int_102.Sub.map (weighted_atlas_transform.binary_monomial_row ((0 : ℚ), (1 : ℚ)) e) (unimodular_tuple_subspace E s ((N : ℤ) - t) e) =
        (E.exi_113 (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (binary_monomial_submodule_map E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have wed_100 := map_rational_binary_monomial_row E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at wed_100
    rw [← wed_100, ih (by omega)]
    congr 1
    push_cast
    ring

theorem fiber_weight_parity (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) : A.type_a_weight_parity_condition (E.exi_113 (0, 1)) :=
  DenseRationalPlaceSystem.weight_parity_transform E.toData_1 E.fin ((0 : ℚ), (1 : ℚ))

theorem fiber_integral_filtration_bound (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (m * s v)) : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (0, 1)) (m * ∑ v, s v) := by
  have key := weighted_atlas_transform.Data_1.integral_filtration_at_infty (of_integral_unimodular_tuple E (fun v => m * s v) hm) (p := ((0 : ℚ), (1 : ℚ)))
    (by simp)
  have h₀' : (of_integral_unimodular_tuple E (fun v => m * s v) hm).uniform_polynomial_criterion (0, 1) := h₀
  rw [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ h₀', fiber_invariant_at_infinity E _ hm h₀] at key
  have h_loc_4634 : (of_integral_unimodular_tuple E (fun v => m * s v) hm).arithmetic_compatibility_of_three_comparisons = m * ∑ v, s v := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, of_integral_unimodular_tuple, Finset.mul_sum]
  rwa [h_loc_4634] at key

theorem degree_eq_neg_sum_steps (d : SubspaceDegree A) {y : A.M.F} (hy : A.type_a_weight_parity_condition y) {R : ℕ} (hR : weighted_atlas_transform.is_bounded_integral_filtration y R) :
    d.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  rw [← d.log_triv_eq_degree, d.divisor_weight_eq_neg_sum (DenseRationalPlaceSystem.LocalDivisorSpaces.triv A) hy hR]
  simp [d.trivial_divisor_degree]

end com_125
