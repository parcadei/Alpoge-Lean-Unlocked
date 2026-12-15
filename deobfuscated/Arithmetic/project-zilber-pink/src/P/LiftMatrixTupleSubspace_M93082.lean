module
public import P.ComapUnimodularSubmoduleSucc_M39696
public import P.MatrixRowPowerShift_M73053
public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.RatioMultiplierMono_M87874
public import P.InfinitePlaceLogSum_M76010

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.ArithmeticMeasures.GaloisPolynomials
open Ari_102 MetricCone PrimeLocalAnalysis weighted_atlas_transform PolynomialMatrices_2

open Polynomial in
def lift_polynomial_2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ} (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ) : L[X] :=
  ∏ v, (C (E.g v 0 0) * X + C (E.g v 0 1)) ^ s v

theorem lift_matrix_tuple_subspace {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ} (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    int_102.Sub.exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix (lift_polynomial_2 E s) e (e + ∑ v, s v)) (unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v)) =
      unimodular_tuple_subspace E s n e := by
  classical
  have hinf : ∀ X : Fin k → h.W.M.Sub (Fin (e + ∑ v, s v)),
      int_102.Sub.exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix (lift_polynomial_2 E s) e (e + ∑ v, s v)) (⨅ v, X v) =
        ⨅ v, int_102.Sub.exi_108 (weighted_atlas_transform.rectangular_polynomial_matrix (lift_polynomial_2 E s) e (e + ∑ v, s v)) (X v) := by
    intro X
    ext x
    show arithmeticAction_1 h.W.M.W _ x ∈ (⨅ v, X v).1 ↔ x ∈ (⨅ v, int_102.Sub.exi_108 _ (X v)).1
    rw [PolynomialMatrixAction.mem_iinf_iff, PolynomialMatrixAction.mem_iinf_iff]
    rfl
  unfold unimodular_tuple_subspace
  rw [hinf]
  congr 1
  funext v
  have ind_103 : ∀ (a : ℤ) (e' : ℕ),
      unimodular_coordinate_submodule E v a e' = prime_ideal_extension_step (E.g v) (fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ))) e' := fun _ _ => rfl
  rw [ind_103, ind_103]
  have hmono : ∀ a : ℤ, Monotone fun j : ℕ => (E.z v).step ((a : ℝ) - (j : ℝ)) := by
    intro a i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have height_bound_prod : lift_polynomial_2 E s =
      matrix_row_polynomial (E.g v) 0 ^ s v * ∏ w ∈ Finset.univ.erase v, matrix_row_polynomial (E.g w) 0 ^ s w :=
    (Finset.mul_prod_erase _ (fun w => matrix_row_polynomial (E.g w) 0 ^ s w) (Finset.mem_univ v)).symm
  have hsum : ∑ w, s w = s v + ∑ w ∈ Finset.univ.erase v, s w :=
    (Finset.add_sum_erase _ s (Finset.mem_univ v)).symm
  have hp : (∏ w ∈ Finset.univ.erase v, matrix_row_polynomial (E.g w) 0 ^ s w).natDegree + e ≤
      e + ∑ w ∈ Finset.univ.erase v, s w := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase v) (fun w => matrix_row_polynomial (E.g w) 0 ^ s w)
    have h2 : ∑ w ∈ Finset.univ.erase v, (matrix_row_polynomial (E.g w) 0 ^ s w).natDegree ≤
        ∑ w ∈ Finset.univ.erase v, s w :=
      Finset.sum_le_sum fun w _ => PolynomialMatrices_1.nat_degree_row_pow_le _ 0 _
    omega
  have hoff : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 := by
    intro w hw
    exact sub_ne_zero.mpr (E.exists_uniform_weight_relation (Ne.symm (Finset.ne_of_mem_erase hw)))
  rw [height_bound_prod, ← PolynomialMatrixAction.polynomial_coefficient_matrix_mul _ hp (e + ∑ w, s w), ← int_102.Sub.matrix_pullback_comp,
    matrix_row_power_shift (E.det v) (s v) _ (e + ∑ w ∈ Finset.univ.erase v, s w) (e + ∑ w, s w)
      (by omega),
    row_minor_estimate (E.det v) (fun i j hij => hmono _ (Nat.add_le_add_right hij (s v))) E.g s
      (Finset.univ.erase v) hoff e _ rfl]
  congr 1
  funext j
  congr 1
  push_cast
  ring

theorem tuple_subspace_ratio_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ} (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) :
    Fin_101.eta_100 (unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v)) ≤
      Fin_101.eta_100 (unimodular_tuple_subspace E s n e) + ∑ v, ∑ i ∈ Finset.range (s v),
        Fin_101.eta_100 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i)) := by
  classical
  have H := distinct_transform_block_matrix (M := h.W.M) E.g E.det E.exists_uniform_weight_relation s e
  dsimp only at H
  obtain ⟨-, blo_104⟩ := H
  have hq : (∏ v, matrix_row_polynomial (E.g v) 0 ^ s v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (PolynomialMatrices_1.matrix_row_ne_zero_of_det_ne_zero (E.det v))
  have exists_weighted_homogeneous_monic_relation : (∏ v, matrix_row_polynomial (E.g v) 0 ^ s v).natDegree ≤ ∑ v, s v :=
    (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ => PolynomialMatrices_1.nat_degree_row_pow_le _ 0 _)
  have ht := polynomial_matrix_map_bound (M := h.W.M) hq e (∑ v, s v) exists_weighted_homogeneous_monic_relation
  have hlg := PolynomialMatrixAction.ratio_multiplier_invariant ht blo_104 (unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v))
  have hc : int_102.Sub.exi_108 (rectangular_polynomial_matrix (∏ v, matrix_row_polynomial (E.g v) 0 ^ s v) e (e + ∑ v, s v))
      (unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v)) = unimodular_tuple_subspace E s n e := lift_matrix_tuple_subspace E s n e
  rw [hlg, hc, add_comm]
  gcongr
  set U : Fin k → ℕ → h.W.M.Sub Unit :=
    fun v j => (E.z v).step ((((n + 1) * (s v : ℤ) : ℤ) : ℝ) - (j : ℝ)) with hU
  have hmono : ∀ v, Monotone (U v) := by
    intro v i j hij
    apply (E.z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : int_102.Sub.map (fun i j => induced_rectangular_matrix (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
      (unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v)) ≤
      PolynomialMatrixAction.assemble_subobjects (fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w)))
        (fun v => exists_unimodular_of_eval_independent (U v) (s v)) := by
    apply PolynomialMatrixAction.map_le_assemble_subobjects
    intro v
    have hsub : (Matrix.submatrix (fun i j => induced_rectangular_matrix (E.g i.1) (s i.1) (e + ∑ v, s v) i.2 j)
        (fun i : Fin (s v) => (⟨v, i⟩ : Σ w, Fin (s w))) id) = induced_rectangular_matrix (E.g v) (s v) (e + ∑ v, s v) := by
      ext i j; rfl
    rw [hsub]
    have hF : IsUnit (symmetric_power_matrix (E.g v) (e + ∑ v, s v)).det := (det_symmetric_power_ne_zero (E.det v) _).isUnit
    have h_loc_14253 : induced_rectangular_matrix (E.g v) (s v) (e + ∑ v, s v) * symmetric_power_matrix (E.g v) (e + ∑ v, s v) =
        trunc L (s v) (e + ∑ v, s v) := by
      unfold induced_rectangular_matrix
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]
    calc int_102.Sub.map (induced_rectangular_matrix (E.g v) (s v) (e + ∑ v, s v)) (unimodular_tuple_subspace E s (n + 1) (e + ∑ v, s v))
        ≤ int_102.Sub.map (induced_rectangular_matrix (E.g v) (s v) (e + ∑ v, s v))
            (unimodular_coordinate_submodule E v ((n + 1) * s v) (e + ∑ v, s v)) := int_102.Sub.map_monomial_1 _ (iInf_le _ v)
      _ = int_102.Sub.map (trunc L (s v) (e + ∑ v, s v)) (exists_unimodular_of_eval_independent (U v) (e + ∑ v, s v)) := by
          show int_102.Sub.map _ (int_102.Sub.map (symmetric_power_matrix (E.g v) _) (exists_unimodular_of_eval_independent (U v) _)) = _
          rw [int_102.Sub.ring_map_comp_compatible, h_loc_14253]
      _ ≤ exists_unimodular_of_eval_independent (U v) (s v) := map_trunc_le (hmono v) _ _
  refine (Fin_101.ratio_multiplier_mono hle).trans (le_of_eq ?_)
  rw [PolynomialMatrixAction.product_measure_eq_sum (f := fun v (i : Fin (s v)) => (⟨v, i⟩ : Σ w, Fin (s w))) Function.bijective_id]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold exists_unimodular_of_eval_independent
  rw [weighted_atlas_transform.rank_direct_sum_eq_sum, Fin.sum_univ_eq_sum_range (fun i => Fin_101.eta_100 (U v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU]
  congr 2
  push_cast
  ring


end com_125.Field.ArithmeticMeasures.GaloisPolynomials
