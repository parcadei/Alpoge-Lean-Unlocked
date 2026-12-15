module

public import P.ScaledCoordinateMeasure_M95856
public import P.PairedCoordinateIndices_M32793
public import P.Tangent_M09919

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : BlowupSequenceOpenCover L)

def conjugate_index (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ := V.2 / E.m₁ + 1

def base_change_coordinate_map (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : (L ≃ₐ[ℚ] L) × ℕ := (E.DifferentialGeneratingSystem ^ k * V.1, V.2 - k * E.m₁)

def galois_polynomial_bound (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ :=
  if k < E.conjugate_index V then f (E.base_change_coordinate_map V k).1 (E.base_change_coordinate_map V k).2 else 0

open Classical in
def conjugate_polynomial_bound (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℝ :=
  if ∀ k' < k, E.galois_polynomial_bound f V k' = 0 then E.measure_scale_2 (E.base_change_coordinate_map V k).2 / E.P else E.measure_scale_2 (E.base_change_coordinate_map V k).2

def conjugate_bound_sequence (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ → ℝ :=
  Local_1.finite_norm_estimate.finsum_sigma_of_finite_support (E.conjugate_index V) (E.galois_polynomial_bound f V) (E.conjugate_polynomial_bound f V)

def polynomial_list_profile (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ → ℝ :=
  Local_1.finite_norm_estimate.interval_pair_weight (E.conjugate_index V) (E.galois_polynomial_bound f V) (E.conjugate_polynomial_bound f V) (E.g.β / E.sc.T) k

def combine_polynomial_list_bounds {ι : Type} [Fintype ι] (f : ι → PolynomialListBounds L) : PolynomialListBounds L := fun τ j => ∑ a, f a τ j

structure PolynomialListSizeBounds {ι : Type} [Fintype ι] (f : ι → PolynomialListBounds L) (n m F : ℕ) (Λ : ℝ) : Prop where
  one_le_parameter : 1 ≤ n
  n_le_m : n ≤ m
  degree_le_size : F ≤ m
  m_le_z : (m : ℝ) ≤ E.Z
  nat_abs_le_level_bound : m ≤ E.sc.n
  depth_le : ∀ a τ j, f a τ j ≤ n
  support_add_lt : ∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.preserves_product_and_polynomial
  disjoint : ∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0
  log_injective_on_support : ∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.galois_index_step x = E.galois_index_step y → x = y
  flat_sum_le : ∀ V, E.conjugate_index_1 (combine_polynomial_list_bounds f) V ≤ F
  normalized_error_le_neg_rpow : ∀ a τ j, f a τ j ≠ 0 → E.measure_scale_2 (j + 1) ≤ Λ
  scaled_quotient_le : (F : ℝ) * Λ / E.P ≤ E.A
  lambda_nonneg : 0 ≤ Λ

def measure_index (i : ℕ) : ℕ := (E.preserves_product_and_polynomial - 1 - i) / E.m₁

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
