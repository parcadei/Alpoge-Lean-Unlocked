module
public import P.TangentMinorCrossIdentity_M76276

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r) {h_arg_4678 : Type}
  {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ)

private theorem finset_sum_derivation_apply_1 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {m : Type*} (s : Finset m) (δ : m → Derivation R A A) (y : A) :
    (∑ i ∈ s, δ i) y = ∑ i ∈ s, δ i y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem PointedFieldExtension.pairing_sum_smul_derivation {m : Type} [Fintype m] (a : Fin ω.g) (u : m → Z.K)
    (δ : m → Derivation ℚ Z.K Z.K) :
    Z.gram_form_eq_quadratic_of_sum ω a (∑ i, u i • δ i) = ∑ i, u i * Z.gram_form_eq_quadratic_of_sum ω a (δ i) := by
  simp only [PointedFieldExtension.gram_form_eq_quadratic_of_sum, finset_sum_derivation_apply_1, Derivation.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable {o : Fin (r + 1)} {ι F : Type} [Field F] [Algebra k F] {T : Type} [Fintype T]
  {w : ι → MvPowerSeries T F} {definable_exists_of_reindexing : Fin (r + 1) → ι}
  {e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)} {m : Type} [Fintype m]

theorem derivation_sum_formal_coordinates {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (δ i y) = algebraMap _ _ (∑ t, b i t * MvPowerSeries.pderiv t Y))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e ((∑ i, u i • δ i) y) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * MvPowerSeries.pderiv t Y) := by
  have key : ∀ i, e ((u i • δ i) y) =
      algebraMap _ _ (U i * ∑ t, b i t * MvPowerSeries.pderiv t Y) := by
    intro i
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, hu, hδ i y Y hy, map_mul]
  rw [finset_sum_derivation_apply_1, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem power_series_derivation_linear_combination {δ : m → Derivation ℚ Z.K Z.K} {b : m → T → MvPowerSeries T F}
    (hδ : ∀ i a, e (Z.gram_form_eq_quadratic_of_sum ω a (δ i)) = algebraMap _ _ (∑ t, b i t * coordinate_power_series ω o w definable_exists_of_reindexing a t))
    {u : m → Z.K} {U : m → MvPowerSeries T F} (hu : ∀ i, e (u i) = algebraMap _ _ (U i))
    (a : Fin ω.g) :
    e (Z.gram_form_eq_quadratic_of_sum ω a (∑ i, u i • δ i)) =
      algebraMap _ _ (∑ t, (∑ i, U i * b i t) * coordinate_power_series ω o w definable_exists_of_reindexing a t) := by
  have key : ∀ i, e (u i * Z.gram_form_eq_quadratic_of_sum ω a (δ i)) =
      algebraMap _ _ (U i * ∑ t, b i t * coordinate_power_series ω o w definable_exists_of_reindexing a t) := by
    intro i
    rw [map_mul, hu, hδ, map_mul]
  rw [PointedFieldExtension.pairing_sum_smul_derivation, map_sum]
  simp_rw [key]
  rw [← map_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

variable [DecidableEq T] {ν : Fin Z.n ≃ T}

theorem power_series_coordinate_derivation
    (h_loc_1763 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (s : Fin Z.n) {y : Z.K} {Y : MvPowerSeries T F} (hy : e y = algebraMap _ _ Y) :
    e (Z.D s y) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * MvPowerSeries.pderiv t Y) := by
  rw [h_loc_1763 s y Y hy]
  simp [ite_mul]

theorem coordinate_power_series_partial_derivative
    (complex_function_pairing : ∀ a s, e (Z.gram_form_eq_quadratic_of_sum ω a (Z.D s)) = algebraMap _ _ (coordinate_power_series ω o w definable_exists_of_reindexing a (ν s)))
    (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.gram_form_eq_quadratic_of_sum ω a (Z.D s)) =
      algebraMap _ _ (∑ t, (if t = ν s then 1 else 0) * coordinate_power_series ω o w definable_exists_of_reindexing a t) := by
  rw [complex_function_pairing a s]
  simp [ite_mul]

end Corollaries_1.GeneratedCotangent_1
