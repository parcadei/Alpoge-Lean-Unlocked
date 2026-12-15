module
public import P.TangentMinorCrossIdentity_M76276

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

private theorem pointed_extension_power_series_relation {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l))) (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval (fun l => w (definable_exists_of_reindexing l)) p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp_rw [h_loc_16558]
  exact (MvPolynomial.comp_aeval_apply (fun l => w (definable_exists_of_reindexing l))
    (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) p).symm

theorem homogeneous_matrix_chart_bound {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1)) (Z : PointedFieldExtension k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_mem_190 : Z.o = o)
    (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l))) (ν : Fin Z.n ≃ T)
    (h_loc_1763 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.gram_form_eq_quadratic_of_sum ω a (Z.D s)) = algebraMap _ _ (coordinate_power_series ω o w definable_exists_of_reindexing a (ν s)) := by
  subst h_mem_190
  simp only [PointedFieldExtension.gram_form_eq_quadratic_of_sum, coordinate_power_series, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pointed_extension_power_series_relation Z T w definable_exists_of_reindexing e h_loc_16558, h_loc_1763 s _ _ (h_loc_16558 l)]

theorem homogeneous_family_over_extension {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1)) (Z : PointedFieldExtension k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_mem_190 : Z.o = o)
    (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l))) (V : Derivation ℚ Z.K Z.K)
    (is_adic_complete_span_singleton : T → MvPowerSeries T F)
    (hV : ∀ (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V y) = algebraMap _ _ (∑ t, is_adic_complete_span_singleton t * MvPowerSeries.pderiv t Y)) (a : Fin ω.g) :
    e (Z.gram_form_eq_quadratic_of_sum ω a V) = algebraMap _ _ (∑ t, is_adic_complete_span_singleton t * coordinate_power_series ω o w definable_exists_of_reindexing a t) := by
  subst h_mem_190
  simp only [PointedFieldExtension.gram_form_eq_quadratic_of_sum, coordinate_power_series, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pointed_extension_power_series_relation Z T w definable_exists_of_reindexing e h_loc_16558, hV _ _ (h_loc_16558 l)]
  simp only [map_sum, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem homogeneous_family_at_point {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1)) (Z : PointedFieldExtension k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_mem_190 : Z.o = o)
    (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l))) (ν : Fin Z.n ≃ T)
    (h_loc_1763 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I : Fin Z.n → Fin ω.g) :
    e (Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I) = algebraMap _ _ (period_coordinate_series ω o w definable_exists_of_reindexing ν I) := by
  simp only [PointedFieldExtension.row_100, period_coordinate_series, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [homogeneous_matrix_chart_bound ω o Z T w definable_exists_of_reindexing e h_mem_190 h_loc_16558 ν h_loc_1763]

theorem pointed_extension_finite_family_condition {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1)) (Z : PointedFieldExtension k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (h_mem_190 : Z.o = o)
    (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l))) (ν : Fin Z.n ≃ T)
    (h_loc_1763 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (I₀ I : Fin Z.n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (period_coordinate_series ω o w definable_exists_of_reindexing ν I₀) ≠ 0) :
    e (Z.tangent_minor_cross_identity ω I₀ I) = algebraMap _ _ (indexed_power_series ω o w definable_exists_of_reindexing ν I₀ I) := by
  have hinv : algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      (period_coordinate_series ω o w definable_exists_of_reindexing ν I₀)⁻¹ =
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
        (period_coordinate_series ω o w definable_exists_of_reindexing ν I₀))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, MvPowerSeries.mul_inv_cancel _ h₀, map_one])
  rw [PointedFieldExtension.tangent_minor_cross_identity, map_div₀, homogeneous_family_at_point ω o Z T w definable_exists_of_reindexing e h_mem_190 h_loc_16558 ν h_loc_1763,
    homogeneous_family_at_point ω o Z T w definable_exists_of_reindexing e h_mem_190 h_loc_16558 ν h_loc_1763, indexed_power_series, map_mul, hinv, div_eq_mul_inv]

theorem power_series_fraction_field_embedding_condition {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} (T : Finset ι) (w : ι → MvPowerSeries T F)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l))) {d : ℕ} (h_mem_467 : ι)
    (hcov : ∀ i, i = h_mem_467 ∨ ∃ l, i = definable_exists_of_reindexing l) (x : ι → F)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467)) (V : Fin d → Derivation ℚ Z.K Z.K)
    (h_loc_11205 : Fin d → T → MvPowerSeries T F)
    (hV : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V j y) = algebraMap _ _ (∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t Y))
    (hcomm : ∀ i j, ⁅V i, V j⁆ = 0) (i j : Fin d) (t : T) :
    ∑ t', h_loc_11205 i t' * MvPowerSeries.pderiv t' (h_loc_11205 j t) =
      ∑ t', h_loc_11205 j t' * MvPowerSeries.pderiv t' (h_loc_11205 i t) := by
  classical
  have hX : ∀ t' : T, MvPowerSeries.pderiv t' (w t) = if t' = t then 1 else 0 := by
    intro t'
    rw [h_mem_1890 t, map_add, Derivation.map_algebraMap, zero_add]
    by_cases h : t' = t
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [h, MvPowerSeries.pderiv_X_of_ne (Ne.symm h)]
  rcases hcov t with h | ⟨l, hl⟩
  · have h1 := hX t
    rw [h, h_loc_4089, Derivation.map_algebraMap] at h1
    simp at h1
  · have hy : e (Z.ξ l) = algebraMap _ _ (w t) := by rw [h_loc_16558 l, ← hl]
    have h_loc_7981 : ∀ j', e (V j' (Z.ξ l)) = algebraMap _ _ (h_loc_11205 j' t) := fun j' => by
      rw [hV j' _ _ hy]
      simp [hX]
    have hc : V i (V j (Z.ξ l)) = V j (V i (Z.ξ l)) := by
      have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D (Z.ξ l)) (hcomm i j)
      simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
      exact sub_eq_zero.mp h
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← hV i _ _ (h_loc_7981 j), ← hV j _ _ (h_loc_7981 i), hc]

end Corollaries_1.GeneratedCotangent_1
