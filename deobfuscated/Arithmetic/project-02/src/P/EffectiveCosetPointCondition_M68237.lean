module
public import P.Specialise_M96793
public import P.LeSizeParameter_M94570
public import P.TangentMinorCrossIdentity_M76276
public import P.PowerSeriesBoundOfEffectiveCoset_M76535
public import P.ConstantCoeffAevalRatMvPolynomial_M98046
public import P.SixthPowerLeSizeParameter_M10733
public import P.BoundedCoordinateSubstitution_M65203
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section


noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

theorem effective_coset_point_condition {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {r : ℕ} {h_arg_4678 : Type} [Fintype h_arg_4678] {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ)
    (hD : effective_coset_condition_1 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type}
    [Fintype ι] (T : Finset ι)
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (m : ℕ)
    (hm : ∀ i ∉ T, w_arith.V.EffectiveForm_1.Bounded_1 m (coordinate_polynomials_1 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι) (h_loc_6906 : x h_mem_467 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467))
    (hnew : ∀ h : MvPolynomial ι ℤ, w_arith.V.EffectiveForm_1.Bounded_1 (EffectiveForm_1.size_parameter m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) (hI : period_coordinate_series ω o w definable_exists_of_reindexing ν I ≠ 0) :
    MvPowerSeries.constantCoeff (period_coordinate_series ω o w definable_exists_of_reindexing ν I) ≠ 0 := by
  classical
  obtain ⟨J, A, blo_104, hA, hJx, hme_112⟩ :=
    ArithmeticExtensions_2.bounded_coordinate_substitution T coordinate_polynomials_1 x hx m hm hcard w h_mem_1890 hw
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact T.card_le_univ.trans hcard
  have hm1 : 1 ≤ m := by have := hD.succ_rank_le_genus; omega
  have hs := CotangentGenerators.power_series_bound_of_effective_coset (canonical_transform := A) hD hgm o definable_exists_of_reindexing h_mem_467 h_loc_6906 h_loc_4089 hA hme_112 ν I
  exact hs.power_series_estimate_of_sized hw0 hJx hI fun P hP =>
    hnew P (hP.mono (CotangentGenerators.quadratic_le_size_parameter hm1 hn))

theorem effective_coset_coordinate_condition {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {r : ℕ} {h_arg_4678 : Type} [Fintype h_arg_4678]
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousMatrixFamily ρ) (hD : effective_coset_condition_1 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι)
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (m : ℕ) (hm : ∀ i ∉ T, w_arith.V.EffectiveForm_1.Bounded_1 m (coordinate_polynomials_1 i))
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_mem_467 : ι)
    (h_loc_6906 : x h_mem_467 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (h_loc_4089 : w h_mem_467 = algebraMap F (MvPowerSeries T F) (x h_mem_467))
    (hnew : ∀ h : MvPolynomial ι ℤ, w_arith.V.EffectiveForm_1.Bounded_1 (EffectiveForm_1.size_parameter m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (period_coordinate_series ω o w definable_exists_of_reindexing ν I₀) ≠ 0) {c : ℕ}
    (R : Fin c → Fin n → Fin ω.g) (C : Fin c → T)
    (hR : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (indexed_power_series ω o w definable_exists_of_reindexing ν I₀ (R i))).det ≠ 0) :
    MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (indexed_power_series ω o w definable_exists_of_reindexing ν I₀ (R i))).det ≠ 0 := by
  classical
  obtain ⟨J, A, blo_104, hA, hJx, hme_112⟩ :=
    ArithmeticExtensions_2.bounded_coordinate_substitution T coordinate_polynomials_1 x hx m hm hcard w h_mem_1890 hw
  have hTm : T.card ≤ m := T.card_le_univ.trans hcard
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact hTm
  have hm1 : 1 ≤ m := by have := hD.succ_rank_le_genus; omega
  have hC : Function.Injective C := by
    intro i j hij
    by_contra eva_108
    exact hR (Matrix.det_zero_of_column_eq eva_108 fun l => by simp [hij])
  have hc : c ≤ m := by
    have h := Fintype.card_le_of_injective C hC
    rw [Fintype.card_fin, Fintype.card_coe] at h
    exact h.trans hTm
  set μ := period_coordinate_series ω o w definable_exists_of_reindexing ν
  have hs := fun I => CotangentGenerators.power_series_bound_of_effective_coset (canonical_transform := A) hD hgm o definable_exists_of_reindexing h_mem_467 h_loc_6906 h_loc_4089 hA hme_112 ν I
  have dif_105 := CotangentGenerators.Sized_1.det (M := Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀))
    fun i j => ((hs I₀).mul ((hs (R i)).bounded_of_pderiv_relations hcard blo_104 hA hme_112 (C j))).fg_adjoin_and_is_transcendence_basis
      ((hs (R i)).mul ((hs I₀).bounded_of_pderiv_relations hcard blo_104 hA hme_112 (C j)))
  have heq : (Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀)) =
      (μ I₀ ^ 2) • Matrix.of fun i j =>
        MvPowerSeries.pderiv (C j) (indexed_power_series ω o w definable_exists_of_reindexing ν I₀ (R i)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, indexed_power_series]
    rw [CotangentGenerators.pderiv_mul_inv h₀]
  rw [heq, Matrix.det_smul, Fintype.card_fin] at dif_105
  have hu : IsUnit ((μ I₀ ^ 2) ^ c) :=
    ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h₀)).pow 2).pow c
  have hcc := dif_105.power_series_estimate_of_sized hw0 hJx (fun h0 => hR (hu.mul_right_eq_zero.mp h0))
    fun P hP =>
      hnew P (hP.mono (CotangentGenerators.nested_bound_le_size_parameter hm1 hn hc))
  rw [map_mul] at hcc
  exact right_ne_zero_of_mul hcc

end Corollaries_1.GeneratedCotangent_1
