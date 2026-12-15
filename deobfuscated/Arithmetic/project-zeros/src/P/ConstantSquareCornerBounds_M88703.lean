module

public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UniformJointFiberBound_M87152
public import P.ScaleBoundSmul_M61679
public import P.ScaleBoundSmul_M70615
public import P.LatticePointScaleComparison_M74684

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

section Points

variable {k : ℕ}

def tra_117 {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F) (R : ℕ)
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) : weighted_atlas_transform.Data_1 w.A.M k :=
  unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) y R hy

theorem lattice_point_family_comparison {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h_le_5470 : siegel_uniformization_1 (exi_114 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) (hy' : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y' v) R')
    (hs : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, bou_100 A (y v)) (hX : ∀ v, bou_100 X (y' v)) :
    dist ((tra_117 hν (fun v => y v ⊞₂ y' v) (R + R') hs).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((tra_117 hν y R hy).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (tra_117 hν y' R' hy').exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
  MatrixMeasure_1.uniform_joint_fiber_bound hν exists_ad_nilpotent_eigenvector_of_row_pairings h_le_5470 hy hy' hs hA hX

end Points

section h_arg_10449

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem constant_square_corner_bounds {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : Inv_100 w Γ) {o : ℝ} (hR : wit_102 y (R / t) o) :
    SquareCornerBounds (has_100 hν pt t R fun _ => y) y (2 * o + 22 / t) :=
  MatrixMeasure_1.square_corner_bounds_of_complexity hν exists_ad_nilpotent_eigenvector_of_row_pairings hk ht y hR

theorem invariant_family_complexity {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_loc_4634 : R ≤ R') (z : Fin k → Inv_100 w Γ) {o : ℝ}
    (hz : ∀ v, wit_102 (z v) (R / t) o) : SquareCornerBounds (has_100 hν pt t R z) (has_100 hν pt t R' z) (4 * o + 4 / t) :=
  MatrixMeasure_1.finite_family_filtration_bound hν exists_ad_nilpotent_eigenvector_of_row_pairings hk ht h_loc_4634 z hz

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]

theorem invariant_family_product_bound {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_loc_4634 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, Inv_100 w (Γ' α)) {o : ℝ} (hz : ∀ v α, wit_102 (z v α) (R' / t) o) :
    SquareCornerBounds (has_100 hν pt t R fun v => Inv_100.wei_100 (z v)) (Inv_100.wei_100 fun α => has_100 hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) :=
  MatrixMeasure_1.lattice_point_scale_comparison hν exists_ad_nilpotent_eigenvector_of_row_pairings hk ht h_loc_4634 z hz

end h_arg_10449

end FiniteIndexData

end ExtendedRiemannHypothesis_1
