module

public import P.CubicSplittingHeightData_M17872
public import P.SeparatedScaleBounds_M23067
public import P.RationalMatrixAlgebraConditions_M91135
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.ConstantSquareCornerBounds_M88703

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem endpoint_residue_sequence_bound {w : com_125.FlatUltrafilterModel} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] {k : ℕ}
    {ν : Fin k → ℤ} (hν : Function.Injective ν) (ha : e.AuxiliarySizeBounds a q) (wi : ℤ) (hk : 0 < k)
    (exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) {t : ℝ≥0} {R' R'' : ℕ}
    {y y' : Inv_100 w (Box q)} {o' d : ℝ} (ht : 0 < t) (hR : R' ≤ R'')
    (hy : ∀ v, wit_102 (e.int_100 (ν v) y) (R' / t) o') (hy' : ∀ v, wit_102 (e.int_100 (ν v) y') (R'' / t) o')
    (hd : SquareCornerBounds y y' d) :
    SquareCornerBounds (e.inv_100 hν wi t R' ha y) (e.inv_100 hν wi t R'' ha y') (d + 4 * o' + 10 / t) := by
  have hcp : lattice_point_condition ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v h => exists_ad_nilpotent_eigenvector_of_row_pairings v ?_⟩
    linear_combination h
  have h1 := invariant_family_complexity hν hcp hk ht hR (fun v => e.int_100 (ν v) y) hy
  have outside_exceptional_primes : ∀ v, SquareCornerBounds (e.int_100 (ν v) y) (e.int_100 (ν v) y') d := fun v =>
    (hd.exi_108 (e.prime_system_estimate (ν v))).square_corner_bounds_map 1 (e.box_place_label (ν v))
  have h2 := SquareCornerBounds.has_100 hν hcp hk ht R'' outside_exceptional_primes
  have h3 : SquareCornerBounds (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.int_100 (ν v) y)
      (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => e.int_100 (ν v) y') (d + 4 * o' + 10 / t) := by
    intro X hX
    have exc_101 : (0 : ℝ) ≤ 4 / (t : ℝ) := div_nonneg (by norm_num) t.2
    have := (dist_triangle _ _ _).trans (add_le_add (h1 X hX) (h2 X hX))
    have hlo_156 : (10 : ℝ) / t = 4 / t + 2 / t + 4 / t := by ring
    linarith
  exact ((h3.exi_108 (e.extended_padic_condition ha wi)).square_corner_bounds_map 1 (e.box_place_color a wi)).exists_annihilator_mod_principal 1 e.transform_box e.restrict_series_degree

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
