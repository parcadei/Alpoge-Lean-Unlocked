module
public import P.PderivAevalOfDelta_M40411
public import P.PowerSeriesCoordinateSpecialization_M11162

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField MvPolynomial

def linear_series_coefficient {ι F : Type} [Field F] {T : Finset ι} (w : ι → MvPowerSeries T F) (t : T) (j : ι) :
    F :=
  MvPowerSeries.constantCoeff (MvPowerSeries.pderiv t (w j))

private theorem constant_coeff_aeval_mv_polynomial {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem constant_coeff_aeval_rat_mv_polynomial {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  rw [constant_coeff_aeval_mv_polynomial]
  simp only [hw0]

theorem linear_coeff_coordinate_shift {ι F : Type} [Field F] [DecidableEq ι] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) (s t : T) :
    linear_series_coefficient w s t = if s = t then 1 else 0 := by
  rw [linear_series_coefficient, h_mem_1890 t, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X]
  by_cases h : s = t
  · subst h
    simp
  · simp [h]

theorem linear_coeff_of_formal_solution {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (s : T) (i : ι) (hi : i ∉ T) :
    ∑ j, linear_series_coefficient w s j * aeval x (pderiv j (coordinate_polynomials_1 i)) = 0 := by
  have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (hw i hi)
  simp only [ArithmeticExtensions_2.pderiv_aeval_of_delta, map_zero, map_sum, map_mul, constant_coeff_aeval_rat_mv_polynomial x w hw0]
    at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem power_series_partial_relation {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (BoundedTranscendenceData N : MvPolynomial ι ℤ) (t : T) (j : ι)
    (h : aeval w BoundedTranscendenceData * MvPowerSeries.pderiv t (w j) = aeval w N) :
    aeval x BoundedTranscendenceData * linear_series_coefficient w t j = aeval x N := by
  have h' := congrArg MvPowerSeries.constantCoeff h
  rwa [map_mul, constant_coeff_aeval_rat_mv_polynomial x w hw0, constant_coeff_aeval_rat_mv_polynomial x w hw0] at h'

theorem normalized_chart_coordinate_bound {k : Type} [Field k] [NumberField k] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_ne_208 : z o = 1) {ι : Type} {T : Finset ι}
    (x : ι → F) (definable_exists_of_reindexing : Fin (r + 1) → ι) (hxc : ∀ l, x (definable_exists_of_reindexing l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (Z : PointedFieldExtension k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_loc_16558 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (definable_exists_of_reindexing l))) (h_loc_1613 : ∀ i, aeval Z.ξ (ρ i) = 0) (s : T) :
    w_arith.AmpleCotangent_1.Tangent_1 ρ z (fun l => linear_series_coefficient w s (definable_exists_of_reindexing l)) := by
  have house_zero_2 : ∀ i, aeval (fun l => w (definable_exists_of_reindexing l)) (ρ i) = 0 := fun i => by
    apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    rw [← power_series_coordinate_specialization Z e (fun l => w (definable_exists_of_reindexing l)) h_loc_16558, h_loc_1613, map_zero, map_zero]
  have hcc : ∀ p : MvPolynomial (Fin (r + 1)) k,
      MvPowerSeries.constantCoeff (aeval (fun l => w (definable_exists_of_reindexing l)) p) = aeval z p := fun p => by
    rw [constant_coeff_aeval_mv_polynomial]
    simp only [hw0, hxc]
  refine ⟨fun h => by simpa [h_ne_208] using congrFun h o, fun i => ⟨?_, ?_⟩⟩
  · rw [← hcc, house_zero_2, map_zero]
  · have h := congrArg (fun f => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv s f)) (house_zero_2 i)
    simp only [ArithmeticExtensions_2.pderiv_aeval_of_delta, map_zero, map_sum, map_mul, hcc] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
