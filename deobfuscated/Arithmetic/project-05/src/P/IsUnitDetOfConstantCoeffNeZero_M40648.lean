module
public import P.ExistsBoundedCounterexampleCondition_M30440

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem formal_series_relation.pol_100 {m : Type} (s : Finset m) {f : m → MvPowerSeries T F}
    (hf : ∀ i ∈ s, formal_series_relation x w (f i)) : formal_series_relation x w (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem (series_subalgebra x w) hf

variable {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m (MvPowerSeries T F)}

private theorem exists_series_matrix_lift (hM : ∀ i j, formal_series_relation x w (M i j)) :
    ∃ N : Matrix m m (series_subalgebra x w),
      (series_subalgebra x w).val.toRingHom.mapMatrix N = M :=
  ⟨fun i j => ⟨M i j, hM i j⟩, rfl⟩

theorem formal_series_relation.det (hM : ∀ i j, formal_series_relation x w (M i j)) : formal_series_relation x w M.det := by
  obtain ⟨N, rfl⟩ := exists_series_matrix_lift hM
  rw [← RingHom.map_det]
  exact N.det.2

theorem is_unit_det_of_constant_coeff_ne_zero (h : MvPowerSeries.constantCoeff M.det ≠ 0) :
    IsUnit M.det :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

theorem formal_series_relation.formal_relation_matrix_inv (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hM : ∀ i j, formal_series_relation x w (M i j)) (h : MvPowerSeries.constantCoeff M.det ≠ 0) (i j : m) :
    formal_series_relation x w (M⁻¹ i j) := by
  have hinv : Ring.inverse M.det = M.det⁻¹ := by
    rw [← mul_one (Ring.inverse M.det), ← MvPowerSeries.mul_inv_cancel _ h, ← mul_assoc,
      Ring.inverse_mul_cancel _ (is_unit_det_of_constant_coeff_ne_zero h), one_mul]
  have hadj : formal_series_relation x w (M.adjugate i j) := by
    obtain ⟨N, rfl⟩ := exists_series_matrix_lift hM
    rw [← RingHom.map_adjugate]
    exact (N.adjugate i j).2
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hinv]
  exact ((formal_series_relation.det hM).exi_104 hw0 h).mul hadj

end Corollaries_1.GeneratedCotangent_1
