module
public import P.DerivationMvPolynomialAeval_M84166

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}
  (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1)) {ι F : Type} [Fintype ι] [Field F]
  [Algebra k F] {T : Finset ι} {coordinate_polynomials_1 : ι → MvPolynomial ι ℤ} {x : ι → F}
  (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x)
  {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
  (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
  (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (definable_exists_of_reindexing : Fin (r + 1) → ι)
include hx hw0 h_mem_1890 hw

omit [Fintype ι] hx hw0 h_mem_1890 hw in
private theorem formal_series_relation_aeval (p : MvPolynomial (Fin (r + 1)) k) :
    formal_series_relation x w (aeval (fun l => w (definable_exists_of_reindexing l)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    exact formal_relation_constant _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p l hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (formal_series_relation_apply (definable_exists_of_reindexing l))

theorem coordinate_series_relation (a : Fin ω.g) (t : T) :
    formal_series_relation x w (coordinate_power_series ω o w definable_exists_of_reindexing a t) := by
  rw [← mem_series_subalgebra_iff]
  refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
  · exact formal_series_relation_aeval (x := x) (w := w) definable_exists_of_reindexing _
  · exact formal_series_relation.bounded_of_pderiv_relations hx hw0 h_mem_1890 hw (formal_series_relation_apply (definable_exists_of_reindexing l)) t

theorem formal_series_relation_matrix {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    formal_series_relation x w (period_coordinate_series ω o w definable_exists_of_reindexing ν I) := by
  let M : Matrix (Fin n) (Fin n) (series_subalgebra x w) := Matrix.of fun i j =>
    ⟨coordinate_power_series ω o w definable_exists_of_reindexing (I i) (ν j), coordinate_series_relation ω o hx hw0 h_mem_1890 hw definable_exists_of_reindexing (I i) (ν j)⟩
  have h : period_coordinate_series ω o w definable_exists_of_reindexing ν I = (series_subalgebra x w).val M.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h, ← mem_series_subalgebra_iff]
  exact SetLike.coe_mem _

theorem formal_series_relation_of_nonzero {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (period_coordinate_series ω o w definable_exists_of_reindexing ν I₀) ≠ 0) :
    formal_series_relation x w (indexed_power_series ω o w definable_exists_of_reindexing ν I₀ I) :=
  (formal_series_relation_matrix ω o hx hw0 h_mem_1890 hw definable_exists_of_reindexing ν I).mul
    ((formal_series_relation_matrix ω o hx hw0 h_mem_1890 hw definable_exists_of_reindexing ν I₀).exi_104 hw0 h₀)

end Corollaries_1.GeneratedCotangent_1
