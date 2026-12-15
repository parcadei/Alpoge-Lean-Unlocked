module
public import P.ExistsChartForParameterFiber_M33429

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace PointedFieldExtension

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r) {h_arg_4678 : Type}
  {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}

def tangent_minor_cross_identity (ω : HomogeneousMatrixFamily ρ) (I₀ I : Fin Z.n → Fin ω.g) : Z.K :=
  Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I / Z.row_100 (fun a i => Z.gram_form_eq_quadratic_of_sum ω a (Z.D i)) I₀

end PointedFieldExtension

def formal_series_relation {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F)
    (f : MvPowerSeries T F) : Prop :=
  ∃ G H : MvPolynomial ι F, eval x H ≠ 0 ∧ f * aeval w H = aeval w G

section Series

variable {k : Type} [Field k] {r : ℕ} {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}
  (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1)) {ι T F : Type} [Field F] [Algebra k F]
  (w : ι → MvPowerSeries T F) (definable_exists_of_reindexing : Fin (r + 1) → ι)

def coordinate_power_series (a : Fin ω.g) (t : T) : MvPowerSeries T F :=
  ∑ l, aeval (fun l => w (definable_exists_of_reindexing l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (definable_exists_of_reindexing l))

def period_coordinate_series {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  (Matrix.of fun i j => coordinate_power_series ω o w definable_exists_of_reindexing (I i) (ν j)).det

def indexed_power_series {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  period_coordinate_series ω o w definable_exists_of_reindexing ν I * (period_coordinate_series ω o w definable_exists_of_reindexing ν I₀)⁻¹

end Series

end Corollaries_1.GeneratedCotangent_1
