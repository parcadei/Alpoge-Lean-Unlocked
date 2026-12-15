import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
noncomputable def log_place_coordinate_1 (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  if h : v = w₀ then -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w else 2 * y ⟨v, h⟩ / v.mult

noncomputable def log_place_coordinate (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  Real.exp (log_place_coordinate_1 y v)

variable (K) in
open scoped Classical in
noncomputable def log_space_region : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)

open scoped Classical in
noncomputable def weighted_archimedean_sum (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) : ℂ :=
  ∫ y in log_space_region K, ((∏ v ∈ A, Real.exp (log_place_coordinate_1 y v.1 / 2) : ℝ) : ℂ) *
    exists_aeval_compatible_specialization S w A (fun v ↦ t * log_place_coordinate y v)

variable (K) in
open scoped Classical in
noncomputable def real_place_factor_1 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal}) : ℂ :=
  if A = ∅ then w 0 * ((volume (log_space_region K)).toReal : ℂ) else 0

variable (K) in
noncomputable def real_place_factor_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) : ℂ :=
  (Module.finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2

variable (K) in
noncomputable def real_place_weight (A : Finset {v : InfinitePlace K // v.IsReal}) : ℝ :=
  (Module.finrank ℚ K : ℝ) / 2 + A.card

open scoped Classical in
noncomputable def real_place_kernel (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) : ℂ :=
  ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
    ((Real.exp (-(Real.pi * ∑ v, (v.mult : ℝ) * Real.exp (x v) * v a ^ 2)) : ℝ) : ℂ) *
    exp (∑ v, ((v.mult : ℂ) * s / 2 + (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) * (x v : ℂ))

end graded_family_bound_2

end Deduction_1
