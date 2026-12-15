import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015

namespace Deduction_1

open NumberField IsDedekindDomain

noncomputable section

def dedekind_norm_bound_3 (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ (σ : Gal(L/K)) (x : ℝ), 2 ≤ x →
    |(count_prime_ideals (frobenius_prime_set_1 σ) x : ℝ) - group_element_weight σ * LieStructureConstants x| ≤
      C * group_element_weight σ * √x * (number_field_constant L + Module.finrank ℚ L * Real.log x)

def discriminant_bound_1 (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ σ : Gal(L/K), 1 < Module.finrank ℚ L →
    ∃ v ∈ frobenius_prime_set_1 σ, (Ideal.absNorm v.asIdeal).Prime ∧
      ¬ ((Ideal.absNorm v.asIdeal : ℤ) ∣ discr L) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ C * number_field_constant L ^ 2

end

end Deduction_1
