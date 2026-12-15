import Mathlib
import P.CubicSplittingHeightData_M33870

namespace Deduction_1

section Primes

open NumberField IsDedekindDomain Filter Topology

noncomputable section

def count_prime_ideals {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℕ :=
  {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.ncard

def frobenius_prime_set_1 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (σ : Gal(L/K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
    Q.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q}

end

end Primes

section Line

open NumberField NumberField.InfinitePlace IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

noncomputable section

open scoped Classical in
def IdealCharacterData.four_coordinate_relation {K : Type*} [Field K] [NumberField K] (c : IdealCharacterData K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.ideal_character_condition then s - 1 else 1) * c.ideal_character_series_1 s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def ideal_character_four_coordinate_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : IdealCharacterData K), c.four_coordinate_relation

end

end Line

end Deduction_1
