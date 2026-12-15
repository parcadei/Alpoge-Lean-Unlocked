module

public import P.ExistsResidueSpecialization_M57832
public import P.SmallRangeSequence_M63347

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition

structure EventualResidueModel (X : determinant_product_equations) (R : UltrafilterScale) extends ResidueDerivationData R where
  exact : ∀ᶠ p in R.prime_scale_filter, X p.2 (A.res p.2) R.n (ζ p) (valuation_specialization_of_integral_generator p.1)
  normal : ∀ᶠ p in R.prime_scale_filter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)) a,
    siegel_uniformization_1 (fun ω α => E α ω) →
      (ζ p E a).exists_computable_theta_level = ProbabilityTheory.gaussianReal 0 (MetricCone.isi_100 (ζ p E a) ^ 2).toNNReal

end Ari_102.Pri_101
