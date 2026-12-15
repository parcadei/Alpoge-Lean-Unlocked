module

public import P.ExistsFiniteFiberOffExceptionalSet_M11855

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

def reduction_finset_element (G : ReductionCompatible W j) (g : fib_100 p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => if l ∈ s then reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g l)) else G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g l))

def InvariantSpanningFamily (g : fib_100 p j) (s : Finset ℕ) (d : ℕ) (AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)) : Prop :=
  finitary_linear_group.GeneratedFunctionAlgebra g d ∧ s ⊆ Finset.range d ∧ AnalyticParametrization = Submodule.span (ZMod p) ((fun l => reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g l)) '' s)

open Classical in
def projective_reduction_family (G : ReductionCompatible W j) (AnalyticParametrization : Submodule (ZMod p) (finite_coordinate_space p)) (d : ℕ) : W.M.F :=
  if h : ∃ integral_and_residue_independent : fib_100 p j × Finset ℕ, InvariantSpanningFamily integral_and_residue_independent.1 integral_and_residue_independent.2 d AnalyticParametrization then reduction_finset_element G h.choose.1 h.choose.2 d else 0

def period_map_absolute_value_bound (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (finite_coordinate_space p) :=
  Finsupp.supported _ _ (Finset.range d : Set ℕ)

def reduction_coefficient (G : ReductionCompatible W j) (d : ℕ) : W.M.F := projective_reduction_family G (period_map_absolute_value_bound p d) d

def fiber_measure_element (D : CommonMeasureFamily W) (η l : ℝ) (g : fib_100 p j) (d : ℕ) : W.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range d) (fun i => val_166 D η l j (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ⊞₂ finite_coordinate_element W (prime_measure_indices (p ^ (j + 1)) even_embedding d)

def chart_reduction_value (D : CommonMeasureFamily W) (η l : ℝ) (G : ReductionCompatible W j) (g : fib_100 p j) (φ : CommonFormallyEtaleHypersurfaceChart p) (d : ℕ) : W.M.F :=
  projective_reduction_family G (LinearMap.ker φ ⊓ period_map_absolute_value_bound p d) d ⊞₂ fiber_measure_element D η l g d

open Classical in
def chart_measure_element (D : CommonMeasureFamily W) (η l : ℝ) (G : ReductionCompatible W j) (φ : CommonFormallyEtaleHypersurfaceChart p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then chart_reduction_value D η l G 1 φ h.choose else 0

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
