module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations

open Complex

theorem has_prod_exp_tsum_fibers {α : Type} (f : α × ℕ → ℂ) (hf : Summable f) :
    HasProd (fun a => Complex.exp (∑' j, f (a, j))) (Complex.exp (∑' x, f x)) := by
  exact (hf.hasSum.prod_fiberwise fun a => (hf.prod_factor a).hasSum).cexp

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations
