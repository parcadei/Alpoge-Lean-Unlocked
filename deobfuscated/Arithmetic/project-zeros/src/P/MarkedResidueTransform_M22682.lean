module

public import P.PrimeResidueTransform_M13618

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Pair

open ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {Φ : Type} {r : ℕ}

def marked_residue_transform {m : ℕ} (v : marked_geometric_fiber) (e : Φ × Fin (r + 1) → ZMod m) : Φ × Fin (r + 1) → ZMod m :=
  match v with
  | none => fun p => e (p.1, Fin.rev p.2)
  | some u => fun p => exists_unique_power_series_lift (u : ZMod m) (fun l => e (p.1, l)) p.2

def wt (ρ₀ : ℝ≥0) (α : Φ × Fin (r + 1)) : ℝ≥0 := ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀

end ExtendedRiemannHypothesis_1.Pair
