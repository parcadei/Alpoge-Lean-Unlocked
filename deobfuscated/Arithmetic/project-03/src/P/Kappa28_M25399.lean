module
public import P.HeightLeLogOfPlaceBound_M54177
public import P.LogHeightLeLogBound_M32366
public import P.HouseProdLe_M21706

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

def kappa28_1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23_1 kappa25_1 kappa26_1 kappa27_1

def kappa28_computability : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa28_1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end w_arith.Roth_1.Subspace_1
