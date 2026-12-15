import P.HeightLeLogOfPlaceBound_M03942
import P.LogHeightLeLogBound_M26910
import P.HouseProdLe_M89876
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
def kappa28_1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23_1 kappa25_1 kappa26_1 kappa27_1

def kappa28_computability : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa28_1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end ExplicitBounds_1.EffectiveSubspace_1
