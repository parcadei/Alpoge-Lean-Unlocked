module

public import P.ExistsMarkedCurveFamily_M13905
public import P.OnePointFactorNeZero_M86677
public import P.ExistsChartForParameterFiber_M49694

@[expose] public section

noncomputable section
namespace com_125
open Ari_102 Polynomial

section Ring
variable {R : Type} [CommRing R]

def polynomial_of_pair (p : R × R) : R[X] := C p.1 * X + C p.2

theorem nat_degree_polynomial_of_pair_le_one (p : R × R) : (polynomial_of_pair p).natDegree ≤ 1 :=
  natDegree_linear_le

end Ring

section Field
variable {K : Type} [Field K]

def frame_index_map (γ : Matrix (Fin 2) (Fin 2) K) (p : K × K) : K × K :=
  (p.1 * γ 0 0 + p.2 * γ 1 0, p.1 * γ 0 1 + p.2 * γ 1 1)

theorem symmetric_power_one_eq_one (γ : Matrix (Fin 2) (Fin 2) K) : weighted_atlas_transform.symmetric_power_matrix γ 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [weighted_atlas_transform.symmetric_power_matrix]

end Field

end com_125
