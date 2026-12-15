module

public import P.ExistsBoundAfterMatrixMap_M00506
public import Q.ExistsNsmulMemLatticeSpan_M92097

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace MonotoneTensorFunctional
variable {P : Type} (F : MonotoneTensorFunctional P)

theorem spec {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (y : V → P) :
    PadicComplexValuation.Spec ℚ V fun u v => F.d (y u) (y v) := by
  have h0 : 0 < F.g y + 1 := by linarith [F.g_nonneg_1 y]
  refine subset_closure ⟨V, inferInstance, inferInstance, inferInstance, F.weighted_polynomial_size y (F.g y + 1),
    F.g y + 1, id, F.weighted_size_germ_bound y (by linarith) h0, h0, ?_⟩
  simp [F.weighted_size_distance y h0, mul_div_cancel₀ _ h0.ne']

theorem common_zero_iff_of_span_eq {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) :
    F.d c z ^ 2 ≤ (1 - r) * F.d x z ^ 2 + r * F.d v z ^ 2 - r * (1 - r) * F.d x v ^ 2 := by
  simpa using ContinuousFiniteSums_1.TranslatedThresholdFamily.cat (F.spec ![x, v, c, z]) (x := 0) (v := 1) (c := 2) hr
    (by simp [PadicComplexValuation.M.is_metric_interpolant, h₁, h₂]) 3

theorem exists_hermitian_quadratic_potential (a b c e : P) :
    F.d a c ^ 2 + F.d b e ^ 2 ≤ F.d a b ^ 2 + F.d b c ^ 2 + F.d c e ^ 2 + F.d e a ^ 2 := by
  simpa [F.dist_comm_1 c b, F.dist_comm_1 a e] using PadicComplexValuation.quadrilateral_dist_sq_le (F.spec ![a, b, c, e]) 0 1 2 3

end MonotoneTensorFunctional

end Ari_102
