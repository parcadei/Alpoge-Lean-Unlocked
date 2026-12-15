import Mathlib
import P.ProjCompSmulAdd_M24072
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

variable {g : ℕ} {p q : Type} [DecidableEq q]

private lemma block_polynomial_eq_block_diagonal (Hp : p → p → MvPolynomial (coordinate_linear_map_2 g × coordinate_linear_map_2 g) ℝ) (J : upper_half_plane_relation g ℝ) :
    blo_100 (fun a b : p × q => if a.2 = b.2 then Hp a.1 b.1 else 0) J =
      blockDiagonal fun _ : q => blo_100 Hp J := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [blo_100, blockDiagonal_apply]
  · simp [blo_100, blockDiagonal_apply, h]

private lemma dir_126 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix p p ℝ) (x w : E) :
    matrix_directional_derivative ℝ (fun y => blockDiagonal fun _ : q => F y) x w = blockDiagonal fun _ : q => matrix_directional_derivative ℝ F x w := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [matrix_directional_derivative, blockDiagonal_apply]
  · simp [matrix_directional_derivative, blockDiagonal_apply, h]

private lemma block_diagonal_eq_kronecker (M : Matrix p p ℝ) :
    (blockDiagonal fun _ : q => M) = kroneckerMap (fun x y => x * y) M (1 : Matrix q q ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [blockDiagonal_apply, kroneckerMap_apply]
  · simp [blockDiagonal_apply, kroneckerMap_apply, one_apply, h]

theorem finite_polynomial_criterion : block_diagonal_replication_exists := by
  intro g p q _ _ _ _ R
  refine ⟨{ ρ := { toFun := fun γ => blockDiagonal fun _ : q => R.ρ γ
                   map_one' := by simp only [map_one]; exact blockDiagonal_one
                   map_mul' := fun a b => by simp only [map_mul]; exact blockDiagonal_mul _ _ }
            mal_100 := { toFun := fun a => blockDiagonal fun _ : q => R.mal_100 a
                         map_add' := fun a b => by simp only [map_add]; exact blockDiagonal_add _ _
                         map_smul' := fun c a => by
                           simp only [map_smul, RingHom.id_apply]; exact blockDiagonal_smul c (fun _ : q => R.mal_100 a) }
            Hp := fun a b => if a.2 = b.2 then R.Hp a.1 b.1 else 0
            pos := ?_, inv := ?_, aev_100 := ?_ }, fun γ => rfl, fun a => rfl⟩
  · intro v wed_100
    rw [block_polynomial_eq_block_diagonal, block_diagonal_eq_kronecker]
    exact (R.pos v wed_100).kronecker PosDef.one
  · intro γ v wed_100
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [block_polynomial_eq_block_diagonal, block_polynomial_eq_block_diagonal, blockDiagonal_map _ _ (Int.cast_zero),
      blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, R.inv γ v wed_100]
  · intro v wed_100 w
    simp only [block_polynomial_eq_block_diagonal, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dir_126, ← blockDiagonal_mul, R.aev_100 v wed_100 w]

end SiegelGeometry.holds_for_admissible_forms
