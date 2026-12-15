import P.RankCokernelEqDegreeDet_M11560
import P.ProjectiveMatrixDescent_M46529

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : GaloisEquivariantPlaneData k d}

theorem Dua_100.polynomial_span_of_det_ne_zero (hb : Dua_100 φ b) {h : Fin k → A} {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') (dif_105 : M.det ≠ 0) (N : Submodule ℂ A)
    (hN : ∀ y, y ∈ N ↔ ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * h a) :
    Module.rank ℂ (A ⧸ N) = M.det.natDegree := by
  let L : (Fin k → ℂ[X]) →ₗ[ℂ] A :=
    { toFun := fun q => ∑ a, aeval φ (q a) * b a
      map_add' := fun q q' => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum] }
  let e : (Fin k → ℂ[X]) ≃ₗ[ℂ] A :=
    LinearEquiv.ofBijective L ⟨fun _ _ => hb.polynomial_matrix_weight_eq_add_of_gap_bases, fun y => (hb y).exists.imp fun _ h => h.symm⟩
  have hL : ∀ q, e (M.vecMulLinear q) = ∑ a, aeval φ (q a) * h a := fun q => by
    change ∑ a, aeval φ (∑ a', q a' * M a' a) * b a = _
    simp only [hM, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have is_unit_of_matrix_base_change : ((LinearMap.range M.vecMulLinear).restrictScalars ℂ).map (e : (Fin k → ℂ[X]) →ₗ[ℂ] A) = N := by
    ext y
    rw [hN]
    exact ⟨fun ⟨_, ⟨q, hq⟩, hy⟩ => ⟨q, by rw [← hL, hq]; exact hy.symm⟩,
      fun ⟨q, hq⟩ => ⟨_, ⟨q, rfl⟩, (hL q).trans hq.symm⟩⟩
  rw [← rank_cokernel_eq_degree_det M dif_105, ← (Submodule.Quotient.equiv _ _ e is_unit_of_matrix_base_change).rank_eq,
    (Submodule.Quotient.restrictScalarsEquiv ℂ _).rank_eq]

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
