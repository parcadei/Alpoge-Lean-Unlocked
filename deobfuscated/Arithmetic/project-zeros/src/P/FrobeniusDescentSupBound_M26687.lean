module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.OpLeftInverse_M44294
public import P.PowUnit_M38715

@[expose] public section

noncomputable section
namespace com_125.Field.PrimeIdealModel
open Ari_102
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PrimeIdealModel 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem frobenius_descent_sup_bound {c : O} (hc : c ≠ 0) {t t' : Matrix κ ι O} (h : ∀ k i, c ∣ t k i - t' k i)
    {Y : B.T.Sub ι} (hY : Y ∈ B.T.C ι) (h_loc_9511 : Y ≤ B.T.o.pow ι) :
    B.frobenius_descent_of_stable t Y ≤ B.frobenius_descent_of_stable t' Y ⊔ B.T.exists_uniform_valuation_bound_of_is_algebraic (B.val c) (B.T.o.pow κ) := by
  classical
  choose r hr using h
  have ht : t = t' + (c • (1 : Matrix κ κ O)) * Matrix.of r := by
    ext k i
    have := hr k i
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    linear_combination this
  have h_loc_12364 : B.frobenius_descent_of_stable (Matrix.of r) Y ∈ B.T.C κ := B.matrix_class_compat (Matrix.of r) Y hY
  have hro : B.frobenius_descent_of_stable (Matrix.of r) Y ≤ B.T.o.pow κ :=
    ((B.matrix_descent_galois_connection (Matrix.of r)).monotone_l h_loc_9511).trans (B.matrix_action_1 (Matrix.of r))
  have hlo_148 : B.frobenius_descent_of_stable ((c • (1 : Matrix κ κ O)) * Matrix.of r) Y =
      B.T.exists_uniform_valuation_bound_of_is_algebraic (B.val c) (B.frobenius_descent_of_stable (Matrix.of r) Y) := by
    rw [← B.op_left_inverse]
    exact B.scalar c hc _ h_loc_12364
  rw [ht]
  refine (B.frobenius_descent_le_sup _ _ Y).trans (sup_le_sup_left ?_ _)
  rw [hlo_148]
  exact (Ari_102.Closed_1.transform_le_transform_iff (T := B.T) _ h_loc_12364 Ari_102.Closed_1.origin_mem_unit_cone_1).2 hro

end com_125.Field.PrimeIdealModel
