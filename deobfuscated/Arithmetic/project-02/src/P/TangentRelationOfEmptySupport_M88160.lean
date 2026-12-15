module
public import P.Closed_M69270
import P.AevalSmulOfHomogeneous_M19194

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open MvPolynomial

theorem tangent_relation_of_empty_support {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {h_arg_4678 : Type}
    {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} {deg : h_arg_4678 → ℕ}
    (h_le_1549 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : HomogeneousMatrixFamily ρ) (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (h_ne_208 : z o = 1) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : w_arith.AmpleCotangent_1.Tangent_1 ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) := by
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have h_loc_20426 : w_arith.AmpleCotangent_1.Tangent_1 ρ z z := by
    refine ⟨hy.1, fun i => ⟨(hy.2 i).1, ?_⟩⟩
    have h := congrArg (aeval z) (h_le_1549 i).sum_X_mul_pderiv
    simpa [map_sum, (hy.2 i).1] using h
  have hsep : ∑ l, aeval z (ω.c a b l) * z l = 0 :=
    (ω.exists_index_of_distinct_coordinates F z z h_loc_20426).2 ⟨1, by simp⟩ a b
  have h_loc_1676 := ω.glue F z y hy a b o
  rw [h_ne_208, one_pow, one_mul] at h_loc_1676
  have hL : ∑ l, aeval z (ω.c a o l) * y l =
      (∑ l, aeval z (ω.c a b l) * y l) / z b ^ (ω.M + 1) := by
    rw [h_loc_1676, mul_div_cancel_left₀ _ (pow_ne_zero _ hzb)]
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) * ∑ l, aeval z (ω.c a b l) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).aeval_smul_of_homogeneous]
    ring
  rw [hL, hR, hsep, mul_zero, sub_zero]
  field_simp
  rw [one_div, inv_pow, pow_succ]
  field_simp

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
