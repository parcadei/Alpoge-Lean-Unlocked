import P.WeightedIrreducibilityBounds_M10298
import P.ExistsUniformValuationBoundOfIsAlgebra_M07522
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open Matrix PolynomialFunctionFiltration
open Fintype (card)

theorem prime_matrix_condition_of_analytic (hk : siegel_uniformization_of_galois_compatibility) : homogeneous_elimination_and_height_bound := by
  intro ι T _ _ x L k l b h_loc_4676 eventually_one_le_weighted_norm_sq inj hl exi_122 lb hζ h_arg_9783 hL hb
  choose P hP e using fun p : Fin (l * card ι + 1) × ι × Fin l => exists_homogeneous_of_bounded_polynomial eventually_one_le_weighted_norm_sq hL hb hl.pos lb p.1 p.2.1 (inv_mem (pow_mem h_arg_9783 p.2.2.1))
  refine ⟨_, fun j => P ((Fintype.equivFin _).symm j), ?_, fun j => hP _, fun a => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (card ι), pow_succ', sq]
    exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_mul_self _))
  · obtain ⟨c, i, r, tendsto_inv_pow_at_top_zero, h1, h2, h3⟩ := prime_specialization_of_uniformizer eventually_one_le_weighted_norm_sq hk inj hl exi_122 lb hζ a
    have pr : IsPrimitiveRoot (h_loc_4676 ^ r.1) l := hζ.pow_of_coprime _ ((hl.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt tendsto_inv_pow_at_top_zero r.2)).symm)
    have s : ∀ m : ℕ, a + b + m • b = a + (m + 1) • b := fun m => by rw [succ_nsmul', add_assoc]
    refine ⟨Fintype.equivFin _ (c, i, r), _, h_loc_4676 ^ r.1, h2, pr, ?_, ?_, h3⟩
    · simp only [Equiv.symm_apply_apply]
      exact e (c, i, r) a h1
    · have := e (c, i, r) (a + b) fun m => by rw [s]; exact h1 _
      simp only [s] at this
      rw [exists_bounded_eval_multiple (pr.ne_zero hl.ne_zero) pr.pow_eq_one (fun m => x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b)) (by rw [lb, zero_nsmul])] at this
      simp only [Equiv.symm_apply_apply]
      exact this

end CanonicalHeights_1.P
