module
public import P.LocalProfileEqReduction_M71243
public import P.AnalyticLocalSection_M17281
public import P.PolynomialReconstructionConditions_M79224
public import P.SmulLocalDerivative_M12131
import P.AdjoinGenEqTop_M54361
import P.ResidueZpowParameter_M03688

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K]

theorem valuation_scalar_eq_res_trace {t : K} (ht : valuation_tuple_condition k t) :
    ∃ res : k → k⟮t⟯ →ₗ[k] k, (∀ a, FramePoleData.RationalResidueFunctional k (res a) (AdjoinSimple.gen k t) {a}) ∧
      ∀ (a : k) (g : K), valuation_scalar_value k t (local_rational_function t a g) = res a (Algebra.trace k⟮t⟯ K g) := by
  classical
  let := lie_word_functional_of_finite_extension (k := k) ht
  have hg := valuation_condition_gen (k := k) ht
  set ξ := AdjoinSimple.gen k t with hξ
  have hB : ∀ a : k, ∃ b : PadicComplexValuation k k⟮t⟯, 0 < b.valuation_pow_degree_le_of_total_degree_le (ξ - algebraMap k k⟮t⟯ a) ∧
      b.valuation_pow_degree_le_of_total_degree_le (ξ - algebraMap k k⟮t⟯ a) = 1 := fun a => (base_scalar_identity ht a).exists
  choose B hB using hB
  let res : k → k⟮t⟯ →ₗ[k] k := fun a =>
    { toFun := exists_surjective_residue_map_1 k ξ (B a)
      map_add' := residue_factorization_add hg (B a)
      map_smul' := fun c h => by
        rw [Algebra.smul_def, residue_map_mul_constant hg, RingHom.id_apply, smul_eq_mul] }
  refine ⟨res, fun a => ?_, fun a g => ?_⟩
  · have hlt : (B a).1 (ξ - algebraMap k k⟮t⟯ a) < 1 := by
      have eva_108 : ξ - algebraMap k k⟮t⟯ a ≠ 0 := fun e => hg.1 (by
        rw [sub_eq_zero.1 e]
        exact isAlgebraic_algebraMap _)
      exact ((B a).valuation_factor_pos_of_finite eva_108).1 (hB a).1
    have h_le_668 : (B a).1 ξ ≤ 1 := by
      rw [show ξ = (ξ - algebraMap k k⟮t⟯ a) + algebraMap k k⟮t⟯ a by ring]
      exact (B a).1.map_add_le hlt.le (valuation_algebra_map_le_one_3 _ a)
    refine ⟨hg.1, fun G D hD => ?_, fun b hb => ?_, fun b hb n hn => ?_⟩
    · have h_loc_21159 := hD a rfl
      have hdiff : (B a).1 (aeval ξ D - algebraMap k k⟮t⟯ (D.eval a)) < 1 := by
        have e : aeval ξ D - algebraMap k k⟮t⟯ (D.eval a) =
            (ξ - algebraMap k k⟮t⟯ a) * aeval ξ (D /ₘ (X - C a)) := by
          conv_lhs => rw [← modByMonic_add_div D (X - C a), modByMonic_X_sub_C_eq_C_eval]
          simp
        rw [e, map_mul]
        exact mul_lt_one_of_lt_of_le hlt (valuation_aeval_le_one_of_le_one_1 _ h_le_668 _)
      have h_le_3096 : (B a).1 (aeval ξ D) ≤ 1 := valuation_aeval_le_one_of_le_one_1 _ h_le_668 _
      have h_le_3934 : 1 ≤ (B a).1 (aeval ξ D) := by
        refine le_of_not_gt fun h => h_loc_21159 ?_
        rw [← (B a).eval_eq_quadratic_remainder hdiff]
        exact ((B a).ev_eq_zero_iff_valuation_lt_one h_le_3096).2 h
      refine residue_eq_zero_of_derivative_bound hg (B a) ?_
      rw [map_mul, map_div₀]
      refine mul_le_one' ?_ (valuation_derivation_le_one (B a) h_le_668)
      exact div_le_one_of_le₀ ((valuation_aeval_le_one_of_le_one_1 _ h_le_668 _).trans h_le_3934) zero_le
    · rw [Set.mem_singleton_iff.1 hb]
      change exists_surjective_residue_map_1 k ξ (B a) _ = 1
      have := residue_shifted_pole hg a 1 (B a) (hB a).1
      rw [pow_one] at this
      rw [this, (hB a).2]
      simp
    · rw [Set.mem_singleton_iff.1 hb]
      change exists_surjective_residue_map_1 k ξ (B a) _ = 0
      rw [residue_shifted_pole hg a n (B a) (hB a).1]
      simp only [show n ≠ 1 by omega, ↓reduceIte]
  · have exc_101 : t - algebraMap k K a ≠ 0 := fun e => ht.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    change _ = exists_surjective_residue_map_1 k ξ (B a) _
    rw [← adjoin_element_property ht g (B a), valuation_scalar_value]
    refine finsum_congr fun Q => ?_
    rw [finsum_eq_if]
    have hiff : (adjoin_differential_lie_comparison t).exists_residue_specialization Q = B a ↔ Q.1 (t - algebraMap k K a) < 1 :=
      (residue_zero_iff_lt_one ht a Q (B a) (hB a).1).trans (Q.valuation_factor_pos_of_finite exc_101)
    by_cases h : Q.1 (t - algebraMap k K a) < 1
    · simp only [local_rational_function, h, hiff.2 h, ↓reduceIte]
    · simp only [local_rational_function, h, mt hiff.1 h, ↓reduceIte]
      simpa using residue_map_mul_constant ht Q 0 0

end w_arith.scalar_extension_condition_1
