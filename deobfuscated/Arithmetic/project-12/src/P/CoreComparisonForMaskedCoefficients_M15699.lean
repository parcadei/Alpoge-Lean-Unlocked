import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102

theorem core_comparison_for_masked_coefficients : index_block_core_comparison_condition := by
  intro _ A d T K a Q' y e hK hQ hV
  have hq : (1 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.one_lt
  have tan_101 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := one_pos.trans hq
  have exh_100 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos hq
  have blo_104 : 0 ≤ K.J := hK.scale_j_pos.le
  have hQR : (K.Q : ℝ) ^ 12 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_loc_10616 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left blo_104 (hK.prime_pow_pos 12) hQR
  have h_loc_24509 : (0 : ℝ) < (Q' : ℝ) := (hK.prime_pow_pos 12).trans_le hQR
  have mul_map_div_of_fixed : ∀ x : ℤ, |(x : ℝ)| ≤ Real.exp (w_arith.derivation_finset_prod x) := by
    intro x
    unfold w_arith.derivation_finset_prod
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hy : ∀ v l, |(y v l : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l
    have h2 := (hV.adm v l).2
    have h3 : w_arith.derivation_finset_prod (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by
      have h4 : w_arith.derivation_finset_prod (y v l) - e v l * Real.log ((a.q : ℕ) : ℝ) ≤ K.J / (Q' : ℝ) := by
        rw [le_div_iff₀ h_loc_24509]
        linarith
      linarith
    calc |(y v l : ℝ)| ≤ Real.exp (w_arith.derivation_finset_prod (y v l)) := mul_map_div_of_fixed _
      _ ≤ Real.exp (e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h3
      _ = ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log tan_101]
  have he : ∀ v l, e v l ≤ a.InvolutionPreservingRepresentation l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.homogeneous_relation_matrix l).1
    have hk : 0 ≤ (1 : ℝ) / (T.k : ℝ) := by positivity
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.InvolutionPreservingRepresentation l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 exh_100
  refine ⟨he, fun v l => ?_, ?_, fun v wed_100 => ?_⟩
  ·
    show |((auxiliary_variable_polynomial_transform (a.q : ℕ) a.InvolutionPreservingRepresentation y e v l : ℤ) : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
    simp only [auxiliary_variable_polynomial_transform]
    push_cast
    calc |(y v l : ℝ) * ((a.q : ℕ) : ℝ) ^ (a.InvolutionPreservingRepresentation l - e v l)|
        = |(y v l : ℝ)| * ((a.q : ℕ) : ℝ) ^ (a.InvolutionPreservingRepresentation l - e v l) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg tan_101.le _)]
      _ ≤ (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) * ((a.q : ℕ) : ℝ) ^ (a.InvolutionPreservingRepresentation l - e v l) :=
          mul_le_mul_of_nonneg_right (hy v l) (pow_nonneg tan_101.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  ·
    funext l
    simp [auxiliary_variable_polynomial_transform, hV.zero]
  ·
    have hs : e v = 0 := hV.small v wed_100
    refine ⟨y v, fun l => ?_, ?_⟩
    · simpa [hs] using hy v l
    · funext l
      simp [auxiliary_variable_polynomial_transform, hs]

end w_arith.E.RationalUltrascale
