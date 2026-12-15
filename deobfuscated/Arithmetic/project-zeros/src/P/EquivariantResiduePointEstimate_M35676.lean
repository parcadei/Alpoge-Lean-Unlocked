module

public import P.TendstoCoeffSumSmul_M37836

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

theorem equivariant_residue_point_estimate {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L} {S : EquivariantResidueModel h c p} {𝒢 : Set (h.W.M.F × h.W.M.F)}
    {A : ℝ≥0} {ρ γ : ℝ} (hI : Indep S 𝒢 A ρ γ) (z : h.W.M.F) (hz : projective_point_field_condition h.toExt ρ z) (r : ℕ)
    (y u w : ℕ → h.W.M.F) (pt : ℕ → S.X) (h_loc_99 : ∀ j < r, (y j, u j) ∈ 𝒢)
    (hw : ∀ j < r, projective_point_field_condition h.toExt ρ (w j)) (hap : ∀ j < r, quadruple_pair_condition h.toExt {u j} {z, w j})
    (h0 : ∀ j < r, pt j = S.exists_fixed_tripotent_of_idempotent (A • (u j ⊞₂ w j))) (h1 : ∀ j < r, pt (j + 1) = S.exists_fixed_tripotent_of_idempotent (A • w j)) :
    S.b z (pt 0) - r * ((A : ℝ) * γ) ≤ S.b z (pt r) := by
  have key : ∀ n, n ≤ r → S.b z (pt 0) - n * ((A : ℝ) * γ) ≤ S.b z (pt n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < r := hn
      have ih' := ih hlt.le
      have hd := hI.drop (y n) (u n) (h_loc_99 n hlt) z (w n) hz (hw n hlt) (hap n hlt)
      rw [← h0 n hlt, ← h1 n hlt] at hd
      push_cast
      calc S.b z (pt 0) - ((n : ℝ) + 1) * ((A : ℝ) * γ)
          = (S.b z (pt 0) - n * ((A : ℝ) * γ)) - (A : ℝ) * γ := by ring
        _ ≤ S.b z (pt n) - (A : ℝ) * γ := sub_le_sub_right ih' _
        _ ≤ S.b z (pt (n + 1)) := sub_le_comm.mp (abs_sub_le_iff.mp hd).1
  exact key r le_rfl

theorem scaled_gamma_le_beta_div_pow (k : ℕ) (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem (k + 2)) (r : ℕ) (hr : (r : ℝ) ≤ E.Z) :
    (r : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  obtain ⟨-, hZT, hγ⟩ := hE
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos int_109
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hβ := E.g.beta_condition
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_diff).le
  have h_mem_1604 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := le_trans hZT (le_self_pow₀ hT (by omega))
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := le_trans hγ (inv_anti₀ (pow_pos h_diff _) h_mem_1604)
  rw [hA]
  calc (r : ℝ) * (E.g.β * E.Z * E.γ) ≤ E.Z * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        have h_loc_1851 : 0 ≤ E.g.β * E.Z := (mul_pos hβ h_diff).le
        exact mul_le_mul hr (mul_le_mul_of_nonneg_left hγ' h_loc_1851) (mul_nonneg h_loc_1851 E.gamma_pos_1.le) h_diff.le
    _ = E.g.β * (E.Z ^ k)⁻¹ := by
        field_simp
        ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies

end
