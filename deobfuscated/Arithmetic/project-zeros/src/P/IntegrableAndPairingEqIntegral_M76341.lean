module
public import P.EstimateAddLimitLeTranslate_M74262
import P.FiltrationDegreeEqIntegral_M45105

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
namespace PolynomialIntegrals
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem measure_eq_sum_range {z : M.F} {R : ℕ} (h : is_bounded_integral_filtration z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z + (n - R) * Fin_101.eta_100 S = ∑ i ∈ Finset.range n, Fin_101.eta_100 (M := M) (S ⊓ z.step (R - i)) := by
  have top : ∀ i ∈ Finset.Ico (2 * R) n, Fin_101.eta_100 (M := M) (S ⊓ z.step (R - i)) = Fin_101.eta_100 S := fun i hi => by
    have hi : (2 * R : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    have le := z.anti (show (R : ℝ) - i ≤ -R by linarith)
    rw [h.2.1] at le
    rw [top_unique le, inf_top_eq]
  rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_congr rfl top, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← h.bilinear_form_add_eq_sum S, Nat.cast_sub hn]
  push_cast; ring

theorem sum_partial_sums_eq_weighted_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm, add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

theorem model_le_const_top (𝔟 : SaturatedSiegelFamilyData M) : 𝔟 ≤ SaturatedSiegelFamilyData.const ⊤ :=
  SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => by simp [SaturatedSiegelFamilyData.const_top_apply]
theorem const_bot_le (𝔟 : SaturatedSiegelFamilyData M) : SaturatedSiegelFamilyData.const ⊥ ≤ 𝔟 :=
  SaturatedSiegelFamilyData.le_iff_pointwise.2 fun _ => by simp [SaturatedSiegelFamilyData.const_bot_apply]
private theorem indicator_nonpos_ae_eq_neg (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp] with a ha
  simp only [le_iff_lt_or_eq, ha, or_false]

theorem integrable_step_sub_indicator_2 (c : FixedPairDecomposition M) (χ : SaturatedSiegelFamilyData M → ℝ) (h₀ : χ (SaturatedSiegelFamilyData.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (SaturatedSiegelFamilyData.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := And.intro c.low c.high
  have int := integrable_sub_step c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => le_antisymm (model_le_const_top _) (hlo ▸ c.anti ha))
    (fun a ha => le_antisymm (hhi ▸ c.anti ha) (const_bot_le _)) χ h₀
  exact h₁ ▸ int.congr (EventuallyEq.rfl.sub (indicator_nonpos_ae_eq_neg _))

theorem integrable_and_pairing_eq_integral {L : Type*} [CompleteValuedLattice L] (x y : Mri_100 L) :
    Integrable (fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) ∧
      matrix_family_bilinear_form x y = ∫ a, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a < 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) := by
  have e := EventuallyEq.rfl.sub (indicator_nonpos_ae_eq_neg y.mul_volume_ball_le_lintegral_of_circle_average) (f := fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (x.step a)) y)
  exact ⟨(Mri_100.integrable_centered_weighted_tail x y).congr e, (Mri_100.integrable_and_pairing_eq_integral x y).trans (integral_congr_ae e)⟩

theorem const_model_transform_eq {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R)
    (S : M.Sub Unit) : (SaturatedSiegelFamilyData.const S).matrix_action_weight g z R = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z := by
  rw [SaturatedSiegelFamilyData.matrix_action_weight, SaturatedSiegelFamilyData.glue_const S hg, exists_common_integral_basis, weighted_sum_inf, rank_direct_sum_eq_sum, SaturatedSiegelFamilyData.const_rank_eq,
    Fin.sum_univ_eq_sum_range (fun i => Fin_101.eta_100 (M := M) (S ⊓ z.step (R - i)))]
  linarith [hz.bilinear_form_add_eq_sum S]

theorem polynomial_measure_constant_symm (c c' : FixedPairDecomposition M) : c.polynomial_measure_constant c' = c'.polynomial_measure_constant c := by
  simp only [FixedPairDecomposition.polynomial_measure_constant, matrix_family_pairing_comm]

theorem sqrt_le_mul_sqrt {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! hlt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 (hC.trans_lt hlt)).le]

end PolynomialIntegrals
end weighted_atlas_transform
end Ari_102
