import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply FilteredValuationUnit)

namespace separated_scale_invariance_and_permutation

variable {A : MaskedCoefficientBounds} {n : ℕ}

theorem invariant_siegel_family_mono_2 {S : SubobjectIntervalQuotient A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → augmented_index_sum}
    {p p' : ℝ} (h : S.Inv_100 Z p) (hp : p ≤ p') : S.Inv_100 Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem card_product_matrix_coordinates (K : BlockMatrixModel A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem exponential_error_le_quarter {K : BlockMatrixModel A n} (h : K.ScaleSeparationBounds_1) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.residue_polynomial_1 - K.prime_parameter_2)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.mul_pow_le_of_mul_le (i := 60) (j := 80) (by norm_num), h.prime_pow_pos 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) * 4 = 8 * c * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by ring
    _ ≤ K.π := h.analytic_component_size.2

theorem exp_prime_error_le {K : BlockMatrixModel A n} (h : K.ScaleSeparationBounds_1) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.prime_parameter_2) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.residue_polynomial_1 := mul_nonneg (Nat.cast_nonneg n) h.bounded_complexity_polynomial_locus.2.1
  have he : Real.exp (-K.prime_parameter_2) ≤ Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.prime_parameter_2)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.mul_pow_le_of_mul_le (i := 35) (j := 80) (by norm_num), h.prime_pow_pos 35]
  rw [le_div_iff₀ (h.prime_pow_pos 20)]
  calc 2 * c * Real.exp (-K.prime_parameter_2) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) * (K.Q : ℝ) ^ 20 := by
          have := h.prime_pow_pos 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by ring
    _ ≤ K.π := h.analytic_component_size.2

theorem power_error_le_quarter {K : BlockMatrixModel A n} (h : K.ScaleSeparationBounds_1) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.analytic_component_size.1.le (by norm_num)
    (by linarith [h.mul_pow_le_of_mul_le (i := 0) (j := 20) (by norm_num)])

end separated_scale_invariance_and_permutation

open separated_scale_invariance_and_permutation in
theorem core_condition_holds : prime_distribution_of_number_field_condition := by
  intro hB A n K hK
  have extended_function_family : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → augmented_index_sum) (z : 𝒜 → ℝ) (i : ℕ),
      CharZeroCoordinateData Z z 0 → (∀ α, K.prime_parameter_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.Inv_100 Z (i * K.π) ∧ K.S.Inv_100 Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i int_109 hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := invariant_siegel_family_mono_2 ((hB Z z K.prime_parameter_2 int_109).1 K.S hz) (exponential_error_le_quarter hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨invariant_siegel_family_mono_2 h4 ?_, h4⟩
    nlinarith [hK.analytic_component_size.1]
  refine ⟨extended_function_family, ?_⟩
  intro σ _ _ Z z int_109 hσ
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_product_matrix_coordinates]
    push_cast
    gcongr
    exact_mod_cast hσ
  suffices finite_polynomial_system_estimate : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), FilteredValuationUnit top bot → (∀ β, K.prime_parameter_2 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.prime_parameter_2) ≤ Real.exp (z (top β) - K.exists_common_exceptional_integer I)) →
      ∃ g : configuration_permutation_subgroup, uniform_polynomial_criterion (permute_configuration g Z) (cont_diff_at_complex_linear_apply (weighted_incidence_operator_1 top bot c) Z) (K.π / (K.Q : ℝ) ^ 20) by
    refine ⟨fun _ i hi => (extended_function_family Z (K.image_kernel_factorizations z) i int_109 (fun _ => le_max_left _ _) ?_ hi).1, fun α γ u hαγ hγ hu => ?_,
      fun top bot c hs hz hc => (finite_polynomial_system_estimate top bot c hs hz hc).imp fun _ hg => hg.trans (power_error_le_quarter hK)⟩
    · rw [card_product_matrix_coordinates]
      exact Nat.mul_le_mul_right _ (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num)))
    · have he : weighted_incidence_operator_1 (fun _ : Unit => α) (fun _ => γ) (fun _ => (Pi.single ∅ u : K.C → ℤ)) = lift_exponent_transform (transfer_exponent α γ u) := by
        funext v ⟨a, I⟩
        by_cases hI : I = ∅ <;> by_cases hl : a = α <;> simp [weighted_incidence_operator_1, lift_exponent_transform, transfer_exponent, hI, hl, eq_comm (a := α)]
      refine he ▸ finite_polynomial_system_estimate _ _ _ ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩ (fun _ => hγ) fun _ I => ?_
      by_cases hI : I = ∅
      · simpa [hI, BlockMatrixModel.exists_common_exceptional_integer] using hu
      · simpa [hI] using (Real.exp_pos _).le
  · intro B _ top bot c hs hz hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have h_linIndep_45 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have noe_100 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.image_kernel_factorizations z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.image_kernel_factorizations z l - K.prime_parameter_2) := by
      intro v wed_100 l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := wed_100 (bot β₀, ∅)
        have hcb := hc β₀ l.2
        rw [show K.image_kernel_factorizations z (bot β₀, ∅) = z (bot β₀) by simp [BlockMatrixModel.image_kernel_factorizations, BlockMatrixModel.exists_common_exceptional_integer, hz β₀]] at hb
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀)) := by gcongr
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + K.prime_parameter_2) * Real.exp (-K.prime_parameter_2) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right]
          _ ≤ Real.exp (z (top β₀) - K.exists_common_exceptional_integer l.2) * Real.exp (-K.prime_parameter_2) := by gcongr
          _ ≤ Real.exp (K.image_kernel_factorizations z l - K.prime_parameter_2) := by
              rw [← Real.exp_add, h₀]
              exact Real.exp_le_exp.2 (sub_le_sub_right (le_max_right _ _) _)
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.image_kernel_factorizations z) K.prime_parameter_2 int_109).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) h_linIndep_45
      (fun v l hl => hnone v l hl) noe_100
    exact ⟨g, hg.trans (exp_prime_error_le hK hcard)⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
