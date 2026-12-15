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

theorem subset_parameter_nonneg {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ subset_parameter x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold subset_parameter
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem subset_parameter_empty {r : ℕ} (x : ℝ) : subset_parameter x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [subset_parameter]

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
  have hx := hK.bounded_complexity_polynomial_locus.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_product_matrix_coordinates]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (extended_function_family Z (K.image_kernel_factorizations z) i int_109 (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (subset_parameter_nonneg hx l.2))
  · rw [card_product_matrix_coordinates]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.hundred_le_Q]) (by norm_num)))
  · intro α γ u hαγ hu
    have h_linIndep_45 : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have house_zero_2 : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have noe_100 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.image_kernel_factorizations z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.image_kernel_factorizations z l - K.prime_parameter_2) := by
      intro v wed_100 l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := wed_100 (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.image_kernel_factorizations z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.prime_parameter_2) * Real.exp (subset_parameter K.x l.2 - K.prime_parameter_2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [BlockMatrixModel.image_kernel_factorizations]; ring
          _ ≤ Real.exp (z α) * Real.exp (subset_parameter K.x l.2 - K.prime_parameter_2) := by gcongr
          _ = Real.exp (K.image_kernel_factorizations z l - K.prime_parameter_2) := by
              rw [← Real.exp_add]; congr 1; simp only [BlockMatrixModel.image_kernel_factorizations, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.image_kernel_factorizations z) K.prime_parameter_2 int_109).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) h_linIndep_45 house_zero_2 noe_100
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        theta_addition_condition_of_plane_curve (transfer_exponent α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [theta_addition_condition_of_plane_curve, transfer_exponent]
      · simp [theta_addition_condition_of_plane_curve, transfer_exponent, hl]
    rw [he] at hg
    exact hg.trans (exp_prime_error_le hK hcard)
  · intro B _ top bot c hs hc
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
        have hoff : subset_parameter K.x (∅ : K.C) ≤ 2 * K.x * K.r + subset_parameter K.x l.2 := by
          rw [subset_parameter_empty]; linarith [subset_parameter_nonneg hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.image_kernel_factorizations z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.prime_parameter_2 +
                (subset_parameter K.x l.2 - K.prime_parameter_2)) := by
              gcongr; simp only [BlockMatrixModel.image_kernel_factorizations]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.prime_parameter_2) *
                Real.exp (subset_parameter K.x l.2 - K.prime_parameter_2) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (subset_parameter K.x l.2 - K.prime_parameter_2) := by gcongr
          _ = Real.exp (K.image_kernel_factorizations z l - K.prime_parameter_2) := by
              rw [← Real.exp_add]; congr 1; simp only [BlockMatrixModel.image_kernel_factorizations, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.image_kernel_factorizations z) K.prime_parameter_2 int_109).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) h_linIndep_45
      (fun v l hl => hnone v l hl) noe_100
    exact ⟨g, hg.trans ((exp_prime_error_le hK hcard).trans (power_error_le_quarter hK))⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
