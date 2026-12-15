module
public import P.ModelLiftingPrinciples_M50596

@[expose] public section

namespace w_arith.Deduction_1.SectorPacking_1
open MvPolynomial w_arith.Deduction_1.BinaryValues_1

private lemma rational_pair_locus_mono {q α : ℝ} (hq : 0 < q) (h_loc_18864 : q ≤ α) : rational_pair_locus q ⊆ rational_pair_locus α := by
  rintro z ⟨h0, h1⟩
  have h_loc_23187 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right h_loc_18864 hx)⟩

private lemma not_complex_realization_of_bound (hT : polynomial_value_condition_1) (hF : polynomial_values_bound_1) {f : BinaryPolynomial_1} {α : ℝ} (hp : binary_polynomial_value_condition_2 f α) :
    ¬ complex_realization_condition f := by
  intro ht
  obtain ⟨n, hn⟩ := hF f (hT f ht)
  obtain ⟨z, -, hz⟩ := hp.2.surjOn ⟨n, rfl⟩
  exact hn ⟨z, hz⟩

private lemma nonnegative_binary_polynomial_estimate (hR : binary_value_or_dyadic_derivation) (hC : polynomial_values_condition) (hT : polynomial_value_condition_1) (hF : polynomial_values_bound_1)
    {f : BinaryPolynomial_1} {α : ℝ} (hp : binary_polynomial_value_condition_2 f α) (hd : 3 ≤ f.totalDegree) {q : ℚ} (hq : 0 < q) (h_loc_18864 : (q : ℝ) ≤ α) :
    binary_value_condition_1 f (rational_pair_locus q) := by
  have hsub := rational_pair_locus_mono (by exact_mod_cast hq) h_loc_18864
  rcases hR f q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC f _ h (hp.2.injOn.mono fun z hz => hsub hz)).elim
  · exact absurd h (not_complex_realization_of_bound hT hF hp)
  · refine absurd ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩ hb
    obtain ⟨n, hn⟩ := hp.2.mapsTo (hsub hz)
    rw [← hn]
    exact Nat.cast_nonneg n

theorem polynomial_value_growth_of_auxiliary_bounds : polynomial_value_range_condition := by
  intro hL hR hY hC hT hF f α hp hd
  have hα := hp.1
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ :=
      (hY f α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right (not_complex_realization_of_bound hT hF hp)
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans tangent_size_one_of_height_axioms
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right tangent_size_one_of_height_axioms hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _
      (nonnegative_binary_polynomial_estimate hR hC hT hF hp hd (by exact_mod_cast hq) rat_norm_inv_two_le_one.le)
      ((hL f).2.1 _ _ hs ((hL f).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have h_loc_23187 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have spe_100 : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact nonnegative_binary_polynomial_estimate hR hC hT hF hp hd (by exact_mod_cast hα) le_rfl

end w_arith.Deduction_1.SectorPacking_1
