import P.ExistsUniformModelThreshold_M90124

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma support_coeff_mul_decomposition {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma nested_weight_add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : nested_weight_condition w u F y) (hF' : nested_weight_condition w u F' y) : nested_weight_condition w u (F + F') y := by
  classical
  intro β i m hm
  have log_height_add_le_of_finrank_le : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [log_height_add_le_of_finrank_le] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma nested_weight_neg {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : nested_weight_condition w u F y) : nested_weight_condition w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma nested_weight_monomial {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    nested_weight_condition w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def weighted_polynomial_substitution_condition (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ nested_weight_condition w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma weighted_polynomial_zero : weighted_polynomial_substitution_condition w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma weighted_polynomial_substitution_condition.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : weighted_polynomial_substitution_condition w u a G y F) (hF' : weighted_polynomial_substitution_condition w u a G y F') : weighted_polynomial_substitution_condition w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, hne_107, h_le_1430⟩ := hF
  obtain ⟨R', hR', h_mem_1705, h_loc_11755⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, nested_weight_add h_le_1430 h_loc_11755⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem hne_107 h_mem_1705

private lemma weighted_polynomial_substitution_condition.exi_106 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : weighted_polynomial_substitution_condition w u a G y F) : weighted_polynomial_substitution_condition w u a G y (-F) := by
  obtain ⟨R, hR, hne_107, h_le_1430⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, nested_weight_neg h_le_1430⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem hne_107

private lemma weighted_polynomial_substitution_condition.weighted_polynomial_of_support {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : weighted_polynomial_substitution_condition w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : weighted_polynomial_substitution_condition w u a G y F := by
  obtain ⟨R, hR, hne_107, h_le_1430⟩ := hF'
  refine ⟨R, hR, ?_, h_le_1430⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h hne_107

private lemma weighted_polynomial_condition_sum {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, weighted_polynomial_substitution_condition w u a G y (F i)) : weighted_polynomial_substitution_condition w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => weighted_polynomial_substitution_condition.add) weighted_polynomial_zero hF

private lemma weighted_monomial_support_bound {g : ℕ} (hG : polynomial_family_weight_condition u a g G) (h_le_422 : ∀ v, nested_weight_condition w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → weighted_polynomial_substitution_condition w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c h_loc_13390 hc
  by_cases height_bound_scaled_monomial : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, nested_weight_monomial hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact height_bound_scaled_monomial
  push Not at height_bound_scaled_monomial
  obtain ⟨v, wed_100⟩ := height_bound_scaled_monomial
  obtain ⟨hav, hei_109⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr wed_100)).symm
  have h_loc_21954 : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : weighted_polynomial_substitution_condition w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine weighted_polynomial_condition_sum _ _ fun γ hγ => ?_
    have h_le_1456 := hei_109 γ hγ
    have eva_108 : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at h_le_1456
      exact lt_irrefl _ h_le_1456
    have h_loc_12326 : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, eva_108]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← h_loc_13390, map_add, h_loc_21954]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := support_coeff_mul_decomposition hm
    have h₁ := hc j m₁ hm₁
    have h₂ := h_le_422 v γ k m₂ (h_loc_12326 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.exi_106.weighted_polynomial_of_support ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem weighted_polynomial_property : exists_weighted_bounded_remainder := by
  intro σ φ K _ _ w u a g y G F hG h_le_422 hF
  classical
  rw [as_sum F]
  exact weighted_polynomial_condition_sum _ _ fun β _ => weighted_monomial_support_bound hG h_le_422 _ β _ rfl fun i m hm => hF β i m hm

end w_arith.MultivariatePolynomialCoefficients
