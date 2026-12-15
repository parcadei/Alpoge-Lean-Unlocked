import P.TrivialPolynomialReduction_M00775
import P.WeightSingle_M29515

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem card_relation_term (r n : ℕ) : Fintype.card (RelationTerm (exponent_vector r n)) = r * n := by
  let e : RelationTerm (exponent_vector r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem cast_weight_eq_pow_mul (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : Mat_100 (exponent_vector r (m + 1))) :
    (weight (fun v : RelationTerm (exponent_vector r (m + 1)) => p ^ v.1.2) a : ℝ) = finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, exists_monic_division_degree_bound, Pi.one_apply, one_mul, exponent_vector]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem polynomial_dimension_condition_holds : polynomial_symmetry_of_elimination := by
  intro homogeneous_pullback_vanishing ranked_height_criterion low p _ K _ _ _ r m N Q γ hN hp hQ hγ h_le_479
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hlo_102 : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold polynomial_rank_bound
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have h_mem_608 : Q ∈ weight_filtration_1 p _ K 1 (N : ℕ) := mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hγ a ha).le.trans h_le_479
  obtain ⟨ρ, R, hρ, hlo_118, hRs, h_loc_20370, h_loc_14013⟩ :=
    homogeneous_pullback_vanishing p K r m Q N 1 (N + 1) hQ h_mem_608 Nat.one_pos hN (by rw [mul_one]) hlo_102
  set w : RelationTerm (exponent_vector r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have h_loc_17074 : all_support_weights_le w R (c * ρ) := by
    intro a ha
    have h1 := mem_iff_support_weight_le.1 h_loc_14013 a ha
    have h2 := cast_weight_eq_pow_mul p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hne_106, h_le_3485, h_loc_21509, h_loc_2234⟩ := ranked_height_criterion p (RelationTerm (exponent_vector r (m + 1))) K w _ _ R ρ c hρ hlo_118 hRs h_loc_20370 h_loc_17074
  have h_le_8386 : ∀ a ∈ G.support, finrank_adjoin_le_card_of_galois_labels p 1 a ≤ polynomial_rank_bound r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (RelationTerm (exponent_vector r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (h_loc_2234 a ha)
    rw [cast_weight_eq_pow_mul p a, card_relation_term, hc] at h1
    unfold polynomial_rank_bound
    push_cast at h1 ⊢
    have h2 : finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hne_106
  set G' := MultivariatePolynomialCoefficients.comp p _ K (finrank_adjoin_le_card_of_galois_labels p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', MultivariatePolynomialCoefficients.comp, coeff_weightedHomogeneousComponent]
    rfl
  have h_ne_zero_454 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have h_mem_370 : G' ∈ weighted_polynomial_subspace p _ K 1 (finrank_adjoin_le_card_of_galois_labels p 1 a₀) := by
    refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have h_mem_865 : G' ∈ supported K {v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at h_le_3485 ⊢
    intro v wed_100
    obtain ⟨d, hd, h_loc_15804⟩ := (mem_vars_iff_mem_support v).1 wed_100
    exact h_le_3485 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, h_loc_15804⟩)
  have h_mem_974 : G' ∈ polynomial_threshold_ideal p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := MultivariatePolynomialCoefficients.exists_bounded_weight_representative (δ := finrank_adjoin_le_card_of_galois_labels p 1 a₀) hγ h_loc_21509 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (polynomial_threshold_ideal p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (MultivariatePolynomialCoefficients.derivation_of_witt_relations hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, h_loc_16210⟩ := low p K r m G' (finrank_adjoin_le_card_of_galois_labels p 1 a₀) h_ne_zero_454 h_mem_865 h_mem_370
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (h_le_8386 a₀ ha₀)
  · rw [h_loc_16210]
    refine MultivariatePolynomialCoefficients.polynomial_threshold_ideal_mono ?_ Q (MultivariatePolynomialCoefficients.mem_threshold_ideal_add_weight h_mem_974 I)
    push_cast
    linarith

end w_arith.MultivariatePolynomialCoefficients
