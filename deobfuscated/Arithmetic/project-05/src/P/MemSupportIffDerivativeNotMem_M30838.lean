import P.TrivialPolynomialReduction_M00775

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def residue_polynomial_ideal (q : Ideal (Pol_101 K (exponent_vector r n))) :
    Pol_101 K (exponent_vector r n) →+* MvPolynomial (RelationTerm (exponent_vector r n)) (Pol_101 K (exponent_vector r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (eventually_distance_bound_of_rationality p (exponent_vector r n) K).toRingHom

private theorem mem_support_iff_derivative_not_mem (q : Ideal (Pol_101 K (exponent_vector r n))) (F : Pol_101 K (exponent_vector r n)) (I : Mat_100 (exponent_vector r n)) :
    I ∈ (residue_polynomial_ideal p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def weighted_atlas_condition (q : Ideal (Pol_101 K (exponent_vector r n))) (F : Pol_101 K (exponent_vector r n)) : Prop :=
  ∃ I ∈ (residue_polynomial_ideal p K q F).support, ∃ a ∈ F.support, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ finrank_adjoin_le_card_of_galois_labels p 1 a / p

theorem polynomial_reduction_condition_holds : polynomial_dependence_of_degree_condition := by
  intro ext p _ K _ r n q R θ hq hR exists_weighted_homogeneous_monic_relation hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : RelationTerm (exponent_vector r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * exists_monic_division_degree_bound p v
  have hw : ∀ a : Mat_100 (exponent_vector r n), finrank_adjoin_le_card_of_galois_labels p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : Pol_101 K (exponent_vector r n), x ≠ 0 → x ∣ R → weighted_atlas_condition p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have h_le_745 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (mem_support_iff_derivative_not_mem q _ 0).2 ?_, 0, ?_, by simp [finrank_adjoin_le_card_of_galois_labels]⟩
      · have hcop : eventually_distance_bound_of_rationality p (exponent_vector r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (eventually_distance_bound_of_rationality p (exponent_vector r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih period_pairing_add_left_1 height_ratio_le
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans height_ratio_le)
      obtain ⟨a₁, ha₁, h_loc_9509⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans height_ratio_le)
      unfold weighted_ideal_condition at h_loc_9509
      push Not at h_loc_9509
      obtain ⟨I₁, hle₁, hI₁⟩ := h_loc_9509
      rw [← mem_support_iff_derivative_not_mem] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', h_le_6684⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 exists_weighted_homogeneous_monic_relation) ha
  have hθ : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ θ := by
    calc finrank_adjoin_le_card_of_galois_labels p 1 I ≤ finrank_adjoin_le_card_of_galois_labels p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (mem_support_iff_derivative_not_mem q R I).1 hI (hind I hθ)

end w_arith.MultivariatePolynomialCoefficients
