import P.TrivialPolynomialReduction_M00775
import P.WeightSingle_M29515

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem supported_erase_of_exponent_zero {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem prime_mul_weight_le {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : RelationTerm (exponent_vector r n)} (wed_100 : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * exists_monic_division_degree_bound p v ≤ exists_monic_division_degree_bound p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [exists_monic_division_degree_bound, exponent_vector, wed_100, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem term_weight_le_monomial_weight {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : RelationTerm (exponent_vector r n)} {a : Mat_100 (exponent_vector r n)}
    (ha : a y ≠ 0) : exists_monic_division_degree_bound p y ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := by
  have h := support_partial_degree_add (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, MultivariatePolynomialCoefficients.weight_single_1] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := MultivariatePolynomialCoefficients.unit_weight_nonneg (p := p) (a.erase y)
  have h3 := monic_division_degree_bound_pos (p := p) y
  nlinarith

theorem polynomial_coefficient_condition_proof : polynomial_lifting_of_relation_hypotheses := by
  intro aev_100 dvd two ext pow h_loc_24892 h_arg_12787 local_test_mul_left p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ h_le_5759 he hp h_loc_14297
  classical
  by_contra hnot
  let M : Submonoid (Pol_101 K (exponent_vector r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (polynomial_threshold_ideal p (c + 2 * δ) Q : Set (Pol_101 K (exponent_vector r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx h_loc_19113 => hnot ⟨x, hx, h_loc_19113.2, h_loc_19113.1⟩
  obtain ⟨q, hq, h_le_8361, h_loc_19743⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 h_loc_19743 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hlo_118, hRS, h_arg_6715, h_loc_23105⟩ := pow p K r m S Q c γ δ e hS hQ hδ h_le_5759 he h_loc_14297
  have h_loc_6295 : weighted_ideal_condition p q (ρ * δ) R := by
    refine h_loc_24892 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ h_arg_6715
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact h_le_8361
  have h_loc_14013 : R ∈ weight_filtration_1 p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have commutator_of_weight_vector : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have h_loc_747 : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast commutator_of_weight_vector
    exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h_loc_23105 a ha).trans h_loc_747
  obtain ⟨F, h_irred_44, hne_107, h_arg_1169⟩ := h_arg_12787 p K r (m + 1) q R (ρ * δ) hq hlo_118 h_loc_14013 h_loc_6295
  have hF0 : F ≠ 0 := h_irred_44.ne_zero
  have h_mem_2241 : F ∈ supported K S := dvd _ K S F R hlo_118 hRS hne_107
  have eva_108 : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_mem_542 : F ∈ q := by
    obtain ⟨a, ha⟩ := eva_108
    have h := h_arg_1169 a ha 0 (by
      rw [MultivariatePolynomialCoefficients.adjoint_degree_zero]
      exact div_nonneg (MultivariatePolynomialCoefficients.unit_weight_nonneg a) hp0.le)
    rwa [degree_zero_1, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F h_mem_542 (supported_erase_of_exponent_zero h_mem_2241 h))
  obtain ⟨v, height_cons_one_le_sum, hne_106⟩ := local_test_mul_left p K r (m + 1) F h_irred_44
  set G := D p K (Finsupp.single v 1) F with hG
  have h_loc_17015 : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v 1) = exists_monic_division_degree_bound p v := by
    rw [MultivariatePolynomialCoefficients.weight_single_1, Nat.cast_one, one_mul]
  have h_lt_377 : G ∈ q := by
    refine h_arg_1169 a ha _ ?_
    rw [h_loc_17015, le_div_iff₀ hp0, mul_comm]
    exact (prime_mul_weight_le height_cons_one_le_sum hy).trans (term_weight_le_monomial_weight hay)
  have h_le_6322 : G ∈ supported K S := aev_100 p K r (m + 1) S hS _ F h_mem_2241
  have h_loc_23403 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' eva_108 (finrank_adjoin_le_card_of_galois_labels p 1)
    have h_le_3971 : F ∈ weight_filtration_1 p _ K 1 (F.support.sup' eva_108 (finrank_adjoin_le_card_of_galois_labels p 1)) :=
      mem_iff_support_weight_le.2 fun b hb => Finset.le_sup' (finrank_adjoin_le_card_of_galois_labels p 1) hb
    have hlo_167 := derivative_mem_weight_filtration_2 (Finsupp.single v 1) h_le_3971
    have h_ne_zero_173 : H ≠ 0 := by
      rintro rfl
      exact hne_106 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_ne_zero_173)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * exists_monic_division_degree_bound p u) F H a₁ ha₁ b hb).2
    change finrank_adjoin_le_card_of_galois_labels p 1 a₁ + finrank_adjoin_le_card_of_galois_labels p 1 b ≤ finrank_adjoin_le_card_of_galois_labels p 1 d at hle
    rw [← hH] at hd
    have h_le_4336 := mem_iff_support_weight_le.1 hlo_167 d hd
    rw [h_loc_17015, ht] at h_le_4336
    have := MultivariatePolynomialCoefficients.unit_weight_nonneg (p := p) b
    have := monic_division_degree_bound_pos (p := p) v
    linarith
  obtain ⟨H, h_loc_21825, h_ne_zero_173, h_mem_412⟩ := two _ K S y F G h_irred_44 h_mem_2241 h_le_6322 h_loc_23403
  have h_le_2500 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h_mem_542, h_lt_377⟩)) h_loc_21825
  exact h_ne_zero_173 (hout H h_le_2500 h_mem_412)

end w_arith.MultivariatePolynomialCoefficients
