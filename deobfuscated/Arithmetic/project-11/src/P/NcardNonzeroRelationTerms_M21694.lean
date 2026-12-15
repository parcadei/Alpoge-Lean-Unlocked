import P.TrivialPolynomialReduction_M00775

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private def nonzero_relation_term_equiv (r m : ℕ) :
    ({v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0}ᶜ : Set (RelationTerm (exponent_vector r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [exponent_vector] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [exponent_vector]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, wed_100⟩ := v
    have h₂ : j ≠ 0 := wed_100
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem ncard_nonzero_relation_terms (r m : ℕ) :
    ({v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0}ᶜ : Set (RelationTerm (exponent_vector r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (nonzero_relation_term_equiv r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem trivial_reduction_zero_terms (r m : ℕ) : TrivialPolynomialReduction {v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0} := by
  intro v wed_100 u _ hu
  simp only [Set.mem_ofPred_eq] at wed_100 ⊢
  omega

private theorem trivial_reduction_erase_max {r m : ℕ} {S : Set (RelationTerm (exponent_vector r (m + 1)))} (hS : TrivialPolynomialReduction S) {y : RelationTerm (exponent_vector r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : TrivialPolynomialReduction (S \ {y}) := by
  intro v wed_100 u hu₁ hu₂
  refine ⟨hS v wed_100.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨wed_100.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact wed_100.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem weight_filtration_shift_bound (h_loc_14014 : trivial_reduction_polynomial_lifting_condition) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : Pol_101 K (exponent_vector r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ weight_filtration_1 p _ K 1 γ) (hδ : 0 < δ)
    (h_le_5759 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (RelationTerm (exponent_vector r (m + 1)))) (c : ℝ), TrivialPolynomialReduction S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → ideal_relation_condition (polynomial_threshold_ideal p c Q) S →
      ideal_relation_condition (polynomial_threshold_ideal p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ h_loc_24781
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using h_loc_24781
  | succ n ih =>
    intro S c hS hsub hn hc h_loc_24781
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have eva_108 : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr eva_108)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have h_loc_2442 : ∀ v ∈ S \ {v : RelationTerm (exponent_vector r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v wed_100 =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr wed_100)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have exists_square_parameter_configuration := h_loc_14014 p K r m S y Q c γ δ e hS hy0 hγ hδ h_le_5759 he hpk h_loc_24781
    have h_loc_14249 := Set.ncard_add_ncard_compl S
    have h_loc_11129 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have h_lt_1189 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (trivial_reduction_erase_max hS hy0 h_loc_2442)
      (fun v wed_100 => ⟨hsub wed_100, by rintro rfl; exact hy0 wed_100⟩) hn' (by omega) exists_square_parameter_configuration
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem polynomial_relation_bound_holds : elimination_of_ratio_multiplier_and_lifting := by
  intro ten_101 h_loc_14014 p _ K _ _ _ r m Q γ δ e hQ hγ hδ h_le_5759 he hp
  have hstart : ideal_relation_condition (polynomial_threshold_ideal p 0 Q) (Set.univ : Set (RelationTerm (exponent_vector r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [finrank_adjoin_le_card_of_galois_labels], by rw [degree_zero_1]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have h_loc_24781 := weight_filtration_shift_bound h_loc_14014 p K r m Q γ δ e hγ hδ h_le_5759 he hp (r * m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, ncard_nonzero_relation_terms]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, exists_weighted_homogeneous_monic_relation⟩ :=
    ten_101 p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (trivial_reduction_zero_terms r m) hγ hδ h_le_5759 he h_loc_24781
  rw [ncard_nonzero_relation_terms] at exists_weighted_homogeneous_monic_relation
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, exists_weighted_homogeneous_monic_relation⟩

end w_arith.MultivariatePolynomialCoefficients
