import P.MvPolynomialSystemCondition_M49028

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private lemma weight_rename_of_proportional (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : RelationTerm (fun _ : ι => n) → RelationTerm (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p ω' (a.mapDomain e) = c * finrank_adjoin_le_card_of_galois_labels p ω a := by
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [exists_monic_division_degree_bound, he, hω, nsmul_eq_mul]
  ring

private lemma exists_support_preimage_of_rename_1 {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem polynomial_dependence_condition_holds : polynomial_dependence_condition := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename_1 _ G hd
    have h : finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (weight_rename_of_proportional p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := exists_support_preimage_of_rename_1 _ G hd
    have h : γ ≤ finrank_adjoin_le_card_of_galois_labels p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (weight_rename_of_proportional p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
