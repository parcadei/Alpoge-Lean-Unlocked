import P.ClosedProjectiveEmbedding_M93602
import P.ClosedOfHomogeneousReparametrization_M28918
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5.ContainsSpecialLinear_1
open AlgebraicCoordinates_1
variable {ν : ℕ}
open MvPolynomial Module ValuedFieldExtensions_6
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L)

section
variable {O} {K : ℕ} {p q : ClosedProjectiveEmbedding ν L} {t t' : O.ValueGroup}
theorem has_normalized_inverse_data.mul (h : has_normalized_inverse_data O K p t) (h' : has_normalized_inverse_data O K q t') : has_normalized_inverse_data O K (p * q) (t * t') := by
  intro α hα
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Valuation.map_sum_le _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ α.degree := Finsupp.degree_mono (hx ▸ le_self_add)
  have h2 : x.2.degree ≤ α.degree := Finsupp.degree_mono (hx ▸ le_add_self)
  rw [map_mul]
  exact mul_le_mul' (h _ (h1.trans hα)) (h' _ (h2.trans hα))
theorem normalized_inverse_data_add (h : has_normalized_inverse_data O K p t) (h' : has_normalized_inverse_data O K q t) : has_normalized_inverse_data O K (p + q) t := by
  intro α hα
  rw [map_add]
  exact (Valuation.map_add _ _ _).trans (max_le (h α hα) (h' α hα))
theorem normalized_inverse_data_zero : has_normalized_inverse_data O K (0 : ClosedProjectiveEmbedding ν L) t := by
  intro α _
  rw [map_zero, map_zero]
  exact zero_le
theorem normalized_inverse_data_sum {ι : Type} (s : Finset ι) (f : ι → ClosedProjectiveEmbedding ν L) (h : ∀ i ∈ s, has_normalized_inverse_data O K (f i) t) :
    has_normalized_inverse_data O K (∑ i ∈ s, f i) t := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact normalized_inverse_data_zero
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact normalized_inverse_data_add (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
theorem normalized_inverse_one : has_normalized_inverse_data O K (1 : ClosedProjectiveEmbedding ν L) 1 := by
  intro α _
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · rw [map_one]
  · rw [map_zero]; exact zero_le
theorem normalized_inverse_data_algebra_map (c : L) (hc : O.valuation c ≤ t) : has_normalized_inverse_data O K (algebraMap L (ClosedProjectiveEmbedding ν L) c) t := by
  intro α _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, MvPowerSeries.coeff_one, smul_eq_mul]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero, map_zero]; exact zero_le
theorem normalized_inverse_data_prod_1 {ι : Type} (s : Finset ι) (f : ι → ClosedProjectiveEmbedding ν L) (h : ∀ i ∈ s, has_normalized_inverse_data O K (f i) 1) :
    has_normalized_inverse_data O K (∏ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty]; exact normalized_inverse_one
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have := has_normalized_inverse_data.mul (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
    rwa [mul_one] at this
theorem normalized_inverse_data_pow_2 (h : has_normalized_inverse_data O K p 1) (n : ℕ) : has_normalized_inverse_data O K (p ^ n) 1 := by
  induction n with
  | zero => rw [pow_zero]; exact normalized_inverse_one
  | succ n ih =>
    rw [pow_succ]
    have := has_normalized_inverse_data.mul ih h
    rwa [mul_one] at this
theorem has_normalized_inverse_data.aeval {ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L} (h : ∀ a, has_normalized_inverse_data O K (ξ a) 1) {P : EmbeddingParameters L ν} (hP : IndependentResidueFamily O P t) : has_normalized_inverse_data O K (aeval ξ P) t := by
  classical
  rw [P.as_sum, map_sum]
  refine normalized_inverse_data_sum _ _ fun m _ => ?_
  rw [MvPolynomial.aeval_monomial]
  have := has_normalized_inverse_data.mul (normalized_inverse_data_algebra_map (P.coeff m) (hP m))
    (normalized_inverse_data_prod_1 m.support (fun i => ξ i ^ m i) fun i _ => normalized_inverse_data_pow_2 (h i) (m i))
  rwa [mul_one] at this
theorem exists_maximal_coefficient_1 {α : Fin ν →₀ ℕ} (h : has_normalized_inverse_data O K p (O.valuation (p.coeff α))) (hα : α.degree ≤ K) :
    ∃ α' : Fin ν →₀ ℕ, α'.degree ≤ α.degree ∧ O.valuation (p.coeff α') = O.valuation (p.coeff α) ∧
      ∀ δ : Fin ν →₀ ℕ, δ.degree ≤ K → MonomialOrder.degLex.toSyn δ < MonomialOrder.degLex.toSyn α' →
        O.valuation (p.coeff δ) < O.valuation (p.coeff α) := by
  obtain ⟨s, ⟨hs1, det_eq_weight_two_minor⟩, stable_subspace_of_commuting_span⟩ := (wellFounded_lt (α := MonomialOrder.degLex.syn (σ := Fin ν))).has_min
    {s | (MonomialOrder.degLex.toSyn.symm s).degree ≤ K ∧
      O.valuation (p.coeff (MonomialOrder.degLex.toSyn.symm s)) = O.valuation (p.coeff α)}
    ⟨MonomialOrder.degLex.toSyn α, by simp [hα]⟩
  refine ⟨MonomialOrder.degLex.toSyn.symm s, ?_, det_eq_weight_two_minor, ?_⟩
  · have hle : s ≤ MonomialOrder.degLex.toSyn α := by
      by_contra hc
      exact stable_subspace_of_commuting_span _ ⟨by simpa using hα, by simp⟩ (lt_of_not_ge hc)
    have : MonomialOrder.degLex.toSyn (MonomialOrder.degLex.toSyn.symm s) ≤ MonomialOrder.degLex.toSyn α := by
      simpa using hle
    exact Finsupp.DegLex.monotone_degree this
  · intro δ hδ hlt
    refine lt_of_le_of_ne (h δ hδ) ?_
    intro heq
    exact stable_subspace_of_commuting_span (MonomialOrder.degLex.toSyn δ) ⟨by simpa using hδ, by simpa using heq⟩ hlt

theorem has_normalized_inverse_data.exists_product_coeff_of_bounded_degree {α β : Fin ν →₀ ℕ} (h : has_normalized_inverse_data O K p (O.valuation (p.coeff α))) (h' : has_normalized_inverse_data O K q (O.valuation (q.coeff β)))
    (hK : α.degree + β.degree ≤ K) : ∃ γ : Fin ν →₀ ℕ, γ.degree ≤ α.degree + β.degree ∧
      O.valuation ((p * q).coeff γ) = O.valuation (p.coeff α) * O.valuation (q.coeff β) := by
  classical
  have h_loc_12658 : α.degree ≤ K := le_trans (Nat.le_add_right _ _) hK
  have h_le_3678 : β.degree ≤ K := le_trans (Nat.le_add_left _ _) hK
  by_cases hp0 : O.valuation (p.coeff α) = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have h0 : O.valuation (p.coeff 0) = 0 := le_antisymm (hp0 ▸ h 0 (by simp)) (by simp)
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, map_mul, h0, hp0,
      zero_mul, zero_mul]
  by_cases tan_101 : O.valuation (q.coeff β) = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have h0 : O.valuation (q.coeff 0) = 0 := le_antisymm (tan_101 ▸ h' 0 (by simp)) (by simp)
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, map_mul, h0, tan_101,
      mul_zero, mul_zero]
  obtain ⟨α', h_arg_12731, h_arg_6030, h_le_4713⟩ := exists_maximal_coefficient_1 h h_loc_12658
  obtain ⟨β', h_arg_3827, h_arg_2623, h_arg_1433⟩ := exists_maximal_coefficient_1 h' h_le_3678
  refine ⟨α' + β', ?_, ?_⟩
  · rw [map_add]; omega
  have hmem : (α', β') ∈ Finset.HasAntidiagonal.antidiagonal (α' + β') := by simp
  have h_loc_3471 : O.valuation (p.coeff α' * q.coeff β') =
      O.valuation (p.coeff α) * O.valuation (q.coeff β) := by rw [map_mul, h_arg_6030, h_arg_2623]
  rw [MvPowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem, Valuation.map_add_eq_of_lt_left, h_loc_3471]
  rw [h_loc_3471]
  apply Valuation.map_sum_lt _ (mul_ne_zero hp0 tan_101)
  intro x hx
  obtain ⟨eva_108, hx⟩ := Finset.mem_erase.1 hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have exists_weighted_homogeneous_monic_relation := congrArg Finsupp.degree hx
  rw [map_add, map_add] at exists_weighted_homogeneous_monic_relation
  have exists_normalized_moment_derivative : x.1.degree ≤ K := by omega
  have has_deriv_at_linear_mul_difference : x.2.degree ≤ K := by omega
  have hs := congrArg MonomialOrder.degLex.toSyn hx
  rw [map_add, map_add] at hs
  have hP := h x.1 exists_normalized_moment_derivative
  have hQ := h' x.2 has_deriv_at_linear_mul_difference
  rw [map_mul]
  rcases lt_trichotomy (MonomialOrder.degLex.toSyn x.1) (MonomialOrder.degLex.toSyn α') with hl | he | hg
  · have h1 := h_le_4713 x.1 exists_normalized_moment_derivative hl
    exact (mul_le_mul_of_nonneg_left hQ (by simp)).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 tan_101))
  · exfalso
    apply eva_108
    have h1 : x.1 = α' := MonomialOrder.degLex.toSyn.injective he
    have h2 : x.2 = β' := by rw [h1] at hx; exact add_left_cancel hx
    exact Prod.ext h1 h2
  · have hl : MonomialOrder.degLex.toSyn x.2 < MonomialOrder.degLex.toSyn β' := by
      by_contra hc
      have hc' := le_of_not_gt hc
      have := add_lt_add_of_lt_of_le hg hc'
      rw [hs] at this
      exact lt_irrefl _ this
    have h2 := h_arg_1433 x.2 has_deriv_at_linear_mul_difference hl
    exact (mul_le_mul_of_nonneg_right hP (by simp)).trans_lt (mul_lt_mul_of_pos_left h2 (zero_lt_iff.2 hp0))
theorem IndependentResidueFamily.cancel_nonzero_differentiable_factor {P Q : EmbeddingParameters L ν} (h : IndependentResidueFamily O (P * Q) t) {α} (hP : 1 ≤ O.valuation (P.coeff α)) : IndependentResidueFamily O Q t := by
  unfold IndependentResidueFamily at h ⊢
  classical
  intro β
  by_contra hβ
  push Not at hβ
  set v := O.valuation with wed_100
  have hPs : α ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, map_zero] at hP; exact absurd hP (not_le.mpr zero_lt_one)
  have hQs : β ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, map_zero] at hβ; exact absurd hβ (not_lt.mpr zero_le')
  obtain ⟨h_loc_8021, hα1, h_arg_4064⟩ := P.support.exists_max_image (fun a => v (P.coeff a)) ⟨α, hPs⟩
  obtain ⟨h_le_6287, h_le_1699, h_arg_5499⟩ := Q.support.exists_max_image (fun a => v (Q.coeff a)) ⟨β, hQs⟩
  obtain ⟨α0, hα0, h_arg_1299⟩ := (P.support.filter (fun a => v (P.coeff a) = v (P.coeff h_loc_8021))).exists_max_image toLex
    ⟨h_loc_8021, Finset.mem_filter.mpr ⟨hα1, rfl⟩⟩
  obtain ⟨h_ne_zero_720, h_ne_zero_1056, h_arg_14761⟩ := (Q.support.filter (fun a => v (Q.coeff a) = v (Q.coeff h_le_6287))).exists_max_image toLex
    ⟨h_le_6287, Finset.mem_filter.mpr ⟨h_le_1699, rfl⟩⟩
  rw [Finset.mem_filter] at hα0 h_ne_zero_1056
  set ad_commutes_with_local_operators := v (P.coeff h_loc_8021)
  set mQ := v (Q.coeff h_le_6287)
  have h_loc_19757 : 1 ≤ ad_commutes_with_local_operators := hP.trans (h_arg_4064 α hPs)
  have h_loc_17958 : t < mQ := hβ.trans_le (h_arg_5499 β hQs)
  have h_ne_zero_916 : ad_commutes_with_local_operators ≠ 0 := (zero_lt_one.trans_le h_loc_19757).ne'
  have h_ne_zero_855 : mQ ≠ 0 := (zero_le'.trans_lt h_loc_17958).ne'
  have h_loc_3471 : v (P.coeff α0 * Q.coeff h_ne_zero_720) = ad_commutes_with_local_operators * mQ := by rw [map_mul, hα0.2, h_ne_zero_1056.2]
  have h_mem_588 : v (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (α0 + h_ne_zero_720)).erase (α0, h_ne_zero_720), P.coeff x.1 * Q.coeff x.2) < ad_commutes_with_local_operators * mQ := by
    refine Valuation.map_sum_lt _ (mul_ne_zero h_ne_zero_916 h_ne_zero_855) fun x hx => ?_
    rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    by_cases hx1 : P.coeff x.1 = 0
    · rw [hx1, map_zero, zero_mul]; exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_916 h_ne_zero_855)
    by_cases hx2 : Q.coeff x.2 = 0
    · rw [hx2, map_zero, mul_zero]; exact zero_lt_iff.mpr (mul_ne_zero h_ne_zero_916 h_ne_zero_855)
    have diagonal_exponent_le_add_one : v (P.coeff x.1) ≤ ad_commutes_with_local_operators := h_arg_4064 _ (MvPolynomial.mem_support_iff.mpr hx1)
    have term_le_of_neg_translate : v (Q.coeff x.2) ≤ mQ := h_arg_5499 _ (MvPolynomial.mem_support_iff.mpr hx2)
    rcases diagonal_exponent_le_add_one.lt_or_eq with l1 | e1
    · calc v (P.coeff x.1) * v (Q.coeff x.2) ≤ v (P.coeff x.1) * mQ := by gcongr
        _ < ad_commutes_with_local_operators * mQ := mul_lt_mul_of_pos_right l1 (zero_lt_iff.mpr h_ne_zero_855)
    rcases term_le_of_neg_translate.lt_or_eq with exists_square_decomposition_of_quartic | e2
    · rw [e1]; exact mul_lt_mul_of_pos_left exists_square_decomposition_of_quartic (zero_lt_iff.mpr h_ne_zero_916)
    exfalso
    have t1 : toLex x.1 ≤ toLex α0 := h_arg_1299 _ (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hx1, e1⟩)
    have t2 : toLex x.2 ≤ toLex h_ne_zero_720 := h_arg_14761 _ (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hx2, e2⟩)
    have hs : toLex x.1 + toLex x.2 = toLex α0 + toLex h_ne_zero_720 := by
      rw [← toLex_add, ← toLex_add, hx.2]
    rcases t1.lt_or_eq with l1 | h_loc_19995
    · exact absurd hs (add_lt_add_of_lt_of_le l1 t2).ne
    have a1 : x.1 = α0 := toLex.injective h_loc_19995
    have a2 : x.2 = h_ne_zero_720 := by rw [a1] at hs; exact toLex.injective (add_left_cancel hs)
    exact hx.1 (Prod.ext a1 a2)
  have key : v ((P * Q).coeff (α0 + h_ne_zero_720)) = ad_commutes_with_local_operators * mQ := by
    have hm : ((α0, h_ne_zero_720) : (Fin (ν + 1) →₀ ℕ) × (Fin (ν + 1) →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal (α0 + h_ne_zero_720) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ (fun x => P.coeff x.1 * Q.coeff x.2) hm]
    rw [Valuation.map_add_eq_of_lt_left _ (h_loc_3471 ▸ h_mem_588), h_loc_3471]
  have := h (α0 + h_ne_zero_720)
  rw [key] at this
  exact absurd (h_loc_17958.trans_le ((le_mul_of_one_le_left' h_loc_19757).trans this)) (lt_irrefl _)
end
theorem mul_coeff_zero_of_degree_lt (f g : ClosedProjectiveEmbedding ν L) (m n : ℕ)
    (hf : ∀ γ : Fin ν →₀ ℕ, γ.degree < m → f.coeff γ = 0)
    (hg : ∀ γ : Fin ν →₀ ℕ, γ.degree < n → g.coeff γ = 0) :
    ∀ γ : Fin ν →₀ ℕ, γ.degree < m + n → (f * g).coeff γ = 0 := by
  classical
  intro γ hγ
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h2 : p.1.degree + p.2.degree = γ.degree := by
    rw [← hp, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, ← Finset.sum_add_distrib]
    rfl
  by_cases h1 : p.1.degree < m
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem polynomial_low_degree_cancellation (p P q Q : ClosedProjectiveEmbedding ν L) (n m : ℕ)
    (hP : ∀ γ : Fin ν →₀ ℕ, γ.degree < n → P.coeff γ = 0)
    (hp : ∀ γ : Fin ν →₀ ℕ, γ.degree < n + 1 → (p - P).coeff γ = 0)
    (hQ : ∀ γ : Fin ν →₀ ℕ, γ.degree < m → Q.coeff γ = 0)
    (hq : ∀ γ : Fin ν →₀ ℕ, γ.degree < m + 1 → (q - Q).coeff γ = 0) :
    (∀ γ : Fin ν →₀ ℕ, γ.degree < n + m → (P * Q).coeff γ = 0) ∧
    (∀ γ : Fin ν →₀ ℕ, γ.degree < n + m + 1 → (p * q - P * Q).coeff γ = 0) := by
  refine ⟨mul_coeff_zero_of_degree_lt P Q n m hP hQ, ?_⟩
  have hq' : ∀ γ : Fin ν →₀ ℕ, γ.degree < m → q.coeff γ = 0 := by
    intro γ hγ
    have h1 := hq γ (by omega)
    have h2 := hQ γ hγ
    rw [map_sub, sub_eq_zero] at h1
    rw [h1, h2]
  have e : p * q - P * Q = (p - P) * q + P * (q - Q) := by ring
  intro γ hγ
  rw [e, map_add, mul_coeff_zero_of_degree_lt (p - P) q (n + 1) m hp hq' γ (by omega),
    mul_coeff_zero_of_degree_lt P (q - Q) n (m + 1) hP hq γ (by omega), add_zero]

theorem coeff_pow_of_vanishing_below (p P : ClosedProjectiveEmbedding ν L) (n : ℕ)
    (hP : ∀ γ : Fin ν →₀ ℕ, γ.degree < n → P.coeff γ = 0)
    (hp : ∀ γ : Fin ν →₀ ℕ, γ.degree < n + 1 → (p - P).coeff γ = 0) (e : ℕ) :
    (∀ γ : Fin ν →₀ ℕ, γ.degree < n * e → (P ^ e).coeff γ = 0) ∧
    (∀ γ : Fin ν →₀ ℕ, γ.degree < n * e + 1 → (p ^ e - P ^ e).coeff γ = 0) := by
  induction e with
  | zero => exact ⟨fun γ h => by omega, fun γ _ => by simp⟩
  | succ e ih =>
    have h := polynomial_low_degree_cancellation (p ^ e) (P ^ e) p P (n * e) n ih.1 ih.2 hP hp
    rw [pow_succ, pow_succ, show n * (e + 1) = n * e + n by ring]
    exact h

theorem theta_relation_zero (ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (a : Fin (ν + 1)) : exists_theta_relation_polynomials ξ a 0 = (ξ a).coeff 0 := by
  simp [exists_theta_relation_polynomials]
theorem theta_relation_succ (ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (a : Fin (ν + 1)) (i : Fin ν) :
    exists_theta_relation_polynomials ξ a i.succ = (ξ a).coeff (Finsupp.single i 1) := by
  simp [exists_theta_relation_polynomials]

theorem degree_lt_two_cases (γ : Fin ν →₀ ℕ) (h : γ.degree < 2) :
    γ = 0 ∨ ∃ i, γ = Finsupp.single i 1 := by
  classical
  by_cases h0 : γ = 0
  · exact Or.inl h0
  right
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact h0 (Finsupp.ext hc)
  refine ⟨i, ?_⟩
  have hsplit : γ.degree = γ i + ∑ j ∈ Finset.univ.erase i, γ j := by
    rw [Finsupp.degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h_mem_588 : ∑ j ∈ Finset.univ.erase i, γ j = 0 := by omega
  ext j
  by_cases hj : j = i
  · subst hj
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
    exact (Finset.sum_eq_zero_iff.1 h_mem_588) j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)

theorem coeff_of_first_jet_eq_one (lam : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (hl : exists_theta_relation_polynomials lam = 1) (a : Fin (ν + 1)) :
    (lam a).coeff 0 = (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a 0 ∧
    ∀ i : Fin ν, (lam a).coeff (Finsupp.single i 1) = (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a i.succ := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← hl, theta_relation_zero]
  · rw [← hl, theta_relation_succ]

theorem linear_coefficient_matrix_identity (lam : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (hl : exists_theta_relation_polynomials lam = 1) (a : Fin (ν + 1)) (P : ClosedProjectiveEmbedding ν L)
    (h0 : P.coeff 0 = (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a 0)
    (h1 : ∀ i : Fin ν, P.coeff (Finsupp.single i 1) = (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a i.succ) :
    ∀ γ : Fin ν →₀ ℕ, γ.degree < 2 → (lam a - P).coeff γ = 0 := by
  obtain ⟨e0, e1⟩ := coeff_of_first_jet_eq_one lam hl a
  intro γ hγ
  rcases degree_lt_two_cases γ hγ with rfl | ⟨i, rfl⟩ <;> rw [map_sub, sub_eq_zero]
  · rw [e0, h0]
  · rw [e1 i, h1 i]

theorem coeff_variable_eq_zero_of_degree_lt_one (i : Fin ν) :
    ∀ γ : Fin ν →₀ ℕ, γ.degree < 1 → (MvPowerSeries.X i : ClosedProjectiveEmbedding ν L).coeff γ = 0 := by
  intro γ hγ
  have h0 : γ = 0 := by
    rcases degree_lt_two_cases γ (by omega) with h | ⟨j, h⟩
    · exact h
    · rw [h, Finsupp.degree_single] at hγ; omega
  rw [h0]
  exact MvPowerSeries.coeff_zero_X i

theorem prod_congr_leading_terms {ι : Type} (s : Finset ι) (p P : ι → ClosedProjectiveEmbedding ν L) (n : ι → ℕ)
    (hP : ∀ i ∈ s, ∀ γ : Fin ν →₀ ℕ, γ.degree < n i → (P i).coeff γ = 0)
    (hp : ∀ i ∈ s, ∀ γ : Fin ν →₀ ℕ, γ.degree < n i + 1 → (p i - P i).coeff γ = 0) :
    (∀ γ : Fin ν →₀ ℕ, γ.degree < ∑ i ∈ s, n i → (∏ i ∈ s, P i).coeff γ = 0) ∧
    (∀ γ : Fin ν →₀ ℕ, γ.degree < ∑ i ∈ s, n i + 1 → (∏ i ∈ s, p i - ∏ i ∈ s, P i).coeff γ = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun γ h => by simp at h, fun γ _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    have h := polynomial_low_degree_cancellation (p i) (P i) (∏ j ∈ s, p j) (∏ j ∈ s, P j) (n i) (∑ j ∈ s, n j)
      (hP i (Finset.mem_insert_self i s)) (hp i (Finset.mem_insert_self i s)) ih1 ih2
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact h

theorem prod_variable_pow_eq_monomial_1 (β : Fin ν →₀ ℕ) :
    (∏ i : Fin ν, (MvPowerSeries.X i : ClosedProjectiveEmbedding ν L) ^ β i) = MvPowerSeries.monomial β 1 := by
  classical
  have key : ∀ s : Finset (Fin ν), (∏ i ∈ s, (MvPowerSeries.X i : ClosedProjectiveEmbedding ν L) ^ β i) =
      MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (β i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      ext γ
      simp [MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_one]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [key]
  congr 1
  ext j
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem coeff_normalized_prod_of_degree_le (lam : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (hl : exists_theta_relation_polynomials lam = 1) (a : ℕ) (β γ : Fin ν →₀ ℕ)
    (hγ : γ.degree ≤ β.degree) :
    (lam 0 ^ a * ∏ i : Fin ν, lam i.succ ^ β i).coeff γ = if γ = β then 1 else 0 := by
  classical
  have n0 := coeff_pow_of_vanishing_below (lam 0) 1 0 (fun γ h => by omega)
    (fun γ h => linear_coefficient_matrix_identity lam hl 0 1 (by simp [MvPowerSeries.coeff_one])
      (fun i => by rw [MvPowerSeries.coeff_one, if_neg (by simp), Matrix.one_apply_ne (Fin.succ_ne_zero i).symm])
      γ (by omega)) a
  have integral_matrix_hypotheses_of_growth := fun i : Fin ν => coeff_pow_of_vanishing_below (lam i.succ) (MvPowerSeries.X i) 1 (coeff_variable_eq_zero_of_degree_lt_one i)
    (linear_coefficient_matrix_identity lam hl i.succ _
      (by rw [MvPowerSeries.coeff_zero_X, Matrix.one_apply_ne (Fin.succ_ne_zero i)])
      (fun i' => by
        rw [MvPowerSeries.coeff_X, Matrix.one_apply]
        by_cases h : i' = i
        · subst h; simp
        · rw [if_neg (fun e => h (Finsupp.single_left_injective one_ne_zero e)),
            if_neg (fun e => h (Fin.succ_injective _ e).symm)])) (β i)
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := prod_congr_leading_terms Finset.univ (fun i => lam i.succ ^ β i)
    (fun i => MvPowerSeries.X i ^ β i) (fun i => 1 * β i) (fun i _ => (integral_matrix_hypotheses_of_growth i).1) (fun i _ => (integral_matrix_hypotheses_of_growth i).2)
  have n := polynomial_low_degree_cancellation _ _ _ _ (0 * a) (∑ i, 1 * β i) n0.1 n0.2 bracket_quadratic_form_le definable_formula_exists_arrays
  have exists_weighted_homogeneous_monic_relation : β.degree = ∑ i, β i := Finsupp.degree_eq_sum β
  have hd := n.2 γ (by simp only [zero_mul, one_mul, zero_add]; omega)
  rw [map_sub, sub_eq_zero] at hd
  rw [hd, one_pow, one_mul, prod_variable_pow_eq_monomial_1, MvPowerSeries.coeff_monomial]

theorem linear_substitution_mem_homogeneous (k : ℕ) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) :
    ∀ p ∈ homogeneousSubmodule (Fin (ν + 1)) L k,
      (bind₁ (fun a => ∑ i, C (M a i) * X i) : EmbeddingParameters L ν →ₐ[L] EmbeddingParameters L ν).toLinearMap p ∈
        homogeneousSubmodule (Fin (ν + 1)) L k := by
  intro p hp
  rw [mem_homogeneousSubmodule] at hp ⊢
  have h := hp.eval₂ (algebraMap L (EmbeddingParameters L ν)) (fun a => ∑ i, C (M a i) * X i)
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ r)
    (fun a => IsHomogeneous.sum _ _ 1 fun i _ => isHomogeneous_C_mul_X _ _)
  rw [one_mul] at h
  exact h

noncomputable def homogeneous_coordinate_operator (k : ℕ) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) :
    homogeneousSubmodule (Fin (ν + 1)) L k →ₗ[L] homogeneousSubmodule (Fin (ν + 1)) L k :=
  (bind₁ (fun a => ∑ i, C (M a i) * X i) : EmbeddingParameters L ν →ₐ[L] EmbeddingParameters L ν).toLinearMap.restrict (linear_substitution_mem_homogeneous k M)

theorem homogeneous_transform_eq_bind (k : ℕ) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (p : homogeneousSubmodule (Fin (ν + 1)) L k) :
    ((homogeneous_coordinate_operator k M p : homogeneousSubmodule (Fin (ν + 1)) L k) : EmbeddingParameters L ν) =
      bind₁ (fun a => ∑ i, C (M a i) * X i) (p : EmbeddingParameters L ν) := rfl

theorem homogeneous_substitution_one (k : ℕ) : homogeneous_coordinate_operator k (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) = LinearMap.id := by
  ext p : 1
  apply Subtype.ext
  rw [homogeneous_transform_eq_bind]
  have e : (fun a : Fin (ν + 1) => ∑ i, C ((1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) a i) * (X i : EmbeddingParameters L ν)) = X := by
    funext a
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Matrix.one_apply_ne (Ne.symm hb), map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ a) h), Matrix.one_apply_eq, map_one, one_mul]
  rw [e, bind₁_X_left]
  rfl

theorem homogeneous_substitution_mul (k : ℕ) (M M' : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) :
    homogeneous_coordinate_operator k (M * M') = homogeneous_coordinate_operator k M' ∘ₗ homogeneous_coordinate_operator k M := by
  ext p : 1
  apply Subtype.ext
  rw [LinearMap.comp_apply, homogeneous_transform_eq_bind, homogeneous_transform_eq_bind, homogeneous_transform_eq_bind, bind₁_bind₁]
  congr 2
  funext a
  simp only [map_sum, map_mul, bind₁_C_right, bind₁_X_right, Matrix.mul_apply]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

noncomputable def matrix_determinant_hom (k : ℕ) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L →* L where
  toFun M := LinearMap.det (homogeneous_coordinate_operator k M)
  map_one' := by rw [homogeneous_substitution_one, LinearMap.det_id]
  map_mul' M M' := by rw [homogeneous_substitution_mul, LinearMap.det_comp, mul_comm]

theorem homogeneous_substitution_scalar (k : ℕ) (μ : Basis (ExtendedLieSubalgebraData ν k) L (homogeneousSubmodule (Fin (ν + 1)) L k))
    (hμ : ∀ α, (μ α : EmbeddingParameters L ν) = X 0 ^ (k - α.1.degree) * ∏ i : Fin ν, X i.succ ^ α.1 i) (c : L) :
    homogeneous_coordinate_operator k (c • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L)) = (c ^ k) • LinearMap.id := by
  refine μ.ext fun α => ?_
  apply Subtype.ext
  rw [homogeneous_transform_eq_bind, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul, hμ]
  have e : (fun a : Fin (ν + 1) => ∑ i, C ((c • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L)) a i) * (X i : EmbeddingParameters L ν)) =
      fun a => C c * X a := by
    funext a
    rw [Finset.sum_eq_single a (fun b _ hb => by
        rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_zero, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ a) h), Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [e]
  have hd : α.1.degree = ∑ i, α.1 i := Finsupp.degree_eq_sum α.1
  have hk : α.1.degree ≤ k := α.2
  simp only [map_mul, map_pow, map_prod, bind₁_X_right, mul_pow, Finset.prod_mul_distrib]
  rw [smul_eq_C_mul]
  have h3 : c ^ k = c ^ (k - α.1.degree) * ∏ i, c ^ α.1 i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; omega
  rw [h3, C_mul, C_pow, map_prod]
  simp only [C_pow]
  ring

theorem homogeneous_matrix_scalar (k : ℕ) (μ : Basis (ExtendedLieSubalgebraData ν k) L (homogeneousSubmodule (Fin (ν + 1)) L k))
    (hμ : ∀ α, (μ α : EmbeddingParameters L ν) = X 0 ^ (k - α.1.degree) * ∏ i : Fin ν, X i.succ ^ α.1 i) (c : L) :
    matrix_determinant_hom k (c • (1 : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L)) = c ^ (k * Fintype.card (ExtendedLieSubalgebraData ν k)) := by
  show LinearMap.det (homogeneous_coordinate_operator k _) = _
  rw [homogeneous_substitution_scalar k μ hμ, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_eq_card_basis μ, pow_mul]

noncomputable def homogeneous_evaluation_map (k : ℕ) (η : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) :
    homogeneousSubmodule (Fin (ν + 1)) L k →ₗ[L] (ExtendedLieSubalgebraData ν k → L) :=
  LinearMap.pi fun β => MvPowerSeries.coeff β.1 ∘ₗ (aeval η : EmbeddingParameters L ν →ₐ[L] ClosedProjectiveEmbedding ν L).toLinearMap ∘ₗ
    (homogeneousSubmodule (Fin (ν + 1)) L k).subtype

theorem coordinate_eq_aeval_coeff (k : ℕ) (η : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (p : homogeneousSubmodule (Fin (ν + 1)) L k) (β : ExtendedLieSubalgebraData ν k) :
    homogeneous_evaluation_map k η p β = (aeval η (p : EmbeddingParameters L ν)).coeff β.1 := rfl

theorem evaluation_eq_comp_substitution (k : ℕ) (ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (J : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (blo_104 : IsUnit J.det) :
    homogeneous_evaluation_map k ξ = homogeneous_evaluation_map k (fun a => ∑ b, J⁻¹ a b • ξ b) ∘ₗ homogeneous_coordinate_operator k J := by
  have e : (fun a => aeval (fun a => ∑ b, J⁻¹ a b • ξ b) (∑ i, C (J a i) * X i : EmbeddingParameters L ν)) = ξ := by
    funext a
    simp only [map_sum, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv J blo_104]
    simp [Matrix.one_apply]
  ext p : 1
  funext β
  rw [LinearMap.comp_apply, coordinate_eq_aeval_coeff, coordinate_eq_aeval_coeff, homogeneous_transform_eq_bind, aeval_bind₁, e]

theorem first_jet_linear_combination (ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) :
    exists_theta_relation_polynomials (fun a => ∑ b, M a b • ξ b) = M * exists_theta_relation_polynomials ξ := by
  ext a i
  induction i using Fin.cases with
  | zero => simp [theta_relation_zero, Matrix.mul_apply, map_sum]
  | succ i => simp [theta_relation_succ, Matrix.mul_apply, map_sum]

open Classical in
theorem normalized_evaluation_matrix (k : ℕ) (lam : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (hl : exists_theta_relation_polynomials lam = 1)
    (μ : Basis (ExtendedLieSubalgebraData ν k) L (homogeneousSubmodule (Fin (ν + 1)) L k))
    (hμ : ∀ α, (μ α : EmbeddingParameters L ν) = X 0 ^ (k - α.1.degree) * ∏ i : Fin ν, X i.succ ^ α.1 i) :
    (LinearMap.toMatrix μ (Pi.basisFun L (ExtendedLieSubalgebraData ν k)) (homogeneous_evaluation_map k lam)).det = 1 := by
  rw [← Matrix.det_transpose]
  have hM : ∀ β' β : ExtendedLieSubalgebraData ν k, (LinearMap.toMatrix μ (Pi.basisFun L (ExtendedLieSubalgebraData ν k)) (homogeneous_evaluation_map k lam)).transpose β' β =
      (aeval lam (μ β' : EmbeddingParameters L ν)).coeff β.1 := by
    intro β' β
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, coordinate_eq_aeval_coeff]
  have h_loc_16003 : ∀ β' β : ExtendedLieSubalgebraData ν k, β.1.degree ≤ β'.1.degree →
      (aeval lam (μ β' : EmbeddingParameters L ν)).coeff β.1 = if β = β' then 1 else 0 := by
    intro β' β h
    have h_le_4758 : aeval lam (μ β' : EmbeddingParameters L ν) = lam 0 ^ (k - β'.1.degree) * ∏ i : Fin ν, lam i.succ ^ β'.1 i := by
      rw [hμ]
      simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [h_le_4758, coeff_normalized_prod_of_degree_le lam hl _ _ _ h]
    by_cases hb : β = β'
    · subst hb; simp
    · rw [if_neg hb, if_neg (fun h2 => hb (Subtype.ext h2))]
  have hbt : Matrix.BlockTriangular (LinearMap.toMatrix μ (Pi.basisFun L (ExtendedLieSubalgebraData ν k)) (homogeneous_evaluation_map k lam)).transpose
      (fun β => β.1.degree) := by
    intro β' β h
    rw [hM, h_loc_16003 β' β h.le, if_neg]
    rintro rfl
    exact lt_irrefl _ h
  rw [hbt.det]
  refine Finset.prod_eq_one fun d _ => ?_
  have h1 : (LinearMap.toMatrix μ (Pi.basisFun L (ExtendedLieSubalgebraData ν k)) (homogeneous_evaluation_map k lam)).transpose.toSquareBlock
      (fun β => β.1.degree) d = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.one_apply]
    change (LinearMap.toMatrix μ (Pi.basisFun L (ExtendedLieSubalgebraData ν k)) (homogeneous_evaluation_map k lam)).transpose i j = _
    have hi' : i.1.degree = d := hi
    have hj' : j.1.degree = d := hj
    rw [hM, h_loc_16003 i j (by rw [hi', hj'])]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬ (⟨i, hi⟩ : {a : ExtendedLieSubalgebraData ν k // a.1.degree = d}) = ⟨j, hj⟩ := fun h2 => h (congrArg Subtype.val h2)
      rw [if_neg (Ne.symm h), if_neg h']
  rw [h1, Matrix.det_one]

open Classical in
theorem evaluation_matrix_of_nonzero_determinant [CharZero L] {k : ℕ} (g : Basis (ExtendedLieSubalgebraData ν k) L (homogeneousSubmodule (Fin (ν + 1)) L k)) : ∃ c : L, c ≠ 0 ∧
    ∀ ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L, (exists_theta_relation_polynomials ξ).det ≠ 0 → (Matrix.of fun α β : ExtendedLieSubalgebraData ν k => (aeval ξ (g α : EmbeddingParameters L ν)).coeff β.1).det ^ (ν + 1) =
      c * (exists_theta_relation_polynomials ξ).det ^ (k * Fintype.card (ExtendedLieSubalgebraData ν k)) := by
  obtain ⟨μ, hμ⟩ := monomial_eq_prod_succ_pow (L := L) (N := ν) k
  refine ⟨(LinearMap.toMatrix g μ LinearMap.id).det ^ (ν + 1), ?_, ?_⟩
  · have h1 : LinearMap.toMatrix μ g LinearMap.id * LinearMap.toMatrix g μ LinearMap.id = 1 := by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at h2
    exact pow_ne_zero (ν + 1) (right_ne_zero_of_mul_eq_one h2)
  · intro ξ hξ
    have blo_104 : IsUnit (exists_theta_relation_polynomials ξ).det := isUnit_iff_ne_zero.mpr hξ
    have hl : exists_theta_relation_polynomials (fun a => ∑ b, (exists_theta_relation_polynomials ξ)⁻¹ a b • ξ b) = 1 := by
      rw [first_jet_linear_combination, Matrix.nonsing_inv_mul _ blo_104]
    have hA : (Matrix.of fun α β : ExtendedLieSubalgebraData ν k => (aeval ξ (g α : EmbeddingParameters L ν)).coeff β.1) =
        (LinearMap.toMatrix g (Pi.basisFun L (ExtendedLieSubalgebraData ν k)) (homogeneous_evaluation_map k ξ)).transpose := by
      ext α β
      rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, coordinate_eq_aeval_coeff]
      rfl
    have e1 : LinearMap.toMatrix g (Pi.basisFun L (ExtendedLieSubalgebraData ν k)) (homogeneous_evaluation_map k ξ) =
        LinearMap.toMatrix μ (Pi.basisFun L (ExtendedLieSubalgebraData ν k)) (homogeneous_evaluation_map k (fun a => ∑ b, (exists_theta_relation_polynomials ξ)⁻¹ a b • ξ b)) *
          LinearMap.toMatrix g μ LinearMap.id * LinearMap.toMatrix g g (homogeneous_coordinate_operator k (exists_theta_relation_polynomials ξ)) := by
      rw [evaluation_eq_comp_substitution k ξ (exists_theta_relation_polynomials ξ) blo_104, LinearMap.toMatrix_comp g g, ← LinearMap.toMatrix_comp g μ,
        LinearMap.comp_id]
    rw [hA, Matrix.det_transpose, e1, Matrix.det_mul, Matrix.det_mul, normalized_evaluation_matrix k _ hl μ hμ,
      LinearMap.det_toMatrix, one_mul, mul_pow]
    congr 1
    have h3 := character_pow_eq_det_scalar (matrix_determinant_hom k) (exists_theta_relation_polynomials ξ) hξ
    rw [Fintype.card_fin, homogeneous_matrix_scalar k μ hμ] at h3
    exact h3

def rescale_projective_embedding (η : L) (p : ClosedProjectiveEmbedding ν L) : ClosedProjectiveEmbedding ν L := fun α => η ^ α.degree * MvPowerSeries.coeff α p

theorem coeff_scaled_power_series (η : L) (p : ClosedProjectiveEmbedding ν L) (α : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff α (rescale_projective_embedding η p) = η ^ α.degree * MvPowerSeries.coeff α p := rfl

noncomputable def projective_coordinate_endomorphism (η : L) : ClosedProjectiveEmbedding ν L →ₐ[L] ClosedProjectiveEmbedding ν L where
  toFun := rescale_projective_embedding η
  map_one' := by
    classical
    ext α
    rw [coeff_scaled_power_series, MvPowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  map_mul' p q := by
    classical
    ext α
    rw [coeff_scaled_power_series, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_scaled_power_series, coeff_scaled_power_series, ← hx, map_add Finsupp.degree, pow_add]
    ring
  map_zero' := by
    ext α
    rw [coeff_scaled_power_series]; simp
  map_add' p q := by
    ext α
    rw [coeff_scaled_power_series, map_add, map_add, coeff_scaled_power_series, coeff_scaled_power_series, mul_add]
  commutes' c := by
    classical
    ext α
    change MvPowerSeries.coeff α (rescale_projective_embedding η (algebraMap L (ClosedProjectiveEmbedding ν L) c)) = _
    rw [coeff_scaled_power_series, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp

theorem coeff_scaled_power_series_1 (η : L) (p : ClosedProjectiveEmbedding ν L) (α : Fin ν →₀ ℕ) :
    MvPowerSeries.coeff α (projective_coordinate_endomorphism η p) = η ^ α.degree * MvPowerSeries.coeff α p := rfl

theorem first_jet_rescale (η : L) (ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) :
    exists_theta_relation_polynomials (fun a => projective_coordinate_endomorphism η (ξ a)) = exists_theta_relation_polynomials ξ * Matrix.diagonal (Fin.cons 1 fun _ => η) := by
  ext a b
  rw [Matrix.mul_diagonal]
  induction b using Fin.cases with
  | zero => simp [theta_relation_zero, coeff_scaled_power_series_1]
  | succ i => simp [theta_relation_succ, coeff_scaled_power_series_1, mul_comm]

theorem adjugate_and_det_valuation_le_one (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (hM : ∀ a b, O.valuation (M a b) ≤ 1) :
    (∀ a b, O.valuation (M.adjugate a b) ≤ 1) ∧ O.valuation M.det ≤ 1 := by
  let M' : Matrix (Fin (ν + 1)) (Fin (ν + 1)) O := Matrix.of fun a b => ⟨M a b, (O.valuation_le_one_iff _).1 (hM a b)⟩
  have hM' : O.subtype.mapMatrix M' = M := by ext a b; rfl
  refine ⟨fun a b => ?_, ?_⟩
  · rw [O.valuation_le_one_iff, ← hM', ← RingHom.map_adjugate]
    exact (M'.adjugate a b).2
  · rw [O.valuation_le_one_iff, ← hM', ← RingHom.map_det]
    exact (M'.det).2

theorem theta_relation_entries_integral (K : ℕ) (hK : 1 ≤ K) (ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (h : ∀ a, has_normalized_inverse_data O K (ξ a) 1) :
    ∀ a b, O.valuation (exists_theta_relation_polynomials ξ a b) ≤ 1 := by
  intro a b
  induction b using Fin.cases with
  | zero => rw [theta_relation_zero]; exact h a 0 (by simp)
  | succ i => rw [theta_relation_succ]; exact h a (Finsupp.single i 1) (by simpa using hK)

theorem normalized_inverse_data_univ_sum (K : ℕ) (t : O.ValueGroup) (f : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (h : ∀ i, has_normalized_inverse_data O K (f i) t) :
    has_normalized_inverse_data O K (∑ i, f i) t := by
  intro α hα
  rw [map_sum]
  exact Valuation.map_sum_le _ (fun i _ => h i α hα)

theorem inverse_coeff_valuation_le (K j : ℕ) (p q : ClosedProjectiveEmbedding ν L) (hpq : p * q = 1) (hp0 : MvPowerSeries.coeff 0 p = 1)
    (tan_101 : MvPowerSeries.coeff 0 q = 1)
    (hp : ∀ α : Fin ν →₀ ℕ, j ≤ α.degree → α.degree ≤ K → O.valuation (MvPowerSeries.coeff α p) ≤ 1)
    (hq : ∀ α : Fin ν →₀ ℕ, j ≤ α.degree → α.degree ≤ K → O.valuation (MvPowerSeries.coeff α q) ≤ 1)
    (hK : 2 * (j - 1) ≤ K) : has_normalized_inverse_data O K p 1 ∧ has_normalized_inverse_data O K q 1 := by
  classical
  have h0 : (0 : Fin ν →₀ ℕ).degree ≤ j - 1 := by simp
  obtain ⟨α, -, hα⟩ := Finset.exists_max_image (Finset.univ : Finset (ExtendedLieSubalgebraData ν (j - 1)))
    (fun α => O.valuation (MvPowerSeries.coeff α.1 p)) ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  obtain ⟨β, -, hβ⟩ := Finset.exists_max_image (Finset.univ : Finset (ExtendedLieSubalgebraData ν (j - 1)))
    (fun α => O.valuation (MvPowerSeries.coeff α.1 q)) ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  have hα1 : 1 ≤ O.valuation (MvPowerSeries.coeff α.1 p) := by
    have := hα ⟨0, h0⟩ (Finset.mem_univ _)
    simpa [hp0] using this
  have h_le_1699 : 1 ≤ O.valuation (MvPowerSeries.coeff β.1 q) := by
    have := hβ ⟨0, h0⟩ (Finset.mem_univ _)
    simpa [tan_101] using this
  have bp : has_normalized_inverse_data O K p (O.valuation (MvPowerSeries.coeff α.1 p)) := by
    intro γ hγ
    by_cases h_loc_13702 : γ.degree ≤ j - 1
    · exact hα ⟨γ, h_loc_13702⟩ (Finset.mem_univ _)
    · exact (hp γ (by omega) hγ).trans hα1
  have normalized_inverse_data_of_eval : has_normalized_inverse_data O K q (O.valuation (MvPowerSeries.coeff β.1 q)) := by
    intro γ hγ
    by_cases h_loc_13702 : γ.degree ≤ j - 1
    · exact hβ ⟨γ, h_loc_13702⟩ (Finset.mem_univ _)
    · exact (hq γ (by omega) hγ).trans h_le_1699
  have h_loc_24502 := α.2
  have h_loc_17078 := β.2
  obtain ⟨γ, -, hγ⟩ := has_normalized_inverse_data.exists_product_coeff_of_bounded_degree bp normalized_inverse_data_of_eval (by omega)
  rw [hpq, MvPowerSeries.coeff_one] at hγ
  have hm : 1 ≤ O.valuation (MvPowerSeries.coeff α.1 p) * O.valuation (MvPowerSeries.coeff β.1 q) :=
    one_le_mul hα1 h_le_1699
  have height_bound_prod : O.valuation (MvPowerSeries.coeff α.1 p) * O.valuation (MvPowerSeries.coeff β.1 q) = 1 := by
    split_ifs at hγ
    · simpa using hγ.symm
    · rw [map_zero] at hγ
      rw [← hγ] at hm
      exact absurd hm (not_le.mpr zero_lt_one)
  have hA : O.valuation (MvPowerSeries.coeff α.1 p) ≤ 1 :=
    (le_mul_of_one_le_right' h_le_1699).trans height_bound_prod.le
  have hB : O.valuation (MvPowerSeries.coeff β.1 q) ≤ 1 :=
    (le_mul_of_one_le_left' hα1).trans height_bound_prod.le
  exact ⟨fun γ hγ => (bp γ hγ).trans hA, fun γ hγ => (normalized_inverse_data_of_eval γ hγ).trans hB⟩

theorem pow_mul_square_rearrange {M : Type} [CommMonoid M] (a b : M) (j : ℕ) :
    (a ^ j * b ^ 2) ^ (j + ν) = (a ^ ν * (a ^ j * b ^ 2)) ^ j * b ^ (2 * ν) := by
  calc (a ^ j * b ^ 2) ^ (j + ν) = a ^ (j * (j + ν)) * b ^ (2 * (j + ν)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
    _ = a ^ (ν * j + j * j) * b ^ (2 * j + 2 * ν) := by
        rw [show j * (j + ν) = ν * j + j * j by ring, show 2 * (j + ν) = 2 * j + 2 * ν by ring]
    _ = (a ^ ν * (a ^ j * b ^ 2)) ^ j * b ^ (2 * ν) := by
        rw [pow_add, pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ac_rfl

theorem cardinality_and_separated_critical_values [IsAlgClosed L] {b₀ K j : ℕ} (Φ : Fin (ν + 1) → EmbeddingParameters L ν) (A : Fin (ν + 1) → Fin (ν + 1) → EmbeddingParameters L ν)
    (h : ∀ c, X c ^ b₀ = ∑ i, A c i * Φ i) (e : O.ValueGroup) (he : 1 ≤ e) (hΦ : ∀ a, IndependentResidueFamily O (Φ a) e) (hA : ∀ a b, IndependentResidueFamily O (A a b) e)
    (ξ φ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L) (c b' : Fin (ν + 1)) (hc : ξ c = 1) (hφ : ∀ a, aeval ξ (Φ a) = aeval ξ (Φ b') * φ a)
    (h1 : ∀ a, has_normalized_inverse_data O K (ξ a) 1 ∧ has_normalized_inverse_data O K (φ a) 1) (hw : (exists_theta_relation_polynomials ξ).det ≠ 0) (hj : 0 < j) (hK : 2 * (j + ν) ≤ K) :
    ∃ coordinate_values, PowerSeriesFrobeniusLift O Φ K (j + ν) (e ^ 2) coordinate_values ((aeval ξ (Φ b')).coeff 0) ∧
      O.valuation (exists_theta_relation_polynomials ξ).det ^ (j + ν) = O.valuation (exists_theta_relation_polynomials coordinate_values).det ^ j * e ^ (2 * ν) := by
  classical
  have h_loc_13027 : ∀ a, has_normalized_inverse_data O K (ξ a) 1 := fun a => (h1 a).1
  obtain ⟨-, h_loc_8144⟩ := adjugate_and_det_valuation_le_one O (exists_theta_relation_polynomials ξ) (theta_relation_entries_integral O K (by omega) ξ h_loc_13027)
  have hBS : aeval ξ (Φ b') * ∑ i, aeval ξ (A c i) * φ i = 1 := by
    have := congrArg (aeval ξ) (h c)
    simp only [map_pow, aeval_X, hc, one_pow, map_sum, map_mul] at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hφ i]; ring
  have h_le_6888 : has_normalized_inverse_data O K (∑ i, aeval ξ (A c i) * φ i) e :=
    normalized_inverse_data_univ_sum O K e _ fun i => by simpa using has_normalized_inverse_data.mul (has_normalized_inverse_data.aeval h_loc_13027 (hA c i)) (h1 i).2
  have h_loc_7283 : has_normalized_inverse_data O K (aeval ξ (Φ b')) e := has_normalized_inverse_data.aeval h_loc_13027 (hΦ b')
  have h0 : MvPowerSeries.coeff 0 (aeval ξ (Φ b')) * MvPowerSeries.coeff 0 (∑ i, aeval ξ (A c i) * φ i) = 1 := by
    have := congrArg (MvPowerSeries.coeff 0) hBS
    rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, MvPowerSeries.coeff_one] at this
    exact this.trans (by simp)
  have hβ : MvPowerSeries.coeff 0 (aeval ξ (Φ b')) ≠ 0 := left_ne_zero_of_mul_eq_one h0
  have h_loc_1360 : O.valuation (MvPowerSeries.coeff 0 (aeval ξ (Φ b'))) ≤ e := h_loc_7283 0 (by simp)
  have h_le_42 : O.valuation (MvPowerSeries.coeff 0 (aeval ξ (Φ b')))⁻¹ ≤ e := by
    rw [inv_eq_of_mul_eq_one_right h0]; exact h_le_6888 0 (by simp)
  have he0 : e ≠ 0 := (zero_lt_one.trans_le he).ne'
  obtain ⟨ε, hε⟩ := O.valuation_surjective e
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((exists_theta_relation_polynomials ξ).det / ε ^ 2) hj
  have h_loc_14599 : O.valuation η ^ j * e ^ 2 = O.valuation (exists_theta_relation_polynomials ξ).det := by
    have := congrArg O.valuation hη
    rw [map_pow, map_div₀, map_pow, hε] at this
    rw [this, div_mul_cancel₀ _ (pow_ne_zero 2 he0)]
  have intertwine_transformed_operator : 1 ≤ e ^ 2 := one_le_pow_of_one_le' he 2
  have hu1 : O.valuation η ≤ 1 := by
    refine (pow_le_one_iff hj.ne').1 ?_
    calc O.valuation η ^ j ≤ O.valuation η ^ j * e ^ 2 := le_mul_of_one_le_right' intertwine_transformed_operator
      _ ≤ 1 := h_loc_14599 ▸ h_loc_8144
  have hlt_103 : η ≠ 0 := by
    rintro rfl
    rw [zero_pow hj.ne', eq_comm, div_eq_zero_iff] at hη
    rcases hη with hη | hη
    · exact hw hη
    · rw [pow_eq_zero_iff two_ne_zero] at hη
      subst hη
      rw [map_zero] at hε
      exact he0 hε.symm
  have h_loc_16840 : ∀ (p : ClosedProjectiveEmbedding ν L) α, O.valuation (MvPowerSeries.coeff α (projective_coordinate_endomorphism η p)) =
      O.valuation η ^ α.degree * O.valuation (MvPowerSeries.coeff α p) := fun p α => by
    rw [coeff_scaled_power_series_1, map_mul, map_pow]
  have h_loc_14013 : ∀ (p : ClosedProjectiveEmbedding ν L) α t, O.valuation (MvPowerSeries.coeff α p) ≤ t →
      O.valuation (MvPowerSeries.coeff α (projective_coordinate_endomorphism η p)) ≤ t := fun p α t hp => by
    rw [h_loc_16840]; exact (mul_le_of_le_one_left' (pow_le_one' hu1 _)).trans hp
  have h_loc_3587 : ∀ P, aeval (fun a => projective_coordinate_endomorphism η (ξ a)) P = projective_coordinate_endomorphism η (aeval ξ P) := fun P =>
    (MvPolynomial.comp_aeval_apply ξ (projective_coordinate_endomorphism η) P).symm
  have hdet' : (exists_theta_relation_polynomials fun a => projective_coordinate_endomorphism η (ξ a)).det = η ^ ν * (exists_theta_relation_polynomials ξ).det := by
    rw [first_jet_rescale, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp; ring
  have hlo_102 : ∀ (x : L) (p : ClosedProjectiveEmbedding ν L) (α : Fin ν →₀ ℕ), O.valuation x ≤ e → O.valuation (MvPowerSeries.coeff α p) ≤ e →
      j ≤ α.degree → O.valuation (x * MvPowerSeries.coeff α (projective_coordinate_endomorphism η p)) ≤ 1 := by
    intro x p α hx hp hα
    rw [map_mul, h_loc_16840]
    calc O.valuation x * (O.valuation η ^ α.degree * O.valuation (MvPowerSeries.coeff α p))
        ≤ e * (O.valuation η ^ j * e) := mul_le_mul' hx (mul_le_mul' (pow_le_pow_right_of_le_one' hu1 hα) hp)
      _ = O.valuation η ^ j * e ^ 2 := by rw [pow_two]; ac_rfl
      _ ≤ 1 := h_loc_14599 ▸ h_loc_8144
  set β := MvPowerSeries.coeff 0 (aeval ξ (Φ b')) with h_arg_7427
  set R := projective_coordinate_endomorphism η with h_loc_18331
  have hFG : (MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) * (MvPowerSeries.C β * R (∑ i, aeval ξ (A c i) * φ i)) = 1 := by
    calc (MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) * (MvPowerSeries.C β * R (∑ i, aeval ξ (A c i) * φ i))
        = MvPowerSeries.C (β⁻¹ * β) * R (aeval ξ (Φ b') * ∑ i, aeval ξ (A c i) * φ i) := by
          rw [map_mul, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hβ, hBS, map_one, map_one, one_mul]
  have hF0 : MvPowerSeries.coeff 0 (MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) = 1 := by
    rw [MvPowerSeries.coeff_C_mul, h_loc_18331, coeff_scaled_power_series_1, map_zero Finsupp.degree, pow_zero, one_mul,
      ← h_arg_7427, inv_mul_cancel₀ hβ]
  have hne_106 : MvPowerSeries.coeff 0 (MvPowerSeries.C β * R (∑ i, aeval ξ (A c i) * φ i)) = 1 := by
    rw [MvPowerSeries.coeff_C_mul, h_loc_18331, coeff_scaled_power_series_1, map_zero Finsupp.degree, pow_zero, one_mul]
    exact h0
  obtain ⟨h_ne_zero_193, h_loc_1919⟩ := inverse_coeff_valuation_le O K j _ _ hFG hF0 hne_106
    (fun α hα h_loc_12658 => by rw [MvPowerSeries.coeff_C_mul]; exact hlo_102 _ _ α h_le_42 (h_loc_7283 α h_loc_12658) hα)
    (fun α hα h_loc_12658 => by rw [MvPowerSeries.coeff_C_mul]; exact hlo_102 _ _ α h_loc_1360 (h_le_6888 α h_loc_12658) hα)
    (by omega)
  refine ⟨fun a => R (ξ a), ⟨?_, hβ, ?_, ?_, intertwine_transformed_operator, ?_, ?_, ?_⟩, ?_⟩
  · rw [hdet']; exact mul_ne_zero (pow_ne_zero ν hlt_103) hw
  · exact fun a α hα => h_loc_14013 _ _ _ (h_loc_13027 a α hα)
  · intro a α hα
    have hE : aeval (fun a => R (ξ a)) (Φ a) =
        MvPowerSeries.C β * ((MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) * R (φ a)) := by
      rw [h_loc_3587, hφ a, map_mul]
      rw [show MvPowerSeries.C β * ((MvPowerSeries.C β⁻¹ * R (aeval ξ (Φ b'))) * R (φ a)) =
          MvPowerSeries.C (β * β⁻¹) * (R (aeval ξ (Φ b')) * R (φ a)) by rw [map_mul]; ring,
        mul_inv_cancel₀ hβ, map_one, one_mul]
    have hb := has_normalized_inverse_data.mul h_ne_zero_193 (fun γ hγ => h_loc_14013 _ _ _ ((h1 a).2 γ hγ)) α hα
    rw [hE, MvPowerSeries.coeff_C_mul, map_mul]
    rw [mul_one] at hb
    exact mul_le_of_le_one_right' hb
  · intro a α
    rw [MvPolynomial.coeff_C_mul, map_mul, pow_two]
    exact mul_le_mul' h_le_42 (hΦ a α)
  · intro P n hP α hα h_loc_12658
    rw [h_loc_3587, h_loc_16840]
    have hb := has_normalized_inverse_data.aeval h_loc_13027 hP α h_loc_12658
    have hnj : n * j ≤ α.degree := by
      have : n * j ≤ n * (j + ν) := Nat.mul_le_mul_left _ (by omega)
      omega
    calc O.valuation η ^ α.degree * O.valuation (MvPowerSeries.coeff α (aeval ξ P))
        ≤ O.valuation η ^ (n * j) * (e ^ 2) ^ n := mul_le_mul' (pow_le_pow_right_of_le_one' hu1 hnj) hb
      _ = (O.valuation η ^ j * e ^ 2) ^ n := by rw [mul_pow, mul_comm n j, pow_mul]
      _ = O.valuation (exists_theta_relation_polynomials ξ).det ^ n := by rw [h_loc_14599]
      _ ≤ 1 := pow_le_one' h_loc_8144 n
  · intro a α hα h_loc_12658
    obtain ⟨hadj, -⟩ := adjugate_and_det_valuation_le_one O (exists_theta_relation_polynomials fun a => R (ξ a))
      (theta_relation_entries_integral O K (by omega) _ fun a α hα => h_loc_14013 _ _ _ (h_loc_13027 a α hα))
    have hsum : O.valuation (∑ b, (exists_theta_relation_polynomials fun a => R (ξ a)).adjugate a b * MvPowerSeries.coeff α (R (ξ b))) ≤
        O.valuation η ^ α.degree := by
      refine Valuation.map_sum_le _ fun b _ => ?_
      rw [map_mul, h_loc_16840]
      calc O.valuation ((exists_theta_relation_polynomials fun a => R (ξ a)).adjugate a b) * (O.valuation η ^ α.degree * O.valuation (MvPowerSeries.coeff α (ξ b)))
          ≤ 1 * (O.valuation η ^ α.degree * 1) := mul_le_mul' (hadj a b) (mul_le_mul' le_rfl (h_loc_13027 b α h_loc_12658))
        _ = O.valuation η ^ α.degree := by rw [one_mul, mul_one]
    have hx0 : O.valuation (η ^ ν * (exists_theta_relation_polynomials ξ).det) ≠ 0 := by
      rw [Ne, map_eq_zero]; exact mul_ne_zero (pow_ne_zero ν hlt_103) hw
    have hle : O.valuation η ^ α.degree ≤ O.valuation (η ^ ν * (exists_theta_relation_polynomials ξ).det) := by
      rw [map_mul, map_pow, ← h_loc_14599]
      calc O.valuation η ^ α.degree ≤ O.valuation η ^ (ν + (j + 1)) := pow_le_pow_right_of_le_one' hu1 (by omega)
        _ = O.valuation η ^ ν * (O.valuation η ^ j * O.valuation η) := by rw [← pow_succ, ← pow_add]
        _ ≤ O.valuation η ^ ν * (O.valuation η ^ j * e ^ 2) := mul_le_mul' le_rfl (mul_le_mul' le_rfl (hu1.trans intertwine_transformed_operator))
    have hrw : ∑ b, (exists_theta_relation_polynomials fun a => R (ξ a))⁻¹ a b * MvPowerSeries.coeff α (R (ξ b)) =
        (η ^ ν * (exists_theta_relation_polynomials ξ).det)⁻¹ * ∑ b, (exists_theta_relation_polynomials fun a => R (ξ a)).adjugate a b * MvPowerSeries.coeff α (R (ξ b)) := by
      rw [Matrix.inv_def, hdet', Ring.inverse_eq_inv', Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [hrw, map_mul, map_inv₀]
    calc (O.valuation (η ^ ν * (exists_theta_relation_polynomials ξ).det))⁻¹ * O.valuation (∑ b, (exists_theta_relation_polynomials fun a => R (ξ a)).adjugate a b * MvPowerSeries.coeff α (R (ξ b)))
        ≤ (O.valuation (η ^ ν * (exists_theta_relation_polynomials ξ).det))⁻¹ * O.valuation (η ^ ν * (exists_theta_relation_polynomials ξ).det) :=
          mul_le_mul' le_rfl (hsum.trans hle)
      _ = 1 := inv_mul_cancel₀ hx0
  · rw [hdet', map_mul, map_pow, ← h_loc_14599]
    exact pow_mul_square_rearrange _ _ j
section
open Classical
variable [CharZero L] {Φ : Fin (ν + 1) → EmbeddingParameters L ν} {K j : ℕ} {e : O.ValueGroup} {ξ : Fin (ν + 1) → ClosedProjectiveEmbedding ν L} {β : L} {n a b : ℕ}
  (g : Basis (ExtendedLieSubalgebraData ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
section
omit [CharZero L]
variable {O} {p q : ClosedProjectiveEmbedding ν L} {t t' : O.ValueGroup}
theorem valuation_mul_coeff_le {α : Fin ν →₀ ℕ} (h : ∀ β γ, β + γ = α → O.valuation (p.coeff β) * O.valuation (q.coeff γ) ≤ t) :
    O.valuation ((p * q).coeff α) ≤ t := by
  rw [MvPowerSeries.coeff_mul]
  exact O.valuation.map_sum_le fun x hx => (map_mul _ _ _).trans_le (h _ _ (by simpa using hx))
theorem one_has_normalized_inverse : has_normalized_inverse_data O K (1 : ClosedProjectiveEmbedding ν L) 1 := fun α _ => by rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
theorem normalized_inverse_data_prod {m : ℕ} {f : Fin m → ClosedProjectiveEmbedding ν L} (h : ∀ i, has_normalized_inverse_data O K (f i) t) : has_normalized_inverse_data O K (∏ i, f i) (t ^ m) := by
  induction m with
  | zero => simpa using one_has_normalized_inverse
  | succ m ih => rw [Fin.prod_univ_succ, pow_succ']; exact (h 0).mul (ih fun i => h _)
theorem normalized_inverse_data_pow_1 (h : has_normalized_inverse_data O K p t) (m : ℕ) : has_normalized_inverse_data O K (p ^ m) (t ^ m) := by simpa using normalized_inverse_data_prod (m := m) fun _ => h
theorem integral_filtration_rounding_bound (h : has_normalized_inverse_data O K p t) (c : L) : has_normalized_inverse_data O K (c • p) (O.valuation c * t) := fun α hα => by
  rw [map_smul, smul_eq_mul, map_mul]; exact mul_le_mul_right (h α hα) _
theorem exists_normalized_inverse_coefficient (p : ClosedProjectiveEmbedding ν L) : ∃ α : Fin ν →₀ ℕ, α.degree ≤ K ∧ has_normalized_inverse_data O K p (O.valuation (p.coeff α)) :=
  have : Nonempty (ExtendedLieSubalgebraData ν K) := ⟨⟨0, by simp⟩⟩
  (Finite.exists_max fun α : ExtendedLieSubalgebraData ν K => O.valuation (p.coeff α.1)).elim fun α h => ⟨α.1, α.2, fun β hβ => h ⟨β, hβ⟩⟩
theorem exists_coeff_independent_residue (P : EmbeddingParameters L ν) : ∃ α, IndependentResidueFamily O P (O.valuation (P.coeff α)) := by
  obtain ⟨α, -, h⟩ := Finset.exists_max_image (insert 0 P.support) (fun α => O.valuation (P.coeff α)) (by simp)
  refine ⟨α, fun β => (_root_.em _).elim (fun e => h β (Finset.mem_insert_of_mem e)) fun e => ?_⟩
  rw [notMem_support_iff.1 e, map_zero]; exact zero_le
theorem independent_residue_family_mul {P Q : EmbeddingParameters L ν} (h : IndependentResidueFamily O P t) (h' : IndependentResidueFamily O Q t') : IndependentResidueFamily O (P * Q) (t * t') := fun α => by
  rw [coeff_mul]
  exact O.valuation.map_sum_le fun x _ => (map_mul _ _ _).trans_le (mul_le_mul' (h _) (h' _))
theorem independent_residue_family_prod {m : ℕ} {f : Fin m → EmbeddingParameters L ν} (h : ∀ i, IndependentResidueFamily O (f i) t) : IndependentResidueFamily O (∏ i, f i) (t ^ m) := by
  induction m with
  | zero => intro α; rw [Fin.prod_univ_zero, coeff_one]; split_ifs <;> simp
  | succ m ih => rw [Fin.prod_univ_succ, pow_succ']; exact independent_residue_family_mul (h 0) (ih fun i => h _)
theorem exists_independent_residue_family (h : PowerSeriesFrobeniusLift O Φ K j e ξ β) {P : EmbeddingParameters L ν} (hP : embedding_parameter_condition Φ a b P) :
    has_normalized_inverse_data O K (β⁻¹ ^ a • aeval ξ P) 1 ∧ IndependentResidueFamily O (β⁻¹ ^ a • P) (e ^ a) := by
  obtain ⟨p, q, rfl⟩ := hP
  constructor
  · have := integral_filtration_rounding_bound ((normalized_inverse_data_prod fun i => h.phi (p i)).mul (normalized_inverse_data_prod fun i => h.int (q i))) (β⁻¹ ^ a)
    rw [one_pow, mul_one, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ h.beta_ne_zero_1, one_pow, map_one] at this
    simpa only [map_mul, map_prod, aeval_X] using this
  · have := independent_residue_family_mul (independent_residue_family_prod fun i => h.integral_and_residue_independent (p i)) (independent_residue_family_prod (t := 1) (f := fun i => X (q i)) fun i α => by
      rw [coeff_X]; split_ifs <;> simp)
    simpa only [Finset.prod_mul_distrib, smul_eq_C_mul, mul_assoc, Finset.prod_const, Finset.card_fin, map_pow, one_pow,
      mul_one] using this
theorem sum_scaled_basis_eq {M : Type} [AddCommGroup M] [Module L M] (φ : EmbeddingParameters L ν →ₗ[L] M) (hβ : β ≠ 0)
    (P : homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)) : ∑ γ, (β ^ a * g.repr P γ) • β⁻¹ ^ a • φ (g γ) = φ P := by
  conv_rhs => rw [← g.sum_repr P, Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [smul_smul, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hβ, one_pow, one_mul, Submodule.coe_smul, map_smul]
theorem valuation_coeff_pow_le (h : has_normalized_inverse_data O K p 1) (ht : t ≤ 1) (h1 : ∀ α : Fin ν →₀ ℕ, α.degree ≤ 1 → O.valuation (p.coeff α) ≤ t) (m : ℕ) :
    ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation ((p ^ m).coeff α) ≤ t ^ (m - α.degree / 2) := by
  induction m with
  | zero => intro α hα; simpa using one_has_normalized_inverse α hα
  | succ m ih =>
    intro α hα
    rw [pow_succ]
    refine valuation_mul_coeff_le fun β γ e => ?_
    have d : β.degree + γ.degree = α.degree := by rw [← e, map_add]
    by_cases c : γ.degree ≤ 1
    · exact (mul_le_mul' (ih β (by omega)) (h1 γ c)).trans ((pow_succ _ _).ge.trans (pow_le_pow_right_of_le_one' ht (by omega)))
    · exact (mul_le_mul' (ih β (by omega)) (h γ (by omega))).trans ((mul_one _).trans_le (pow_le_pow_right_of_le_one' ht (by omega)))
theorem exists_unit_coeff_pow_1 (h : has_normalized_inverse_data O K p 1) {α : Fin ν →₀ ℕ} (h1 : O.valuation (p.coeff α) = 1) (hα : α.degree ≤ j) (m : ℕ) (hm : m * j ≤ K) :
    ∃ γ : Fin ν →₀ ℕ, γ.degree ≤ m * j ∧ O.valuation ((p ^ m).coeff γ) = 1 := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hm ⊢
    obtain ⟨γ, a1, a2⟩ := ih (by omega)
    obtain ⟨γ', evr_100, blm_100⟩ := has_normalized_inverse_data.exists_product_coeff_of_bounded_degree (p := p ^ m) (α := γ) (by simpa [a2] using normalized_inverse_data_pow_1 h m) (h1.symm ▸ h) (by omega)
    exact ⟨γ', by omega, by rw [pow_succ, blm_100, a2, h1, one_mul]⟩
theorem normalized_jet_coeff_valuation_le_one (h : (exists_theta_relation_polynomials ξ).det ≠ 0) (c : Fin (ν + 1)) {α : Fin ν →₀ ℕ} (hα : α.degree ≤ 1) :
    O.valuation ((∑ d, (exists_theta_relation_polynomials ξ)⁻¹ c d • ξ d).coeff α) ≤ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ d, (ξ d).coeff α = exists_theta_relation_polynomials ξ d i := by
    rcases degree_lt_two_cases α (by omega) with rfl | ⟨i, rfl⟩
    · exact ⟨0, fun d => (theta_relation_zero ξ d).symm⟩
    · exact ⟨i.succ, fun d => (theta_relation_succ ξ d i).symm⟩
  simp only [map_sum, map_smul, smul_eq_mul, hi]
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ h.isUnit, Matrix.one_apply]
  split_ifs <;> simp
theorem linear_form_mem_homogeneous (c : Fin (ν + 1) → L) : (∑ d, c d • X d : EmbeddingParameters L ν) ∈ homogeneousSubmodule (Fin (ν + 1)) L 1 :=
  sum_mem fun d _ => Submodule.smul_mem _ _ (isHomogeneous_X L d)
end
theorem rational_function_derivation_identity (hν : 1 ≤ ν) (h : PowerSeriesFrobeniusLift O Φ K j e ξ β) (hg : ∀ α, embedding_parameter_condition Φ a b (g α)) (hb : b + 2 ≤ n) (hK : (4 * n + a) * j + 8 * n + b ≤ K) :
    ∃ N : O.ValueGroup, (∀ c, has_normalized_inverse_data O K (∑ d, (exists_theta_relation_polynomials ξ)⁻¹ c d • ξ d) N) ∧
      N ^ (4 * n * Fintype.card (ExtendedLieSubalgebraData ν (4 * n + b))) * O.valuation (FinitePlacePairing g a ξ β) ^ 16 ≤ 1 := by
  have hA : ∀ α γ, (Matrix.of fun α γ : ExtendedLieSubalgebraData ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : EmbeddingParameters L ν)).coeff γ.1) α γ ∈ O :=
    fun α γ => (O.valuation_le_one_iff _).1 ((exists_independent_residue_family h (hg α)).1 γ.1 (γ.2.trans (by omega)))
  choose α hα hb' using fun c => exists_normalized_inverse_coefficient (O := O) (K := K) (∑ d, (exists_theta_relation_polynomials ξ)⁻¹ c d • ξ d)
  obtain ⟨c, hc⟩ := Finite.exists_max fun c => O.valuation ((∑ d, (exists_theta_relation_polynomials ξ)⁻¹ c d • ξ d).coeff (α c))
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, ϖ = (∑ d, (exists_theta_relation_polynomials ξ)⁻¹ c d • ξ d).coeff (α c) := ⟨_, rfl⟩
  rw [← hϖ] at hc
  refine ⟨_, fun c' γ hγ => (hb' c' γ hγ).trans (hc c'), ?_⟩
  rcases le_or_gt (O.valuation ϖ) 1 with l | l
  · exact mul_le_one' (pow_le_one' l _) (pow_le_one' ((valuation_det_le_prod_row_sup_1 O _ (fun _ => 1) fun i j =>
      (O.valuation_le_one_iff _).2 (hA i j)).trans_eq Finset.prod_const_one) _)
  have h_ne_zero_341 : O.valuation ϖ ≠ 0 := (zero_lt_one.trans l).ne'
  have t1 : (O.valuation ϖ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ l.le
  obtain ⟨ℓ, order_1, hℓ⟩ : ∃ ℓ : EmbeddingParameters L ν, ℓ.IsHomogeneous 1 ∧ aeval ξ ℓ = ϖ⁻¹ • ∑ d, (exists_theta_relation_polynomials ξ)⁻¹ c d • ξ d :=
    ⟨_, Submodule.smul_mem _ ϖ⁻¹ (linear_form_mem_homogeneous ((exists_theta_relation_polynomials ξ)⁻¹ c)), by simp⟩
  have p1 : has_normalized_inverse_data O K (aeval ξ ℓ) 1 := by simpa only [hℓ, ← hϖ, map_inv₀, inv_mul_cancel₀ h_ne_zero_341] using integral_filtration_rounding_bound (hb' c) ϖ⁻¹
  have finite_prime_condition_of_max_valuation_diff : (4 * n + a) * j = 4 * n * j + a * j := add_mul _ _ _
  obtain ⟨γ, h_mem_1711, h_loc_19751⟩ := exists_unit_coeff_pow_1 (j := j) (α := α c) p1 (by rw [hℓ, map_smul, ← hϖ, smul_eq_mul, map_mul, map_inv₀, inv_mul_cancel₀ h_ne_zero_341])
    (not_lt.1 fun e => l.not_ge (by simpa [hϖ] using h.dual c _ e (hα c))) (4 * n) (by omega)
  obtain ⟨δ, hδ⟩ := exists_coeff_independent_residue (O := O) (ℓ ^ (4 * n))
  have h_le_8259 : 1 ≤ O.valuation ((ℓ ^ (4 * n)).coeff δ) := h_loc_19751.ge.trans (by simpa using has_normalized_inverse_data.aeval h.int hδ γ (by omega))
  have h_ne_zero_959 : ℓ ^ (4 * n) ≠ 0 := fun e => by simp [e] at h_le_8259
  let m : homogeneousSubmodule (Fin (ν + 1)) L (4 * n + b) →ₗ[L] homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b) :=
    (LinearMap.mulLeft L (ℓ ^ (4 * n))).restrict fun s hs => by
      have := (order_1.pow (4 * n)).mul hs
      rwa [show 1 * (4 * n) + (4 * n + b) = 8 * n + b by ring] at this
  let Ψ := (β ^ a • g.equivFun.toLinearMap) ∘ₗ m
  let J : homogeneousSubmodule (Fin (ν + 1)) L (4 * n + b) →ₗ[L] ExtendedLieSubalgebraData ν (2 * n + b) → L :=
    .pi fun γ => MvPowerSeries.coeff γ.1 ∘ₗ (aeval ξ).toLinearMap ∘ₗ Submodule.subtype _
  have inj : Function.Injective Ψ := fun s s' e => Subtype.ext (mul_left_cancel₀ h_ne_zero_959 (congrArg Subtype.val
    (g.equivFun.injective (smul_right_injective _ (pow_ne_zero a h.beta_ne_zero_1) e))))
  obtain ⟨μ, -⟩ := monomial_eq_prod_succ_pow (L := L) (N := ν) (4 * n + b)
  have := Module.Finite.of_basis μ
  have r1 := J.finrank_range_add_finrank_ker
  have r2 := (LinearMap.range J).finrank_le
  rw [finrank_eq_card_basis μ, (Submodule.equivMapOfInjective Ψ inj _).finrank_eq] at r1
  rw [Module.finrank_fintype_fun_eq_card] at r2
  have key := closed_of_homogeneous_reparametrization O _ hA ((LinearMap.ker J).map Ψ) ((O.valuation ϖ)⁻¹ ^ n) (by
    rintro _ ⟨s, hs, rfl⟩ hi δ'
    replace hi : ∀ γ, O.valuation (β ^ a * g.repr (m s) γ) ≤ 1 := fun γ => (O.valuation_le_one_iff _).2 (hi γ)
    have e1 := sum_scaled_basis_eq g (a := a) (aeval ξ).toLinearMap h.beta_ne_zero_1 (m s)
    have e2 := sum_scaled_basis_eq g (a := a) LinearMap.id h.beta_ne_zero_1 (m s)
    change _ = aeval ξ (ℓ ^ (4 * n) * s.1) at e1
    change _ = ℓ ^ (4 * n) * s.1 at e2
    rw [map_mul, map_pow] at e1
    have evr_100 : has_normalized_inverse_data O K (aeval ξ ℓ ^ (4 * n) * aeval ξ s.1) 1 := fun γ hγ => by
      rw [← e1, map_sum]
      exact O.valuation.map_sum_le fun x _ => (integral_filtration_rounding_bound (exists_independent_residue_family h (hg x)).1 _ γ hγ).trans ((mul_one _).trans_le (hi x))
    have blm_100 : IndependentResidueFamily O s.1 (e ^ a) := IndependentResidueFamily.cancel_nonzero_differentiable_factor (fun γ => by
      rw [← e2, coeff_sum]
      exact O.valuation.map_sum_le fun x _ => (map_mul _ _ _).trans_le ((mul_le_mul' (hi x) ((exists_independent_residue_family h (hg x)).2 γ)).trans_eq
        (one_mul _))) h_le_8259
    obtain ⟨ε, h_loc_22067, h_loc_16105⟩ := exists_normalized_inverse_coefficient (O := O) (K := K) (aeval ξ s.1)
    have def_100 : O.valuation ((aeval ξ s.1).coeff ε) ≤ 1 := by
      refine (lt_or_ge (a * j) ε.degree).elim (fun e => h.high _ a blm_100 ε e h_loc_22067) fun e => ?_
      obtain ⟨γ', c1, c2⟩ := has_normalized_inverse_data.exists_product_coeff_of_bounded_degree (p := aeval ξ ℓ ^ (4 * n)) (α := γ) (by simpa [h_loc_19751] using normalized_inverse_data_pow_1 p1 (4 * n)) h_loc_16105 (by omega)
      simpa only [c2, h_loc_19751, one_mul] using evr_100 γ' (by omega)
    have spe_100 : Matrix.vecMul (Ψ s) (Matrix.of fun α γ : ExtendedLieSubalgebraData ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : EmbeddingParameters L ν)).coeff γ.1) δ' =
        (aeval ξ ℓ ^ (4 * n) * aeval ξ s.1).coeff δ'.1 := by rw [← e1, map_sum]; rfl
    rw [spe_100]
    refine valuation_mul_coeff_le fun β' γ' e => ?_
    have d : β'.degree + γ'.degree ≤ 8 * n + b := by rw [← map_add, e]; exact δ'.2
    by_cases c' : γ'.degree ≤ 2 * n + b
    · rw [show (aeval ξ s.1).coeff γ' = 0 from congrFun hs ⟨γ', c'⟩, map_zero, mul_zero]; exact zero_le
    · refine (mul_le_mul' (valuation_coeff_pow_le p1 t1 (fun α' h' => ?_) _ β' (by omega)) ((h_loc_16105 γ' (by omega)).trans def_100)).trans
        ((mul_one _).trans_le (pow_le_pow_right_of_le_one' t1 (by omega)))
      rw [hℓ, map_smul, smul_eq_mul, map_mul, map_inv₀]
      exact mul_le_of_le_one_right' (normalized_jet_coeff_valuation_le_one h.ne c h'))
  have add_le_mul_add_div : Fintype.card (ExtendedLieSubalgebraData ν (4 * n + b)) ≤ 4 * finrank L ((LinearMap.ker J).map Ψ) := by
    have := lie_data_card_scale_comparison hν hb; omega
  refine (mul_le_mul' (pow_le_pow_right' l.le (Nat.mul_le_mul_left _ add_le_mul_add_div)) (pow_le_pow_left' key 16)).trans_eq ?_
  rw [← pow_mul, ← pow_mul, inv_pow, show 4 * n * (4 * finrank L ((LinearMap.ker J).map Ψ)) =
    n * (finrank L ((LinearMap.ker J).map Ψ) * 16) by ring, mul_inv_cancel₀ (pow_ne_zero _ h_ne_zero_341)]
theorem rat_func_derivation_identity (hν : 1 ≤ ν) (hO : ∀ q : ℚ, (q : L) ∈ O) (h : PowerSeriesFrobeniusLift O Φ K j e ξ β) (hg : ∀ α, embedding_parameter_condition Φ (2 * a) b (g α)) (hb : b + 2 ≤ n)
    (hK : (4 * n + 2 * a) * j + 8 * n + b ≤ K) (g' : ExtendedLieSubalgebraData ν (4 * n + b) → EmbeddingParameters L ν)
    (hg' : ∀ α, embedding_parameter_condition Φ a b (g' α) ∧ (g' α).IsHomogeneous (4 * n + b)) (z : ExtendedLieSubalgebraData ν (4 * n + b) → finite_coordinate_space L ν) :
    (∏ i, sup_coordinate_valuation O ((exists_theta_relation_polynomials ξ)⁻¹.mulVec (z i))) ^ (4 * n) * O.valuation (Matrix.of fun α i => eval (z i) (g' α)).det *
      O.valuation (FinitePlacePairing g (2 * a) ξ β) ^ 17 * O.valuation β ^ (a * Fintype.card (ExtendedLieSubalgebraData ν (4 * n + b))) ≤
        ∏ i, sup_coordinate_valuation O (fun c => eval (z i) (Φ c)) ^ (2 * a) * sup_coordinate_valuation O (z i) ^ b := by
  obtain ⟨N, hN, h1⟩ := rational_function_derivation_identity O g hν h hg hb hK
  obtain ⟨c, hc⟩ := exists_bounded_span_polynomial O hO fun i => (exists_theta_relation_polynomials ξ)⁻¹.mulVec (z i)
  obtain ⟨ℓ, order_1, h_arg_12504, h_arg_2818⟩ : ∃ ℓ : EmbeddingParameters L ν, ℓ.IsHomogeneous 1 ∧ has_normalized_inverse_data O K (aeval ξ ℓ) N ∧
      ∀ i, O.valuation (eval (z i) ℓ) = sup_coordinate_valuation O ((exists_theta_relation_polynomials ξ)⁻¹.mulVec (z i)) := by
    refine ⟨_, sum_mem (t := Finset.univ) fun a _ => Submodule.smul_mem _ (c a : L) (linear_form_mem_homogeneous ((exists_theta_relation_polynomials ξ)⁻¹ a)), fun γ hγ => ?_,
      fun i => .trans (congrArg _ (by simp [Matrix.mulVec, dotProduct])) (hc i)⟩
    rw [map_sum, map_sum]
    refine O.valuation.map_sum_le fun a _ => le_trans ?_ (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O (c a))))
    simpa only [map_smul, map_sum, aeval_X] using integral_filtration_rounding_bound (hN a) (c a : L) γ hγ
  have hP : ∀ α, ℓ ^ (4 * n) * β⁻¹ ^ a • g' α ∈ homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b) := fun α => by
    have := (order_1.pow (4 * n)).mul ((homogeneousSubmodule _ _ _).smul_mem (β⁻¹ ^ a) (hg' α).2)
    rwa [show 1 * (4 * n) + (4 * n + b) = 8 * n + b by ring] at this
  have h_ne_zero_720 : O.valuation β ≠ 0 := (map_ne_zero _).2 h.beta_ne_zero_1
  have key := valuation_matrix_product_bound_1 O (Matrix.of fun α γ : ExtendedLieSubalgebraData ν (8 * n + b) => β⁻¹ ^ (2 * a) * (aeval ξ (g α : EmbeddingParameters L ν)).coeff γ.1)
    (fun α γ => (O.valuation_le_one_iff _).1 ((exists_independent_residue_family h (hg α)).1 γ.1 (γ.2.trans (by omega))))
    (Matrix.of fun α γ => β ^ (2 * a) * g.repr ⟨_, hP α⟩ γ) (Matrix.of fun γ i => β⁻¹ ^ (2 * a) * aeval (z i) (g γ : EmbeddingParameters L ν))
    (N ^ (4 * n)) (fun i => (O.valuation β)⁻¹ ^ (2 * a) * (sup_coordinate_valuation O (fun c => eval (z i) (Φ c)) ^ (2 * a) * sup_coordinate_valuation O (z i) ^ b))
    (fun α δ => by
      refine (congrArg _ (sum_scaled_basis_eq g (MvPowerSeries.coeff δ.1 ∘ₗ (aeval ξ).toLinearMap) h.beta_ne_zero_1 ⟨_, hP α⟩)).trans_le ?_
      simpa using (normalized_inverse_data_pow_1 h_arg_12504 (4 * n)).mul (exists_independent_residue_family h (hg' α).1).1 δ.1 (δ.2.trans (by omega)))
    (fun γ i => by
      obtain ⟨p, q, e⟩ := hg γ
      simp only [Matrix.of_apply, e, map_mul, map_prod, map_pow, map_inv₀, aeval_X]
      refine mul_le_mul_right (mul_le_mul' ((Finset.prod_le_pow_card _ _ _ fun x _ => Finset.le_sup
        (f := fun c => O.valuation (eval (z i) (Φ c))) (Finset.mem_univ (p x))).trans_eq ?_) ((Finset.prod_le_pow_card _ _ _
          fun x _ => Finset.le_sup (f := fun c => O.valuation (z i c)) (Finset.mem_univ (q x))).trans_eq ?_)) _ <;>
        rw [Finset.card_fin] <;> rfl)
  rw [show (Matrix.of fun α γ => β ^ (2 * a) * g.repr ⟨_, hP α⟩ γ) * (Matrix.of fun γ i => β⁻¹ ^ (2 * a) *
      aeval (z i) (g γ : EmbeddingParameters L ν)) = Matrix.of fun α i => (eval (z i) ℓ ^ (4 * n) * β⁻¹ ^ a) *
        (Matrix.of fun α i => eval (z i) (g' α)) α i from Matrix.ext fun α i =>
      (sum_scaled_basis_eq g (aeval (z i)).toLinearMap h.beta_ne_zero_1 ⟨_, hP α⟩).trans (by simp [mul_assoc, mul_left_comm]), Matrix.det_mul_row] at key
  simp only [map_mul, map_prod, map_pow, map_inv₀, h_arg_2818, Finset.prod_mul_distrib (f := fun _ => _ ^ _), Finset.prod_const,
    Finset.card_univ, Finset.prod_pow, ← pow_mul] at key ⊢
  change _ * O.valuation (FinitePlacePairing g (2 * a) ξ β) ≤ _ at key
  generalize O.valuation (FinitePlacePairing g (2 * a) ξ β) = D at key h1 ⊢
  generalize Fintype.card (ExtendedLieSubalgebraData ν (4 * n + b)) = r at key h1 ⊢
  have := mul_le_mul_left key (D ^ 16 * O.valuation β ^ (2 * a * r))
  refine le_trans (le_of_eq ?_) (this.trans (le_trans (le_of_eq ?_) (mul_le_of_le_one_left' h1)))
  · rw [mul_assoc 2, two_mul, pow_add, inv_pow]; field_simp
  · rw [inv_pow]; field_simp
end

end
end ValuedPolynomial_5.ContainsSpecialLinear_1
