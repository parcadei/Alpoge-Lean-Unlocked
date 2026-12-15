module
public import P.GeneratingPointData_M79251
public import P.ExistsGramFormOfSmoothCoordinates_M00524

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.intermediate_field_condition_13
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def polynomial_vector_field (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
  ∑ l, h l • pderiv l

theorem directional_deriv_eq_sum (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (y : MvPolynomial (Fin (r + 1)) k) :
    polynomial_vector_field h y = ∑ l, h l * pderiv l y := by
  rw [polynomial_vector_field, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp [Derivation.coeFn_coe, Derivation.smul_apply]

theorem aeval_derivation_transform (D : Derivation k K K) {x : Fin (r + 1) → K}
    {h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} (hh : ∀ l, aeval x (h l) = D (x l))
    (y : MvPolynomial (Fin (r + 1)) k) : aeval x (polynomial_vector_field h y) = D (aeval x y) := by
  rw [directional_deriv_eq_sum, IntegralExtensions_2.derivation_aeval_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, hh, smul_eq_mul, mul_comm]

theorem exists_common_number_field (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ i l,
      aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b) := by
  have := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at this
  choose h hh using this
  exact ⟨h, hh⟩

theorem adjoin_coordinate_ratios_eq_top (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)} (h_mem_1352 : ξ b ≠ 0) :
    IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b) = ⊤ := by
  refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨l, rfl⟩
  have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
    rw [Φ.reindex_auxiliary_polynomial.2.1]
    field_simp
  rw [hl]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)

theorem exists_multiplier_of_minimal_prime {S : Type} [CommRing S] [IsNoetherianRing S] {J p : Ideal S}
    (h_loc_1568 : J.IsRadical) (hp : p ∈ J.minimalPrimes) : ∃ c, c ∉ p ∧ ∀ y ∈ p, c * y ∈ J := by
  classical
  haveI : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  have hc : ∃ c, c ∉ p ∧ ∀ q ∈ J.minimalPrimes, q ≠ p → c ∈ q := by
    by_contra hno
    push_neg at hno
    have hle : (hfin.toFinset.erase p).inf id ≤ p := fun c commute_adjoin_of_commute_pow => by
      by_contra hcp
      obtain ⟨q, hq, hqp, h_loc_4405⟩ := hno c hcp
      exact h_loc_4405 ((Finset.inf_le (Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩) : _ ≤ id q) commute_adjoin_of_commute_pow)
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' ‹p.IsPrime›).1 hle
    obtain ⟨h_ne_zero_80, hqm⟩ := Finset.mem_erase.1 hq
    have h_loc_18435 := hfin.mem_toFinset.1 hqm
    exact h_ne_zero_80 (le_antisymm hqp (hp.2 h_loc_18435.1 hqp))
  obtain ⟨c, hcp, h_loc_4405⟩ := hc
  refine ⟨c, hcp, fun y hy => ?_⟩
  have e : J = sInf J.minimalPrimes := by rw [Ideal.sInf_minimalPrimes, h_loc_1568.radical]
  rw [e, Submodule.mem_sInf]
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_mem_left _ _ hy
  · exact Ideal.mul_mem_right _ _ (h_loc_4405 q hq hqp)

private theorem mem_of_mul_mem_residue_ne_zero {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {p : Ideal S}
    [p.IsPrime] {c y : S} (hc : c ∉ p) (hy : y ∈ p) (h : δ (c * y) ∈ p) : δ y ∈ p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h3 := sub_mem h (Ideal.mul_mem_right (δ c) _ hy)
  rw [add_sub_cancel_right] at h3
  exact (‹p.IsPrime›.mem_or_mem h3).resolve_left hc

theorem derivation_mem_minimal_prime {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {J p : Ideal S} (blo_104 : ∀ y ∈ J, δ y ∈ J) (h_loc_1568 : J.IsRadical)
    (hp : p ∈ J.minimalPrimes) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  obtain ⟨c, hcp, hc⟩ := exists_multiplier_of_minimal_prime h_loc_1568 hp
  exact fun y hy => mem_of_mul_mem_residue_ne_zero δ hcp hy (hp.1.2 (blo_104 _ (hc y hy)))

theorem minimal_prime_of_radical_section {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {P p : Ideal S} {s : S} (hP : ∀ y ∈ P, δ y ∈ P) (h_loc_1568 : (P ⊔ Ideal.span {s}).IsRadical)
    (hp : p ∈ (P ⊔ Ideal.span {s}).minimalPrimes) (hs : δ s ∈ p) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  have h_prime_5 : P ⊔ Ideal.span {s} ≤ p := hp.1.2
  obtain ⟨c, hcp, hc⟩ := exists_multiplier_of_minimal_prime h_loc_1568 hp
  intro y hy
  obtain ⟨a, ha, t', ht', hat⟩ := Submodule.mem_sup.1 (hc y hy)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
  have commuting_matrix_polynomial_relation : s ∈ p := h_prime_5 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  refine mem_of_mul_mem_residue_ne_zero δ hcp hy ?_
  rw [← hat, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (h_prime_5 (Ideal.mem_sup_left (hP a ha)))
    (add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_right _ _ commuting_matrix_polynomial_relation))

theorem homogeneous_coefficient_system_bound_1 [CharZero k] (hρ : Homogeneous_1 ρ) (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_1352 : ξ b ≠ 0) {h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hh : ∀ i l, aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b))
    {s : MvPolynomial (Fin (r + 1)) k} (hs : aeval (fun l => ξ l / ξ b) s ≠ 0)
    (h_loc_1568 : (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical)
    (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L) (hx : is_specialization_over k (fun l => ξ l / ξ b) x)
    (hs0 : aeval x s = 0) (prime_bound_le : ∀ i, aeval x (polynomial_vector_field (h i) s) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  classical
  have hδ : ∀ i y, aeval (fun l => ξ l / ξ b) (polynomial_vector_field (h i) y) =
      Φ.D i (aeval (fun l => ξ l / ξ b) y) := fun i y => aeval_derivation_transform (Φ.D i) (hh i) y
  have h_mem_333 : ∀ i, ∀ y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K),
      polynomial_vector_field (h i) y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
    intro i y hy
    rw [RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)).IsPrime := RingHom.ker_isPrime _
  have h_loc_10616 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s} ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L) :=
    sup_le (fun y hy => RingHom.mem_ker.2 (hx y (RingHom.mem_ker.1 hy)))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hs0))
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le h_loc_10616
  haveI : p.IsPrime := hp.1.1
  have h_le_4082 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ p := le_sup_left.trans hp.1.2
  have commuting_matrix_polynomial_relation : s ∈ p := hp.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have h_loc_10577 : s ∉ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := fun h' => hs (RingHom.mem_ker.1 h')
  have hnot : ¬ ∀ i, polynomial_vector_field (h i) s ∈ p := by
    intro szp_100
    have hst : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
      rw [← directional_deriv_eq_sum]
      exact minimal_prime_of_radical_section (polynomial_vector_field (h i)) (h_mem_333 i) h_loc_1568 hp (szp_100 i) y hy
    exact h_loc_10577 (PolynomialFieldExtension_2.homogeneous_derivation_rank_bound hρ Φ hb h_mem_1352 (fun i l => (hh i l).symm) p h_le_4082 hst commuting_matrix_polynomial_relation)
  have h1 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (PolynomialFieldExtension_2.augmented_substitution p))) := by
    by_contra hle
    push_neg at hle
    apply hnot
    intro i
    have e := intermediate_field_condition_108.relations_of_trdeg (PolynomialFieldExtension_2.augmented_substitution p) x
      (fun q hq => RingHom.mem_ker.1 (hpQ ((PolynomialFieldExtension_2.augmented_eval_eq_zero_iff p q).1 hq))) hle _ (prime_bound_le i)
    exact (PolynomialFieldExtension_2.augmented_eval_eq_zero_iff p _).1 e
  have h2 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (PolynomialFieldExtension_2.augmented_substitution p))) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) := by
    by_contra hle
    push_neg at hle
    exact h_loc_10577 (RingHom.mem_ker.2 (intermediate_field_condition_108.relations_of_trdeg (fun l => ξ l / ξ b)
      (PolynomialFieldExtension_2.augmented_substitution p)
      (fun q hq => (PolynomialFieldExtension_2.augmented_eval_eq_zero_iff p q).2 (h_le_4082 (RingHom.mem_ker.2 hq))) hle s
      ((PolynomialFieldExtension_2.augmented_eval_eq_zero_iff p s).2 commuting_matrix_polynomial_relation)))
  have h3 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) = Φ.n := by
    obtain ⟨t, y', hy'⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := K) Φ.adjoin
    obtain ⟨b', -⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (K := K) hy'
    have height_comparison_of_auxiliary_hypotheses : t = Φ.n := by
      have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
      simpa using this
    rw [adjoin_coordinate_ratios_eq_top Φ h_mem_1352, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin,
      height_comparison_of_auxiliary_hypotheses]
  rw [h3] at h2
  obtain ⟨B, hB⟩ := Cardinal.lt_aleph0.1 (h2.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨A, hA⟩ := Cardinal.lt_aleph0.1 (h1.trans (h2.trans Cardinal.natCast_lt_aleph0))
  rw [hB] at h1 h2
  rw [hA] at h1 ⊢
  have h_loc_21736 : A < B := by exact_mod_cast h1
  have h2' : B < Φ.n := by exact_mod_cast h2
  exact_mod_cast (show A + 2 ≤ Φ.n by omega)

end Corollaries_1.LogCotangent_1.intermediate_field_condition_13
