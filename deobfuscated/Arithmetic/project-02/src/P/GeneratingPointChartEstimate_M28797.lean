module
public import P.DerivationMemRadical_M04990

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial number_field_extension_condition_20 intermediate_field_condition_13

theorem HomogeneousCoefficientSystem.generating_point_chart_estimate {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous_1 ρ) {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.GeneratingPointData o ξ) (hΛ : ∀ b, ω.Λ b = ∅) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : Homogeneous_1 σ) (h_loc_19902 : ∃ i, aeval ξ (σ i) ≠ 0) :
    ω.pointed_polynomial_condition o ξ σ := by
  classical
  obtain ⟨i₀, hi₀⟩ := h_loc_19902
  intro O b hk h_mem_1352 h_loc_13692
  obtain ⟨h, hh⟩ := exists_common_number_field Φ (hΛ b)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  have hδ : ∀ i y, aeval x (polynomial_vector_field (h i) y) = Φ.D i (aeval x y) :=
    fun i y => aeval_derivation_transform (Φ.D i) (hh i) y
  let word : List (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k → MvPolynomial (Fin (r + 1)) k :=
    fun l y => l.foldr (fun j y => polynomial_vector_field (h j) y) y
  have h_loc_15247 : ∀ l y, aeval x (word l y) = (l.map Φ.D).foldr (fun D f => D f) (aeval x y) := by
    intro l y
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [word, List.foldr_cons, List.map_cons] at ih ⊢
      rw [hδ, ih]
  by_contra hno
  push_neg at hno
  have hlt : ∀ i l, O.valuation (aeval x (word l (σ i))) < 1 := by
    intro i l
    rw [h_loc_15247]
    refine hno i (l.map Φ.D) fun D hD a => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hD
    exact ⟨Φ.e j a, (Φ.value_eq_sum_over_extensions j a).symm⟩
  have hx0 : aeval x (σ i₀) ≠ 0 := by
    obtain ⟨e, he⟩ := hσ i₀
    have hxs : x = (ξ b)⁻¹ • ξ := funext fun l => by simp [x, div_eq_inv_mul]
    rw [hxs, intermediate_field_condition_108.aeval_smul_of_is_homogeneous he]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_mem_1352)) hi₀
  let φ : MvPolynomial (Fin (r + 1)) k →+* O :=
    eval₂Hom ((algebraMap k K).codRestrict O.toSubring hk) fun l => ⟨x l, h_loc_13692 l⟩
  have hφ : ∀ y, (φ y : K) = aeval x y := by
    intro y
    rw [aeval_def]
    exact eval₂_comp_left O.toSubring.subtype _ _ y
  set P0 := RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) with hP0
  set I : Ideal (MvPolynomial (Fin (r + 1)) k) :=
    P0 ⊔ Ideal.span (Set.range fun q : ι' × List (Fin Φ.n) => word q.2 (σ q.1))
  have h_mem_776 : ∀ i, ∀ y ∈ P0, polynomial_vector_field (h i) y ∈ P0 := by
    intro i y hy
    rw [hP0, RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  have h_mem_1954 : ∀ i, ∀ y ∈ I, polynomial_vector_field (h i) y ∈ I := by
    intro i y hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine add_mem (Ideal.mem_sup_left (h_mem_776 i a ha)) (Ideal.mem_sup_right ?_)
    refine derivation_mem_span (polynomial_vector_field (h i)) ?_ c hc
    rintro _ ⟨q, rfl⟩
    exact Ideal.subset_span ⟨(q.1, i :: q.2), rfl⟩
  set Q := Ideal.comap φ (IsLocalRing.maximalIdeal O) with hQ
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hIQ : I ≤ Q := by
    refine sup_le (fun y hy => ?_) (Ideal.span_le.2 ?_)
    · have h0 : φ y = 0 := Subtype.ext (by rw [hφ]; exact RingHom.mem_ker.1 hy)
      rw [hQ, Ideal.mem_comap, h0]
      exact zero_mem _
    · rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, hQ, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff, hφ]
      exact hlt q.1 q.2
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.IsPrime.radical_le_iff ‹Q.IsPrime›).2 hIQ)
  haveI : p.IsPrime := hp.1.1
  have h_mem_84 : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
    rw [← directional_deriv_eq_sum]
    exact derivation_mem_minimal_prime (polynomial_vector_field (h i)) (derivation_mem_radical _ (h_mem_1954 i))
      (Ideal.radical_isRadical I) hp y hy
  have h_le_4082 : P0 ≤ p := fun y hy => hp.1.2 (Ideal.le_radical (Ideal.mem_sup_left hy))
  have hle := PolynomialFieldExtension_2.homogeneous_derivation_rank_bound hρ Φ (hΛ b) h_mem_1352 (fun i l => (hh i l).symm) p h_le_4082 h_mem_84
  have h_le_1770 : σ i₀ ∈ p :=
    hp.1.2 (Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span ⟨(i₀, []), rfl⟩)))
  exact hx0 (RingHom.mem_ker.1 (hle h_le_1770))

end Corollaries_1.LogCotangent_1
