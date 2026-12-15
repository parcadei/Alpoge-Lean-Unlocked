import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.IdealSetUnitSubgroup_M98714
import P.GaloisMapsIdealSet_M57215
import P.CountSpanSingletonEqZero_M86306
import P.CountSpanSingletonNorm_M27758
import P.CountSpanSingletonAlgebraMap_M09928
import P.FractionalIdealCountOutsideSupport_M61183

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open IsDedekindDomain

private def height_one_of_maximal_1 {F : Type} [Field F] [NumberField F] (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩

private lemma fractional_count_mul {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a * b)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) a) +
        FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.count_mul]
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using hb

private lemma galois_pow_action_units (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (i : ℕ)
    (z : Additive (ideal_set_unit_subgroup K M S)) :
    (((((restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_maps_ideal_set S σ)) ^ i) z).toMul :
      ideal_set_unit_subgroup K M S) : Mˣ) = galois_units_hom K M (σ ^ i) ((z.toMul : ideal_set_unit_subgroup K M S) : Mˣ) := by
  induction i with
  | zero => ext; simp [galois_units_hom]
  | succ i ih =>
    rw [pow_succ']
    change galois_units_hom K M σ ((((restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S)
      (galois_maps_ideal_set S σ)) ^ i) z).toMul : Mˣ) = _
    rw [ih]
    ext
    simp [galois_units_hom, pow_succ', AlgEquiv.mul_apply]

private lemma norm_sum_eq_prod_conjugates (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (n : ℕ)
    (z : Additive (ideal_set_unit_subgroup K M S)) :
    ((((endomorphism_power (restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_maps_ideal_set S σ)) n)
      z).toMul : ideal_set_unit_subgroup K M S) : Mˣ) =
      ∏ i ∈ Finset.range n, galois_units_hom K M (σ ^ i) ((z.toMul : ideal_set_unit_subgroup K M S) : Mˣ) := by
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, (restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S)
      (galois_maps_ideal_set S σ)) ^ i) z = ∑ i ∈ s, ((restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S)
      (galois_maps_ideal_set S σ)) ^ i) z := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [endomorphism_power, hsum, toMul_sum, Subgroup.val_finsetProd]
  simp only [galois_pow_action_units]

private lemma prod_galois_powers_eq_norm (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (m : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) m = algebraMap K M (Algebra.norm K m) := by
  rw [Algebra.norm_eq_prod_automorphisms]
  have h_loc_11950 : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ]
    simpa [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K M
  rw [← h_loc_11950, ← Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) m)]
  refine Fintype.prod_bijective (fun i : Fin (orderOf σ) => σ ^ (i : ℕ)) ?_ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) hab), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hσ]

private lemma count_unit_outside_set_eq_zero (S : Finset (Ideal (𝓞 K))) (Q : HeightOneSpectrum (𝓞 M))
    (hQ : Q.asIdeal.under (𝓞 K) ∉ S) (u : Mˣ) (hu : u ∈ ideal_set_unit_subgroup K M S) :
    FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (u : M)) = 0 := by
  have h : u ∈ prime_congruence_subgroup M Q.asIdeal 0 := by
    simp only [ideal_set_unit_subgroup, Subgroup.mem_iInf] at hu
    exact hu Q.asIdeal ⟨Q.isMaximal, hQ⟩
  exact (count_span_singleton_eq_zero Q u).1 h

private lemma hilbert_ninety_for_s_units (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hK : ideal_family_condition K (· ∈ S))
    (h_loc_2301 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K M p → p ∈ S)
    (x : Mˣ) (hx : x ∈ ideal_set_unit_subgroup K M S)
    (hN : ∏ i ∈ Finset.range (Module.finrank K M), galois_units_hom K M (σ ^ i) x = 1) :
    ∃ y ∈ ideal_set_unit_subgroup K M S, y / galois_units_hom K M σ y = x := by
  classical
  have hnorm : Algebra.norm K (x : M) = 1 := by
    have h1 := congrArg (fun u : Mˣ => (u : M)) hN
    simp only [Units.coe_prod, galois_units_hom, Units.coe_map, MonoidHom.coe_coe, Units.val_one] at h1
    rw [prod_galois_powers_eq_norm σ hσ] at h1
    exact (algebraMap K M).injective (by rw [h1, map_one])
  have : IsCyclic Gal(M/K) := ⟨⟨σ, fun g => Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
  have hyx : (y : M) = (x : M) * σ (y : M) := by
    rw [← hy]; field_simp
  have hinv : ∀ (k : ℕ) (Q : HeightOneSpectrum (𝓞 M)), Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        ((σ ^ k) (y : M))) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro k Q hQ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have e : (σ ^ k) (y : M) = (σ ^ k) (x : M) * (σ ^ (k + 1)) (y : M) := by
        rw [pow_succ, AlgEquiv.mul_apply, ← map_mul, ← hyx]
      have hxk : galois_units_hom K M (σ ^ k) x ∈ ideal_set_unit_subgroup K M S := galois_maps_ideal_set S (σ ^ k) x hx
      have h0 := count_unit_outside_set_eq_zero S Q hQ _ hxk
      simp only [galois_units_hom, Units.coe_map, MonoidHom.coe_coe] at h0
      rw [e, fractional_count_mul Q _ _ ((map_ne_zero (σ ^ k)).2 x.ne_zero) ((map_ne_zero (σ ^ (k + 1))).2 y.ne_zero), h0, zero_add]
  have h_loc_5323 : ∀ Q Q' : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = Q'.asIdeal.under (𝓞 K) →
      Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q' (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro Q Q' h hQ
    obtain ⟨τ, hτ⟩ := exists_galois_comap_eq Q.asIdeal Q'.asIdeal Q.isMaximal Q'.isMaximal h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, σ ^ k = τ := mem_powers_iff_mem_zpowers.2 (hσ τ)
    rw [count_span_singleton_norm (σ ^ k) Q Q' hτ, hinv k Q hQ]
  let c : HeightOneSpectrum (𝓞 K) → ℤ := fun p =>
    if h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal then
      (if p.asIdeal ∈ S then 0 else
        FractionalIdeal.count M h.choose
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)))
    else 0
  have h_loc_11972 : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite, c p = 0 := by
    have hfin := FractionalIdeal.finite_factors (K := M)
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M))
    rw [Filter.eventually_cofinite] at hfin ⊢
    refine (hfin.biUnion fun Q _ =>
      (show ({p : HeightOneSpectrum (𝓞 K) | p.asIdeal = Q.asIdeal.under (𝓞 K)}).Subsingleton from
        fun p1 h1 p2 h2 => HeightOneSpectrum.ext (h1.trans h2.symm)).finite).subset ?_
    intro p hp
    have hp : ¬ c p = 0 := hp
    by_cases h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal
    · by_cases hS' : p.asIdeal ∈ S
      · exact absurd (by simp only [c, dif_pos h, if_pos hS']) hp
      · have hp' : ¬ FractionalIdeal.count M h.choose
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) = 0 := by
          simpa only [c, dif_pos h, if_neg hS'] using hp
        exact Set.mem_iUnion₂.2 ⟨h.choose, hp', h.choose_spec.symm⟩
    · exact absurd (by simp only [c, dif_neg h]) hp
  let b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ p : HeightOneSpectrum (𝓞 K), (p.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ c p
  have hcb : ∀ p, FractionalIdeal.count K p b = c p := fun p =>
    FractionalIdeal.count_finprod K p c h_loc_11972
  obtain ⟨t, ht⟩ : ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        c p := by
    by_cases analytic_polynomial_condition_of_special_linear : b = 0
    · refine ⟨1, fun p _ => ?_⟩
      rw [← hcb p, analytic_polynomial_condition_of_special_linear, FractionalIdeal.count_zero, Units.val_one,
        FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    · obtain ⟨t, ht⟩ := fractional_ideal_count_outside_support S hK b analytic_polynomial_condition_of_special_linear
      exact ⟨t, fun p hp => (ht p hp).trans (hcb p)⟩
  have htne : algebraMap K M (t : K) ≠ 0 := (map_ne_zero _).2 t.ne_zero
  let matrix_family_bounded_sum : Mˣ := Units.mk0 (algebraMap K M (t : K)) htne
  have h_loc_20095 : σ (algebraMap K M (t : K)) = algebraMap K M (t : K) := σ.commutes _
  refine ⟨y / matrix_family_bounded_sum, ?_, ?_⟩
  · simp only [ideal_set_unit_subgroup, Subgroup.mem_iInf]
    rintro Q ⟨h_monic_31, h_lt_508⟩
    have projection_intertwines_matrix : (Q.under (𝓞 K)).IsMaximal := by
      haveI := h_monic_31
      first | infer_instance | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    let v := height_one_of_maximal_1 Q h_monic_31
    let p := height_one_of_maximal_1 (Q.under (𝓞 K)) projection_intertwines_matrix
    refine (count_span_singleton_eq_zero v (y / matrix_family_bounded_sum)).2 ?_
    have e1 : (y : M) = ((y / matrix_family_bounded_sum : Mˣ) : M) * algebraMap K M (t : K) := by
      simp [matrix_family_bounded_sum, Units.val_div_eq_div_val, htne]
    have h1 := fractional_count_mul v ((y / matrix_family_bounded_sum : Mˣ) : M) (algebraMap K M (t : K)) (Units.ne_zero _) htne
    rw [← e1] at h1
    have h2 := count_span_singleton_extension p v rfl (fun h => h_lt_508 (h_loc_2301 _ projection_intertwines_matrix h)) (t : K)
    have h3 := ht p h_lt_508
    have hex : ∃ Q' : HeightOneSpectrum (𝓞 M), Q'.asIdeal.under (𝓞 K) = p.asIdeal := ⟨v, rfl⟩
    have h4 : c p = FractionalIdeal.count M v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
      simp only [c, dif_pos hex]
      rw [if_neg (show p.asIdeal ∉ S from h_lt_508)]
      exact h_loc_5323 v hex.choose hex.choose_spec.symm h_lt_508
    linarith
  · apply Units.ext
    simp only [Units.val_div_eq_div_val, galois_units_hom, Units.coe_map, MonoidHom.coe_coe, map_div₀,
      matrix_family_bounded_sum, Units.val_mk0, h_loc_20095]
    rw [← hy]
    have : σ (y : M) ≠ 0 := (map_ne_zero σ).2 y.ne_zero
    field_simp

theorem card_fixed_points_cyclic_units (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (hK : ideal_family_condition K (· ∈ S))
    (h_loc_2301 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K M p → p ∈ S) :
    Nat.card (iterate_fixed_points (restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_maps_ideal_set S σ)) (Module.finrank K M)) = 1 := by
  classical
  have key : (endomorphism_power (restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_maps_ideal_set S σ))
      (Module.finrank K M)).ker ≤
      (1 - restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_maps_ideal_set S σ)).range := by
    intro z hz
    have hN : ∏ i ∈ Finset.range (Module.finrank K M),
        galois_units_hom K M (σ ^ i) ((z.toMul : ideal_set_unit_subgroup K M S) : Mˣ) = 1 := by
      have h0 : (endomorphism_power (restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_maps_ideal_set S σ))
          (Module.finrank K M)) z = 0 := hz
      rw [← norm_sum_eq_prod_conjugates, h0]
      rfl
    obtain ⟨y, hy, hyx⟩ := hilbert_ninety_for_s_units σ hσ S hK h_loc_2301 _ (z.toMul).2 hN
    refine ⟨Additive.ofMul ⟨y, hy⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [← hyx]
    rfl
  have hsub : Subsingleton (iterate_fixed_points (restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S)
      (galois_maps_ideal_set S σ)) (Module.finrank K M)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact key (-a + b).2)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨0⟩⟩

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
