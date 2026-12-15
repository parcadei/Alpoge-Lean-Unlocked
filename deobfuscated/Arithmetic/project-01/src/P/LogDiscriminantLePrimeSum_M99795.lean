import Mathlib
import P.BinaryPolynomial_M57542
import P.ExistsLocalIntegralOfValuationMem_M84410
import P.LogDiscrLeFinrankSqMulSumLogPrimes_M49277

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1
open NumberField Module

namespace P

theorem log_discriminant_le_prime_sum : NumberFieldPolynomials_1.RationalBoxApproximation.log_discr_le_finrank_sq_mul_sum_log_primes := fun K _ _ => log_discr_le_finrank_sq_mul_sum_log_primes K

theorem finite_place_nat_cast_le_one_5 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℕ) :
    w (n : L) ≤ 1 := by
  simpa using NumberFieldPolynomials_1.P.finite_place_algebra_map_integer_le_one_2 w (n : 𝓞 L)

theorem finite_place_int_cast_le_one_3 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℤ) :
    w (n : L) ≤ 1 := by
  simpa using NumberFieldPolynomials_1.P.finite_place_algebra_map_integer_le_one_2 w (n : 𝓞 L)

theorem prime_unique_of_place_lt_one {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hwp : w (p : L) < 1) (hwq : w (q : L) < 1) : p = q := by
  by_contra eva_108
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr eva_108
  have h1 : ((Nat.gcd p q : ℕ) : ℤ) = p * Nat.gcdA p q + q * Nat.gcdB p q := Nat.gcd_eq_gcd_ab p q
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at h1
  have h2 : (1 : L) = (p : L) * (Nat.gcdA p q : L) + (q : L) * (Nat.gcdB p q : L) := by
    have h3 := congrArg (fun z : ℤ => (z : L)) h1
    push_cast at h3
    exact h3
  have h4 : w (1 : L) ≤ max (w ((p : L) * (Nat.gcdA p q : L))) (w ((q : L) * (Nat.gcdB p q : L))) := by
    rw [h2]; exact FinitePlace.add_le w _ _
  rw [map_one, map_mul, map_mul] at h4
  have ha := finite_place_int_cast_le_one_3 w (Nat.gcdA p q)
  have hb := finite_place_int_cast_le_one_3 w (Nat.gcdB p q)
  have ha' := mul_le_of_le_one_right (apply_nonneg w (p : L)) ha
  have hb' := mul_le_of_le_one_right (apply_nonneg w (q : L)) hb
  rcases le_max_iff.mp h4 with h | h <;> linarith

theorem exists_finset_places_over_nat {L : Type} [Field L] [NumberField L] (p : ℕ) :
    ∃ T : Finset (FinitePlace L), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : L) < 1 := by
  classical
  by_cases hp : p = 0
  · exact ⟨∅, fun w => by simp [hp]⟩
  · have hp' : (p : L) ≠ 0 := by exact_mod_cast hp
    have hfin : (Function.mulSupport fun w : FinitePlace L => w (p : L)).Finite :=
      FinitePlace.hasFiniteMulSupport hp'
    refine ⟨hfin.toFinset, fun w => ?_⟩
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    exact ⟨fun h => ⟨hp, lt_of_le_of_ne (finite_place_nat_cast_le_one_5 w p) h⟩, fun h => h.2.ne⟩

theorem sum_neg_log_places {L : Type} [Field L] [NumberField L] (p : ℕ) (hp : p.Prime)
    (T : Finset (FinitePlace L)) (hT : ∀ w, w ∈ T ↔ w (p : L) < 1) :
    ∑ w ∈ T, -Real.log (w (p : L)) = (finrank ℚ L : ℝ) * Real.log p := by
  have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have height_bound_prod := FinitePlace.prod_eq_inv_abs_norm hp0
  have hsub : Function.mulSupport (fun w : FinitePlace L => w (p : L)) ⊆ (T : Set (FinitePlace L)) := by
    intro w hw
    rw [Function.mem_mulSupport] at hw
    rw [Finset.mem_coe, hT]
    exact lt_of_le_of_ne (finite_place_nat_cast_le_one_5 w p) hw
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at height_bound_prod
  have hnorm : Algebra.norm ℚ (p : L) = (p : ℚ) ^ finrank ℚ L := by
    have h1 : (p : L) = algebraMap ℚ L (p : ℚ) := by simp
    rw [h1, Algebra.norm_algebraMap]
  rw [hnorm] at height_bound_prod
  have hpos : ∀ w : FinitePlace L, 0 < w (p : L) := fun w => by
    rcases (apply_nonneg w (p : L)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∏ w ∈ T, w (p : L) = 0 := by
        by_cases hw : w ∈ T
        · exact Finset.prod_eq_zero hw h.symm
        · exfalso
          rw [hT] at hw
          rw [← h] at hw
          exact hw (by norm_num)
      rw [h0] at height_bound_prod
      have eva_108 : ((p : ℚ) ^ finrank ℚ L : ℚ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have : (|(((p : ℚ) ^ finrank ℚ L : ℚ) : ℝ)|)⁻¹ ≠ 0 := by
        refine inv_ne_zero ?_
        rw [abs_ne_zero]; exact_mod_cast eva_108
      exact this (by exact_mod_cast height_bound_prod.symm)
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), height_bound_prod]
  push_cast
  rw [Real.log_inv, neg_neg, abs_pow, Real.log_pow, Nat.abs_cast]

theorem sum_log_primes_le_1 (p₀ : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ p₀) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ 2 * p₀ := by
  classical
  have hsub : S ⊆ (Finset.range (p₀ + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hS p hp).2, (hS p hp).1⟩
  have h1 : ∑ p ∈ S, Real.log (p : ℝ) ≤ ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log ((primorial p₀ : ℕ) : ℝ) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  have h3 : Real.log ((primorial p₀ : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ p₀) := by
    apply Real.log_le_log
    · exact_mod_cast primorial_pos p₀
    · exact_mod_cast primorial_le_four_pow p₀
  have h4 : Real.log ((4 : ℝ) ^ p₀) ≤ 2 * p₀ := by
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    have hp0 : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg p₀
    push_cast
    nlinarith
  linarith

theorem log_bound_of_discriminant_estimate (h5 : NumberFieldPolynomials_1.RationalBoxApproximation.exists_embedding_of_dvd_discr) (h7 : NumberFieldPolynomials_1.RationalBoxApproximation.log_discr_le_finrank_sq_mul_sum_log_primes) : NumberFieldPolynomials_1.RationalBoxApproximation.num_106 := by
  intro K _ _ p₀ θ hθ h_loc_5707
  classical
  have hY : ∀ q : (K →+* Alg_100) × (K →+* Alg_100), ∃ Y : Finset Alg_100, q.1 ≠ q.2 →
      ¬ (∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* Alg_100) (s s' : K →+* L),
        j.comp s = q.1 ∧ j.comp s' = q.2 ∧ (∀ y ∈ Y, y ∈ j.range) ∧
          ∃ Λ : ScaledFiltrationCompatibility s s' p₀, θ * finrank ℚ L ≤ Λ.wt) := by
    intro q
    by_cases hq : q.1 ≠ q.2
    · obtain ⟨Y, hY⟩ := not_forall.mp (h_loc_5707 q.1 q.2 hq)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose LevelCorrespondenceLifting h_finite_23 using hY
  let b := Module.finBasis ℚ K
  let T : Finset Alg_100 := Finset.univ.biUnion LevelCorrespondenceLifting ∪
    Finset.univ.biUnion (fun σ : K →+* Alg_100 => Finset.univ.image fun i => σ (b i))
  let F : IntermediateField ℚ Alg_100 := IntermediateField.adjoin ℚ (T : Set Alg_100)
  haveI : Algebra.IsAlgebraic ℚ Alg_100 := by
    convert (AlgebraicClosure.isAlgebraic ℚ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ))
    all_goals rfl
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral)
  haveI : NumberField F := ⟨⟩
  have h_mem_2350 : ∀ y ∈ T, y ∈ F := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have h_loc_48 : ∀ (σ : K →+* Alg_100) (x : K), σ x ∈ F := by
    intro σ x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine F.smul_mem (h_mem_2350 _ ?_)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  let j : F →+* Alg_100 := algebraMap F Alg_100
  let extend_matrix_subspace : (K →+* Alg_100) → (K →+* F) := fun σ => σ.codRestrict F (h_loc_48 σ)
  have hj : ∀ σ, j.comp (extend_matrix_subspace σ) = σ := fun σ => RingHom.ext fun x => rfl
  have h_inj_42 : ∀ s s' : K →+* F, j.comp s = j.comp s' → s = s' := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : ∀ σ : K →+* Alg_100, ∃ s : K →+* F, j.comp s = σ := fun σ => ⟨extend_matrix_subspace σ, hj σ⟩
  have hwt : ∀ q : (K →+* Alg_100) × (K →+* Alg_100), q.1 ≠ q.2 → ∀ s s' : K →+* F, j.comp s = q.1 →
      j.comp s' = q.2 → ∀ Λ : ScaledFiltrationCompatibility s s' p₀, Λ.wt < θ * finrank ℚ F := by
    intro q hq s s' h1 h2 Λ
    by_contra has_independent_restrictions
    push Not at has_independent_restrictions
    exact h_finite_23 q hq ⟨F, inferInstance, inferInstance, j, s, s', h1, h2, fun y hy =>
      RingHom.mem_range.mpr ⟨⟨y, h_mem_2350 y (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_univ _, hy⟩))⟩, rfl⟩, Λ, has_independent_restrictions⟩
  set d := finrank ℚ K with hd
  let h_loc_4421 : Finset ℕ := (discr K).natAbs.primeFactors.filter (fun p => p₀ < p)
  have hPprime : ∀ p ∈ h_loc_4421, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have h_loc_1328 : ∀ p ∈ h_loc_4421, (p : ℤ) ∣ discr K := fun p hp =>
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  have h_lt_816 : ∀ p ∈ h_loc_4421, p₀ < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hWp : ∀ p : ℕ, ∃ T : Finset (FinitePlace F), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : F) < 1 :=
    fun p => exists_finset_places_over_nat p
  choose block_submodule hWp using hWp
  let W : Finset (FinitePlace F) := h_loc_4421.biUnion block_submodule
  have h_loc_281 : ∀ w ∈ W, ∃ p ∈ h_loc_4421, w (p : F) < 1 := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
    exact ⟨p, hp, ((hWp p w).mp hwp).2⟩
  let pf : FinitePlace F → ℕ := fun w =>
    if h : ∃ p ∈ h_loc_4421, w (p : F) < 1 then h.choose else 0
  have hpf : ∀ w, ∀ p ∈ h_loc_4421, w (p : F) < 1 → pf w = p := by
    intro w p hp hw
    have h : ∃ p ∈ h_loc_4421, w (p : F) < 1 := ⟨p, hp, hw⟩
    simp only [pf, dif_pos h]
    obtain ⟨hq, hqw⟩ := h.choose_spec
    exact prime_unique_of_place_lt_one w _ _ (hPprime _ hq) (hPprime p hp) hqw hw
  obtain ⟨σ₀⟩ : Nonempty (K →+* Alg_100) := inferInstance
  have h_loc_7251 : ∀ w : FinitePlace F, ∃ q : (K →+* F) × (K →+* F), (∃ p ∈ h_loc_4421, w (p : F) < 1) →
      q.1 ≠ q.2 ∧ ∀ a : K, w (q.1 a) ≤ 1 → w (q.2 a - q.1 a) < 1 := by
    intro w
    by_cases h : ∃ p ∈ h_loc_4421, w (p : F) < 1
    · obtain ⟨p, hp, hw⟩ := h
      obtain ⟨s, s', eva_108, h_loc_11455⟩ := h5 K F j hsurj w p (h_loc_1328 p hp) hw
      exact ⟨(s, s'), fun _ => ⟨eva_108, h_loc_11455⟩⟩
    · exact ⟨(extend_matrix_subspace σ₀, extend_matrix_subspace σ₀), fun h' => absurd h' h⟩
  choose finite_type_of_open_fiber_point hqf using h_loc_7251
  let exists_coordinate_slice_degree_lt_three : FinitePlace F → (K →+* Alg_100) × (K →+* Alg_100) := fun w => (j.comp (finite_type_of_open_fiber_point w).1, j.comp (finite_type_of_open_fiber_point w).2)
  let encard_bounded_polynomial_pairs_le : Finset ((K →+* Alg_100) × (K →+* Alg_100)) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  have hmaps : ∀ w ∈ W, exists_coordinate_slice_degree_lt_three w ∈ encard_bounded_polynomial_pairs_le := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => (hqf w (h_loc_281 w hw)).1 (h_inj_42 _ _ h)⟩
  let l : FinitePlace F → ℝ := fun w => -Real.log (w ((pf w : ℕ) : F))
  have hA : ∑ w ∈ W, l w ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps l]
    have h_mem_2460 : ∀ q ∈ encard_bounded_polynomial_pairs_le, ∑ w ∈ W with exists_coordinate_slice_degree_lt_three w = q, l w ≤ θ * finrank ℚ F := by
      intro q hq
      have hq' : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hS : ∀ w ∈ W.filter (fun w => exists_coordinate_slice_degree_lt_three w = q), ∃ p ∈ h_loc_4421, w (p : F) < 1 ∧ pf w = p := by
        intro w hw
        obtain ⟨p, hp, hwp⟩ := h_loc_281 w (Finset.mem_filter.mp hw).1
        exact ⟨p, hp, hwp, hpf w p hp hwp⟩
      have h_loc_19963 : ∀ w ∈ W.filter (fun w => exists_coordinate_slice_degree_lt_three w = q), finite_type_of_open_fiber_point w = (extend_matrix_subspace q.1, extend_matrix_subspace q.2) := by
        intro w hw
        have he := (Finset.mem_filter.mp hw).2
        have h1 : j.comp (finite_type_of_open_fiber_point w).1 = j.comp (extend_matrix_subspace q.1) := by rw [hj]; exact congrArg Prod.fst he
        have h2 : j.comp (finite_type_of_open_fiber_point w).2 = j.comp (extend_matrix_subspace q.2) := by rw [hj]; exact congrArg Prod.snd he
        exact Prod.ext (h_inj_42 _ _ h1) (h_inj_42 _ _ h2)
      let Λ : ScaledFiltrationCompatibility (extend_matrix_subspace q.1) (extend_matrix_subspace q.2) p₀ :=
        { S := W.filter (fun w => exists_coordinate_slice_degree_lt_three w = q)
          p := pf
          prime := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact hPprime p hp
          exi_138 := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact h_lt_816 p hp
          small := fun w hw => by
            obtain ⟨p, hp, hwp, he⟩ := hS w hw
            rw [he]; exact hwp
          law := fun w hw a ha => by
            have h_loc_11455 := (hqf w (h_loc_281 w (Finset.mem_filter.mp hw).1)).2
            rw [h_loc_19963 w hw] at h_loc_11455
            exact h_loc_11455 a ha }
      exact (hwt q hq' _ _ (hj q.1) (hj q.2) Λ).le
    calc ∑ q ∈ encard_bounded_polynomial_pairs_le, ∑ w ∈ W with exists_coordinate_slice_degree_lt_three w = q, l w
        ≤ ∑ q ∈ encard_bounded_polynomial_pairs_le, θ * finrank ℚ F := Finset.sum_le_sum h_mem_2460
      _ = encard_bounded_polynomial_pairs_le.card * (θ * finrank ℚ F) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hθ (Nat.cast_nonneg _))
          have hc : encard_bounded_polynomial_pairs_le.card ≤ d ^ 2 := by
            calc encard_bounded_polynomial_pairs_le.card ≤ (Finset.univ : Finset ((K →+* Alg_100) × (K →+* Alg_100))).card :=
                  Finset.card_filter_le _ _
              _ = d ^ 2 := by
                  rw [Finset.card_univ, Fintype.card_prod, NumberField.Embeddings.card K Alg_100, sq]
          exact_mod_cast hc
  have hB : ∑ w ∈ W, l w = (finrank ℚ F : ℝ) * ∑ p ∈ h_loc_4421, Real.log (p : ℝ) := by
    have hdisj : (h_loc_4421 : Set ℕ).PairwiseDisjoint block_submodule := by
      intro p hp p' hp' eva_108
      show Disjoint (block_submodule p) (block_submodule p')
      refine Finset.disjoint_left.mpr fun w h1 h2 => eva_108 ?_
      exact prime_unique_of_place_lt_one w p p' (hPprime p hp) (hPprime p' hp')
        ((hWp p w).mp h1).2 ((hWp p' w).mp h2).2
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hc : ∑ w ∈ block_submodule p, l w = ∑ w ∈ block_submodule p, -Real.log (w (p : F)) :=
      Finset.sum_congr rfl fun w hw => by
        simp only [l]; rw [hpf w p hp ((hWp p w).mp hw).2]
    rw [hc]
    exact sum_neg_log_places p (hPprime p hp) (block_submodule p) fun w =>
      ⟨fun h => ((hWp p w).mp h).2, fun h => (hWp p w).mpr ⟨(hPprime p hp).ne_zero, h⟩⟩
  have h_loc_12245 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_16619 : ∑ p ∈ h_loc_4421, Real.log (p : ℝ) ≤ (d : ℝ) ^ 2 * θ := by
    have h := hB ▸ hA
    have h' : (finrank ℚ F : ℝ) * ∑ p ∈ h_loc_4421, Real.log (p : ℝ) ≤ (finrank ℚ F : ℝ) * ((d : ℝ) ^ 2 * θ) := by
      linarith
    exact le_of_mul_le_mul_left h' h_loc_12245
  have h_loc_18716 : ∑ p ∈ (discr K).natAbs.primeFactors.filter (fun p => ¬ p₀ < p), Real.log (p : ℝ) ≤ 2 * p₀ :=
    sum_log_primes_le_1 p₀ _ fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
      not_lt.mp (Finset.mem_filter.mp hp).2⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (discr K).natAbs.primeFactors (fun p => p₀ < p)
    (fun p => Real.log (p : ℝ))
  have h_loc_23807 := h7 K
  have has_deriv_at_linear_mul_difference : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  calc Real.log |(discr K : ℝ)|
      ≤ (d : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log (p : ℝ) := h_loc_23807
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * θ + 2 * p₀) := by
        apply mul_le_mul_of_nonneg_left _ has_deriv_at_linear_mul_difference
        rw [← hsplit]
        exact add_le_add h_loc_16619 h_loc_18716

theorem embedding_of_discriminant_divisibility : NumberFieldPolynomials_1.RationalBoxApproximation.exists_embedding_of_dvd_discr := by
  intro K L _ _ _ _ j hj w p h_loc_2611 hw
  classical
  have hinj : Function.Injective (fun s : K →+* L => j.comp s) := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : Function.Surjective (fun s : K →+* L => j.comp s) := fun σ => hj σ
  have hL : Fintype.card (K →+* L) = Module.finrank ℚ K := by
    rw [Fintype.card_of_bijective ⟨hinj, hsurj⟩, NumberField.Embeddings.card K Alg_100]
  exact _root_.NumberFieldPolynomials_1.exists_embedding_of_dvd_discr hL p h_loc_2611 w hw

theorem rational_box_log_bound : NumberFieldPolynomials_1.RationalBoxApproximation.num_106 := log_bound_of_discriminant_estimate embedding_of_discriminant_divisibility log_discriminant_le_prime_sum

end P

end NumberFieldPolynomials_1
