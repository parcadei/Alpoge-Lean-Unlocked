import P.ThetaRelationIdealEqValuationModel_M27650
import P.DifferentialGeneratingSystem_M86809
import P.ContDiffAtComplexLinearApply_M26042
import P.IterateCompLinearMap_M24064
import P.DirectionalDerivativeEqSumPartials_M59683
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial E291425 IntermediateField
noncomputable section

def valuation_subring_predicate_condition (q : ValuationSubring base_field → Prop) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m →
  ∀ V : ValuationSubring base_field, V.valuation (p : base_field) < 1 → q V
def coeffs_in_valuation_subring {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ base_field) : Prop := ∀ m, P.coeff m ∈ V
theorem valuation_nat_cast_of_not_dvd_2 (V : ValuationSubring base_field) (p n : ℕ) (hp : p.Prime)
    (wed_100 : V.valuation (p : base_field) < 1) (hn : ¬ p ∣ n) : V.valuation (n : base_field) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  have h1 : ((p : ℤ) * Nat.gcdA p n + n * Nat.gcdB p n) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hc]; simp
  have hle : ∀ z : ℤ, V.valuation (z : base_field) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hn1 : V.valuation (n : base_field) ≤ 1 := by exact_mod_cast hle n
  by_contra eva_108
  have hlt : V.valuation (n : base_field) < 1 := lt_of_le_of_ne hn1 eva_108
  have h2 : (1 : base_field) = p * (Nat.gcdA p n : base_field) + n * (Nat.gcdB p n : base_field) := by
    exact_mod_cast h1.symm
  have key : V.valuation ((p : base_field) * (Nat.gcdA p n : base_field) + n * (Nat.gcdB p n : base_field)) < 1 := by
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) wed_100
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  rw [← h2, map_one] at key
  exact lt_irrefl _ key

theorem prime_eq_of_valuation_lt_one_1 (V : ValuationSubring base_field) (p l : ℕ) (hp : p.Prime) (hl : l.Prime)
    (wed_100 : V.valuation (p : base_field) < 1) (h_ne_zero_17 : V.valuation (l : base_field) < 1) : l = p := by
  by_contra h
  have hnd : ¬ p ∣ l := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
  have := valuation_nat_cast_of_not_dvd_2 V p l hp wed_100 hnd
  rw [this] at h_ne_zero_17
  exact lt_irrefl _ h_ne_zero_17

theorem integral_away_from_denominator_1 (c : base_field) : ∃ d : ℕ, 0 < d ∧ ∀ (V : ValuationSubring base_field) (p : ℕ),
    p.Prime → ¬ p ∣ d → V.valuation (p : base_field) < 1 → c ∈ V := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ base_field).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun V p hp hpd wed_100 => ?_⟩
  have hint : IsIntegral V (y • c) := hy.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hmem : (y : base_field) * c ∈ V := by
    rw [← zsmul_eq_mul, ← hz]; exact z.2
  have hy1 : V.valuation (y : base_field) = 1 := by
    have hu := valuation_nat_cast_of_not_dvd_2 V p y.natAbs hp wed_100 hpd
    rcases Int.natAbs_eq y with h | h
    · rw [h, Int.cast_natCast]; exact hu
    · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact hu
  have := (V.valuation_le_one_iff _).2 hmem
  rw [map_mul, hy1, one_mul] at this
  exact (V.valuation_le_one_iff _).1 this
theorem valuation_subring_predicate_condition.eve_100 {q q'} (h : valuation_subring_predicate_condition q) (h' : valuation_subring_predicate_condition q') : valuation_subring_predicate_condition fun V => q V ∧ q' V := by
  obtain ⟨m, hm0, hm⟩ := h
  obtain ⟨m', h_loc_24250, hm'⟩ := h'
  refine ⟨m * m', Nat.mul_pos hm0 h_loc_24250, fun p hp hd V wed_100 => ⟨?_, ?_⟩⟩
  · exact hm p hp (fun h => hd (dvd_mul_of_dvd_left h _)) V wed_100
  · exact hm' p hp (fun h => hd (dvd_mul_of_dvd_right h _)) V wed_100
theorem valuation_subring_predicate_condition.all {ι : Type} [Finite ι] {q : ι → _} (h : ∀ i, valuation_subring_predicate_condition (q i)) : valuation_subring_predicate_condition fun V => ∀ i, q i V := by
  cases nonempty_fintype ι
  choose m hm0 hm using h
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm0 i), fun p hp hd V wed_100 i => ?_⟩
  exact hm i p hp (fun h => hd (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V wed_100
theorem valuation_subring_predicate_condition.poly_prime_of_valuation_test {σ : Type} (P : MvPolynomial σ base_field) : valuation_subring_predicate_condition fun V => coeffs_in_valuation_subring V P := by
  choose d has_matrix_derivative_at_ratio hd using integral_away_from_denominator_1
  refine ⟨∏ m ∈ P.support, d (P.coeff m), Finset.prod_pos (fun m _ => has_matrix_derivative_at_ratio _), fun p hp hpd V wed_100 m => ?_⟩
  by_cases hm : m ∈ P.support
  · exact hd _ V p hp (fun h => hpd (h.trans (Finset.dvd_prod_of_mem _ hm))) wed_100
  · rw [MvPolynomial.notMem_support_iff.1 hm]; exact V.zero_mem
theorem valuation_subring_predicate_condition.exi_138 (N : ℕ) : valuation_subring_predicate_condition fun V => ∀ p : ℕ, p.Prime → (p : weierstrass_rational_function_3 V) = 0 → N < p := by
  refine ⟨N.factorial, Nat.factorial_pos N, fun p hp hd V wed_100 l hl hlo_200 => ?_⟩
  have h1 : IsLocalRing.residue V (l : V) = 0 := by rw [map_natCast]; exact hlo_200
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
  have h2 : V.valuation (l : base_field) < 1 := by simpa using h1
  rw [prime_eq_of_valuation_lt_one_1 V p l hp hl wed_100 h2]
  exact not_le.1 (fun h => hd ((hp.dvd_factorial).2 h))
theorem ne_top_of_valuation_lt_one (V : ValuationSubring base_field) (x : base_field) (hx : x ≠ 0) (h : V.valuation x < 1) :
    V ≠ ⊤ := by
  rintro rfl
  have h1 : (⊤ : ValuationSubring base_field).valuation x⁻¹ ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 trivial
  have h2 : (⊤ : ValuationSubring base_field).valuation (x * x⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul] at h2
  have : (⊤ : ValuationSubring base_field).valuation x * (⊤ : ValuationSubring base_field).valuation x⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  rw [h2] at this
  exact lt_irrefl _ this

theorem exists_eventual_valuation_sequence {q} (h : ¬ valuation_subring_predicate_condition q) : ∃ V : ℕ → ValuationSubring base_field, (∀ i, V i ≠ ⊤ ∧ ¬ q (V i)) ∧
    ∀ q', valuation_subring_predicate_condition q' → ∀ᶠ i in Filter.atTop, q' (V i) := by
  have key : ∀ i : ℕ, ∃ p : ℕ, p.Prime ∧ i < p ∧ ∃ V : ValuationSubring base_field,
      V.valuation (p : base_field) < 1 ∧ ¬ q V := by
    intro i
    have hi : ¬ ∀ p : ℕ, p.Prime → ¬ p ∣ i.factorial →
        ∀ V : ValuationSubring base_field, V.valuation (p : base_field) < 1 → q V :=
      fun H => h ⟨i.factorial, Nat.factorial_pos i, H⟩
    push Not at hi
    obtain ⟨p, hp, hpd, V, hV, hq⟩ := hi
    refine ⟨p, hp, ?_, V, hV, hq⟩
    by_contra hle
    push Not at hle
    exact hpd (Nat.dvd_factorial hp.pos hle)
  choose p hp hip V hV hq using key
  refine ⟨V, fun i => ⟨ne_top_of_valuation_lt_one (V i) (p i)
    (Nat.cast_ne_zero.2 (hp i).ne_zero) (hV i), hq i⟩, ?_⟩
  rintro q' ⟨m, hm, H⟩
  rw [Filter.eventually_atTop]
  refine ⟨m, fun i hi => H (p i) (hp i) ?_ (V i) (hV i)⟩
  intro hd
  have := Nat.le_of_dvd hm hd
  have := hip i
  omega

section
variable {σ : Type} [Fintype σ]
theorem coeff_reduce_polynomial_1 {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ base_field) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp only [coeff_monomial, ↓reduceIte]
  · intro b _ hb
    simp only [coeff_monomial, hb, ↓reduceIte]
  · intro h
    simp only [coeff_monomial, ↓reduceIte]
    rw [notMem_support_iff.mp h]
    unfold valuation_submodule_element
    split_ifs with h0
    · exact map_zero (IsLocalRing.residue V)
    · rfl

theorem exists_valuation_subring_lift {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ base_field)
    (h : ∀ m, P.coeff m ∈ V) : ∃ P' : MvPolynomial σ V, map V.toSubring.subtype P' = P := by
  have : P ∈ Set.range (map (σ := σ) V.toSubring.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem reduce_map_subtype_1 {σ : Type} (V : ValuationSubring base_field) (P' : MvPolynomial σ V) :
    reduce_polynomial V (map V.toSubring.subtype P') = map (IsLocalRing.residue V) P' := by
  ext m
  rw [coeff_reduce_polynomial_1, coeff_map, coeff_map]
  unfold valuation_submodule_element
  split_ifs with h
  · rfl
  · exact absurd (P'.coeff m).2 h

theorem valuation_ideal_model_eq_map_comap {σ : Type} (V : ValuationSubring base_field) (J : Ideal (MvPolynomial σ base_field)) :
    valuation_ideal_model V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (σ := σ) V.toSubring.subtype) J) := by
  apply le_antisymm
  · rw [valuation_ideal_model, Ideal.span_le]
    rintro _ ⟨P, ⟨blo_104, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := exists_valuation_subring_lift V P hV
    rw [reduce_map_subtype_1]
    exact Ideal.mem_map_of_mem _ blo_104
  · rw [Ideal.map_le_iff_le_comap]
    intro P' hP'
    rw [Ideal.mem_comap, ← reduce_map_subtype_1]
    apply Ideal.subset_span
    refine ⟨_, ⟨hP', fun m => ?_⟩, rfl⟩
    rw [coeff_map]
    exact (P'.coeff m).2

theorem mem_reduced_ideal_iff {V} {J : Ideal (MvPolynomial σ base_field)} {Q} : Q ∈ valuation_ideal_model V J ↔ ∃ P ∈ J, coeffs_in_valuation_subring V P ∧ reduce_polynomial V P = Q := by
  rw [valuation_ideal_model_eq_map_comap, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  constructor
  · rintro ⟨P', hP', rfl⟩
    refine ⟨_, hP', fun m => ?_, reduce_map_subtype_1 V P'⟩
    rw [coeff_map]
    exact (P'.coeff m).2
  · rintro ⟨P, blo_104, hV, rfl⟩
    obtain ⟨P', rfl⟩ := exists_valuation_subring_lift V P hV
    exact ⟨P', blo_104, (reduce_map_subtype_1 V P').symm⟩
theorem exists_mv_polynomial_lift_of_coeff_mem {τ : Type} (V : ValuationSubring base_field) (Q : MvPolynomial τ base_field)
    (h : ∀ m, Q.coeff m ∈ V) : ∃ indexed_auxiliary_polynomial_1 : MvPolynomial τ V, map (algebraMap V base_field) indexed_auxiliary_polynomial_1 = Q := by
  classical
  refine ⟨∑ m ∈ Q.support, monomial m ⟨Q.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact Q.support_sum_monomial_coeff

theorem degree_map_injective {τ R S : Type} [CommRing R] [CommRing S] (m : MonomialOrder τ) (f : R →+* S)
    (hf : Function.Injective f) (p : MvPolynomial τ R) : m.degree (map f p) = m.degree p := by
  classical
  simp only [MonomialOrder.degree, support_map_of_injective p hf]

theorem exists_finite_monic_groebner_basis_1 {τ : Type} [Finite τ] (m : MonomialOrder τ) (I : Ideal (MvPolynomial τ base_field)) :
    ∃ (D : Finset (τ →₀ ℕ)) (G : (τ →₀ ℕ) → MvPolynomial τ base_field),
      (∀ d ∈ D, G d ∈ I ∧ m.degree (G d) = d ∧ m.leadingCoeff (G d) = 1) ∧
      ∀ P ∈ I, P ≠ 0 → ∃ d ∈ D, d ≤ m.degree P := by
  classical
  let M : Set (τ →₀ ℕ) := {d | ∃ P ∈ I, P ≠ 0 ∧ m.degree P = d}
  let prime_degree_bounds_map_cast_int_matrix : Set (MvPolynomial τ base_field) := (fun s => monomial s (1 : base_field)) '' M
  have hfg : (Submodule.span (MvPolynomial τ base_field) prime_degree_bounds_map_cast_int_matrix).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', hlo_136⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  let ch : MvPolynomial τ base_field → (τ →₀ ℕ) := fun x => if h : x ∈ prime_degree_bounds_map_cast_int_matrix then h.choose else 0
  have hch : ∀ x ∈ prime_degree_bounds_map_cast_int_matrix, ch x ∈ M ∧ monomial (ch x) (1 : base_field) = x := by
    intro x hx
    simp only [ch, hx, ↓reduceDIte]
    exact hx.choose_spec
  let pick : (τ →₀ ℕ) → MvPolynomial τ base_field := fun d => if h : d ∈ M then h.choose else 0
  have h_mem_2091 : ∀ d ∈ M, pick d ∈ I ∧ pick d ≠ 0 ∧ m.degree (pick d) = d := by
    intro d hd
    simp only [pick, hd, ↓reduceDIte]
    exact hd.choose_spec
  refine ⟨s'.image ch, fun d => (m.leadingCoeff (pick d))⁻¹ • pick d, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨h1, h2, h3⟩ := h_mem_2091 _ (hch x (hs' hx)).1
    have hl : m.leadingCoeff (pick (ch x)) ≠ 0 := m.leadingCoeff_ne_zero_iff.2 h2
    have hreg : IsRegular (m.leadingCoeff (pick (ch x)))⁻¹ := IsRegular.of_ne_zero (inv_ne_zero hl)
    have exists_weighted_homogeneous_monic_relation := m.degree_smul_of_isRegular hreg (f := pick (ch x))
    refine ⟨Submodule.smul_of_tower_mem _ _ h1, exists_weighted_homogeneous_monic_relation.trans h3, ?_⟩
    rw [MonomialOrder.leadingCoeff, exists_weighted_homogeneous_monic_relation, coeff_smul, ← MonomialOrder.leadingCoeff, smul_eq_mul,
      inv_mul_cancel₀ hl]
  · intro P hP hP0
    have hM : m.degree P ∈ M := ⟨P, hP, hP0, rfl⟩
    have hmem : monomial (m.degree P) (1 : base_field) ∈ Submodule.span (MvPolynomial τ base_field) prime_degree_bounds_map_cast_int_matrix :=
      Submodule.subset_span ⟨_, hM, rfl⟩
    rw [hlo_136] at hmem
    have hle : Submodule.span (MvPolynomial τ base_field) (s' : Set (MvPolynomial τ base_field)) ≤
        Ideal.span ((fun s => monomial s (1 : base_field)) '' ((s'.image ch : Finset (τ →₀ ℕ)) : Set (τ →₀ ℕ))) := by
      refine Submodule.span_le.2 fun x hx => Ideal.subset_span ?_
      refine ⟨ch x, ?_, (hch x (hs' hx)).2⟩
      simp only [Finset.coe_image]
      exact Set.mem_image_of_mem _ hx
    have h2 := mem_ideal_span_monomial_image.1 (hle hmem) (m.degree P) (by
      simp)
    obtain ⟨d, hd, h_le_4336⟩ := h2
    exact ⟨d, by simpa using hd, h_le_4336⟩

theorem exists_integral_span_coefficients {ι : Type} [Fintype ι] (g : ι → MvPolynomial σ base_field) : valuation_subring_predicate_condition fun V => ∀ P ∈ Ideal.span (Set.range g), coeffs_in_valuation_subring V P →
    ∃ c : ι → MvPolynomial σ base_field, (∀ i, coeffs_in_valuation_subring V (c i)) ∧ P = ∑ i, c i * g i := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let m : MonomialOrder σ := MonomialOrder.lex
  obtain ⟨D, G, hG, stable_subspace_of_commuting_span⟩ := exists_finite_monic_groebner_basis_1 m (Ideal.span (Set.range g))
  have ha : ∀ d : D, ∃ a : ι → MvPolynomial σ base_field, ∑ i, a i * g i = G d := fun d =>
    Ideal.mem_span_range_iff_exists_fun.1 (hG d d.2).1
  choose a ha using ha
  obtain ⟨N, hN, hq⟩ := valuation_subring_predicate_condition.all (ι := D) (q := fun d V => coeffs_in_valuation_subring V (G d) ∧ ∀ i, coeffs_in_valuation_subring V (a d i))
    (fun d => valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.poly_prime_of_valuation_test _) (valuation_subring_predicate_condition.all fun i => valuation_subring_predicate_condition.poly_prime_of_valuation_test _))
  refine ⟨N, hN, fun p hp h_loc_6042 V hV => ?_⟩
  have hV' := hq p hp h_loc_6042 V hV
  intro P hP h_loc_4065
  have hf : Function.Injective (algebraMap V base_field) := FaithfulSMul.algebraMap_injective _ _
  choose local_section_compatible h_loc_10308 using fun d : D => exists_mv_polynomial_lift_of_coeff_mem V (G d) (hV' d).1
  choose measure_estimate_of_continuous_graph hav using fun (d : D) (i : ι) => exists_mv_polynomial_lift_of_coeff_mem V (a d i) ((hV' d).2 i)
  obtain ⟨analytic_ideal_condition_1, h_mem_1051⟩ := exists_mv_polynomial_lift_of_coeff_mem V P h_loc_4065
  have h_loc_15706 : ∀ d : D, m.degree (local_section_compatible d) = d := fun d => by
    rw [← degree_map_injective m _ hf, h_loc_10308 d]; exact (hG d d.2).2.1
  have hunit : ∀ d : D, IsUnit (m.leadingCoeff (local_section_compatible d)) := by
    intro d
    have h1 : m.leadingCoeff (local_section_compatible d) = 1 := by
      apply hf
      rw [map_one, ← (hG d d.2).2.2, MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, ← coeff_map,
        h_loc_10308 d, h_loc_15706 d, (hG d d.2).2.1]
    rw [h1]; exact isUnit_one
  obtain ⟨q, r, hqr, -, hr⟩ := m.div hunit analytic_ideal_condition_1
  have hsum : map (algebraMap V base_field) (Finsupp.linearCombination (MvPolynomial σ V) local_section_compatible q) =
      ∑ d : D, map (algebraMap V base_field) (q d) * G d := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, map_mul, h_loc_10308 d]
  have h_loc_19951 : P = ∑ d : D, map (algebraMap V base_field) (q d) * G d + map (algebraMap V base_field) r := by
    rw [← h_mem_1051, hqr, map_add, hsum]
  have hr0 : map (algebraMap V base_field) r = 0 := by
    by_contra eva_108
    have hI : map (algebraMap V base_field) r ∈ Ideal.span (Set.range g) := by
      have : map (algebraMap V base_field) r = P - ∑ d : D, map (algebraMap V base_field) (q d) * G d := by
        rw [h_loc_19951]; ring
      rw [this]
      refine Ideal.sub_mem _ hP (Ideal.sum_mem _ fun d _ => Ideal.mul_mem_left _ _ (hG d d.2).1)
    obtain ⟨d, hd, hle⟩ := stable_subspace_of_commuting_span _ hI eva_108
    have h_loc_10698 : r ≠ 0 := fun h => eva_108 (by rw [h, map_zero])
    rw [degree_map_injective m _ hf] at hle
    exact hr _ (m.degree_mem_support h_loc_10698) ⟨d, hd⟩ (by rw [h_loc_15706]; exact hle)
  refine ⟨fun i => map (algebraMap V base_field) (∑ d : D, q d * measure_estimate_of_continuous_graph d i), fun i n => ?_, ?_⟩
  · rw [coeff_map]; exact Subtype.prop _
  · rw [h_loc_19951, hr0, add_zero]
    simp only [map_sum, map_mul, hav, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
theorem valuation_element_eq_residue (V : ValuationSubring base_field) (a : base_field) (h : a ∈ V) :
    valuation_submodule_element V a = IsLocalRing.residue V ⟨a, h⟩ := by
  unfold valuation_submodule_element
  split_ifs
  rfl

theorem valuation_reduction_zero (V : ValuationSubring base_field) : valuation_submodule_element V 0 = 0 := by
  rw [valuation_element_eq_residue V 0 V.zero_mem]; exact map_zero (IsLocalRing.residue V)

theorem residue_one (V : ValuationSubring base_field) : valuation_submodule_element V 1 = 1 := by
  rw [valuation_element_eq_residue V 1 V.one_mem]; exact map_one (IsLocalRing.residue V)

theorem residue_sub_mul_eq_self (V : ValuationSubring base_field) (x c y : base_field) (hx : x ∈ V) (hc : c ∈ V) (hy : y ∈ V)
    (h : valuation_submodule_element V c = 0) : valuation_submodule_element V (x - c * y) = valuation_submodule_element V x := by
  have hm : x - c * y ∈ V := sub_mem hx (mul_mem hc hy)
  rw [valuation_element_eq_residue V _ hm, valuation_element_eq_residue V _ hx]
  rw [valuation_element_eq_residue V _ hc] at h
  have e : (⟨x - c * y, hm⟩ : V) = ⟨x, hx⟩ - ⟨c, hc⟩ * ⟨y, hy⟩ := rfl
  rw [e, map_sub, map_mul, h, zero_mul, sub_zero]

theorem coeff_reduce_polynomial_2 (V : ValuationSubring base_field) (P : MvPolynomial σ base_field) (μ : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff μ = valuation_submodule_element V (P.coeff μ) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, valuation_reduction_zero]

theorem exists_integral_smul_with_unit_coeff (V : ValuationSubring base_field) (r : MvPolynomial σ base_field) (hr : r ≠ 0) :
    ∃ (c : base_field) (μ : σ →₀ ℕ), coeffs_in_valuation_subring V (c • r) ∧ (c • r).coeff μ = 1 := by
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image r.support (fun ν => V.valuation (r.coeff ν))
    (support_nonempty.2 hr)
  have h0 : r.coeff μ ≠ 0 := mem_support_iff.1 hμ
  refine ⟨(r.coeff μ)⁻¹, μ, fun ν => ?_, ?_⟩
  · rw [coeff_smul, smul_eq_mul]
    by_cases hν : ν ∈ r.support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have wed_100 : V.valuation (r.coeff μ) ≠ 0 := by simpa using h0
      have := hmax ν hν
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 wed_100), mul_one]; exact this
    · rw [notMem_support_iff.1 hν, mul_zero]; exact V.zero_mem
  · rw [coeff_smul, smul_eq_mul, inv_mul_cancel₀ h0]

theorem valuation_reduction_of_monic_groebner_basis (V : ValuationSubring base_field) (local_congruence_of_intertwining : MonomialOrder σ) (J : Ideal (MvPolynomial σ base_field))
    (ι : Type) (g : ι → MvPolynomial σ base_field) (h_loc_14347 : ∀ i, g i ∈ J) (hg1 : ∀ i, local_congruence_of_intertwining.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, local_congruence_of_intertwining.degree (g i) ≤ local_congruence_of_intertwining.degree f) (hgV : ∀ i, coeffs_in_valuation_subring V (g i))
    (P : MvPolynomial σ base_field) (hPJ : P ∈ J) (h_loc_4065 : coeffs_in_valuation_subring V P) (hP : reduce_polynomial V P ≠ 0) :
    ∃ P' ∈ J, coeffs_in_valuation_subring V P' ∧ reduce_polynomial V P' = reduce_polynomial V P ∧ valuation_submodule_element V (local_congruence_of_intertwining.leadingCoeff P') ≠ 0 := by
  classical
  suffices H : ∀ s : local_congruence_of_intertwining.syn, ∀ P0 : MvPolynomial σ base_field, local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree P0) = s → P0 ∈ J → coeffs_in_valuation_subring V P0 →
      reduce_polynomial V P0 = reduce_polynomial V P → ∃ P' ∈ J, coeffs_in_valuation_subring V P' ∧ reduce_polynomial V P' = reduce_polynomial V P ∧ valuation_submodule_element V (local_congruence_of_intertwining.leadingCoeff P') ≠ 0 from
    H _ P rfl hPJ h_loc_4065 rfl
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro P0 hs h_arg_3502 h_arg_8341 h_arg_5235
  by_cases hlc : valuation_submodule_element V (local_congruence_of_intertwining.leadingCoeff P0) = 0
  · have h_ne_zero_493 : P0 ≠ 0 := by
      rintro rfl
      apply hP
      rw [← h_arg_5235]
      simp [reduce_polynomial]
    obtain ⟨i, hi⟩ := hgb P0 h_arg_3502 h_ne_zero_493
    obtain ⟨c, hc⟩ : ∃ c, c = local_congruence_of_intertwining.leadingCoeff P0 := ⟨_, rfl⟩
    rw [← hc] at hlc
    obtain ⟨d, hd⟩ : ∃ d, d = local_congruence_of_intertwining.degree P0 - local_congruence_of_intertwining.degree (g i) := ⟨_, rfl⟩
    obtain ⟨scaled_corrections_mem_valuation_subring, hP1⟩ : ∃ scaled_corrections_mem_valuation_subring, scaled_corrections_mem_valuation_subring = P0 - monomial d c * g i := ⟨_, rfl⟩
    have h_mem_256 : c ∈ V := hc ▸ h_arg_8341 _
    have co_mul_vec_eq_map_of_real_mul_vec : ∀ μ, scaled_corrections_mem_valuation_subring.coeff μ = P0.coeff μ - c * (if d ≤ μ then (g i).coeff (μ - d) else 0) := by
      intro μ
      rw [hP1, coeff_sub, coeff_monomial_mul']
      split_ifs <;> simp
    have h_loc_13480 : coeffs_in_valuation_subring V scaled_corrections_mem_valuation_subring := by
      intro μ
      rw [co_mul_vec_eq_map_of_real_mul_vec]
      refine sub_mem (h_arg_8341 μ) (mul_mem h_mem_256 ?_)
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have h_loc_10822 : reduce_polynomial V scaled_corrections_mem_valuation_subring = reduce_polynomial V P := by
      rw [← h_arg_5235]
      ext μ
      rw [coeff_reduce_polynomial_2, coeff_reduce_polynomial_2, co_mul_vec_eq_map_of_real_mul_vec]
      refine residue_sub_mul_eq_self V _ _ _ (h_arg_8341 μ) h_mem_256 ?_ hlc
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have h_mem_1753 : scaled_corrections_mem_valuation_subring ∈ J := hP1 ▸ J.sub_mem h_arg_3502 (J.mul_mem_left _ (h_loc_14347 i))
    have h_ne_zero_325 : scaled_corrections_mem_valuation_subring ≠ 0 := by
      intro h0
      apply hP
      rw [← h_loc_10822, h0]
      simp [reduce_polynomial]
    have htop : scaled_corrections_mem_valuation_subring.coeff (local_congruence_of_intertwining.degree P0) = 0 := by
      rw [co_mul_vec_eq_map_of_real_mul_vec, hd, if_pos (tsub_le_self), tsub_tsub_cancel_of_le hi]
      have : (g i).coeff (local_congruence_of_intertwining.degree (g i)) = 1 := hg1 i
      rw [this, mul_one, hc, MonomialOrder.leadingCoeff, sub_self]
    have hle : local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree scaled_corrections_mem_valuation_subring) ≤ local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree P0) := by
      rw [hP1]
      apply le_trans MonomialOrder.degree_sub_le
      simp only [sup_le_iff, le_refl, true_and]
      apply le_trans MonomialOrder.degree_mul_le
      have h1 : local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree (monomial d c)) ≤ local_congruence_of_intertwining.toSyn d := MonomialOrder.degree_monomial_le c
      calc local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree (monomial d c) + local_congruence_of_intertwining.degree (g i))
          = local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree (monomial d c)) + local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree (g i)) := map_add _ _ _
        _ ≤ local_congruence_of_intertwining.toSyn d + local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree (g i)) := add_le_add h1 le_rfl
        _ = local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree P0) := by rw [← map_add, hd, tsub_add_cancel_of_le hi]
    have hlt : local_congruence_of_intertwining.toSyn (local_congruence_of_intertwining.degree scaled_corrections_mem_valuation_subring) < s := by
      rw [← hs]
      refine lt_of_le_of_ne hle fun e => ?_
      have e' : local_congruence_of_intertwining.degree scaled_corrections_mem_valuation_subring = local_congruence_of_intertwining.degree P0 := local_congruence_of_intertwining.toSyn.injective e
      exact (local_congruence_of_intertwining.coeff_degree_ne_zero_iff.2 h_ne_zero_325) (e' ▸ htop)
    exact ih _ hlt scaled_corrections_mem_valuation_subring rfl h_mem_1753 h_loc_13480 h_loc_10822
  · exact ⟨P0, h_arg_3502, h_arg_8341, h_arg_5235, hlc⟩

theorem exists_monic_groebner_basis (local_congruence_of_intertwining : MonomialOrder σ) (J : Ideal (MvPolynomial σ base_field)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → MvPolynomial σ base_field), (∀ i, g i ∈ J) ∧
      (∀ i, local_congruence_of_intertwining.leadingCoeff (g i) = 1) ∧ ∀ f ∈ J, f ≠ 0 → ∃ i, local_congruence_of_intertwining.degree (g i) ≤ local_congruence_of_intertwining.degree f := by
  classical
  let S : Set (σ →₀ ℕ) := {μ | ∃ f ∈ J, f ≠ 0 ∧ local_congruence_of_intertwining.degree f = μ}
  let M : Set (σ →₀ ℕ) := {μ | Minimal (· ∈ S) μ}
  have hM : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hch : ∀ μ : M, ∃ f ∈ J, f ≠ 0 ∧ local_congruence_of_intertwining.degree f = μ.1 := fun μ => μ.2.prop
  choose f h_ne_zero_517 eq_zero_of_rat_mul_integral hfd using hch
  have hreg : ∀ μ : M, IsRegular (local_congruence_of_intertwining.leadingCoeff (f μ))⁻¹ := fun μ =>
    IsRegular.of_ne_zero (inv_ne_zero (local_congruence_of_intertwining.leadingCoeff_ne_zero_iff.2 (eq_zero_of_rat_mul_integral μ)))
  refine ⟨M, hM.to_subtype, fun μ => (local_congruence_of_intertwining.leadingCoeff (f μ))⁻¹ • f μ, fun μ => ?_, fun μ => ?_, ?_⟩
  · exact Submodule.smul_of_tower_mem J _ (h_ne_zero_517 μ)
  · rw [MonomialOrder.leadingCoeff, MonomialOrder.degree_smul_of_isRegular (hreg μ), coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (local_congruence_of_intertwining.leadingCoeff_ne_zero_iff.2 (eq_zero_of_rat_mul_integral μ))
  · intro F h_loc_18529 hF0
    have hS : local_congruence_of_intertwining.degree F ∈ S := ⟨F, h_loc_18529, hF0, rfl⟩
    obtain ⟨b, hb, h_le_8748⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hS
    refine ⟨⟨b, h_le_8748⟩, ?_⟩
    simp only
    rw [MonomialOrder.degree_smul_of_isRegular (hreg _), hfd]
    exact hb

theorem groebner_basis_specialization (V : ValuationSubring base_field) (local_congruence_of_intertwining : MonomialOrder σ) (J : Ideal (MvPolynomial σ base_field))
    (ι : Type) (g : ι → MvPolynomial σ base_field) (h_loc_14347 : ∀ i, g i ∈ J) (hg1 : ∀ i, local_congruence_of_intertwining.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, local_congruence_of_intertwining.degree (g i) ≤ local_congruence_of_intertwining.degree f) (hgV : ∀ i, coeffs_in_valuation_subring V (g i))
    (a : MvPolynomial σ base_field) (ha : a ∉ J) :
    ∃ (c : base_field) (P : MvPolynomial σ base_field), coeffs_in_valuation_subring V P ∧ c • a - P ∈ J ∧ reduce_polynomial V P ∉ valuation_ideal_model V J := by
  classical
  obtain ⟨q, r, height_ratio_le, -, hr⟩ := MonomialOrder.div (m := local_congruence_of_intertwining) (b := g)
    (fun i => by rw [hg1 i]; exact isUnit_one) a
  have coefficient_linear_map_3 : Finsupp.linearCombination (MvPolynomial σ base_field) g q ∈ J := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact J.sum_mem fun i _ => J.smul_mem _ (h_loc_14347 i)
  have ball_subset_of_local_bounds : a - r ∈ J := by
    have : a - r = Finsupp.linearCombination (MvPolynomial σ base_field) g q := by
      rw [height_ratio_le]; ring
    rw [this]; exact coefficient_linear_map_3
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply ha
    simpa using ball_subset_of_local_bounds
  obtain ⟨c, μ, h_mem_256, hc1⟩ := exists_integral_smul_with_unit_coeff V r hr0
  refine ⟨c, c • r, h_mem_256, ?_, ?_⟩
  · rw [← smul_sub]
    exact Submodule.smul_of_tower_mem J c ball_subset_of_local_bounds
  · intro hmem
    have eva_108 : reduce_polynomial V (c • r) ≠ 0 := by
      intro h
      have := congrArg (fun Q : MvPolynomial σ (weierstrass_rational_function_3 V) => Q.coeff μ) h
      rw [coeff_reduce_polynomial_2, hc1, residue_one] at this
      exact one_ne_zero (this.trans (by simp))
    obtain ⟨P0, h_arg_3502, h_arg_8341, h_arg_8292⟩ := mem_reduced_ideal_iff.1 hmem
    obtain ⟨P', h_loc_8680, h_arg_4624, h_loc_24639, hlc⟩ :=
      valuation_reduction_of_monic_groebner_basis V local_congruence_of_intertwining J ι g h_loc_14347 hg1 hgb hgV P0 h_arg_3502 h_arg_8341 (by rw [h_arg_8292]; exact eva_108)
    have h_ne_zero_1206 : P' ≠ 0 := by
      rintro rfl
      apply hlc
      rw [MonomialOrder.leadingCoeff_zero, valuation_reduction_zero]
    obtain ⟨i, hi⟩ := hgb P' h_loc_8680 h_ne_zero_1206
    have h1 : (reduce_polynomial V (c • r)).coeff (local_congruence_of_intertwining.degree P') ≠ 0 := by
      rw [← h_arg_8292, ← h_loc_24639, coeff_reduce_polynomial_2]
      exact hlc
    rw [coeff_reduce_polynomial_2] at h1
    have h2 : (c • r).coeff (local_congruence_of_intertwining.degree P') ≠ 0 := by
      intro h
      rw [h, valuation_reduction_zero] at h1
      exact h1 rfl
    rw [coeff_smul, smul_eq_mul] at h2
    exact hr _ (mem_support_iff.2 (right_ne_zero_of_mul h2)) i hi

theorem exists_polynomial_outside_reduction_ideal (J : Ideal (MvPolynomial σ base_field)) : valuation_subring_predicate_condition fun V => ∀ a ∉ J, ∃ (c : base_field) (P : MvPolynomial σ base_field), coeffs_in_valuation_subring V P ∧ c • a - P ∈ J ∧
    reduce_polynomial V P ∉ valuation_ideal_model V J := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨ι, hι, g, h_loc_14347, hg1, hgb⟩ := exists_monic_groebner_basis (MonomialOrder.lex (σ := σ)) J
  obtain ⟨m, hm, h_loc_6647⟩ := valuation_subring_predicate_condition.all (q := fun i V => coeffs_in_valuation_subring V (g i)) fun i => valuation_subring_predicate_condition.poly_prime_of_valuation_test (g i)
  exact ⟨m, hm, fun p hp projection_intertwines_matrix V hV a ha =>
    groebner_basis_specialization V _ J ι g h_loc_14347 hg1 hgb (h_loc_6647 p hp projection_intertwines_matrix V hV) a ha⟩
theorem reduce_polynomial_coeff (V : ValuationSubring base_field) (P : MvPolynomial σ base_field) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    simp only [valuation_submodule_element, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm
theorem valuation_sub_lt_one_of_residue_eq_1 (V : ValuationSubring base_field) {x y : base_field} (hx : x ∈ V) (hy : y ∈ V)
    (h : valuation_submodule_element V x = valuation_submodule_element V y) : V.valuation (x - y) < 1 := by
  simp only [valuation_submodule_element, hx, hy, ↓reduceDIte] at h
  have h' := sub_eq_zero.mpr h
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h'
  simpa using h'
theorem eval_mem_valuation_subring (V : ValuationSubring base_field) (c : MvPolynomial σ base_field) (hc : coeffs_in_valuation_subring V c) (z : σ → base_field)
    (hz : ∀ i, z i ∈ V) : MvPolynomial.eval z c ∈ V := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (hz i) _)
theorem exists_common_zero_of_colon_ideal (J : Ideal (MvPolynomial σ base_field)) (a : MvPolynomial σ base_field) (ha : a ∉ J) :
    ∃ z : σ → base_field, ∀ u, u * a ∈ J → MvPolynomial.eval z u = 0 := by
  have hL : J.colon {a} ≠ ⊤ := by
    intro htop
    apply ha
    have h1 : (1 : MvPolynomial σ base_field) ∈ J.colon {a} := htop ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨M, hM, h_loc_23854⟩ := Ideal.exists_le_maximal _ hL
  obtain ⟨z, hz⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  refine ⟨z, fun u hu => ?_⟩
  have hu' : u ∈ M := h_loc_23854 (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hu))
  rw [hz, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hu'
  simpa [MvPolynomial.coe_aeval_eq_eval] using hu'
theorem exists_reduction_not_mem_ideal {J : Ideal (MvPolynomial σ base_field)} {a} (h : a ∉ J) : valuation_subring_predicate_condition fun V => coeffs_in_valuation_subring V a ∧ reduce_polynomial V a ∉ valuation_ideal_model V J := by
  classical
  obtain ⟨z, hz⟩ := exists_common_zero_of_colon_ideal J a h
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ base_field := fun o => Option.elim o a (fun x => x.1)
  have h_le_5412 : J ≤ Ideal.span (Set.range g) := by
    rw [← hs]
    exact Ideal.span_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩
  obtain ⟨m, hm, H⟩ := valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.poly_prime_of_valuation_test a)
    (valuation_subring_predicate_condition.eve_100 (exists_integral_span_coefficients g) (finite_family_coeff_integrality fun i : σ => (MvPolynomial.C (z i) : MvPolynomial σ base_field)))
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV => ?_⟩
  obtain ⟨ha, hf, hzV⟩ := H p hp projection_intertwines_matrix V hV
  have h_mem_189 : ∀ i, z i ∈ V := fun i => by simpa using hzV i 0
  refine ⟨ha, fun hmem => ?_⟩
  obtain ⟨Q, h_le_6143, hQ, hQa⟩ := mem_reduced_ideal_iff.mp hmem
  have h_lt_335 : ∀ m', V.valuation ((a - Q).coeff m') < 1 := by
    intro m'
    have h1 := congrArg (fun R => R.coeff m') hQa
    simp only [reduce_polynomial_coeff] at h1
    have h2 := valuation_sub_lt_one_of_residue_eq_1 V (ha m') (hQ m') h1.symm
    simpa [MvPolynomial.coeff_sub] using h2
  have analytic_polynomial_condition_of_special_linear : a - Q ≠ 0 := by
    intro h0
    apply h
    rw [sub_eq_zero.mp h0]
    exact h_le_6143
  obtain ⟨m0, hm0, hmax⟩ := (a - Q).support.exists_max_image (fun m' => V.valuation ((a - Q).coeff m'))
    (MvPolynomial.support_nonempty.mpr analytic_polynomial_condition_of_special_linear)
  have uniformizer_ne_zero_1 : (a - Q).coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have he : coeffs_in_valuation_subring V (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
    intro m'
    rw [MvPolynomial.coeff_C_mul]
    by_cases hm' : m' ∈ (a - Q).support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have wed_100 : 0 < V.valuation ((a - Q).coeff m0) := (Valuation.pos_iff _).mpr uniformizer_ne_zero_1
      rw [inv_mul_le_one₀ wed_100]
      exact hmax m' hm'
    · rw [MvPolynomial.notMem_support_iff.mp hm', mul_zero]
      exact V.zero_mem
  have h_mem_2456 : MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q) ∈ Ideal.span (Set.range g) :=
    Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨none, rfl⟩) (h_le_5412 h_le_6143))
  obtain ⟨c, hc, hce⟩ := hf _ h_mem_2456 he
  have hu : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a ∈ J := by
    have hbe : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ uniformizer_ne_zero_1, MvPolynomial.C_1, one_mul]
    rw [hce, Fintype.sum_option] at hbe
    have h_loc_18397 : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (c none * a + ∑ x : s, c (some x) * x.1) := hbe
    have local_valuation_transfer_of_variable_family : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a
        = Q + MvPolynomial.C ((a - Q).coeff m0) * ∑ x : s, c (some x) * x.1 := by
      linear_combination h_loc_18397
    rw [local_valuation_transfer_of_variable_family]
    refine J.add_mem h_le_6143 (J.mul_mem_left _ (J.sum_mem fun x _ => J.mul_mem_left _ ?_))
    rw [← hs]
    exact Ideal.subset_span x.2
  have h0 := hz _ hu
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C] at h0
  have hcz := eval_mem_valuation_subring V (c none) (hc none) z h_mem_189
  have hlt : V.valuation ((a - Q).coeff m0 * MvPolynomial.eval z (c none)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff V _).mpr hcz)) (h_lt_335 m0)
  rw [← sub_eq_zero.mp h0] at hlt
  simp at hlt
theorem reduce_map_subtype (V : ValuationSubring base_field) (Q : MvPolynomial σ V) :
    reduce_polynomial V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  classical
  ext m
  rw [coeff_map]
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [coeff_map]
    simp [valuation_submodule_element, (Q.coeff m).2]
  · rw [MvPolynomial.notMem_support_iff, coeff_map] at h
    have h0 : Q.coeff m = 0 := by
      apply Subtype.ext
      simpa using h
    rw [h0, map_zero]

theorem exists_subtype_lift_of_integral_coeffs (V : ValuationSubring base_field) (P : MvPolynomial σ base_field) (hP : coeffs_in_valuation_subring V P) :
    ∃ Q : MvPolynomial σ V, map V.subtype Q = P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (MvPolynomial.as_sum P).symm

theorem relation_finset_sup (J : Ideal (MvPolynomial σ base_field)) (f) :
    valuation_subring_predicate_condition fun V => valuation_ideal_model V (J ⊔ Ideal.span {f}) = valuation_ideal_model V J ⊔ Ideal.span {reduce_polynomial V f} := by
  classical
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ base_field := fun o => Option.elim o f (fun i => (i : MvPolynomial σ base_field))
  have h_le_3003 : ∀ i : s, (i : MvPolynomial σ base_field) ∈ J := fun i => by
    rw [← hs]
    exact Ideal.subset_span i.2
  have hlo_136 : Ideal.span (Set.range g) = J ⊔ Ideal.span {f} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
      | some i => exact Ideal.mem_sup_left (h_le_3003 i)
    · apply sup_le
      · rw [← hs]
        apply Ideal.span_le.mpr
        intro x hx
        exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨none, rfl⟩
  obtain ⟨m, hm, szp_100⟩ := (exists_integral_span_coefficients g).eve_100 (valuation_subring_predicate_condition.poly_prime_of_valuation_test f)
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV => ?_⟩
  obtain ⟨hfl, hf⟩ := szp_100 p hp projection_intertwines_matrix V hV
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨P, ⟨hPJ, h_loc_4065⟩, rfl⟩
    rw [← hlo_136] at hPJ
    obtain ⟨c, h_mem_256, hPc⟩ := hfl P hPJ h_loc_4065
    obtain ⟨P', hP'⟩ := exists_subtype_lift_of_integral_coeffs V P h_loc_4065
    obtain ⟨c', hc'⟩ := exists_subtype_lift_of_integral_coeffs V (c none) (h_mem_256 none)
    obtain ⟨f', hf'⟩ := exists_subtype_lift_of_integral_coeffs V f hf
    have hA : P - c none * f ∈ J := by
      have : P - c none * f = ∑ i : s, c (some i) * (i : MvPolynomial σ base_field) := by
        rw [hPc, Fintype.sum_option]
        simp [g]
      rw [this]
      exact J.sum_mem fun i _ => J.mul_mem_left _ (h_le_3003 i)
    have h_loc_752 : map V.subtype (P' - c' * f') = P - c none * f := by
      rw [map_sub, map_mul, hP', hc', hf']
    have h_loc_23300 : coeffs_in_valuation_subring V (P - c none * f) := fun n => by
      rw [← h_loc_752, coeff_map]
      exact ((P' - c' * f').coeff n).2
    have hR : reduce_polynomial V P = reduce_polynomial V (P - c none * f) + map (IsLocalRing.residue V) c' * reduce_polynomial V f := by
      rw [← h_loc_752, ← hf', reduce_map_subtype, reduce_map_subtype, ← hP', reduce_map_subtype, map_sub, map_mul]
      ring
    rw [hR]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, ⟨hA, h_loc_23300⟩, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  · apply sup_le
    · apply Ideal.span_mono
      rintro _ ⟨P, ⟨h1, h2⟩, rfl⟩
      exact ⟨P, ⟨Ideal.mem_sup_left h1, h2⟩, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨f, ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self f), hf⟩, rfl⟩
theorem coeff_reduction_eq_residue_1 {τ : Type} (V : ValuationSubring base_field) (P : MvPolynomial τ base_field) (m : τ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    unfold valuation_submodule_element
    rw [dif_pos V.zero_mem]
    show IsLocalRing.residue V 0 = 0
    exact map_zero _

theorem reduce_polynomial_map {τ : Type} (V : ValuationSubring base_field) (x : MvPolynomial τ V) :
    reduce_polynomial V (MvPolynomial.map (algebraMap V base_field) x) = MvPolynomial.map (IsLocalRing.residue V) x := by
  ext m
  rw [coeff_reduction_eq_residue_1, coeff_map, coeff_map]
  unfold valuation_submodule_element
  rw [dif_pos (show (algebraMap V base_field) (x.coeff m) ∈ V from (x.coeff m).2)]
  rfl

theorem exists_lift_of_integral_coeffs_2 {τ : Type} (V : ValuationSubring base_field) (P : MvPolynomial τ base_field) (h : coeffs_in_valuation_subring V P) :
    ∃ x : MvPolynomial τ V, MvPolynomial.map (algebraMap V base_field) x = P := by
  classical
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (as_sum P).symm

theorem integral_coeffs_map_algebra_map {τ : Type} (V : ValuationSubring base_field) (x : MvPolynomial τ V) :
    coeffs_in_valuation_subring V (MvPolynomial.map (algebraMap V base_field) x) := fun m => by
  rw [coeff_map]
  exact (x.coeff m).2

theorem exists_maximal_ideal_factor_1 {τ : Type} (V : ValuationSubring base_field) (x : MvPolynomial τ V)
    (hx : MvPolynomial.map (IsLocalRing.residue V) x = 0) :
    ∃ w ∈ IsLocalRing.maximalIdeal V, ∃ b : MvPolynomial τ V, x = C w * b := by
  have hc : ∀ m, x.coeff m ∈ IsLocalRing.maximalIdeal V := fun m => by
    have := congrArg (fun y : MvPolynomial τ (weierstrass_rational_function_3 V) => y.coeff m) hx
    have h1 : IsLocalRing.residue V (x.coeff m) = 0 := by
      rw [coeff_map] at this
      exact this
    exact (IsLocalRing.residue_eq_zero_iff _).mp h1
  let I : Ideal V := Ideal.span ((fun m => x.coeff m) '' (x.support : Set (τ →₀ ℕ)))
  have hI : I.IsPrincipal := IsBezout.isPrincipal_of_FG I (Submodule.fg_span (Set.Finite.image _ x.support.finite_toSet))
  let w := Submodule.IsPrincipal.generator I
  have h_loc_21518 : I = Ideal.span {w} := (Ideal.span_singleton_generator I).symm
  have hle : I ≤ IsLocalRing.maximalIdeal V := by
    refine Ideal.span_le.mpr ?_
    intro y hy
    obtain ⟨m, -, rfl⟩ := hy
    exact hc m
  refine ⟨w, hle (Submodule.IsPrincipal.generator_mem I), ?_⟩
  have hdvd : C w ∣ x := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    by_cases hm : x.coeff m = 0
    · rw [hm]; exact dvd_zero w
    · have hmem : x.coeff m ∈ I := Ideal.subset_span (Set.mem_image_of_mem _ (mem_support_iff.mpr hm))
      rw [h_loc_21518] at hmem
      exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨b, hb⟩ := hdvd
  exact ⟨b, hb⟩

theorem regular_mod_reduced_ideal {J : Ideal (MvPolynomial σ base_field)} {g} (h : ∀ a, g * a ∈ J → a ∈ J) :
    valuation_subring_predicate_condition fun V => ∀ a, reduce_polynomial V g * a ∈ valuation_ideal_model V J → a ∈ valuation_ideal_model V J := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  have h_le_3003 : ∀ x ∈ s, x ∈ J := fun x hx => hs ▸ Submodule.subset_span hx
  let G : Option s → MvPolynomial σ base_field := fun o => Option.elim o g Subtype.val
  have h_le_7274 : J ≤ Ideal.span (Set.range G) := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
  have h_le_472 : Ideal.span {g} ≤ Ideal.span (Set.range G) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨none, rfl⟩))
  obtain ⟨m, hm, hP⟩ := valuation_subring_predicate_condition.eve_100 (exists_integral_span_coefficients G) (valuation_subring_predicate_condition.poly_prime_of_valuation_test g)
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV => ?_⟩
  obtain ⟨exists_chain_preimage, hg⟩ := hP p hp projection_intertwines_matrix V hV
  intro Q hQ
  obtain ⟨g', hg'⟩ := exists_lift_of_integral_coeffs_2 V g hg
  obtain ⟨q', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := V)) Q
  have height_bound_prod : reduce_polynomial V g * MvPolynomial.map (IsLocalRing.residue V) q' =
      reduce_polynomial V (g * MvPolynomial.map (algebraMap V base_field) q') := by
    rw [← hg', ← map_mul, reduce_polynomial_map, reduce_polynomial_map, map_mul]
  rw [height_bound_prod, mem_reduced_ideal_iff] at hQ
  obtain ⟨P, hPJ, h_loc_4065, h_loc_19951⟩ := hQ
  obtain ⟨p', hp'⟩ := exists_lift_of_integral_coeffs_2 V P h_loc_4065
  have hd : MvPolynomial.map (IsLocalRing.residue V) (g' * q' - p') = 0 := by
    rw [← hg', ← hp', ← map_mul, reduce_polynomial_map, reduce_polynomial_map] at h_loc_19951
    rw [map_sub, h_loc_19951, sub_self]
  obtain ⟨w, hw, b', hb'⟩ := exists_maximal_ideal_factor_1 V _ hd
  have key : g * MvPolynomial.map (algebraMap V base_field) q' - P =
      C (algebraMap V base_field w) * MvPolynomial.map (algebraMap V base_field) b' := by
    rw [← hg', ← hp', ← map_mul, ← map_sub, hb', map_mul, map_C]
  have hres : IsLocalRing.residue V w = 0 := (IsLocalRing.residue_eq_zero_iff w).mpr hw
  by_cases h0 : algebraMap V base_field w = 0
  · rw [h0, C_0, zero_mul, sub_eq_zero] at key
    have ha : MvPolynomial.map (algebraMap V base_field) q' ∈ J := h _ (by rw [key]; exact hPJ)
    exact mem_reduced_ideal_iff.mpr ⟨_, ha, integral_coeffs_map_algebra_map V q', reduce_polynomial_map V q'⟩
  · have hu : IsUnit (C (algebraMap V base_field w) : MvPolynomial σ base_field) := (Ne.isUnit h0).map C
    have hb1 : C (algebraMap V base_field w) * MvPolynomial.map (algebraMap V base_field) b' ∈ J ⊔ Ideal.span {g} := by
      rw [← key]
      exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)))
        (Ideal.mem_sup_left hPJ)
    have hb2 : MvPolynomial.map (algebraMap V base_field) b' ∈ Ideal.span (Set.range G) :=
      sup_le h_le_7274 h_le_472 ((Ideal.unit_mul_mem_iff_mem _ hu).mp hb1)
    obtain ⟨c, h_mem_256, hc⟩ := exists_chain_preimage _ hb2 (integral_coeffs_map_algebra_map V b')
    rw [Fintype.sum_option] at hc
    obtain ⟨c0, hc0⟩ := exists_lift_of_integral_coeffs_2 V (c none) (h_mem_256 none)
    have h_mem_588 : ∑ i : s, c (some i) * G (some i) ∈ J :=
      Ideal.sum_mem _ (fun i _ => J.mul_mem_left _ (h_le_3003 i.1 i.2))
    have hne_106 : G none = g := rfl
    rw [hne_106] at hc
    have hmem : MvPolynomial.map (algebraMap V base_field) q' - C (algebraMap V base_field w) * c none ∈ J := by
      refine h _ ?_
      have e : g * (MvPolynomial.map (algebraMap V base_field) q' - C (algebraMap V base_field w) * c none) =
          P + C (algebraMap V base_field w) * ∑ i : s, c (some i) * G (some i) := by
        linear_combination key + C (algebraMap V base_field w) * hc
      rw [e]
      exact add_mem hPJ (J.mul_mem_left _ h_mem_588)
    have e2 : MvPolynomial.map (algebraMap V base_field) q' - C (algebraMap V base_field w) * c none =
        MvPolynomial.map (algebraMap V base_field) (q' - C w * c0) := by
      rw [map_sub, map_mul, map_C, hc0]
    refine mem_reduced_ideal_iff.mpr ⟨_, hmem, ?_, ?_⟩
    · rw [e2]; exact integral_coeffs_map_algebra_map V _
    · rw [e2, reduce_polynomial_map, map_sub, map_mul, map_C, hres, C_0, zero_mul, sub_zero]
theorem residue_of_subring_element (V : ValuationSubring base_field) (a : V) : valuation_submodule_element V (a : base_field) = IsLocalRing.residue V a := by
  simp [valuation_submodule_element, a.2]

theorem exists_lift_with_reduction {ι : Type} (V : ValuationSubring base_field) (P : MvPolynomial ι base_field)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = reduce_polynomial V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold reduce_polynomial
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← residue_of_subring_element V ⟨P.coeff m, hP m⟩]

theorem map_generic_product {τ R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (S T : Finset (τ →₀ ℕ))
    (f : MvPolynomial τ R) :
    map (map φ) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R')) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R')) - map C (map φ f) := by
  simp only [map_sub, map_mul, map_sum, map_monomial, map_X, MvPolynomial.map_map, map_comp_C]

theorem eval_generic_product {τ R : Type} [CommRing R] (S T : Finset (τ →₀ ℕ)) (f : MvPolynomial τ R)
    (z : S ⊕ T → R) :
    map (eval z) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (z (Sum.inl m))) * (∑ m : T, monomial (m : τ →₀ ℕ) (z (Sum.inr m))) - f := by
  have h : (eval z).comp C = RingHom.id R := RingHom.ext fun r => eval_C r
  simp only [map_sub, map_mul, map_sum, map_monomial, eval_X, MvPolynomial.map_map, h, MvPolynomial.map_id]

theorem factors_not_units_of_degree_bounds {τ K : Type} [Field K] {g h f : MvPolynomial τ K} (hgh : g * h = f) (hf : f ≠ 0)
    {a d : ℕ} (hd : f.totalDegree = d) (ha : 1 ≤ a) (eventually_det_norm_controls_sum : a < d) (hg : g.totalDegree ≤ a)
    (hh : h.totalDegree ≤ d - a) : ¬ IsUnit g ∧ ¬ IsUnit h := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, zero_mul])
  have log_height_linear_family : h ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, mul_zero])
  have hs := totalDegree_mul_of_isDomain hg0 log_height_linear_family
  rw [hgh, hd] at hs
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega

theorem one_le_total_degree_of_nonunit {τ K : Type} [Field K] {g : MvPolynomial τ K} (h0 : g ≠ 0) (hu : ¬ IsUnit g) :
    1 ≤ g.totalDegree := by
  by_contra hlt
  have hz : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hz
  apply hu
  rw [hz]
  exact (isUnit_iff_ne_zero.2 fun hc => h0 (by rw [hz, hc, C_0])).map C

theorem sum_monomials_of_support_subset {τ R : Type} [CommSemiring R] (S : Finset (τ →₀ ℕ)) (g : MvPolynomial τ R)
    (hS : g.support ⊆ S) : ∑ m : S, monomial (m : τ →₀ ℕ) (g.coeff m) = g := by
  rw [Finset.sum_coe_sort S (fun m => monomial m (g.coeff m))]
  conv_rhs => rw [g.as_sum]
  symm
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, monomial_zero]

theorem total_degree_sum_monomials_le {τ R : Type} [CommSemiring R] (a : ℕ) (S : Finset (τ →₀ ℕ))
    (hS : ∀ m ∈ S, m.degree ≤ a) (c : S → R) :
    (∑ m : S, monomial (m : τ →₀ ℕ) (c m)).totalDegree ≤ a := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_monomial_le _ _).trans ?_)
  exact hS m.1 m.2

theorem support_degree_le_total_degree {τ R : Type} [CommSemiring R] (g : MvPolynomial τ R) (m : τ →₀ ℕ)
    (hm : m ∈ g.support) : m.degree ≤ g.totalDegree :=
  le_totalDegree hm

theorem one_mem_of_no_common_zero {τ : Type} [Finite τ] (J : Ideal (MvPolynomial τ base_field))
    (h : ∀ x : τ → base_field, ∃ p ∈ J, eval x p ≠ 0) : (1 : MvPolynomial τ base_field) ∈ J := by
  have h1 : (1 : MvPolynomial τ base_field) ∈ vanishingIdeal base_field (zeroLocus base_field J) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    obtain ⟨p, hp, eva_108⟩ := h x
    exact absurd (by simpa using hx p hp) eva_108
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨n, hn⟩ := h1
  simpa using hn

theorem reduction_has_no_bounded_factorization (χ : MvPolynomial σ base_field) (hχ : Irreducible χ) (a : ℕ) :
    valuation_subring_predicate_condition fun V => 1 ≤ a → a < χ.totalDegree → ∀ g h : MvPolynomial σ (weierstrass_rational_function_3 V), g.totalDegree ≤ a →
      h.totalDegree ≤ χ.totalDegree - a → g * h ≠ reduce_polynomial V χ := by
  by_cases hA : 1 ≤ a ∧ a < χ.totalDegree
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hA⟩
  obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := hA
  set S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) a).toFinset with hS
  set T : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) (χ.totalDegree - a)).toFinset with hT
  have hSd : ∀ m ∈ S, m.degree ≤ a := fun m hm => by simpa [hS] using hm
  have h_loc_10579 : ∀ m ∈ T, m.degree ≤ χ.totalDegree - a := fun m hm => by simpa [hT] using hm
  set E : MvPolynomial σ (MvPolynomial (S ⊕ T) base_field) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) base_field)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) base_field)) - map C χ with hE
  have h1 : (1 : MvPolynomial (S ⊕ T) base_field) ∈ Ideal.span (Set.range fun m : E.support => E.coeff m) := by
    apply one_mem_of_no_common_zero
    intro x
    by_contra eva_108
    simp only [not_exists, not_and, not_not] at eva_108
    have h0 : map (eval x) E = 0 := by
      ext m
      rw [coeff_map, show (0 : MvPolynomial σ base_field).coeff m = 0 by simp]
      by_cases hm : m ∈ E.support
      · exact eva_108 (E.coeff m) (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩)
      · rw [notMem_support_iff.1 hm, map_zero]
    rw [hE, eval_generic_product] at h0
    have hgh := sub_eq_zero.1 h0
    have h_loc_6260 := factors_not_units_of_degree_bounds hgh hχ.ne_zero rfl harnack_imaginary_part polynomial_differentiation (total_degree_sum_monomials_le a S hSd _)
      (total_degree_sum_monomials_le _ T h_loc_10579 _)
    rcases hχ.isUnit_or_isUnit hgh.symm with hu | hu
    · exact h_loc_6260.1 hu
    · exact h_loc_6260.2 hu
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
  obtain ⟨M, hM, hMp⟩ := valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.poly_prime_of_valuation_test χ) (valuation_subring_predicate_condition.all (fun i : E.support => valuation_subring_predicate_condition.poly_prime_of_valuation_test (c i)))
  refine ⟨M, hM, fun p hp h_loc_18412 V hV _ _ g h hg hh hgh => ?_⟩
  obtain ⟨h_mem_1184, h_mem_256⟩ := hMp p hp h_loc_18412 V hV
  obtain ⟨h_arg_2904, h_loc_9316, h_loc_20861⟩ := exists_lift_with_reduction V χ h_mem_1184
  choose is_adic_complete_span_singleton hc1 nor_101 using fun i => exists_lift_with_reduction V (c i) (h_mem_256 i)
  set restricted_exponent_type : MvPolynomial σ (MvPolynomial (S ⊕ T) V) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) V)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) V)) - map C h_arg_2904 with h_le_6567
  have h_loc_108 : map (map V.subtype) restricted_exponent_type = E := by
    rw [h_le_6567, map_generic_product, h_loc_9316]
  have local_valuation_transfer_of_variable_family : ∑ i, is_adic_complete_span_singleton i * restricted_exponent_type.coeff i = 1 := by
    apply MvPolynomial.map_injective (f := V.subtype) Subtype.val_injective
    rw [map_sum, map_one, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hc1, ← coeff_map, h_loc_108]
  set z : S ⊕ T → weierstrass_rational_function_3 V := Sum.elim (fun m => g.coeff m) (fun m => h.coeff m) with hz
  have house_zero_2 : ∀ i, eval z (map (IsLocalRing.residue V) (restricted_exponent_type.coeff i)) = 0 := by
    intro i
    rw [← coeff_map, ← coeff_map, h_le_6567, map_generic_product, h_loc_20861, eval_generic_product]
    have hg' : ∑ m : S, monomial (m : σ →₀ ℕ) (z (Sum.inl m)) = g :=
      sum_monomials_of_support_subset S g fun m hm => by
        simpa [hS] using (support_degree_le_total_degree g m hm).trans hg
    have hh' : ∑ m : T, monomial (m : σ →₀ ℕ) (z (Sum.inr m)) = h :=
      sum_monomials_of_support_subset T h fun m hm => by
        simpa [hT] using (support_degree_le_total_degree h m hm).trans hh
    rw [hg', hh', hgh, sub_self]
    simp
  have hfin := congrArg (fun P => eval z (map (IsLocalRing.residue V) P)) local_valuation_transfer_of_variable_family
  simp only [map_sum, map_mul, map_one, house_zero_2, mul_zero, Finset.sum_const_zero] at hfin
  exact zero_ne_one hfin

theorem irreducible_reduction_eventually {χ : MvPolynomial σ base_field} (h : Irreducible χ) : valuation_subring_predicate_condition fun V => Irreducible (reduce_polynomial V χ) := by
  have h_le_4882 : χ ≠ 0 := h.ne_zero
  have exists_normalized_moment_derivative : 1 ≤ χ.totalDegree := one_le_total_degree_of_nonunit h_le_4882 h.not_isUnit
  obtain ⟨m0, hm0, h_arg_1756⟩ : ∃ m0 ∈ χ.support, m0.degree = χ.totalDegree := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hlt : ∀ m ∈ χ.support, m.degree ≤ χ.totalDegree - 1 := fun m hm => by
      have h1 := support_degree_le_total_degree χ m hm
      have h2 := hno m hm
      omega
    have h3 : χ.totalDegree ≤ χ.totalDegree - 1 := by
      unfold totalDegree
      exact Finset.sup_le fun m hm => hlt m hm
    omega
  obtain ⟨M, hM, hMp⟩ := valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.poly_prime_of_valuation_test χ) (valuation_subring_predicate_condition.poly_prime_of_valuation_test (C (χ.coeff m0)⁻¹ : MvPolynomial σ base_field)))
    (valuation_subring_predicate_condition.all (fun a : Fin χ.totalDegree => reduction_has_no_bounded_factorization χ h a))
  refine ⟨M, hM, fun p hp h_loc_18412 V hV => ?_⟩
  obtain ⟨⟨h_mem_1184, hinv⟩, exists_square_parameter_configuration⟩ := hMp p hp h_loc_18412 V hV
  obtain ⟨h_arg_2904, h_loc_9316, h_loc_20861⟩ := exists_lift_with_reduction V χ h_mem_1184
  have com_102 : ((h_arg_2904.coeff m0 : V) : base_field) = χ.coeff m0 := by rw [← h_loc_9316, coeff_map]; rfl
  have hnz : χ.coeff m0 ≠ 0 := mem_support_iff.1 hm0
  have hi : (χ.coeff m0)⁻¹ ∈ V := by simpa using hinv 0
  have hu : IsUnit (h_arg_2904.coeff m0) :=
    IsUnit.of_mul_eq_one (⟨(χ.coeff m0)⁻¹, hi⟩ : V) (Subtype.ext (by simp [com_102, hnz]))
  have hc0 : (reduce_polynomial V χ).coeff m0 ≠ 0 := by
    rw [← h_loc_20861, coeff_map]
    exact (hu.map (IsLocalRing.residue V)).ne_zero
  have eva_108 : reduce_polynomial V χ ≠ 0 := fun h0 => hc0 (by rw [h0]; simp)
  have has_independent_restrictions : χ.totalDegree ≤ (reduce_polynomial V χ).totalDegree := h_arg_1756 ▸ le_totalDegree (mem_support_iff.2 hc0)
  have hle : (reduce_polynomial V χ).totalDegree ≤ χ.totalDegree := by
    unfold reduce_polynomial
    exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans (le_totalDegree hm))
  refine ⟨fun hu' => ?_, fun g k hgk => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu').2
    omega
  · by_contra hcon
    rw [not_or] at hcon
    have hg0 : g ≠ 0 := by rintro rfl; exact eva_108 (by rw [hgk, zero_mul])
    have matrix_comparison_of_local_data : k ≠ 0 := by rintro rfl; exact eva_108 (by rw [hgk, mul_zero])
    have hg1 := one_le_total_degree_of_nonunit hg0 hcon.1
    have val_151 := one_le_total_degree_of_nonunit matrix_comparison_of_local_data hcon.2
    have hs := totalDegree_mul_of_isDomain hg0 matrix_comparison_of_local_data
    rw [← hgk] at hs
    exact exists_square_parameter_configuration ⟨g.totalDegree, by omega⟩ hg1 (show g.totalDegree < χ.totalDegree by omega) g k le_rfl
      (show k.totalDegree ≤ χ.totalDegree - g.totalDegree by omega) hgk.symm

variable {k : Type} [Field k] {n : ℕ}
structure AnalyticLocalSection (I : Ideal (MvPolynomial σ k)) (u : Fin n → MvPolynomial σ k) (θ Δ : MvPolynomial σ k) (N : ℕ) : Prop where
  out : ∃ χ : MvPolynomial (Option (Fin n)) k, Irreducible χ ∧ (optionEquivLeft k _ χ).Monic ∧ χ.degreeOf none = N ∧
    (∀ P, aeval (fun o => Option.elim o θ u) P ∈ I ↔ χ ∣ P) ∧ Δ - aeval (fun o => Option.elim o θ u) (pderiv none χ) ∈ I
  ne : Δ ∉ I
  int : ∀ i, ∃ ψ : MvPolynomial (Option (Fin n)) k, (optionEquivLeft k _ ψ).Monic ∧ aeval (fun o => Option.elim o (X i) u) ψ ∈ I
  exists_valuation_extension_adjoin : ∀ i, ∃ Q : MvPolynomial (Option (Fin n)) k, Δ * X i - aeval (fun o => Option.elim o θ u) Q ∈ I
variable {I : Ideal (MvPolynomial σ k)} {u : Fin n → MvPolynomial σ k} {θ Δ : MvPolynomial σ k} {N : ℕ}
theorem mem_ideal_of_pow_mul_mem (hr : ∀ a, Δ * a ∈ I → a ∈ I) (d : ℕ) (a : MvPolynomial σ k)
    (ha : Δ ^ d * a ∈ I) : a ∈ I := by
  induction d generalizing a with
  | zero => simpa using ha
  | succ d ih => exact hr a (ih (Δ * a) (by rwa [pow_succ, mul_assoc] at ha))
theorem exists_quotient_aeval_after_clearing (h : AnalyticLocalSection I u θ Δ N) (f : MvPolynomial σ k) :
    ∃ d : ℕ, ∃ Q : MvPolynomial (Option (Fin n)) k,
      Ideal.Quotient.mk I (Δ ^ d * f) = Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) Q) := by
  obtain ⟨χ, -, -, -, -, hD⟩ := h.out
  have hD' : Ideal.Quotient.mk I Δ =
      Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) (pderiv none χ)) :=
    Ideal.Quotient.eq.mpr hD
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨dp, P, hP⟩ := hp
    obtain ⟨dq, Q, hQ⟩ := hq
    refine ⟨dp + dq, pderiv none χ ^ dq * P + pderiv none χ ^ dp * Q, ?_⟩
    simp only [map_mul, map_pow, map_add] at hP hQ ⊢
    rw [← hD', ← hP, ← hQ]
    ring
  | mul_X p i hp =>
    obtain ⟨d, P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := h.exists_valuation_extension_adjoin i
    have hQ' := Ideal.Quotient.eq.mpr hQ
    refine ⟨d + 1, P * Q, ?_⟩
    simp only [map_mul, map_pow] at hP hQ' ⊢
    rw [← hP, ← hQ']
    ring
theorem AnalyticLocalSection.pol_102 (h : AnalyticLocalSection I u θ Δ N) (hr : ∀ a, Δ * a ∈ I → a ∈ I) : I.IsPrime := by
  obtain ⟨χ, hirr, -, -, height_ratio_le, -⟩ := h.out
  have hp : Prime χ := irreducible_iff_prime.mp hirr
  refine Ideal.isPrime_iff.mpr ⟨fun htop => h.ne (by rw [htop]; exact Submodule.mem_top), ?_⟩
  intro x y hxy
  obtain ⟨d, P, hP⟩ := exists_quotient_aeval_after_clearing h x
  obtain ⟨e, Q, hQ⟩ := exists_quotient_aeval_after_clearing h y
  have hPQ : aeval (fun o => Option.elim o θ u) (P * Q) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, ← hP, ← hQ,
      ← map_mul (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    have hxy' : Δ ^ d * x * (Δ ^ e * y) = Δ ^ d * Δ ^ e * (x * y) := by ring
    rw [hxy']
    exact I.mul_mem_left _ hxy
  rcases hp.dvd_or_dvd ((height_ratio_le _).mp hPQ) with h1 | h1
  · left
    refine mem_ideal_of_pow_mul_mem hr d x ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hP, Ideal.Quotient.eq_zero_iff_mem]
    exact (height_ratio_le _).mpr h1
  · right
    refine mem_ideal_of_pow_mul_mem hr e y ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hQ, Ideal.Quotient.eq_zero_iff_mem]
    exact (height_ratio_le _).mpr h1
theorem integral_primitive_element_relation {A K L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] (t : L) (ht : Algebra.adjoin K {t} = ⊤)
    (h_loc_14065 : IsIntegral A t) (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : L)
    (hc : IsIntegral A c) : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have hK : minpoly K t = (minpoly A t).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K h_loc_14065
  have hd : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) = Polynomial.aeval t (Polynomial.derivative (minpoly A t)) := by
    rw [hK, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have h_le_1872 : IsIntegral K t := h_loc_14065.tower_top
  have h_loc_19512 : IsSeparable K t := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible h_le_1872)]
    intro h0
    apply hsep
    rw [← hd, h0, map_zero]
  have htop : IntermediateField.adjoin K {t} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K {t} := by rw [ht]; exact Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin K {t} hx
  have h1 : Algebra.IsSeparable K (IntermediateField.adjoin K {t}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).2 h_loc_19512
  have : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_algHom K (IntermediateField.adjoin K {t})
      (((IntermediateField.equivOfEq htop).symm.toAlgHom).comp
        (IntermediateField.topEquiv (F := K) (E := L)).symm.toAlgHom)
  have hmem : c ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {t})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hai : IsIntegral A a := adjoin_le_integralClosure h_loc_14065 ha
    rw [Algebra.traceForm_apply]
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := K) (hc.mul hai))
    exact Submodule.mem_one.2 ⟨r, hr⟩
  rw [traceForm_dualSubmodule_adjoin A K ht h_loc_14065, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨b, hb, hbc⟩ := hmem
  have eva_108 : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) ≠ 0 := hd ▸ hsep
  rw [← hd, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ eva_108, one_mul]
  exact hb

theorem option_equiv_pderiv_none_1 {ι R : Type} [CommRing R] (P : MvPolynomial (Option ι) R) :
    MvPolynomial.optionEquivLeft R ι (MvPolynomial.pderiv none P) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft R ι P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.derivative_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    cases i with
    | none =>
      simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.pderiv_X_self]
      ring
    | some j =>
      simp [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.pderiv_X_of_ne]
      ring

theorem aeval_polynomial_adjoin {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (s : Ω) (P : MvPolynomial (Option ι) k) :
    Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      MvPolynomial.aeval (fun o => Option.elim o s x) P := by
  have : ((Polynomial.aeval s : Polynomial (Algebra.adjoin k (Set.range x)) →ₐ[_] Ω).restrictScalars k).comp
      hx.mvPolynomialOptionEquivPolynomialAdjoin.toAlgHom =
      MvPolynomial.aeval (fun o => Option.elim o s x) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_none]
    | some i =>
      simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_some,
        hx.algebraMap_aevalEquiv]
  exact DFunLike.congr_fun this P

theorem separable_integral_element_relation {A K Ω : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω]
    [IsScalarTower A K Ω] (t : Ω) (h_loc_14065 : IsIntegral A t)
    (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : Ω)
    (h_le_8713 : c ∈ IntermediateField.adjoin K {t}) (hc : IsIntegral A c) :
    Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have h_le_1872 : IsIntegral K t := h_loc_14065.tower_top
  have : FiniteDimensional K (IntermediateField.adjoin K {t}) :=
    IntermediateField.adjoin.finiteDimensional h_le_1872
  have : IsScalarTower A (IntermediateField.adjoin K {t}) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : IntermediateField.adjoin K {t} →ₐ[A] Ω :=
    IsScalarTower.toAlgHom A (IntermediateField.adjoin K {t}) Ω
  have hf : Function.Injective f := fun a b h => (algebraMap (IntermediateField.adjoin K {t}) Ω).injective h
  let tg : IntermediateField.adjoin K {t} := IntermediateField.AdjoinSimple.gen K t
  have h_loc_21817 : f tg = t := rfl
  have stable_subspace_of_commuting_span : minpoly A tg = minpoly A t :=
    (minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K {t}) Ω).injective tg).symm
  have h_loc_17168 : IsIntegral A tg := (isIntegral_algHom_iff f hf).1 h_loc_14065
  have htop : Algebra.adjoin K {tg} = ⊤ := by
    have := (IntermediateField.adjoin.powerBasis h_le_1872).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at this
  have hc' : IsIntegral A (⟨c, h_le_8713⟩ : IntermediateField.adjoin K {t}) :=
    (isIntegral_algHom_iff f hf).1 hc
  have h_loc_24606 : Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) ≠ 0 := by
    rw [stable_subspace_of_commuting_span]
    intro h0
    apply hsep
    have h1 := congrArg f h0
    rw [← Polynomial.aeval_algHom_apply, h_loc_21817, map_zero] at h1
    exact h1
  have key := integral_primitive_element_relation tg htop h_loc_17168 h_loc_24606 ⟨c, h_le_8713⟩ hc'
  have grading_compatibility_of_conjugation : f (Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) * ⟨c, h_le_8713⟩) ∈
      (Algebra.adjoin A {tg}).map f := Subalgebra.mem_map.2 ⟨_, key, rfl⟩
  rw [AlgHom.map_adjoin_singleton, map_mul, ← Polynomial.aeval_algHom_apply, h_loc_21817, stable_subspace_of_commuting_span] at grading_compatibility_of_conjugation
  exact grading_compatibility_of_conjugation

theorem aeval_option_comp {ι τ Ω : Type} [Field Ω] [Algebra k Ω] (y : τ → Ω)
    (θ : MvPolynomial τ k) (u : ι → MvPolynomial τ k) (P : MvPolynomial (Option ι) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hf : (fun o : Option ι => aeval y (Option.elim o θ u)) =
      fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a)) := by
    funext o
    cases o <;> rfl
  rw [hf]

theorem option_equiv_rename_some {ι : Type} (P : MvPolynomial ι k) :
    optionEquivLeft k ι (rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

open IntermediateField.algebraAdjoinAdjoin in
theorem adjoin_of_evaluated_generators (h : AnalyticLocalSection I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω]
    {y : σ → Ω} (hy : eval_eq_zero_of_mapped_theta_vanishing k y = I) (t : Ω) (ht : aeval y θ = t) (ub : Fin n → Ω)
    (valuation_polynomial_data : ∀ a, aeval y (u a) = ub a) :
    (IntermediateField.adjoin k (Set.range ub)).relfinrank
        (IntermediateField.adjoin k (Set.range y)) = N ∧
      ∀ c ∈ IntermediateField.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range y)) c →
        aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) := by
  obtain ⟨χ, hirr, h_monic_17, exists_weighted_homogeneous_monic_relation, height_ratio_le, hΔ⟩ := h.out
  have hI : ∀ P, P ∈ I ↔ aeval y P = 0 := fun P => by rw [← hy]; exact RingHom.mem_ker
  have h_loc_24996 : (fun o : Option (Fin n) => Option.elim o (aeval y θ) (fun a => aeval y (u a))) =
      fun o => Option.elim o t ub := by
    funext o
    cases o with
    | none => exact ht
    | some a => exact valuation_polynomial_data a
  have hcomp : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o t ub) P := fun P => by
    rw [aeval_option_comp, h_loc_24996]
  have house_zero_2 : ∀ P, χ ∣ P → aeval (fun o => Option.elim o t ub) P = 0 := fun P hP => by
    rw [← hcomp]; exact (hI _).1 ((height_ratio_le P).2 hP)
  have h_loc_17584 : aeval y Δ = aeval (fun o => Option.elim o t ub) (pderiv none χ) := by
    have := (hI _).1 hΔ
    rw [map_sub, sub_eq_zero, hcomp] at this
    exact this
  have h_ne_zero_5 : aeval y Δ ≠ 0 := fun h0 => h.ne ((hI Δ).2 h0)
  have log_height_nat_cast_le_finrank_mul : (optionEquivLeft k (Fin n) χ).natDegree = N := by
    rw [natDegree_optionEquivLeft, exists_weighted_homogeneous_monic_relation]
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have h1 : optionEquivLeft k (Fin n) χ = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero h_monic_17 (log_height_nat_cast_le_finrank_mul.trans h0)
      have h2 : χ = 1 := (optionEquivLeft k (Fin n)).injective (by rw [h1, map_one])
      exact hirr.not_isUnit (h2 ▸ isUnit_one)
    · exact h0
  have hx : AlgebraicIndependent k ub := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have hQ : aeval (fun o => Option.elim o t ub) (rename some P) = 0 := by
      rw [aeval_rename]; exact hP
    have hdvd : χ ∣ rename some P := (height_ratio_le _).1 ((hI _).2 (by rw [hcomp]; exact hQ))
    have h3 := map_dvd (optionEquivLeft k (Fin n)) hdvd
    rw [option_equiv_rename_some] at h3
    have h4 := Polynomial.natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.2 hP0)
    rw [Polynomial.natDegree_C, log_height_nat_cast_le_finrank_mul] at h4
    omega
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range ub)) :=
    IsIntegrallyClosed.of_equiv hx.aevalEquiv.toRingEquiv
  have heqv : ∀ P, hx.mvPolynomialOptionEquivPolynomialAdjoin P =
      (optionEquivLeft k (Fin n) P).map
        (hx.aevalEquiv : MvPolynomial (Fin n) k →+* Algebra.adjoin k (Set.range ub)) :=
    fun P => rfl
  have exi_115 : ∀ (s : Ω) P, Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      aeval (fun o => Option.elim o s ub) P := aeval_polynomial_adjoin ub hx
  have h_monic_40 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).Monic := by
    rw [heqv]; exact h_monic_17.map _
  have h_irred_12 : Irreducible (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) :=
    (MulEquiv.irreducible_iff hx.mvPolynomialOptionEquivPolynomialAdjoin.toMulEquiv).2 hirr
  have h_ne_zero_439 : Polynomial.aeval t (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) = 0 := by
    rw [exi_115]; exact house_zero_2 χ dvd_rfl
  have h_loc_14065 : IsIntegral (Algebra.adjoin k (Set.range ub)) t :=
    ⟨_, h_monic_40, by rw [← Polynomial.aeval_def]; exact h_ne_zero_439⟩
  have h_loc_12298 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).natDegree = N := by
    rw [heqv, Polynomial.natDegree_map_eq_of_injective hx.aevalEquiv.injective, log_height_nat_cast_le_finrank_mul]
  have h_loc_4337 : minpoly (IntermediateField.adjoin k (Set.range ub)) t =
      (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).map
        (algebraMap (Algebra.adjoin k (Set.range ub)) (IntermediateField.adjoin k (Set.range ub))) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (h_monic_40.map _)).symm
    · exact (h_monic_40.irreducible_iff_irreducible_map_fraction_map).1 h_irred_12
    · rw [Polynomial.aeval_map_algebraMap]; exact h_ne_zero_439
  have h_loc_1347 : minpoly (Algebra.adjoin k (Set.range ub)) t =
      hx.mvPolynomialOptionEquivPolynomialAdjoin χ := by
    have := minpoly.isIntegrallyClosed_eq_field_fractions'
      (IntermediateField.adjoin k (Set.range ub)) h_loc_14065
    rw [h_loc_4337] at this
    exact (Polynomial.map_injective _ (IsFractionRing.injective (Algebra.adjoin k (Set.range ub))
      (IntermediateField.adjoin k (Set.range ub))) this).symm
  have has_deriv_at_radial_eval : Polynomial.aeval t (Polynomial.derivative
      (minpoly (Algebra.adjoin k (Set.range ub)) t)) = aeval y Δ := by
    rw [h_loc_1347, heqv, Polynomial.derivative_map, ← option_equiv_pderiv_none_1, ← heqv, exi_115, h_loc_17584]
  have h_loc_15134 : ∀ P, aeval y P ∈ Algebra.adjoin k (Set.range y) := fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have h_mem_2201 : ∀ P, aeval y P ∈ IntermediateField.adjoin k (Set.range y) := fun P =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (h_loc_15134 P)
  have local_measure_eq : IntermediateField.adjoin k (Set.range ub) ≤ IntermediateField.adjoin k (Set.range y) :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; rw [← valuation_polynomial_data]; exact h_mem_2201 (u a))
  have h_loc_4325 : ∀ P : MvPolynomial (Option (Fin n)) k, aeval (fun o => Option.elim o t ub) P ∈
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    intro P
    have hle : Algebra.adjoin k (Set.range (fun o : Option (Fin n) => Option.elim o t ub)) ≤
        ((IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars
          k).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact IntermediateField.mem_adjoin_simple_self _ t
      | some a =>
        exact IntermediateField.algebraMap_mem _
          (⟨ub a, IntermediateField.subset_adjoin k _ ⟨a, rfl⟩⟩ : IntermediateField.adjoin k (Set.range ub))
    exact hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have h_le_318 : IntermediateField.adjoin k (Set.range y) ≤
      (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨Q, hQ⟩ := h.exists_valuation_extension_adjoin i
    have hQ' := (hI _).1 hQ
    rw [map_sub, map_mul, aeval_X, sub_eq_zero, hcomp] at hQ'
    have hyi : y i = aeval (fun o => Option.elim o t ub) Q / aeval y Δ := by
      rw [← hQ', mul_div_cancel_left₀ _ h_ne_zero_5]
    show y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}
    rw [hyi]
    exact div_mem (h_loc_4325 Q) (by rw [h_loc_17584]; exact h_loc_4325 _)
  have h_loc_5482 : IntermediateField.extendScalars local_measure_eq =
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    apply le_antisymm
    · intro x hx'
      exact h_le_318 ((IntermediateField.mem_extendScalars local_measure_eq).1 hx')
    · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, ← ht]
      exact h_mem_2201 θ
  constructor
  · rw [IntermediateField.relfinrank_eq_finrank_of_le local_measure_eq, h_loc_5482,
      IntermediateField.adjoin.finrank h_loc_14065.tower_top, h_loc_4337, h_monic_40.natDegree_map, h_loc_12298]
  · intro c hc hint
    have h_mem_371 : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} :=
      h_le_318 hc
    have hyi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range ub)) (y i) := by
      intro i
      obtain ⟨ψ, h_measurable_40, hψ⟩ := h.int i
      refine ⟨hx.mvPolynomialOptionEquivPolynomialAdjoin ψ, ?_, ?_⟩
      · rw [heqv]; exact h_measurable_40.map _
      · rw [← Polynomial.aeval_def, exi_115]
        have h5 := (hI _).1 hψ
        rw [aeval_option_comp, aeval_X] at h5
        have h_loc_9861 : (fun o : Option (Fin n) => Option.elim o (y i) (fun a => aeval y (u a))) =
            fun o => Option.elim o (y i) ub := by
          funext o
          cases o with
          | none => rfl
          | some a => exact valuation_polynomial_data a
        rw [h_loc_9861] at h5
        exact h5
    have hBint : ∀ b ∈ Algebra.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range ub)) b := by
      intro b hb
      have hle : Algebra.adjoin k (Set.range y) ≤
          (integralClosure (Algebra.adjoin k (Set.range ub)) Ω).restrictScalars k := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hyi i
      exact hle hb
    have hAB : Algebra.adjoin k (Set.range ub) ≤ Algebra.adjoin k (Set.range y) :=
      Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; rw [← valuation_polynomial_data]; exact h_loc_15134 (u a))
    let _ : Algebra (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      (Subalgebra.inclusion hAB).toAlgebra
    have : IsScalarTower (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.IsIntegral (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      ⟨fun b => (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range ub))
        (Algebra.adjoin k (Set.range y)) Ω) (fun a b h => Subtype.val_injective h)).1
          (hBint b b.2)⟩
    have h_loc_24499 : IsIntegral (Algebra.adjoin k (Set.range ub)) c := isIntegral_trans c hint
    have key := separable_integral_element_relation (K := IntermediateField.adjoin k (Set.range ub)) t h_loc_14065
      (by rw [has_deriv_at_radial_eval]; exact h_ne_zero_5) c h_mem_371 h_loc_24499
    rw [has_deriv_at_radial_eval] at key
    have h_loc_10168 : (Algebra.adjoin (Algebra.adjoin k (Set.range ub)) {t}).restrictScalars k ≤
        Algebra.adjoin k (Set.range y) := by
      rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Algebra.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | rfl)
      · rw [← valuation_polynomial_data]; exact h_loc_15134 (u a)
      · rw [← ht]; exact h_loc_15134 θ
    exact h_loc_10168 key

theorem AnalyticLocalSection.cond_1 (h : AnalyticLocalSection I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y : σ → Ω} (hy : eval_eq_zero_of_mapped_theta_vanishing k y = I) :
    (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) = N ∧
    ∀ c ∈ adjoin k (Set.range y), IsIntegral (Algebra.adjoin k (Set.range y)) c →
      aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) :=
  adjoin_of_evaluated_generators h hy _ rfl _ (fun _ => rfl)
theorem aeval_mem_valuation_subring_4 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x : ι → Ω) (hx : ∀ i, x i ∈ O) (P : MvPolynomial ι k) :
    aeval x P ∈ O := by
  induction P using MvPolynomial.induction_on
  next a => simpa using hk a
  next p q hp hq => simpa using add_mem hp hq
  next p i hp => simpa using mul_mem hp (hx i)

theorem aeval_congr_mod_maximal_ideal {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x x' : ι → Ω) (hx : ∀ i, x i ∈ O) (hx' : ∀ i, x' i ∈ O)
    (hd : ∀ i, O.valuation (x' i - x i) < 1) (P : MvPolynomial ι k) :
    O.valuation (aeval x' P - aeval x P) < 1 := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq =>
    have e : aeval x' (p + q) - aeval x (p + q) = (aeval x' p - aeval x p) + (aeval x' q - aeval x q) := by
      simp only [map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ hp hq
  next p i hp =>
    have e : aeval x' (p * X i) - aeval x (p * X i) =
        (aeval x' p - aeval x p) * x' i + aeval x p * (x' i - x i) := by
      simp only [map_mul, aeval_X]; ring
    rw [e]
    have h1 : O.valuation ((aeval x' p - aeval x p) * x' i) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (hx' i))) hp
    have h2 : O.valuation (aeval x p * (x' i - x i)) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (aeval_mem_valuation_subring_4 O hk x hx p))) (hd i)
    exact Valuation.map_add_lt _ h1 h2

theorem exists_integral_difference_quotient {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (U : ι → Ω) (hU : ∀ i, U i ∈ O) (s s' : Ω) (hs : s ∈ O)
    (hs' : s' ∈ O) (P : MvPolynomial (Option ι) k) : ∃ e ∈ O,
    aeval (fun o => Option.elim o s' U) P - aeval (fun o => Option.elim o s U) P -
      (s' - s) * aeval (fun o => Option.elim o s U) (pderiv none P) = (s' - s) ^ 2 * e := by
  have hW : ∀ o : Option ι, Option.elim o s U ∈ O := fun o => by cases o <;> simp [hs, hU]
  induction P using MvPolynomial.induction_on
  next a =>
    exact ⟨0, zero_mem O, by simp⟩
  next p q hp hq =>
    obtain ⟨e1, he1, h1⟩ := hp
    obtain ⟨e2, intertwine_transformed_operator, h2⟩ := hq
    refine ⟨e1 + e2, add_mem he1 intertwine_transformed_operator, ?_⟩
    simp only [map_add]
    linear_combination h1 + h2
  next p j hp =>
    obtain ⟨e, he, h⟩ := hp
    cases j with
    | none =>
      refine ⟨aeval (fun o => Option.elim o s U) (pderiv none p) + e * s',
        add_mem (aeval_mem_valuation_subring_4 O hk _ hW _) (mul_mem he hs'), ?_⟩
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X_self, map_add, aeval_X, map_one,
        Option.elim_none]
      linear_combination s' * h
    | some i =>
      refine ⟨e * U i, mul_mem he (hU i), ?_⟩
      have h0 : pderiv (none : Option ι) (X (some i) : MvPolynomial (Option ι) k) = 0 :=
        pderiv_X_of_ne (Option.some_ne_none i)
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h0, map_zero, Option.elim_some, Option.elim_none]
      linear_combination U i * h
theorem AnalyticLocalSection.mab_100 (h : AnalyticLocalSection I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y y' : σ → Ω} (hy : I ≤ eval_eq_zero_of_mapped_theta_vanishing k y)
    (hy' : I ≤ eval_eq_zero_of_mapped_theta_vanishing k y') (hu : ∀ a, aeval y' (u a) = aeval y (u a)) {O : ValuationSubring Ω} {D} (hc : valuation_relation_condition O y D) (hD : Δ ∉ D)
    (hn : ∀ i, O.valuation (y' i - y i) < 1) : y' = y := by
  obtain ⟨hk, h_mem_1530, hD'⟩ := hc
  obtain ⟨χ, -, -, -, hχ, hΔ⟩ := h.out
  have h_mem_1167 : ∀ i, y' i ∈ O := fun i => by
    have := add_mem (h_mem_1530 i) ((O.valuation_le_one_iff _).mp (hn i).le)
    simpa using this
  have comp : ∀ (x : σ → Ω) (P : MvPolynomial (Option (Fin n)) k),
      aeval x (aeval (fun o => Option.elim o θ u) P) =
        aeval (fun o => Option.elim o (aeval x θ) (fun a => aeval x (u a))) P := by
    intro x P
    rw [show (fun o : Option (Fin n) => Option.elim o (aeval x θ) (fun a => aeval x (u a))) =
      fun o => aeval x (Option.elim o θ u) from by funext o; cases o <;> rfl]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ker : ∀ x : σ → Ω, I ≤ eval_eq_zero_of_mapped_theta_vanishing k x → ∀ P ∈ I, aeval x P = 0 := fun x hx P hP => RingHom.mem_ker.mp (hx hP)
  have h0 : aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) χ = 0 := by
    rw [← comp]; exact ker y hy _ ((hχ χ).mpr dvd_rfl)
  have h_loc_23187 : aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) χ = 0 := by
    have := comp y' χ
    simp only [hu] at this
    rw [← this]; exact ker y' hy' _ ((hχ χ).mpr dvd_rfl)
  have hd : aeval y Δ = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    rw [← comp]; have := ker y hy _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hd' : aeval y' Δ = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    have e := comp y' (pderiv none χ)
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hv1 : O.valuation (aeval y Δ) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (aeval_mem_valuation_subring_4 O hk y h_mem_1530 Δ))
      (not_lt.mp fun hlt => hD ((hD' Δ).mpr hlt))
  have hδ : O.valuation (aeval y' θ - aeval y θ) < 1 := aeval_congr_mod_maximal_ideal O hk y y' h_mem_1530 h_mem_1167 hn θ
  obtain ⟨e, h_mem_1483, he⟩ := exists_integral_difference_quotient O hk (fun a => aeval y (u a))
    (fun a => aeval_mem_valuation_subring_4 O hk y h_mem_1530 (u a)) (aeval y θ) (aeval y' θ)
    (aeval_mem_valuation_subring_4 O hk y h_mem_1530 θ) (aeval_mem_valuation_subring_4 O hk y' h_mem_1167 θ) χ
  rw [h0, h_loc_23187, ← hd] at he
  have h_loc_16547 : aeval y' θ = aeval y θ := by
    by_contra eva_108
    have hne' : aeval y' θ - aeval y θ ≠ 0 := sub_ne_zero.mpr eva_108
    have hb : aeval y Δ = -((aeval y' θ - aeval y θ) * e) := by
      apply mul_left_cancel₀ hne'
      linear_combination -he
    rw [hb, Valuation.map_neg, Valuation.map_mul] at hv1
    have : O.valuation (aeval y' θ - aeval y θ) * O.valuation e < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr h_mem_1483)) hδ
    rw [hv1] at this
    exact lt_irrefl _ this
  have h_loc_18225 : aeval y' Δ = aeval y Δ := by rw [hd', hd, h_loc_16547]
  have h_ne_zero_829 : aeval y Δ ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hv1
    exact zero_ne_one hv1
  funext i
  obtain ⟨Q, hQ⟩ := h.exists_valuation_extension_adjoin i
  have e1 : aeval y Δ * y i = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) Q := by
    rw [← comp]; have := ker y hy _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  have e2 : aeval y' Δ * y' i = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) Q := by
    have e := comp y' Q
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  rw [h_loc_18225, h_loc_16547, ← e1] at e2
  exact mul_left_cancel₀ h_ne_zero_829 e2
theorem option_equiv_left_map {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Option τ) R) :
    optionEquivLeft S τ (map f P) = Polynomial.map (map f) (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem pderiv_none_eq_derivative_under_option_equiv {R τ : Type} [CommRing R] (P : MvPolynomial (Option τ) R) :
    optionEquivLeft R τ (pderiv none P) = Polynomial.derivative (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    cases o <;> simp [pderiv_X] <;> ring

theorem residue_zero_1 (V : ValuationSubring base_field) : valuation_submodule_element V 0 = 0 := by
  unfold valuation_submodule_element; rw [dif_pos V.zero_mem]; exact map_zero _

theorem coeff_reduced_polynomial (V : ValuationSubring base_field) {ι : Type} (P : MvPolynomial ι base_field) (m : ι →₀ ℕ) :
    (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, residue_zero_1]

theorem reduce_map_algebra_map (V : ValuationSubring base_field) {ι : Type} (P : MvPolynomial ι V) :
    reduce_polynomial V (map (algebraMap V base_field) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [coeff_reduced_polynomial, coeff_map, coeff_map]
  unfold valuation_submodule_element
  have hm : (algebraMap V base_field) (P.coeff m) ∈ V := (P.coeff m).2
  rw [dif_pos hm]
  rfl

theorem exists_map_of_integral_coeffs (V : ValuationSubring base_field) {ι : Type} {P : MvPolynomial ι base_field} (h : coeffs_in_valuation_subring V P) :
    ∃ P' : MvPolynomial ι V, map (algebraMap V base_field) P' = P := by
  have : P ∈ Set.range (map (algebraMap V base_field) : MvPolynomial ι V →+* _) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h m⟩, rfl⟩
  exact this

theorem integral_polynomial_map_range (V : ValuationSubring base_field) (ι : Type) :
    Function.Injective (map (algebraMap V base_field) : MvPolynomial ι V →+* MvPolynomial ι base_field) :=
  map_injective _ Subtype.val_injective

theorem special_fiber_eq_map_comap (V : ValuationSubring base_field) {ι : Type} (J : Ideal (MvPolynomial ι base_field)) :
    valuation_ideal_model V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (algebraMap V base_field)) J) := by
  unfold valuation_ideal_model
  rw [Ideal.map]
  congr 1
  ext x
  constructor
  · rintro ⟨P, ⟨hI, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := exists_map_of_integral_coeffs V hV
    exact ⟨P', hI, (reduce_map_algebra_map V P').symm⟩
  · rintro ⟨P', hP', rfl⟩
    exact ⟨map (algebraMap V base_field) P', ⟨hP', fun m => by rw [coeff_map]; exact (P'.coeff m).2⟩,
      reduce_map_algebra_map V P'⟩

theorem mem_valuation_ideal_model_iff (V : ValuationSubring base_field) {ι : Type} (J : Ideal (MvPolynomial ι base_field))
    (x : MvPolynomial ι (weierstrass_rational_function_3 V)) :
    x ∈ valuation_ideal_model V J ↔ ∃ j : MvPolynomial ι V, map (algebraMap V base_field) j ∈ J ∧ map (IsLocalRing.residue V) j = x := by
  rw [special_fiber_eq_map_comap, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  rfl

theorem dvd_of_map_dvd_of_monic {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {c P : MvPolynomial (Option τ) R} (hc : (optionEquivLeft R τ c).Monic) (h : map f c ∣ map f P) : c ∣ P := by
  rw [← map_dvd_iff (optionEquivLeft R τ), ← Polynomial.modByMonic_eq_zero_iff_dvd hc]
  apply Polynomial.map_injective (map f) (map_injective f hf)
  rw [Polynomial.map_modByMonic _ hc, Polynomial.map_zero, ← option_equiv_left_map, ← option_equiv_left_map,
    Polynomial.modByMonic_eq_zero_iff_dvd, map_dvd_iff]
  · exact h
  · rw [option_equiv_left_map]; exact hc.map _

theorem residue_map_mem_ideal (V : ValuationSubring base_field) {ι : Type} (J : Ideal (MvPolynomial ι base_field))
    (j : MvPolynomial ι V) (h : map (algebraMap V base_field) j ∈ J) : map (IsLocalRing.residue V) j ∈ valuation_ideal_model V J :=
  (mem_valuation_ideal_model_iff V J _).mpr ⟨j, h, rfl⟩

theorem aeval_option_map {R S τ : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (t : MvPolynomial τ R) (w : Fin n → MvPolynomial τ R) (P : MvPolynomial (Option (Fin n)) R) :
    aeval (fun o => Option.elim o (map f t) fun a => map f (w a)) (map f P) =
      map f (aeval (fun o => Option.elim o t w) P) := by
  have h_loc_24996 : (fun o : Option (Fin n) => Option.elim o (map f t) fun a => map f (w a)) =
      fun o => map f (Option.elim o t w) := by
    funext o; cases o <;> rfl
  rw [h_loc_24996, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem monic_of_map_option_equiv {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {P : MvPolynomial (Option τ) R} (h : (optionEquivLeft S τ (map f P)).Monic) : (optionEquivLeft R τ P).Monic := by
  rw [option_equiv_left_map] at h
  exact Polynomial.monic_of_injective (map_injective f hf) h

theorem pow_sub_aeval_pow_mem {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (e : ι → MvPolynomial τ R)
    (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J) (k : ℕ) : D ^ k - aeval e (d ^ k) ∈ J := by
  rw [map_pow]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow D (aeval e d) k
  rw [hc]
  exact J.mul_mem_right _ hD

theorem ideal_relation_of_substitution {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (C0 : Ideal (MvPolynomial ι R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (evr_100 blm_100 : MvPolynomial τ R) (h1 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * evr_100 - aeval e q ∈ J)
    (h2 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * blm_100 - aeval e q ∈ J) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * (evr_100 + blm_100) - aeval e q ∈ J := by
  obtain ⟨FreeGradedGenerators, bracket_quadratic_form_le, tangent_size_one_of_height_axioms, h1⟩ := h1
  obtain ⟨M2, definable_formula_exists_arrays, rat_norm_inv_two_le_one, h2⟩ := h2
  have p1 := pow_sub_aeval_pow_mem J e D d hD FreeGradedGenerators
  have p2 := pow_sub_aeval_pow_mem J e D d hD M2
  refine ⟨FreeGradedGenerators + M2, d ^ M2 * bracket_quadratic_form_le + d ^ FreeGradedGenerators * definable_formula_exists_arrays, C0.add_mem (C0.mul_mem_left _ tangent_size_one_of_height_axioms) (C0.mul_mem_left _ rat_norm_inv_two_le_one), ?_⟩
  have hx : D ^ (FreeGradedGenerators + M2) * (evr_100 + blm_100) - aeval e (d ^ M2 * bracket_quadratic_form_le + d ^ FreeGradedGenerators * definable_formula_exists_arrays) =
      D ^ M2 * (D ^ FreeGradedGenerators * evr_100 - aeval e bracket_quadratic_form_le) + (D ^ M2 - aeval e (d ^ M2)) * aeval e bracket_quadratic_form_le +
        (D ^ FreeGradedGenerators * (D ^ M2 * blm_100 - aeval e definable_formula_exists_arrays) + (D ^ FreeGradedGenerators - aeval e (d ^ FreeGradedGenerators)) * aeval e definable_formula_exists_arrays) := by
    simp only [map_add, map_mul, map_pow]; ring
  rw [hx]
  exact J.add_mem (J.add_mem (J.mul_mem_left _ h1) (J.mul_mem_right _ p2))
    (J.add_mem (J.mul_mem_left _ h2) (J.mul_mem_right _ p1))

theorem clear_denominators_mod_ideal {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (b : MvPolynomial τ R) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ (⊤ : Ideal (MvPolynomial ι R)) ∧ D ^ M * b - aeval e q ∈ J := by
  induction b using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, trivial, by simp [algebraMap_eq]⟩
  | add p q hp hq => exact ideal_relation_of_substitution J ⊤ e D d hD p q hp hq
  | mul_X p i hp =>
    obtain ⟨M, q, -, h⟩ := hp
    refine ⟨M + 1, q * Q i, trivial, ?_⟩
    have hx : D ^ (M + 1) * (p * X i) - aeval e (q * Q i) =
        (D ^ M * p) * (D * X i - aeval e (Q i)) + aeval e (Q i) * (D ^ M * p - aeval e q) := by
      rw [map_mul]; ring
    rw [hx]
    exact J.add_mem (J.mul_mem_left _ (hQ i)) (J.mul_mem_left _ h)

theorem polynomial_substitution_mod_ideal {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (a : Ideal R) (b : MvPolynomial τ R)
    (hb : b ∈ Ideal.map (C : R →+* MvPolynomial τ R) a) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J := by
  have hc := mem_map_C_iff.mp hb
  rw [as_sum b]
  refine Finset.sum_induction _ (fun b => ∃ (M : ℕ) (q : MvPolynomial ι R),
      q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J)
    (fun x y hx hy => ideal_relation_of_substitution J _ e D d hD x y hx hy) ⟨0, 0, Ideal.zero_mem _, by simp⟩ ?_
  intro m _
  obtain ⟨M, r, -, h⟩ := clear_denominators_mod_ideal J e D d hD Q hQ (monomial m 1)
  refine ⟨M, C (b.coeff m) * r, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc m)), ?_⟩
  have hx : D ^ M * monomial m (b.coeff m) - aeval e (C (b.coeff m) * r) =
      C (b.coeff m) * (D ^ M * monomial m 1 - aeval e r) := by
    rw [map_mul, aeval_C, algebraMap_eq, ← mul_one (b.coeff m), ← C_mul_monomial, mul_one]; ring
  rw [hx]
  exact J.mul_mem_left _ h

theorem not_dvd_pderiv_of_degree_lt_char {K τ : Type} [Field K] (c : MvPolynomial (Option τ) K) (hc : (optionEquivLeft K τ c).Monic)
    (hu : ¬ IsUnit c) (hN : ∀ p : ℕ, p.Prime → (p : K) = 0 → c.degreeOf none < p) : ¬ c ∣ pderiv none c := by
  intro hd
  rw [← map_dvd_iff (optionEquivLeft K τ), pderiv_none_eq_derivative_under_option_equiv] at hd
  set F := optionEquivLeft K τ c with hF
  have exists_weighted_homogeneous_monic_relation : F.natDegree = c.degreeOf none := natDegree_optionEquivLeft _ _
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · apply hu
    have h1 : F = 1 := hc.natDegree_eq_zero.mp h0
    have : c = 1 := (optionEquivLeft K τ).injective (by rw [← hF, h1, map_one])
    rw [this]; exact isUnit_one
  obtain ⟨k, hk⟩ : ∃ k, F.natDegree = k + 1 := ⟨F.natDegree - 1, by omega⟩
  have hK : ((k + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      have h2 := hN _ hp (ringChar.Nat.cast_ringChar)
      have h3 := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      rw [hp] at h1
      have := Nat.eq_zero_of_zero_dvd h1
      omega
  have has_deriv_at_radial_eval : Polynomial.derivative F ≠ 0 := by
    intro h0
    have := congrArg (fun g => Polynomial.coeff g k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at this
    rw [← hk, hc.coeff_natDegree, one_mul] at this
    apply hK
    have h2 : ((k : MvPolynomial τ K) + 1) = C (((k + 1 : ℕ) : K)) := by simp
    rw [h2] at this
    exact (C_eq_zero).mp this
  have h1 := Polynomial.natDegree_le_of_dvd hd has_deriv_at_radial_eval
  have h2 := Polynomial.natDegree_derivative_lt (p := F) (by omega)
  omega

theorem AnalyticLocalSection.dist_le_of_rare_residue_error {I : Ideal (MvPolynomial σ base_field)} {u : Fin n → _} {θ Δ} (h : AnalyticLocalSection I u θ Δ N) :
    valuation_subring_predicate_condition fun V => AnalyticLocalSection (valuation_ideal_model V I) (fun a => reduce_polynomial V (u a)) (reduce_polynomial V θ) (reduce_polynomial V Δ) N := by
  obtain ⟨χ, hirr, h_monic_17, exists_weighted_homogeneous_monic_relation, hiff, hΔ⟩ := h.out
  choose ψ h_measurable_40 hψ using h.int
  choose Q hQ using h.exists_valuation_extension_adjoin
  have key := valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.poly_prime_of_valuation_test χ) (valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.poly_prime_of_valuation_test θ) (valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.poly_prime_of_valuation_test Δ)
    (valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.all (q := fun a V => coeffs_in_valuation_subring V (u a)) fun a => valuation_subring_predicate_condition.poly_prime_of_valuation_test (u a))
    (valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.all (q := fun i V => coeffs_in_valuation_subring V (ψ i)) fun i => valuation_subring_predicate_condition.poly_prime_of_valuation_test (ψ i))
    (valuation_subring_predicate_condition.eve_100 (valuation_subring_predicate_condition.all (q := fun i V => coeffs_in_valuation_subring V (Q i)) fun i => valuation_subring_predicate_condition.poly_prime_of_valuation_test (Q i))
    (valuation_subring_predicate_condition.eve_100 (irreducible_reduction_eventually hirr) (valuation_subring_predicate_condition.eve_100 (exists_reduction_not_mem_ideal h.ne) (valuation_subring_predicate_condition.exi_138 N))))))))
  obtain ⟨m, hm, hk⟩ := key
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV => ?_⟩
  obtain ⟨h_mem_1184, h_loc_16114, h_ne_zero_79, huV, h_mem_661, h_le_5864, h_irred_43, ⟨-, eva_108⟩, h_loc_15676⟩ := hk p hp projection_intertwines_matrix V hV
  obtain ⟨χ', rfl⟩ := exists_map_of_integral_coeffs V h_mem_1184
  obtain ⟨θ', rfl⟩ := exists_map_of_integral_coeffs V h_loc_16114
  obtain ⟨Δ', rfl⟩ := exists_map_of_integral_coeffs V h_ne_zero_79
  choose u' hu' using fun a => exists_map_of_integral_coeffs V (huV a)
  choose ψ' hψ' using fun i => exists_map_of_integral_coeffs V (h_mem_661 i)
  choose Q' hQ' using fun i => exists_map_of_integral_coeffs V (h_le_5864 i)
  obtain rfl : u = fun a => map (algebraMap V base_field) (u' a) := funext fun a => (hu' a).symm
  obtain rfl : ψ = fun i => map (algebraMap V base_field) (ψ' i) := funext fun i => (hψ' i).symm
  obtain rfl : Q = fun i => map (algebraMap V base_field) (Q' i) := funext fun i => (hQ' i).symm
  simp only [reduce_map_algebra_map] at h_irred_43 eva_108 ⊢
  have hinj := integral_polynomial_map_range V
  have h_loc_17476 := monic_of_map_option_equiv _ Subtype.val_injective h_monic_17
  have h_monic_49 : (optionEquivLeft (weierstrass_rational_function_3 V) (Fin n) (map (IsLocalRing.residue V) χ')).Monic := by
    rw [option_equiv_left_map]; exact h_loc_17476.map _
  have h_le_2070 : degreeOf none (map (IsLocalRing.residue V) χ') = N := by
    rw [← natDegree_optionEquivLeft, option_equiv_left_map, h_loc_17476.natDegree_map, natDegree_optionEquivLeft]
    rw [← natDegree_optionEquivLeft, option_equiv_left_map, h_loc_17476.natDegree_map, natDegree_optionEquivLeft] at exists_weighted_homogeneous_monic_relation
    exact exists_weighted_homogeneous_monic_relation
  set J' := Ideal.comap (map (algebraMap V base_field) : MvPolynomial σ V →+* _) I with hJ'
  set e' : Option (Fin n) → MvPolynomial σ V := fun o => Option.elim o θ' u' with lie_bracket_eq_zero_of_ne
  have hD : Δ' - aeval e' (pderiv none χ') ∈ J' := by
    rw [Ideal.mem_comap, map_sub, ← aeval_option_map, ← pderiv_map]; exact hΔ
  have h_le_6143 : ∀ i, Δ' * X i - aeval e' (Q' i) ∈ J' := by
    intro i
    rw [Ideal.mem_comap, map_sub, map_mul, map_X, ← aeval_option_map]; exact hQ i
  refine ⟨⟨map (IsLocalRing.residue V) χ', h_irred_43, h_monic_49, h_le_2070, ?_, ?_⟩, eva_108, ?_, ?_⟩
  · intro Int_100
    constructor
    · intro hmem
      obtain ⟨P', rfl⟩ := map_surjective _ IsLocalRing.residue_surjective Int_100
      rw [aeval_option_map, mem_valuation_ideal_model_iff] at hmem
      obtain ⟨j, h_le_1637, hj⟩ := hmem
      have hE : aeval e' P' - j ∈ Ideal.map (C : V →+* MvPolynomial σ V) (RingHom.ker (IsLocalRing.residue V)) := by
        rw [← ker_map, RingHom.mem_ker, map_sub, hj, sub_self]
      obtain ⟨M, q, hq, hMq⟩ := polynomial_substitution_mod_ideal J' e' Δ' (pderiv none χ') hD Q' h_le_6143 _ _ hE
      have ten_101 := pow_sub_aeval_pow_mem J' e' Δ' (pderiv none χ') hD M
      have h_mem_362 : j ∈ J' := h_le_1637
      have combine_arithmetic_bounds : aeval e' (pderiv none χ' ^ M * P' - q) ∈ J' := by
        have hx : aeval e' (pderiv none χ' ^ M * P' - q) =
            -((Δ' ^ M - aeval e' (pderiv none χ' ^ M)) * aeval e' P') + (Δ' ^ M * (aeval e' P' - j) - aeval e' q)
              + Δ' ^ M * j := by
          rw [map_sub, map_mul]; ring
        rw [hx]
        exact J'.add_mem (J'.add_mem (J'.neg_mem (J'.mul_mem_right _ ten_101)) hMq) (J'.mul_mem_left _ h_mem_362)
      have h_loc_17015 : map (algebraMap V base_field) χ' ∣ map (algebraMap V base_field) (pderiv none χ' ^ M * P' - q) := by
        rw [← hiff, aeval_option_map]; exact combine_arithmetic_bounds
      have h_loc_11625 := map_dvd (map (IsLocalRing.residue V))
        (dvd_of_map_dvd_of_monic _ Subtype.val_injective h_loc_17476 h_loc_17015)
      have tan_101 : map (IsLocalRing.residue V) q = 0 := by
        rw [← RingHom.mem_ker, ker_map]; exact hq
      rw [map_sub, tan_101, sub_zero, map_mul, map_pow, ← pderiv_map] at h_loc_11625
      have hpr := h_irred_43.prime
      rcases hpr.dvd_or_dvd h_loc_11625 with h1 | h1
      · exfalso
        refine not_dvd_pderiv_of_degree_lt_char _ h_monic_49 h_irred_43.not_isUnit ?_ (hpr.dvd_of_dvd_pow h1)
        rw [h_le_2070]; exact h_loc_15676
      · exact h1
    · rintro ⟨G, rfl⟩
      rw [map_mul]
      apply Ideal.mul_mem_right
      rw [aeval_option_map]
      apply residue_map_mem_ideal
      rw [← aeval_option_map]
      exact (hiff _).mpr dvd_rfl
  · rw [pderiv_map, aeval_option_map, ← map_sub]
    apply residue_map_mem_ideal
    rw [map_sub, ← aeval_option_map, ← pderiv_map]; exact hΔ
  · intro i
    refine ⟨map (IsLocalRing.residue V) (ψ' i), ?_, ?_⟩
    · rw [option_equiv_left_map]; exact (monic_of_map_option_equiv _ Subtype.val_injective (h_measurable_40 i)).map _
    · rw [← map_X (IsLocalRing.residue V) i, aeval_option_map]
      apply residue_map_mem_ideal
      rw [← aeval_option_map, map_X]; exact hψ i
  · intro i
    refine ⟨map (IsLocalRing.residue V) (Q' i), ?_⟩
    rw [aeval_option_map, ← map_X (IsLocalRing.residue V) i, ← map_mul, ← map_sub]
    apply residue_map_mem_ideal
    rw [map_sub, map_mul, map_X, ← aeval_option_map]; exact hQ i

theorem common_scalar_denominator {B K : Type} [CommRing B] [IsDomain B] [Field K] [Algebra B K] [IsFractionRing B K] {f g : B} (h0 : f ≠ 0)
    (hf : ∀ c : K, IsIntegral B c → f • c ∈ (algebraMap B K).range ∧ g • c ∈ (algebraMap B K).range)
    (h : ∀ a, f ∣ g * a → f ∣ a) : IsIntegrallyClosed B := by
  rw [isIntegrallyClosed_iff K]
  intro c hc
  obtain ⟨⟨evr_100, hb1⟩, ⟨blm_100, hb2⟩⟩ := hf c hc
  rw [Algebra.smul_def] at hb1 hb2
  have hinj := IsFractionRing.injective B K
  have key : g * evr_100 = f * blm_100 := by
    apply hinj
    rw [map_mul, map_mul, hb1, hb2]
    ring
  obtain ⟨a, ha⟩ := h evr_100 ⟨blm_100, key⟩
  refine ⟨a, ?_⟩
  have eq_zero_of_rat_mul_integral : algebraMap B K f ≠ 0 := by
    intro h1
    exact h0 (hinj (by rw [h1, map_zero]))
  apply mul_left_cancel₀ eq_zero_of_rat_mul_integral
  rw [← map_mul, ← ha, hb1]
end

section
variable {k : Type} [Field k] [IsAlgClosed k] {Ω : Type} [Field Ω] [Algebra k Ω]
theorem algebraic_independent_of_integral_coordinates (S : BigradedVariableIdeal k) (y : S.ι → Ω) (hy : S.GeneralPosition_1 y) (u : Fin S.n → S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) :
    AlgebraicIndependent k (fun a => aeval y (u a)) := by
  classical
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  let D' : Subalgebra A' Ω := Algebra.adjoin A' (Set.range y)
  have h_loc_16372 : Algebra.IsIntegral A' D' := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hi i)
  let shifted_entry_eq_diagonal_entry : Fin S.n → D' := fun j => ⟨y (.inl j), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have h_loc_9687 : AlgebraicIndependent k (fun j => y (.inl j)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply S.indep
    rw [← hy]
    show aeval y (rename Sum.inl p) = 0
    rw [aeval_rename]; exact hp
  have h_loc_4752 : AlgebraicIndependent k shifted_entry_eq_diagonal_entry := by
    apply AlgebraicIndependent.of_comp ((D'.val).restrictScalars k)
    exact h_loc_9687
  have h1 : Cardinal.mk (Fin S.n) ≤ Algebra.trdeg k D' := h_loc_4752.cardinalMk_le_trdeg
  have pairing_sub_left : FaithfulSMul A' D' := (faithfulSMul_iff_algebraMap_injective A' D').mpr
    (fun a b h => by
      have h' := congrArg (fun z : D' => (z : Ω)) h
      exact Subtype.ext h')
  have h2 : Algebra.trdeg k A' + Algebra.trdeg A' D' = Algebra.trdeg k D' := trdeg_add_eq k A' (A := D')
  have h3 : Algebra.trdeg A' D' = 0 := by
    have : Algebra.IsAlgebraic A' D' := inferInstance
    exact _root_.trdeg_eq_zero
  rw [h3, add_zero] at h2
  let eval_det_mul_det_mem : Fin S.n → A' := fun a => ⟨aeval y (u a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range eval_det_mul_det_mem) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := k) (s := Set.range fun a => aeval y (u a))]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_preimage, eval_det_mul_det_mem]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range eval_det_mul_det_mem)) A' := ⟨fun a => by
    have ha : a ∈ Algebra.adjoin k (Set.range eval_det_mul_det_mem) := htop ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range eval_det_mul_det_mem))⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k eval_det_mul_det_mem (h2 ▸ h1)
  exact hb.1.map' (f := A'.val) Subtype.val_injective

theorem exists_separable_primitive_generator (A K L : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (x : L) (hx : Algebra.adjoin K {x} = ⊤) (hAx : IsIntegral A x) (c : L)
    (hc : IsIntegral A c) :
    Polynomial.aeval x (Polynomial.derivative (minpoly A x)) * c ∈ Algebra.adjoin A {x} := by
  have hD := traceForm_dualSubmodule_adjoin A K hx hAx
  have stable_subspace_of_commuting_span : minpoly K x = (minpoly A x).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hAx
  have has_deriv_at_radial_eval : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) =
      Polynomial.aeval x (Polynomial.derivative (minpoly A x)) := by
    rw [stable_subspace_of_commuting_span, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have eva_108 : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  have h_ne_zero_817 : c ∈ (Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro b hb
    have pri_105 : IsIntegral A b := by
      have h1 := Algebra.IsIntegral.adjoin (R := A) (S := ({x} : Set L)) (by simpa using hAx)
      exact (h1.isIntegral (⟨b, hb⟩ : Algebra.adjoin A {x})).map (Algebra.adjoin A {x}).val
    have hint : IsIntegral A (Algebra.trace K L (c * b)) := Algebra.isIntegral_trace (hc.mul pri_105)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [Algebra.traceForm_apply, ← ha]
    exact ⟨a, by simp [Algebra.algebraMap_eq_smul_one]⟩
  rw [hD] at h_ne_zero_817
  obtain ⟨b, hb, hbc⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp h_ne_zero_817
  rw [← has_deriv_at_radial_eval, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ eva_108, one_mul]
  exact hb
theorem integral_element_mem_adjoin [CharZero k] (s : Set Ω) (hA : IsIntegrallyClosed (Algebra.adjoin k s)) (t c : Ω)
    (ht : IsIntegral (Algebra.adjoin k s) t) (hc : IsIntegral (Algebra.adjoin k s) c)
    (hmem : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k s) {t}) :
    Polynomial.aeval t (Polynomial.derivative (minpoly (Algebra.adjoin k s) t)) * c ∈
      Algebra.adjoin (Algebra.adjoin k s) {t} := by
  have h_loc_6081 := IntermediateField.algebra_adjoin_le_adjoin k s
  have height_ratio_le : ∀ z ∈ IntermediateField.adjoin k s, ∃ r ∈ Algebra.adjoin k s, ∃ q ∈ Algebra.adjoin k s, z = r / q :=
    fun z hz => IntermediateField.mem_adjoin_iff_div.1 hz
  generalize Algebra.adjoin k s = A at *
  generalize IntermediateField.adjoin k s = K at *
  have := hA
  let φ : A →+* K :=
    { toFun := fun a => ⟨a.1, h_loc_6081 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra A K := φ.toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))
  have : IsFractionRing A K := IsFractionRing.of_field A K (fun z => by
    obtain ⟨r, hr, q, hq, hz⟩ := height_ratio_le z.1 z.2
    refine ⟨⟨r, hr⟩, ⟨q, hq⟩, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_div]
    exact hz)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have backward_orbit_weight_2 : IsIntegral K t := ht.tower_top
  let L := IntermediateField.adjoin K {t}
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional backward_orbit_weight_2
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable K L := inferInstance
  let f : L →ₐ[A] Ω := IsScalarTower.toAlgHom A L Ω
  have hf : Function.Injective f := Subtype.val_injective
  let x : L := IntermediateField.AdjoinSimple.gen K t
  have hfx : f x = t := rfl
  have hx : Algebra.adjoin K {x} = ⊤ := (IntermediateField.adjoin.powerBasis backward_orbit_weight_2).adjoin_gen_eq_top
  have hAx : IsIntegral A x := (isIntegral_algHom_iff f hf).1 ht
  let c' : L := ⟨c, hmem⟩
  have hfc : f c' = c := rfl
  have hc' : IsIntegral A c' := (isIntegral_algHom_iff f hf).1 hc
  have key := exists_separable_primitive_generator A K L x hx hAx c' hc'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at key
  obtain ⟨q, hq⟩ := key
  change Polynomial.aeval x q = _ at hq
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨q, ?_⟩
  change Polynomial.aeval t q = _
  have h2 := congrArg f hq
  rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, ← minpoly.algHom_eq f hf x,
    hfx, hfc] at h2
  exact h2

theorem map_alg_equiv_apply (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial (MvPolynomial (Fin m) k)) :
    Polynomial.mapAlgEquiv f p = p.map (f : MvPolynomial (Fin m) k →+* B) := by
  simp [Polynomial.mapAlgEquiv]
theorem option_equiv_pderiv_none (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (P : MvPolynomial (Option (Fin m)) k) :
    ((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) (pderiv none P) =
      Polynomial.derivative (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, ← hp]
    rcases o with _ | i
    · simp [optionEquivLeft_X_none, pderiv_X, mul_comm, add_comm]
    · simp [optionEquivLeft_X_some, pderiv_X, mul_comm]
theorem monic_option_equiv_symm (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial B) (hp : p.Monic) :
    (optionEquivLeft k (Fin m) (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)).symm p)).Monic := by
  rw [AlgEquiv.symm_trans_apply, AlgEquiv.apply_symm_apply]
  have : (Polynomial.mapAlgEquiv f).symm p = p.map (f.symm : B →+* MvPolynomial (Fin m) k) := by
    simp [Polynomial.mapAlgEquiv]
  rw [this]
  exact hp.map _
theorem aeval_option_substitution (S : BigradedVariableIdeal k) (y : S.ι → Ω) (u : Fin S.n → S.R)
    (hind : AlgebraicIndependent k (fun a => aeval y (u a))) (θ : S.R) (P : MvPolynomial (Option (Fin S.n)) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      Polynomial.aeval (aeval y θ) (((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) P) := by
  have h : (aeval y).comp (aeval (fun o => Option.elim o θ u)) =
      ((Polynomial.aeval (aeval y θ)).restrictScalars k).comp
        ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · simp [optionEquivLeft_X_none]
    · have e1 : ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) (X (some a)) =
          Polynomial.C (hind.aevalEquiv (X a)) := by
        rw [AlgEquiv.trans_apply, optionEquivLeft_X_some, map_alg_equiv_apply, Polynomial.map_C]
        rfl
      have e2 := hind.algebraMap_aevalEquiv (X a)
      rw [aeval_X] at e2
      simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
      rw [e1, Polynomial.aeval_C, e2]
  exact congrArg (fun g => g P) h
theorem integral_adjoin_coordinates [CharZero k] (S : BigradedVariableIdeal k) {y : S.ι → Ω} (hy : S.GeneralPosition_1 y) (u : Fin S.n → S.R) (θ : S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i))
    (hθ : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.exists_bounded_conjugate_fields y) : ∃ Δ N, AnalyticLocalSection S.I u θ Δ N := by
  classical
  have hind := algebraic_independent_of_integral_coordinates S y hy u hi
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  have hic : IsIntegrallyClosed A' := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  set e := (optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv) with he
  set t := aeval y θ with h_arg_6956
  have hI : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := by
    intro P; rw [← hy]; exact RingHom.mem_ker
  have hint : ∀ P : S.R, IsIntegral A' (aeval y P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k A' Ω]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hi i)
  have ht : IsIntegral A' t := hint θ
  set m := minpoly A' t with hm
  have h_loc_1208 : e (e.symm m) = m := e.apply_symm_apply m
  refine ⟨aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m)), (e.symm m).degreeOf none,
    ⟨⟨e.symm m, ?_, monic_option_equiv_symm S.n A' hind.aevalEquiv m (minpoly.monic ht), rfl, ?_, by simp⟩, ?_, ?_, ?_⟩⟩
  · rw [← MulEquiv.irreducible_iff e, h_loc_1208]
    exact minpoly.irreducible ht
  · intro P
    rw [hI, aeval_option_substitution S y u hind θ P, minpoly.isIntegrallyClosed_dvd_iff ht]
    have h_loc_17015 := map_dvd_iff e (a := e.symm m) (b := P)
    rw [h_loc_1208] at h_loc_17015
    exact h_loc_17015
  · have hΔ : aeval y (aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m))) =
        Polynomial.aeval t (Polynomial.derivative m) := by
      rw [aeval_option_substitution S y u hind θ, option_equiv_pderiv_none S.n A' hind.aevalEquiv, ← he, h_loc_1208]
    rw [hI, hΔ]
    intro h0
    have hdvd : m ∣ Polynomial.derivative m := minpoly.isIntegrallyClosed_dvd ht h0
    have hpos : 0 < m.natDegree := minpoly.natDegree_pos ht
    have hz : Polynomial.derivative m = 0 :=
      Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (Polynomial.natDegree_derivative_lt hpos.ne')
    have : CharZero A' := charZero_of_injective_algebraMap (algebraMap k A').injective
    have := Polynomial.derivative_eq_zero.mp hz
    omega
  · intro i
    refine ⟨e.symm (minpoly A' (y i)), monic_option_equiv_symm S.n A' hind.aevalEquiv _ (minpoly.monic (hi i)), ?_⟩
    rw [hI, aeval_option_substitution S y u hind (X i), ← he, e.apply_symm_apply, aeval_X]
    exact minpoly.aeval _ _
  · intro i
    have hmem : y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t} := by
      have h1 : y i ∈ S.exists_bounded_conjugate_fields y := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [← hθ] at h1
      have h2 : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮t⟯ ≤
          (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).restrictScalars k := by
        refine sup_le ?_ ?_
        · intro x hx
          exact (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).algebraMap_mem
            (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)))
        · rw [IntermediateField.adjoin_simple_le_iff]
          exact IntermediateField.mem_adjoin_simple_self _ t
      exact h2 h1
    have hd := integral_element_mem_adjoin (Set.range fun a => aeval y (u a)) hic t (y i) ht (hi i) hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨q, hq⟩ := hd
    refine ⟨e.symm q, ?_⟩
    rw [hI, map_sub, map_mul, aeval_X, aeval_option_substitution S y u hind θ, aeval_option_substitution S y u hind θ,
      option_equiv_pderiv_none S.n A' hind.aevalEquiv, ← he, h_loc_1208, e.apply_symm_apply]
    rw [sub_eq_zero]
    exact hq.symm
theorem coeff_weighted_dilation {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R)
    (m : τ →₀ ℕ) : (aeval (fun i => C (c ^ w i) * X i) P).coeff m = c ^ Finsupp.weight w m * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    have height_bound_prod : (n.prod fun i e => (C (c ^ w i) * X i : MvPolynomial τ R) ^ e) =
        C (c ^ Finsupp.weight w n) * monomial n 1 := by
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [monomial_eq, C_1, one_mul, ← map_finsuppProd]
      congr 2
      rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, smul_eq_mul, mul_comm]
    rw [aeval_monomial, height_bound_prod, coeff_monomial, algebraMap_eq, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]

theorem aeval_weighted_scale {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R) (e : ℕ)
    (h : IsWeightedHomogeneous w P e) : aeval (fun i => C (c ^ w i) * X i) P = C (c ^ e) * P := by
  ext m
  rw [coeff_weighted_dilation, coeff_C_mul]
  by_cases hm : P.coeff m = 0
  · simp [hm]
  · rw [h hm]

theorem weighted_homogeneous_of_scaling {τ R : Type} [Field R] [CharZero R] (w : τ → ℕ) (P : MvPolynomial τ R) (e : ℕ)
    (h : aeval (fun i => C ((2 : R) ^ w i) * X i) P = C (2 ^ e) * P) : IsWeightedHomogeneous w P e := by
  intro m hm
  have h1 := congrArg (fun Q : MvPolynomial τ R => Q.coeff m) h
  rw [coeff_weighted_dilation, coeff_C_mul] at h1
  have h2 : (2 : R) ^ Finsupp.weight w m = 2 ^ e := mul_right_cancel₀ hm h1
  have h3 : ((2 ^ Finsupp.weight w m : ℕ) : R) = ((2 ^ e : ℕ) : R) := by push_cast; exact h2
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h3)

theorem aeval_iterate_bind_2 (S : BigradedVariableIdeal k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (P : S.R)
    (y : S.ι → L) : aeval y ((bind₁ S.F)^[l] P) = aeval (S.cont_diff_at_complex_linear_apply^[l] y) P := by
  induction l generalizing P y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih, aeval_bind₁, Function.iterate_succ_apply']
    rfl

theorem homogeneous_iterate_bind (S : DerivationEmbeddingInvariance k) (l : ℕ) (P : S.R) (e : ℕ) (hP : P.IsHomogeneous e) :
    ((bind₁ S.F)^[l] P).IsHomogeneous (S.d ^ l * e) := by
  induction l generalizing P e with
  | zero => simpa using hP
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (bind₁ S.F P).IsHomogeneous (S.d * e) := hP.aeval S.F S.induced_element_map
    have := ih _ _ h1
    rwa [pow_succ, mul_assoc]

theorem integral_iff_mem_valuation_subrings {L : Type} [Field L] [Algebra k L] (A : Subalgebra k L) (x : L) :
    IsIntegral A x ↔ ∀ O : ValuationSubring L, (∀ a ∈ A, a ∈ O) → x ∈ O := by
  have h := iInf_valuationSubring_superset (K := L) (s := (A : Set L))
  have hc : Subring.closure (A : Set L) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have h2 : x ∈ (integralClosure A.toSubring L).toSubring ↔ _ := Iff.of_eq (congrArg (x ∈ ·) h.symm)
  rw [Subring.mem_iInf] at h2
  constructor
  · intro hx O hO
    exact h2.mp hx ⟨O, fun a ha => hO a ha⟩
  · intro H
    exact h2.mpr fun V => H V.1 fun a ha => V.2 ha

theorem integral_left_of_integral_image (S : BigradedVariableIdeal k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (z : S.ι → L) (hz : S.power_series_evaluation_condition z) (h : ∀ a, S.cont_diff_at_complex_linear_apply z (.inl a) ∈ O) : ∀ a, z (.inl a) ∈ O := by
  have hp := S.pole L z O hO hz
  have h1 : sup_coordinate_valuation O (fun i => aeval z (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (h i)
  rw [max_eq_left h1] at hp
  have h2 : max 1 (sup_coordinate_valuation O fun i => z (.inl i)) ≤ 1 := by
    have hle : max 1 (sup_coordinate_valuation O fun i => z (.inl i)) ≤ max 1 (sup_coordinate_valuation O fun i => z (.inl i)) ^ S.d :=
      le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
    rw [← hp] at hle
    exact hle
  intro a
  rw [← O.valuation_le_one_iff]
  exact le_trans (Finset.le_sup (f := fun i => O.valuation (z (.inl i))) (Finset.mem_univ a))
    (le_trans (le_max_right _ _) h2)

theorem integral_left_of_integral_iterate (S : BigradedVariableIdeal k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (l : ℕ) : ∀ y : S.ι → L, S.power_series_evaluation_condition y → (∀ a, (S.cont_diff_at_complex_linear_apply^[l] y) (.inl a) ∈ O) → ∀ a, y (.inl a) ∈ O := by
  induction l with
  | zero => intro y _ h; exact h
  | succ l ih =>
    intro y hy h
    apply integral_left_of_integral_image S O hO y hy
    apply ih (S.cont_diff_at_complex_linear_apply y) hy.cont_diff_at_complex_linear_apply
    intro a
    rw [← Function.iterate_succ_apply]
    exact h a

theorem integral_right_of_integral_left (S : BigradedVariableIdeal k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : S.ι → L) (hy : S.power_series_evaluation_condition y) (h : ∀ a, y (.inl a) ∈ O) (j : Fin S.M) : y (.inr j) ∈ O := by
  let A := Algebra.adjoin k (Set.range fun a => y (.inl a))
  have hint : IsIntegral A (y (.inr j)) := by
    obtain ⟨χ, hm, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →ₐ[k] A := aeval fun a => ⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
    refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have key : (algebraMap A L).comp φ.toRingHom = (aeval (R := k) y).toRingHom.comp (rename Sum.inl).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro a; simp [φ]
    have hx : y (.inr j) = (aeval (R := k) y).toRingHom (X (.inr j)) := by simp
    rw [key, hx, ← Polynomial.hom_eval₂]
    exact RingHom.mem_ker.mp (hy hχ)
  let B : Subalgebra k L := { O.toSubring with algebraMap_mem' := hO }
  have hAB : A ≤ B := Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h a)
  exact (integral_iff_mem_valuation_subrings A _).mp hint O fun a ha => hAB ha

theorem integral_of_iterated_coordinate_bounds (S : BigradedVariableIdeal k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (y : S.ι → L) (hy : S.power_series_evaluation_condition y)
    (O : ValuationSubring L) (hO : Over k O) (h : ∀ a, aeval y ((bind₁ S.F)^[l] (X (.inl a))) ∈ O) :
    ∀ i, y i ∈ O := by
  have h' : ∀ a, (S.cont_diff_at_complex_linear_apply^[l] y) (.inl a) ∈ O := fun a => by
    have := h a
    rwa [aeval_iterate_bind_2, aeval_X] at this
  have hl := integral_left_of_integral_iterate S O hO l y hy h'
  rintro (a | j)
  · exact hl a
  · exact integral_right_of_integral_left S O hO y hy hl j

theorem exists_primitive_linear_combination_1 {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (C : Set F) (hC : C.Infinite) {ι : Type} (y : ι → E) (s : Finset ι) :
    ∃ c : ι → F, (∀ i, c i ∈ C) ∧ F⟮∑ i ∈ s, algebraMap F E (c i) * y i⟯ = adjoin F (y '' s) := by
  classical
  have : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E (Field.exists_primitive_element F E)
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c0, hc0⟩ := hC.nonempty
    exact ⟨fun _ => c0, fun _ => hc0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, h_loc_19548, hc⟩ := ih
    set γ := ∑ i ∈ s, algebraMap F E (c i) * y i with h_arg_3359
    let f : C → IntermediateField F E := fun x => F⟮γ + algebraMap F E (x : F) * y a⟯
    have : Infinite C := hC.to_subtype
    obtain ⟨x, x', eva_108, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have h_loc_19113 : γ + algebraMap F E (x : F) * y a ∈ f x := mem_adjoin_simple_self F _
    have h_loc_6283 : γ + algebraMap F E (x' : F) * y a ∈ f x := by
      rw [heq]; exact mem_adjoin_simple_self F _
    have hya : y a ∈ f x := by
      have hsub := sub_mem h_loc_19113 h_loc_6283
      have e1 : (γ + algebraMap F E (x : F) * y a) - (γ + algebraMap F E (x' : F) * y a) =
          algebraMap F E ((x : F) - x') * y a := by rw [map_sub]; ring
      rw [e1] at hsub
      have hne' : ((x : F) - x') ≠ 0 := sub_ne_zero.mpr fun h => eva_108 (Subtype.ext h)
      have := mul_mem ((f x).algebraMap_mem ((x : F) - x')⁻¹) hsub
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul] at this
    have hγ : γ ∈ f x := by
      have := sub_mem h_loc_19113 (mul_mem ((f x).algebraMap_mem (x : F)) hya)
      simpa using this
    refine ⟨Function.update c a x, fun i => ?_, ?_⟩
    · by_cases h : i = a
      · subst h; simp [x.2]
      · simp [h, h_loc_19548 i]
    · rw [Finset.sum_insert ha, Function.update_self]
      have hs : ∑ i ∈ s, algebraMap F E (Function.update c a (x : F) i) * y i = γ :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      rw [hs, add_comm]
      change f x = _
      apply le_antisymm
      · rw [adjoin_simple_le_iff]
        apply add_mem
        · have : γ ∈ adjoin F (y '' s) := hc ▸ mem_adjoin_simple_self F γ
          exact adjoin.mono F _ _ (Set.image_mono (by simp)) this
        · exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin F _ ⟨a, by simp, rfl⟩)
      · rw [adjoin_le_iff]
        rintro _ ⟨i, hi, rfl⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi
        · exact hya
        · have h1 : y i ∈ adjoin F (y '' s) := subset_adjoin F _ ⟨i, hi, rfl⟩
          rw [← hc] at h1
          exact (adjoin_simple_le_iff.mpr hγ) h1

theorem monic_relation_degree_bound {R : Type} [Field R] [CharZero R] {n : ℕ} (w : Option (Fin n) → ℕ)
    (hw : w none = 1) (χ : MvPolynomial (Option (Fin n)) R) (N : ℕ) (hirr : Irreducible χ)
    (h_monic_17 : (optionEquivLeft R (Fin n) χ).Monic) (exists_weighted_homogeneous_monic_relation : χ.degreeOf none = N)
    (hdvd : χ ∣ aeval (fun o => C ((2 : R) ^ w o) * X o) χ) : IsWeightedHomogeneous w χ N ∧ 0 < N := by
  classical
  set p := optionEquivLeft R (Fin n) χ with hp
  have h_loc_6042 : p.natDegree = N := by rw [hp, natDegree_optionEquivLeft, exists_weighted_homogeneous_monic_relation]
  have h_le_1119 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      rw [h] at h_loc_6042
      have hp1 := h_monic_17.natDegree_eq_zero.mp h_loc_6042
      have h1 : χ = 1 := (optionEquivLeft R (Fin n)).injective (by rw [← hp, hp1, map_one])
      exact hirr.not_isUnit (h1 ▸ isUnit_one)
    · exact h
  set P := aeval (fun o => C ((2 : R) ^ w o) * X o) χ - C ((2 : R) ^ N) * χ with hP
  have h_loc_13041 : χ ∣ P := dvd_sub hdvd (dvd_mul_left _ _)
  have h_loc_16179 : ∀ m : Option (Fin n) →₀ ℕ, N ≤ m none → P.coeff m = 0 := by
    intro m hm
    have e1 : P.coeff m = (2 : R) ^ Finsupp.weight w m * χ.coeff m - 2 ^ N * χ.coeff m := by
      rw [hP, MvPolynomial.coeff_sub, coeff_weighted_dilation, coeff_C_mul]
    by_cases hc : χ.coeff m = 0
    · rw [e1, hc]; ring
    have hmem : m ∈ χ.support := mem_support_iff.mpr hc
    have hle := monomial_le_degreeOf none hmem
    have hmN : m none = N := le_antisymm (exists_weighted_homogeneous_monic_relation ▸ hle) hm
    have e2 : m = (Finsupp.some m).optionElim (m none) := by
      ext o; cases o <;> simp
    have hc' : (p.coeff (m none)).coeff (Finsupp.some m) ≠ 0 := by
      rw [hp, optionEquivLeft_coeff_coeff, ← e2]; exact hc
    rw [hmN, ← h_loc_6042, h_monic_17.coeff_natDegree, coeff_one] at hc'
    have hs : 0 = Finsupp.some m := by
      by_contra h; simp [h] at hc'
    have hwt : Finsupp.weight w m = N := by
      rw [Finsupp.weight_eq_sum, Fintype.sum_option, hmN, hw]
      have : ∀ a : Fin n, m (some a) = 0 := fun a => by
        have := DFunLike.congr_fun hs a
        rw [Finsupp.some_apply] at this
        exact this.symm
      simp [this]
    rw [e1, hwt]; ring
  have hP0 : P = 0 := by
    by_contra eva_108
    obtain ⟨g, hg⟩ := h_loc_13041
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact eva_108 hg
    have h_ne_zero_940 : optionEquivLeft R (Fin n) g ≠ 0 :=
      (map_ne_zero_iff _ (optionEquivLeft R (Fin n)).injective).mpr hg0
    have h1 : (optionEquivLeft R (Fin n) P).natDegree = N + (optionEquivLeft R (Fin n) g).natDegree := by
      rw [hg, map_mul, ← hp, h_monic_17.natDegree_mul' h_ne_zero_940, h_loc_6042]
    have h2 : P.degreeOf none < N := (degreeOf_lt_iff h_le_1119).mpr fun m hm => by
      by_contra h
      exact (mem_support_iff.mp hm) (h_loc_16179 m (not_lt.mp h))
    rw [natDegree_optionEquivLeft] at h1
    omega
  exact ⟨weighted_homogeneous_of_scaling w χ N (sub_eq_zero.mp hP0), h_le_1119⟩

theorem exists_siegel_combination_matrix [CharZero k] (S : DerivationEmbeddingInvariance k) (l : ℕ) : ∃ θ Δ N e,
    AnalyticLocalSection S.I (fun a => (bind₁ S.F)^[l] (X (.inl a))) θ Δ N ∧ Δ.IsHomogeneous e := by
  classical
  obtain ⟨L, _, _, y, hy, htop⟩ := BigradedVariableIdeal.exists_witt_coefficients_of_support_bound S.toBigradedVariableIdeal
  set u : Fin S.n → S.R := fun a => (bind₁ S.F)^[l] (X (.inl a)) with hu
  have h_mem_1067 : S.power_series_evaluation_condition y := le_of_eq hy.symm
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → (∀ a, aeval y (u a) ∈ O) →
      ∀ i, y i ∈ O := fun O h1 h2 => integral_of_iterated_coordinate_bounds S.toBigradedVariableIdeal l y h_mem_1067 O h1 h2
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i) := fun i =>
    (integral_iff_mem_valuation_subrings _ _).mpr fun O hA =>
      hO O (fun c => hA _ (Subalgebra.algebraMap_mem _ c)) (fun a => hA _ (Algebra.subset_adjoin ⟨a, rfl⟩)) i
  set K : IntermediateField k L := IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) with hK
  have h_loc_21171 : ∀ i, IsIntegral K (y i) := fun i =>
    (integral_iff_mem_valuation_subrings K.toSubalgebra (y i)).mpr fun O hA =>
      hO O (fun c => hA _ (K.algebraMap_mem c)) (fun a => hA _ (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩)) i
  have h_ne_104 : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range y) := by
      have h0 : S.exists_bounded_conjugate_fields y = ⊤ := htop
      rw [BigradedVariableIdeal.exists_bounded_conjugate_fields] at h0
      rw [h0]
      trivial
    have hle : IntermediateField.adjoin k (Set.range y) ≤
        (IntermediateField.adjoin K (Set.range y)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin K _ hz
    exact hle hx
  have : FiniteDimensional K L := by
    have h0 := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range y)
      (fun x ⟨i, hi'⟩ => hi' ▸ h_loc_21171 i)
    rw [h_ne_104] at h0
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable K L := inferInstance
  have : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨c, h_loc_19548, hc⟩ := exists_primitive_linear_combination_1 (F := K) (E := L) (Set.range (algebraMap k K))
    (Set.infinite_range_of_injective (algebraMap k K).injective) y Finset.univ
  choose c0 hc0 using h_loc_19548
  set θ : S.R := ∑ i, C (c0 i) * X i with h_arg_9025
  have h_loc_9721 : aeval y θ = ∑ i, algebraMap K L (c i) * y i := by
    rw [h_arg_9025, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_X, ← hc0 i]
    rfl
  have hθ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.exists_bounded_conjugate_fields y := by
    have h1 : K⟮aeval y θ⟯ = ⊤ := by rw [h_loc_9721, hc, Finset.coe_univ, Set.image_univ, h_ne_104]
    have h2 := congrArg (IntermediateField.restrictScalars k) h1
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
      IntermediateField.adjoin_union, IntermediateField.adjoin_self] at h2
    rw [h2]
    exact htop.symm
  obtain ⟨Δ, N, hch⟩ := integral_adjoin_coordinates S.toBigradedVariableIdeal hy u θ hi hθ
  obtain ⟨χ, hirr, h_monic_17, exists_weighted_homogeneous_monic_relation, height_ratio_le, hΔ⟩ := hch.out
  set ev : Option (Fin S.n) → S.R := fun o => Option.elim o θ u with exi_115
  set Δ' := aeval ev (pderiv none χ) with h_loc_21985
  have h_loc_9530 : AnalyticLocalSection S.I u θ Δ' N := by
    refine ⟨⟨χ, hirr, h_monic_17, exists_weighted_homogeneous_monic_relation, height_ratio_le, by rw [sub_self]; exact S.I.zero_mem⟩, ?_, hch.int, ?_⟩
    · intro h
      apply hch.ne
      have h0 := S.I.add_mem hΔ h
      rwa [sub_add_cancel] at h0
    · intro i
      obtain ⟨Q, hQ⟩ := hch.exists_valuation_extension_adjoin i
      refine ⟨Q, ?_⟩
      have h0 := S.I.sub_mem hQ (S.I.mul_mem_right (X i) hΔ)
      convert h0 using 1
      ring
  set D := S.d ^ l with hD
  have h_loc_5006 : θ.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have h_loc_16036 : ∀ a, (u a).IsHomogeneous D := fun a => by
    simpa using homogeneous_iterate_bind S l (X (.inl a)) 1 (isHomogeneous_X _ _)
  let sc : S.ι → S.R := fun i => C ((2 : k) ^ (1 : S.ι → ℕ) i) * X i
  let w : Option (Fin S.n) → ℕ := fun o => Option.elim o 1 (fun _ => D)
  let sg : Option (Fin S.n) → MvPolynomial (Option (Fin S.n)) k := fun o => C ((2 : k) ^ w o) * X o
  have hcomm : ∀ Q : MvPolynomial (Option (Fin S.n)) k,
      aeval (R := k) sc (aeval (R := k) ev Q) = aeval (R := k) ev (aeval (R := k) sg Q) := by
    intro Q
    have h0 : (aeval (R := k) sc).comp (aeval (R := k) ev) = (aeval (R := k) ev).comp (aeval (R := k) sg) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, aeval_X, sg, map_mul, aeval_C, algebraMap_eq]
      cases o with
      | none => exact aeval_weighted_scale 1 2 θ 1 h_loc_5006
      | some a => exact aeval_weighted_scale 1 2 (u a) D (h_loc_16036 a)
    exact DFunLike.congr_fun h0 Q
  have h_mem_2399 : ∀ P ∈ S.I, aeval sc P ∈ S.I := by
    intro P hP
    rw [← sum_homogeneousComponent P, map_sum]
    refine sum_mem fun j _ => ?_
    rw [aeval_weighted_scale 1 2 _ j (homogeneousComponent_isHomogeneous j P)]
    exact Ideal.mul_mem_left _ _ (S.hom P hP j)
  have hdvd : χ ∣ aeval sg χ := by
    apply (height_ratio_le _).mp
    have h0 := h_mem_2399 _ ((height_ratio_le χ).mpr dvd_rfl)
    rw [hcomm] at h0
    exact h0
  obtain ⟨h_arg_443, h_le_1119⟩ := monic_relation_degree_bound w rfl χ N hirr h_monic_17 exists_weighted_homogeneous_monic_relation hdvd
  have h_diff_78 : IsWeightedHomogeneous w (pderiv none χ) (N - 1) := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 : χ.coeff (m + Finsupp.single none 1) ≠ 0 := left_ne_zero_of_mul hm
    have h2 := h_arg_443 h1
    have hw1 : w none = 1 := rfl
    rw [map_add, Finsupp.weight_single, hw1, smul_eq_mul, mul_one] at h2
    omega
  have module_condition_of_valuation_and_aut : aeval sg (pderiv none χ) = C ((2 : k) ^ (N - 1)) * pderiv none χ :=
    aeval_weighted_scale w 2 _ _ h_diff_78
  refine ⟨θ, Δ', N, N - 1, h_loc_9530, ?_⟩
  apply weighted_homogeneous_of_scaling 1 Δ' (N - 1)
  show aeval (R := k) sc (aeval (R := k) ev (pderiv none χ)) = _
  rw [hcomm, module_condition_of_valuation_and_aut, map_mul, aeval_C, algebraMap_eq]
theorem exists_valuation_factorization [CharZero k] (S : BigradedVariableIdeal k) {D} (h : S.is_metric_interpolant D) : ∃ (u : Fin S.n → S.R) (θ Δ : S.R) (N : ℕ),
    AnalyticLocalSection S.I u θ Δ N ∧ Δ ∉ D := by
  classical
  obtain ⟨Ω, _, _, _, y, hy⟩ := ValuedFieldExtensions_6.D.exi_109 S.prime
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨O, hc⟩ := ValuedFieldExtensions_6.D.exists_maximal_ideal_of_valuation y h.1 (hy.le.trans h.2.1)
  obtain ⟨u, θ, hi, hu⟩ := exists_integral_normalization_generators S h hy hc
  have hm : ∀ P : S.R, aeval y P ∈ S.exists_bounded_conjugate_fields y := fun P =>
    aeval_mem_subring_of_coeff_mem (S.exists_bounded_conjugate_fields y).toSubring (fun i => subset_adjoin k _ ⟨i, rfl⟩) fun _ => (S.exists_bounded_conjugate_fields y).algebraMap_mem _
  obtain ⟨Δ, N, hΔ⟩ := integral_adjoin_coordinates S hy u θ hi (le_antisymm
    (sup_le (adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hm _)) (adjoin_simple_le_iff.2 (hm _))) (adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      generalize hE : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = E
      have h1 : ∀ a, aeval y (u a) ∈ E := fun a => (le_sup_left.trans hE.le) (subset_adjoin k _ ⟨a, rfl⟩)
      have h2 : aeval y θ ∈ E := (le_sup_right.trans hE.le) (mem_adjoin_simple_self k _)
      have h3 : IsAlgebraic E (y i) := IsAlgebraic.tower_top_of_subalgebra_le (B := E.toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h1 a)) (hi i).isAlgebraic
      obtain ⟨c, e⟩ := C.exists_base_coordinates_of_galois_stable_line (y i) h3 fun τ => by
        have h4 : ∀ P : S.R, aeval y P ∈ E → aeval (τ ∘ y) P = aeval y P := fun P hP =>
          (spanning_family_vanishing_criterion.aeval_comp_alg_hom (τ.restrictScalars k : Ω →ₐ[k] Ω) y P).trans (τ.commutes ⟨_, hP⟩)
        exact congrFun (hu (τ ∘ y) (hy.symm.trans (annihilator_comp_embedding (τ.restrictScalars k : Ω →ₐ[k] Ω) y).symm).le
          (fun a => h4 _ (h1 a)) (by simp [h4 _ h2])) i
      exact e ▸ c.2)))
  refine ⟨u, θ, Δ, N, hΔ, fun hD => ?_⟩
  obtain ⟨χ, -, h1, -, h2, h3⟩ := hΔ.out
  have h4 : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P := fun P =>
    (comp_aeval_apply _ _ P).trans (by congr 2; ext (_ | a) <;> rfl)
  have h5 := h1.map (aeval fun a => aeval y (u a) : _ →ₐ[k] Ω).toRingHom
  have abv_100 : aeval y Δ = _ := (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hy.ge h3))).trans ((h4 _).trans
    ((option_polynomial_eval_formula _ _ χ).2.trans ((IsAlgClosed.splits _).eval_root_derivative h5 ((Polynomial.mem_roots h5.ne_zero).2
      ((option_polynomial_eval_formula _ _ χ).1.symm.trans ((h4 χ).symm.trans (hy.ge ((h2 χ).2 dvd_rfl))))))))
  have h7 := (hc.2.2 Δ).1 hD
  rw [abv_100, map_multiset_prod] at h7
  refine h7.not_ge (Multiset.one_le_prod_of_one_le fun b hb => ?_)
  obtain ⟨_, hb', rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb'
  refine not_lt.1 fun hlt => hΔ.ne (hy.le (abv_100.trans (Multiset.prod_eq_zero ?_)))
  suffices aeval y θ - r = 0 from this ▸ hb'
  have h_loc_9582 := (option_polynomial_eval_formula _ r χ).1.trans (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_mem_erase hr))
  obtain ⟨ξ, hξ⟩ := exists_hom_from_aeval_range (k := k) (y := fun o => Option.elim o (aeval y θ) fun a => aeval y (u a))
    (z := fun o => Option.elim o r fun a => aeval y (u a)) fun P hP => by
      obtain ⟨Q, rfl⟩ := (h2 P).1 (hy.le ((h4 P).trans hP))
      exact (map_mul _ _ _).trans (mul_eq_zero_of_left h_loc_9582 _)
  obtain ⟨O₁, hO, φ, h_loc_102, -⟩ := exists_residue_map _ ξ
  have hlo_156 : ∀ (a : Ω) (P : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P = a → ∃ h : a ∈ O₁,
      φ ⟨a, h⟩ = aeval (fun o => Option.elim o r fun a => aeval y (u a)) P := by
    rintro _ P rfl
    exact ⟨hO ⟨P, rfl⟩, (h_loc_102 ⟨_, P, rfl⟩).trans (hξ P)⟩
  have h_loc_5274 : ∀ i, y i ∈ O₁ := fun i => integral_elem_mem_valuation_subring O₁ _
    (spanning_family_vanishing_criterion.aeval_mem_of_integral_coeffs (fun c => (hlo_156 _ _ (aeval_C _ c)).1) fun a => (hlo_156 _ _ (aeval_X _ (some a))).1) (integral_aeval_of_integral_adjoin _ (hi i))
  have h12 : ∀ (P : S.R) (Q : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) Q = aeval y P →
      aeval (fun i => φ ⟨y i, h_loc_5274 i⟩) P = aeval (fun o => Option.elim o r fun a => aeval y (u a)) Q := fun P Q e => by
    obtain ⟨c, e'⟩ := aeval_pair_mem_subring (O₁.subtype.prod φ).range (y := y) (fun i => ⟨⟨y i, h_loc_5274 i⟩, rfl⟩) (P := P) fun α =>
      ⟨⟨_, (hlo_156 _ _ (aeval_C _ (P.coeff α))).1⟩, Prod.ext rfl ((hlo_156 _ _ (aeval_C _ (P.coeff α))).2.trans (aeval_C _ _))⟩
    exact (congrArg Prod.snd e').symm.trans ((congrArg φ (Subtype.ext (congrArg Prod.fst e'))).trans (hlo_156 _ _ e).2)
  have h13 : aeval (fun i => φ ⟨y i, h_loc_5274 i⟩) θ = r := (h12 θ _ (aeval_X _ none)).trans (aeval_X _ none)
  rw [← h13, hu _ (fun P hP => (h12 P 0 ((map_zero _).trans (hy.ge hP).symm)).trans (map_zero _))
    (fun a => (h12 _ _ (aeval_X _ (some a))).trans (aeval_X _ _)) (by rwa [h13]), sub_self]
theorem integral_of_compatible_algebra_maps {R₁ R₂ L : Type} [CommRing R₁] [CommRing R₂] [CommRing L] [Algebra R₁ L]
    [Algebra R₂ L] (φ : R₁ →+* R₂) (hφ : ∀ r, algebraMap R₂ L (φ r) = algebraMap R₁ L r) {x : L}
    (hx : IsIntegral R₁ x) : IsIntegral R₂ x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map φ, hm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap R₂ L).comp φ = algebraMap R₁ L := RingHom.ext hφ
  rw [this]; exact hp

theorem integral_aeval_over_left_coordinates (S : BigradedVariableIdeal k) (L : Type) [CommRing L] [Algebra k L] (z : S.ι → L)
    (hz : ∀ P ∈ S.I, aeval z P = 0) (P : S.R) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (aeval z P) := by
  set C := Algebra.adjoin k (Set.range fun i => z (Sum.inl i)) with hC
  have hgen : ∀ i, IsIntegral C (z i) := by
    intro i
    rcases i with i | j
    · exact isIntegral_algebraMap (R := C) (A := L) (x := ⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →+* C :=
        (aeval fun i => (⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : C)).toRingHom
      refine ⟨χ.map φ, hm.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hc : (algebraMap C L).comp φ = (aeval (R := k) z).toRingHom.comp
          (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; simp [φ]
      have hx : z (Sum.inr j) = (aeval (R := k) z).toRingHom (X (Sum.inr j)) := by simp
      rw [hc, hx, ← Polynomial.hom_eval₂]
      exact hz _ hχ
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k C L]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hgen i)


theorem aeval_mem_valuation_subring_of_forall_mem {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ place_valuation_subring v) (P : MvPolynomial σ k) : aeval s P ∈ place_valuation_subring v := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using algebra_map_mem_of_abs_le_one v a
  | add p q hp hq => simpa using (place_valuation_subring v).add_mem _ _ hp hq
  | mul_X p i hp => simpa using (place_valuation_subring v).mul_mem _ _ hp (hs i)

theorem residue_value_of_mem {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (x : K) (hx : x ∈ place_valuation_subring v) :
    dist_le_of_rare_residue_error v x = IsLocalRing.residue (place_valuation_subring v) ⟨x, hx⟩ := by
  simp [dist_le_of_rare_residue_error, hx]

theorem residue_aeval_10 {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ place_valuation_subring v) (P : MvPolynomial σ k) :
    aeval (fun i => dist_le_of_rare_residue_error v (s i)) P = dist_le_of_rare_residue_error v (aeval s P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, residue_value_of_mem v _ (algebra_map_mem_of_abs_le_one v a)]
    rfl
  | add p q hp hq =>
    have hmp := aeval_mem_valuation_subring_of_forall_mem v s hs p
    have parabolic_lie_automorphism_iff_real := aeval_mem_valuation_subring_of_forall_mem v s hs q
    rw [map_add, map_add, hp, hq, residue_value_of_mem v _ hmp, residue_value_of_mem v _ parabolic_lie_automorphism_iff_real,
      residue_value_of_mem v _ ((place_valuation_subring v).add_mem _ _ hmp parabolic_lie_automorphism_iff_real), ← map_add]
    rfl
  | mul_X p i hp =>
    have hmp := aeval_mem_valuation_subring_of_forall_mem v s hs p
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, residue_value_of_mem v _ hmp,
      residue_value_of_mem v _ (hs i),
      residue_value_of_mem v _ ((place_valuation_subring v).mul_mem _ _ hmp (hs i)), ← map_mul]
    rfl


theorem valuation_subring_lt_one_iff_1 {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (x : K) :
    (place_valuation_subring v).valuation x < 1 ↔ v.val x < 1 :=
  ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem valuation_eq_one_of_residue_ne_zero {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (x : place_valuation_subring v)
    (h : IsLocalRing.residue (place_valuation_subring v) x ≠ 0) : v.val (x : K) = 1 := by
  have hx : v.val (x : K) ≤ 1 := x.2
  refine le_antisymm hx (not_lt.1 fun hlt => h ?_)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : place_valuation_subring v) : K) * ((u⁻¹ : (place_valuation_subring v)ˣ) : place_valuation_subring v) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have h2 : v.val (((u⁻¹ : (place_valuation_subring v)ˣ) : place_valuation_subring v) : K) ≤ 1 := ((u⁻¹ : (place_valuation_subring v)ˣ) : place_valuation_subring v).2
  have h3 := congrArg v.val h1
  rw [map_mul, map_one] at h3
  have : v.val ((u : place_valuation_subring v) : K) * v.val (((u⁻¹ : (place_valuation_subring v)ˣ) : place_valuation_subring v) : K) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem algebraic_independent_uniformizer_lifts {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) {ι : Type} (x : ι → place_valuation_subring v)
    (hx : AlgebraicIndependent k fun i => IsLocalRing.residue (place_valuation_subring v) (x i)) :
    AlgebraicIndependent k fun o : Option ι => o.elim v.eventually_norm_sub_fderiv_le_second_variable fun i => (x i : K) := by
  let φ : MvPolynomial ι k →+* place_valuation_subring v := eval₂Hom ((algebraMap k K).codRestrict (place_valuation_subring v) (algebra_map_mem_of_abs_le_one v)) x
  have hA : ∀ Q : MvPolynomial ι k, ((φ Q : place_valuation_subring v) : K) = aeval (fun i => (x i : K)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
    | mul_X p i hp =>
      rw [map_mul, map_mul, ← hp, aeval_X]
      exact congrArg₂ (· * ·) rfl (by simp [φ])
  have hB : ∀ Q : MvPolynomial ι k, IsLocalRing.residue (place_valuation_subring v) (φ Q) =
      aeval (fun i => IsLocalRing.residue (place_valuation_subring v) (x i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [φ, coe_eval₂Hom, eval₂_C, aeval_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, φ, eval₂Hom_X', aeval_X]
  have hC : ∀ y ∈ Algebra.adjoin k (Set.range fun i => (x i : K)), v.val y ≤ 1 ∧ (y ≠ 0 → v.val y = 1) := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hA Q]
    refine ⟨(φ Q).2, fun eva_108 => valuation_eq_one_of_residue_ne_zero v _ fun h0 => eva_108 ?_⟩
    rw [hB] at h0
    rw [algebraicIndependent_iff.1 hx Q h0, map_zero]; rfl
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun Q hQ => ?_, ?_⟩
  · apply algebraicIndependent_iff.1 hx Q
    rw [← hB, ← hA] at *
    have : φ Q = 0 := Subtype.ext hQ
    rw [this, map_zero]
  rw [transcendental_iff]
  have hu : v.val v.eventually_norm_sub_fderiv_le_second_variable < 1 := by
    rw [v.valuation_gap_value, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hD : ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      v.val (Polynomial.aeval v.eventually_norm_sub_fderiv_le_second_variable p) ≤ 1 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]
    exact mul_le_one' (hC _ (p.coeff i).2).1 (pow_le_one' hu.le _)
  have key : ∀ n, ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      p.natDegree = n → Polynomial.aeval v.eventually_norm_sub_fderiv_le_second_variable p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp
    by_contra eva_108
    have e := Polynomial.divX_mul_X_add p
    have hp' : Polynomial.aeval v.eventually_norm_sub_fderiv_le_second_variable p =
        Polynomial.aeval v.eventually_norm_sub_fderiv_le_second_variable p.divX * v.eventually_norm_sub_fderiv_le_second_variable + ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
      conv_lhs => rw [← e]
      simp
    by_cases hc : p.coeff 0 = 0
    · have h0 : Polynomial.aeval v.eventually_norm_sub_fderiv_le_second_variable p.divX = 0 := by
        rw [hp', hc] at hp
        simpa [v.valuation_gap_ne_zero] using hp
      have exists_weighted_homogeneous_monic_relation : p.natDegree ≠ 0 := fun h =>
        eva_108 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      have h2 := ih (p.natDegree - 1) (by omega) p.divX
        Polynomial.natDegree_divX_eq_natDegree_tsub_one h0
      apply eva_108
      rw [← e, h2, hc]
      simp
    · have h_ne_zero_207 : ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) ≠ 0 :=
        fun h => hc (by exact_mod_cast h)
      have h1 := (hC _ (p.coeff 0).2).2 h_ne_zero_207
      have hlt : v.val (Polynomial.aeval v.eventually_norm_sub_fderiv_le_second_variable p.divX * v.eventually_norm_sub_fderiv_le_second_variable) <
          v.val ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
        rw [h1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hD _)) hu
      have h3 := congrArg v.val hp
      rw [hp', add_comm, v.val.map_add_eq_of_lt_left hlt, h1, map_zero] at h3
      exact one_ne_zero h3
  exact fun p hp => key _ p rfl hp

theorem residue_trdeg_succ_le_1 {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) : Algebra.trdeg k (BasedComparisonFamily v) + 1 ≤ Algebra.trdeg k K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (BasedComparisonFamily v)
  have hsurj : ∀ r : BasedComparisonFamily v, ∃ y : place_valuation_subring v, IsLocalRing.residue (place_valuation_subring v) y = r :=
    IsLocalRing.residue_surjective
  choose x hx using hsurj
  have hi : AlgebraicIndependent k fun i : s => IsLocalRing.residue (place_valuation_subring v) (x i) := by
    have e : (fun i : s => IsLocalRing.residue (place_valuation_subring v) (x i)) = ((↑) : s → BasedComparisonFamily v) := funext fun i => hx i
    rw [e]; exact hs.1
  have h := (algebraic_independent_uniformizer_lifts v (fun i : s => x i) hi).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h
  exact h
theorem residue_eq_zero_iff_7 {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (x : K) (hx : x ∈ place_valuation_subring v) :
    dist_le_of_rare_residue_error v x = 0 ↔ v.val x < 1 := by
  rw [residue_value_of_mem v x hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact valuation_subring_lt_one_iff_1 v x

open IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_quotient_ker_aeval {ι R : Type} [Field R] [Algebra k R] (f : ι → R) :
    Algebra.trdeg k (adjoin k (Set.range f)) =
      Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (aeval f : MvPolynomial ι k →ₐ[k] R)) := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range f)) k (Algebra.adjoin k (Set.range f))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range f)) (A := adjoin k (Set.range f)), add_zero] at h1
  rw [← h1, ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial ι k →ₐ[k] R)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq]

theorem trdeg_coordinate_ring (S : BigradedVariableIdeal k) [S.I.IsPrime] : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  set z : S.ι → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X i) with hz
  have exi_115 : ∀ P : S.R, aeval z P = Ideal.Quotient.mk S.I P := by
    intro P
    have : (aeval z : S.R →ₐ[k] S.R ⧸ S.I) = Ideal.Quotient.mkₐ k S.I := by
      apply MvPolynomial.algHom_ext; intro i; simp [z]
    rw [this]; rfl
  have hind : AlgebraicIndependent k fun i : Fin S.n => z (Sum.inl i) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← exi_115, aeval_rename]
    exact hP
  have hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← exi_115]
    exact integral_aeval_over_left_coordinates S _ z (fun P hP => by rw [exi_115]; exact Ideal.Quotient.eq_zero_iff_mem.2 hP) P
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) :=
    Algebra.IsIntegral.isAlgebraic
  apply le_antisymm
  · calc Algebra.trdeg k (S.R ⧸ S.I) ≤ Cardinal.mk (Set.range fun i : Fin S.n => z (Sum.inl i)) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
      _ ≤ Cardinal.mk (Fin S.n) := Cardinal.mk_range_le
      _ = S.n := Cardinal.mk_fin _
  · have := hind.cardinalMk_le_trdeg
    simpa using this

theorem trdeg_coordinate_fraction_field (S : BigradedVariableIdeal k) [S.I.IsPrime] :
    Algebra.trdeg k (FractionRing (S.R ⧸ S.I)) = S.n := by
  have : Algebra.IsAlgebraic (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : FaithfulSMul k (S.R ⧸ S.I) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have : FaithfulSMul (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have h := trdeg_add_eq (A := FractionRing (S.R ⧸ S.I)) k (S.R ⧸ S.I)
  rw [trdeg_eq_zero (R := S.R ⧸ S.I) (A := FractionRing (S.R ⧸ S.I)), add_zero, trdeg_coordinate_ring] at h
  exact h.symm

theorem order_nonneg_of_integral_1 {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (B : Subalgebra k K)
    (hB : ∀ b ∈ B, v.domain_vector_condition b 0) (x : K) (hx : IsIntegral B x) : v.domain_vector_condition x 0 := by
  have hle : ∀ b ∈ B, b ∈ v.val.integer := fun b hb => v.domain_zero_iff_valuation_le_one.1 (hB b hb)
  let φ : B →+* v.val.integer :=
    { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hx' : IsIntegral v.val.integer x := integral_of_compatible_algebra_maps φ (fun _ => rfl) hx
  exact v.domain_zero_iff_valuation_le_one.2 ((Valuation.integer.integers v.val).mem_of_integral hx')

theorem aeval_quotient_fraction_ring (S : BigradedVariableIdeal k) [S.I.IsPrime] (P : S.R) :
    aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
  have : (aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) :
      S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
      (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [this]; rfl

theorem extension_over_left_coordinates (S : BigradedVariableIdeal k) [S.I.IsPrime] :
    FiniteDimensional (adjoin k (Set.range fun i : Fin S.n =>
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))))
      (FractionRing (S.R ⧸ S.I)) := by
  set K := FractionRing (S.R ⧸ S.I)
  set y : S.ι → K := fun i => algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I (X i)) with hy
  have exi_115 : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I P) :=
    aeval_quotient_fraction_ring S
  set E := adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) with hE
  have hint : ∀ i, IsIntegral E (y i) := by
    intro i
    have h0 := integral_aeval_over_left_coordinates S K y
      (fun P hP => by rw [exi_115, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]) (X i)
    rw [aeval_X] at h0
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)), b ∈ E := fun b hb =>
      algebra_adjoin_le_adjoin k _ hb
    let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) →+* E :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact integral_of_compatible_algebra_maps φ (fun _ => rfl) h0
  have hmem : ∀ P : S.R, aeval y P ∈ adjoin E (Set.range y) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k E K]
      exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have htop : adjoin E (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S.R ⧸ S.I) x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← exi_115, ← exi_115]
    exact div_mem (hmem P) (hmem Q)
  have hfd : FiniteDimensional E (adjoin E (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact hint i)
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := E) (E := K)).toLinearEquiv.finiteDimensional

theorem cancel_mod_coordinate_ideal (S : BigradedVariableIdeal k) {f g : S.R} (h : ∀ D, S.is_metric_interpolant D → f ∈ D → g ∉ D) (a r : S.R)
    (K : Type) [Field K] [Algebra k K] (y : S.ι → K) (hI : ∀ P ∈ S.I, aeval y P = 0)
    (trace_bound_of_entry_bounds : Algebra.trdeg k K = S.n) (hr : g * a - r * f ∈ S.I) (eq_zero_of_rat_mul_integral : aeval y f ≠ 0) (v : Place_1 k K)
    (wed_100 : place_condition (fun i => y (Sum.inl i)) v) : v.domain_vector_condition (aeval y a / aeval y f) 0 := by
  have hyv : ∀ i, v.domain_vector_condition (y i) 0 := by
    intro i
    have h0 := integral_aeval_over_left_coordinates S K y hI (X i)
    rw [aeval_X] at h0
    refine order_nonneg_of_integral_1 v _ (fun b hb => ?_) _ h0
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨Q, rfl⟩ := hb
    exact Place_1.domain_vector_condition.aeval (fun j => wed_100.1 j) Q
  have h_loc_22316 : ∀ P : S.R, v.domain_vector_condition (aeval y P) 0 := fun P => Place_1.domain_vector_condition.aeval hyv P
  have hmem : ∀ i, y i ∈ place_valuation_subring v := fun i =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.domain_zero_iff_valuation_le_one.1 (hyv i))
  have hP : ∀ P, aeval y P ∈ place_valuation_subring v := aeval_mem_valuation_subring_of_forall_mem v y hmem
  set z : S.ι → BasedComparisonFamily v := fun i => dist_le_of_rare_residue_error v (y i) with hz
  set D := RingHom.ker (aeval z : S.R →ₐ[k] BasedComparisonFamily v) with h_arg_1973
  have hD : ∀ P, P ∈ D ↔ v.val (aeval y P) < 1 := by
    intro P
    rw [RingHom.mem_ker]
    have := residue_aeval_10 v y hmem P
    rw [← residue_eq_zero_iff_7 v _ (hP P), ← this]
  have hDiv : S.is_metric_interpolant D := by
    refine ⟨RingHom.ker_isPrime _, fun P h_mem_2304 => (hD P).2 ?_, ?_⟩
    · rw [hI P h_mem_2304, map_zero]; exact zero_lt_one
    have height_linear_forms_le : Algebra.trdeg k (S.R ⧸ D) ≤ Algebra.trdeg k (BasedComparisonFamily v) :=
      trdeg_le_of_injective (Ideal.kerLiftAlg (aeval z : S.R →ₐ[k] BasedComparisonFamily v)) (Ideal.kerLiftAlg_injective _)
    have hres := residue_trdeg_succ_le_1 v
    have hT := wed_100.2
    have hQ : D.comap (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R) =
        RingHom.ker (aeval (fun i => dist_le_of_rare_residue_error v (y (Sum.inl i))) : MvPolynomial (Fin S.n) k →ₐ[k] BasedComparisonFamily v) := by
      ext P
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
      rfl
    have hei_109 : trdeg_of_independent_coordinate_polynomials k (Set.range fun i => dist_le_of_rare_residue_error v (y (Sum.inl i))) ≤ Algebra.trdeg k (S.R ⧸ D) := by
      unfold trdeg_of_independent_coordinate_polynomials
      rw [trdeg_quotient_ker_aeval, ← hQ]
      exact trdeg_le_of_injective (Ideal.quotientMapₐ D (rename Sum.inl) le_rfl)
        (Ideal.quotientMap_injective' (H := le_rfl) le_rfl)
    rw [← trace_bound_of_entry_bounds]
    apply le_antisymm
    · exact (add_le_add height_linear_forms_le le_rfl).trans hres
    · rw [← hT]; exact add_le_add hei_109 le_rfl
  have hrel : aeval y g * aeval y a = aeval y r * aeval y f := by
    have := hI _ hr
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  rw [v.domain_zero_iff_valuation_le_one]
  by_cases hlt : v.val (aeval y f) < 1
  · have h_loc_4093 : f ∈ D := (hD f).2 hlt
    have hg : ¬ v.val (aeval y g) < 1 := fun hh => h D hDiv h_loc_4093 ((hD g).2 hh)
    have hg1 : v.val (aeval y g) = 1 := le_antisymm (v.domain_zero_iff_valuation_le_one.1 (h_loc_22316 g)) (not_lt.1 hg)
    have hg0 : aeval y g ≠ 0 := by
      intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
    have he : aeval y a / aeval y f = aeval y r / aeval y g := by
      rw [div_eq_div_iff eq_zero_of_rat_mul_integral hg0]; linear_combination hrel
    rw [he, map_div₀, hg1, div_one]
    exact v.domain_zero_iff_valuation_le_one.1 (h_loc_22316 r)
  · have hf1 : v.val (aeval y f) = 1 := le_antisymm (v.domain_zero_iff_valuation_le_one.1 (h_loc_22316 f)) (not_lt.1 hlt)
    rw [map_div₀, hf1, div_one]
    exact v.domain_zero_iff_valuation_le_one.1 (h_loc_22316 a)
theorem mem_sup_span_of_mul_mem (S : BigradedVariableIdeal k) {f g : S.R} (hf : f ∉ S.I) (h : ∀ D, S.is_metric_interpolant D → f ∈ D → g ∉ D) (a : S.R)
    (ha : g * a ∈ S.I ⊔ Ideal.span {f}) : a ∈ S.I ⊔ Ideal.span {f} := by
  have : S.I.IsPrime := S.prime
  obtain ⟨i₀, hi₀, z₀, hz₀, hsum⟩ := Submodule.mem_sup.1 ha
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz₀
  have hr : g * a - r * f ∈ S.I := by rw [← hsum]; simpa using hi₀
  have exi_115 := aeval_quotient_fraction_ring S
  have house_zero_2 : ∀ P, aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X i))) P = 0 ↔ P ∈ S.I := by
    intro P
    rw [exi_115, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hfd := extension_over_left_coordinates S
  have eq_zero_of_rat_mul_integral := fun h0 => hf ((house_zero_2 f).1 h0)
  have hc := integral_of_place_condition (k := k) (fun i : Fin S.n => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X (Sum.inl i)))) (fun v wed_100 => cancel_mod_coordinate_ideal S h a r _ _
      (fun P hP => (house_zero_2 P).2 hP) (trdeg_coordinate_fraction_field S) hr eq_zero_of_rat_mul_integral v wed_100)
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)))
    (IsFractionRing.injective _ _)
  have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))),
      b ∈ (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range := by
    intro b hb
    refine Algebra.adjoin_le ?_ hb
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))) →+* S.R ⧸ S.I :=
    e.symm.toRingHom.comp
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
  have key : ∀ w : (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range,
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) = (w : FractionRing (S.R ⧸ S.I)) := by
    intro w
    have h2 : ((e (e.symm w)) : FractionRing (S.R ⧸ S.I)) =
        algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hφ : ∀ b, algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (φ b) = (b : FractionRing (S.R ⧸ S.I)) :=
    fun b => key ⟨b, hle b b.2⟩
  have h_loc_24499 := integral_of_compatible_algebra_maps φ hφ hc
  have hn : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  obtain ⟨q, hq⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (S.R ⧸ S.I))).1 h_loc_24499
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← exi_115, eq_div_iff eq_zero_of_rat_mul_integral] at hq
  have hQ : a - Q * f ∈ S.I := by
    rw [← house_zero_2, map_sub, map_mul, hq, sub_self]
  exact Submodule.mem_sup.2 ⟨a - Q * f, hQ, Q * f, Ideal.mem_span_singleton'.2 ⟨Q, rfl⟩, by ring⟩

theorem derivation_aeval_eq_sum_pderiv_mul_2 {K : Type} [Field K] [Algebra k K] {n : ℕ} (D : Derivation k K K) (s : Fin n → K)
    (P : MvPolynomial (Fin n) k) : D (aeval s P) = ∑ b, aeval s (pderiv b P) * D (s b) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Derivation.leibniz, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [apply_ite (aeval s), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    apply Finset.sum_congr rfl; intros; ring

theorem total_degree_pderiv_add_one_le_1 {n : ℕ} (β : MvPolynomial (Fin n) k) (a : Fin n) (h : pderiv a β ≠ 0) :
    (pderiv a β).totalDegree + 1 ≤ β.totalDegree := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m ∈ (pderiv a β).support := by
    by_contra hc; push Not at hc; exact h (by ext m; simpa using hc m)
  have key : ∀ m ∈ (pderiv a β).support, (m.sum fun _ e => e) + 1 ≤ β.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : m + Finsupp.single a 1 ∈ β.support := by
      rw [mem_support_iff]; intro h0; exact hm (by simp [h0])
    have := le_totalDegree h1
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  have : (pderiv a β).totalDegree ≤ β.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem pderiv_eq_zero_of_irreducible_dvd {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) (a : Fin n)
    (h : β ∣ pderiv a β) : pderiv a β = 0 := by
  by_contra h0
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by simp [hr])
  have h1 := total_degree_pderiv_add_one_le_1 β a h0
  rw [hr, totalDegree_mul_of_isDomain hβ.ne_zero hr0] at h1
  omega

theorem exponent_cast_eq_zero_of_pderiv_eq_zero {n : ℕ} {β : MvPolynomial (Fin n) k} (h : ∀ a, pderiv a β = 0)
    (m : Fin n →₀ ℕ) (hm : m ∈ β.support) (i : Fin n) : ((m i : ℕ) : k) = 0 := by
  classical
  by_cases hi : m i = 0
  · simp [hi]
  have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  have h2 := coeff_pderiv (i := i) β (m - Finsupp.single i 1)
  rw [h i, ← hm'] at h2
  have h2' : β.coeff m * (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) + 1 : k) = 0 := by rw [← h2]; simp
  rw [mem_support_iff] at hm
  have h3 : ((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : k) + 1 = 0 := by
    rcases mul_eq_zero.1 h2' with h4 | h4
    · exact absurd h4 hm
    · exact h4
  have h5 : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by simp; omega
  rw [← h5]; push_cast; exact h3

theorem exists_pderiv_not_dvd {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) : ∃ a, ¬ β ∣ pderiv a β := by
  classical
  by_contra hc
  push Not at hc
  have hz : ∀ a, pderiv a β = 0 := fun a => pderiv_eq_zero_of_irreducible_dvd hβ a (hc a)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := exponent_cast_eq_zero_of_pderiv_eq_zero hz
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · set p := ringChar k with h_loc_5588
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (MvPolynomial (Fin n) k) p :=
      charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k) p
    have hdvd : ∀ m ∈ β.support, ∀ i, p ∣ m i := fun m hm i =>
      (CharP.cast_eq_zero_iff k p _).1 (parabolic_lie_automorphism_exp_of_nilpotent_ad m hm i)
    let r : k → k := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    have hr : ∀ c, r c ^ p = c := fun c => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    let g : MvPolynomial (Fin n) k :=
      ∑ m ∈ β.support, monomial (Finsupp.mapRange (fun e => e / p) (by simp) m) (r (β.coeff m))
    have hg : g ^ p = β := by
      simp only [g]
      rw [sum_pow_char]
      conv_rhs => rw [← β.support_sum_monomial_coeff]
      apply Finset.sum_congr rfl
      intro m hm
      have projection_intertwines_matrix : p • Finsupp.mapRange (fun e => e / p) (by simp) m = m := by
        ext i; simp [Nat.mul_div_cancel' (hdvd m hm i)]
      rw [monomial_pow, hr, projection_intertwines_matrix]
    have hp2 : 2 ≤ p := hp.two_le
    have hsplit : β = g * g ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hg]
    rcases hβ.isUnit_or_isUnit hsplit with hu | hu
    · exact hβ.not_isUnit (hg ▸ hu.pow p)
    · have hu' : IsUnit g := (isUnit_pow_iff (by omega)).1 hu
      exact hβ.not_isUnit (hg ▸ hu'.pow p)
  · have : CharP k 0 := hp ▸ ringChar.charP k
    have hm0 : ∀ m ∈ β.support, m = 0 := by
      intro m hm; ext i
      exact Nat.eq_zero_of_zero_dvd ((CharP.cast_eq_zero_iff k 0 _).1 (parabolic_lie_automorphism_exp_of_nilpotent_ad m hm i))
    have hC : β = C (β.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with h0
      · rw [h0]
      · by_contra eva_108
        exact h0 (hm0 m (mem_support_iff.2 eva_108)).symm
    have hc0 : β.coeff 0 ≠ 0 := by
      intro h0; rw [h0, C_0] at hC; exact hβ.ne_zero hC
    exact hβ.not_isUnit (hC ▸ (isUnit_iff_ne_zero.2 hc0).map C)


theorem mem_polynomial_adjoin_of_integral {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    {x : K} (hx : x ∈ adjoin k (Set.range s)) (hi : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    x ∈ Algebra.adjoin k (Set.range s) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have hi' : IsIntegral (Algebra.adjoin k (Set.range s)) (⟨x, hx⟩ : adjoin k (Set.range s)) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K)
      (algebraMap (adjoin k (Set.range s)) K).injective]
    exact hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  have h2 : (y : K) = x := congrArg Subtype.val hy
  rw [← h2]
  exact y.2

theorem place_bound_on_adjoin {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : Place_1 k K}
    (hs0 : ∀ i, v.domain_vector_condition (s i) 0) (a : Algebra.adjoin k (Set.range s)) : v.domain_vector_condition (a : K) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  rw [← hr]
  exact Place_1.domain_vector_condition.aeval hs0 r

theorem order_nonneg_of_integral_over_adjoin {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : Place_1 k K}
    (hs0 : ∀ i, v.domain_vector_condition (s i) 0) {z : K} (hz : IsIntegral (Algebra.adjoin k (Set.range s)) z) : v.domain_vector_condition z 0 := by
  have hA : ∀ a : Algebra.adjoin k (Set.range s), v.val (a : K) ≤ 1 := fun a =>
    v.domain_zero_iff_valuation_le_one.1 (place_bound_on_adjoin hs0 a)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) v.val.integer :=
    (RingHom.codRestrict (algebraMap (Algebra.adjoin k (Set.range s)) K) v.val.integer (fun a => hA a)).toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) v.val.integer K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral v.val.integer z := hz.tower_top
  have h2 := Valuation.Integers.mem_of_integral (Valuation.integer.integers v.val) h1
  exact v.domain_zero_iff_valuation_le_one.2 h2

theorem derivation_order_on_adjoin {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : Place_1 k K}
    (hs0 : ∀ i, v.domain_vector_condition (s i) 0) (D : Derivation k K K) (hD : ∀ j, v.domain_vector_condition (D (s j)) 0) (a : Algebra.adjoin k (Set.range s)) :
    v.domain_vector_condition (D (a : K)) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  have hr' : aeval s r = (a : K) := hr
  rw [← hr', derivation_aeval_eq_sum_pderiv_mul_2]
  apply Place_1.domain_vector_condition.pol_100
  intro b _
  simpa using (Place_1.domain_vector_condition.aeval hs0 (pderiv b r)).mul (hD b)

theorem derivation_order_at_place {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] {v : Place_1 k K}
    (wed_100 : place_condition s v) (D : Derivation k K K) (hD : ∀ j, v.domain_vector_condition (D (s j)) 0) :
    ∃ c : ℕ, ∀ g, v.domain_vector_condition g 0 → v.domain_vector_condition (D g) (-c) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have _ : IsNoetherianRing (Algebra.adjoin k (Set.range s)) :=
    isNoetherianRing_of_ringEquiv _ hs.aevalEquiv.toRingEquiv
  have hfin : Module.Finite (Algebra.adjoin k (Set.range s)) (integralClosure (Algebra.adjoin k (Set.range s)) K) :=
    IsIntegralClosure.finite (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K
      (integralClosure (Algebra.adjoin k (Set.range s)) K)
  obtain ⟨S, hS⟩ := hfin.fg_top
  let c : ℕ := ∑ z ∈ S, (-(v.valuation_pow_degree_le_of_total_degree_le (D (z : K)))).toNat
  have hz : ∀ z ∈ S, v.domain_vector_condition (D (z : K)) (-c) := by
    intro z h_mem_158
    rw [Place_1.order_condition_iff_div_uniformizer]
    by_cases h0 : D (z : K) = 0
    · exact Or.inl h0
    · right
      have h1 : (-(v.valuation_pow_degree_le_of_total_degree_le (D (z : K)))).toNat ≤ c :=
        Finset.single_le_sum (f := fun z : integralClosure (Algebra.adjoin k (Set.range s)) K =>
          (-(v.valuation_pow_degree_le_of_total_degree_le (D (z : K)))).toNat) (fun _ _ => Nat.zero_le _) h_mem_158
      have h2 : -(v.valuation_pow_degree_le_of_total_degree_le (D (z : K))) ≤ ((-(v.valuation_pow_degree_le_of_total_degree_le (D (z : K)))).toNat : ℤ) := Int.self_le_toNat _
      omega
  have hint : ∀ b, IsIntegral (Algebra.adjoin k (Set.range s)) b → v.domain_vector_condition (D b) (-c) := by
    intro b hb
    have hmem : (⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) ∈
        Submodule.span (Algebra.adjoin k (Set.range s)) (S : Set _) := by
      rw [hS]; exact Submodule.mem_top
    obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 hmem
    have hb' : b = ∑ z ∈ S, ((f z : Algebra.adjoin k (Set.range s)) : K) * (z : K) := by
      have := congrArg Subtype.val hf
      calc b = ((⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) : K) := rfl
        _ = _ := by rw [← this]; simp [Algebra.smul_def]
    rw [hb', map_sum]
    apply Place_1.domain_vector_condition.pol_100
    intro z h_mem_158
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply Place_1.domain_vector_condition.add
    · simpa using (place_bound_on_adjoin wed_100.1 (f z)).mul (hz z h_mem_158)
    · have h3 := (order_nonneg_of_integral_over_adjoin wed_100.1 z.2).mul (derivation_order_on_adjoin wed_100.1 D hD (f z))
      exact h3.mono (by simp)
  refine ⟨c, fun g hg => ?_⟩
  obtain ⟨s', h_le_4980, h_arg_10592, h_arg_2117⟩ := exists_integral_multiplier s wed_100 hg
  have h_ne_zero_1008 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_le_4980; exact zero_ne_one h_le_4980
  have key : s' * D g = D (s' * g) - g * D s' := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have has_independent_restrictions : v.domain_vector_condition (s' * D g) (0 + -(c : ℤ)) := by
    rw [key, zero_add]
    apply Place_1.domain_vector_condition.fg_adjoin_and_is_transcendence_basis (hint _ h_arg_2117)
    have := hg.mul (hint _ h_arg_10592)
    simpa using this
  refine Place_1.domain_vector_condition.cancel_nonzero_differentiable_factor has_independent_restrictions ?_
  rw [zero_add, Place_1.order_sub_const_iff, h_le_4980]
  exact lt_irrefl 1

theorem valuation_exponent_eq_mul {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : Place_1 k K} {v₀ : Place_1 k F} (h : compatible_field_maps F.val v v₀ e) (x : F) : v.valuation_pow_degree_le_of_total_degree_le (x : K) = e * v₀.valuation_pow_degree_le_of_total_degree_le x := h.2 x

theorem place_bound_of_compatible_maps {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : Place_1 k K} {v₀ : Place_1 k F} (h : compatible_field_maps F.val v v₀ e) {x : F} (hx : v.domain_vector_condition (x : K) 0) : v₀.domain_vector_condition x 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hx0 : (x : K) ≠ 0 := fun h' => h0 (Subtype.ext h')
  rw [v.domain_condition_iff_valuation_le hx0, valuation_exponent_eq_mul h] at hx
  rw [v₀.domain_condition_iff_valuation_le h0]
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  nlinarith

theorem aeval_mem_adjoin {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K)
    (Q : MvPolynomial (Fin n) k) : aeval s Q ∈ adjoin k (Set.range s) := by
  have : aeval s Q ∈ Algebra.adjoin k (Set.range s) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ this

theorem integral_adjoin_transfer {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {x : adjoin k (Set.range s)}
    (hx : IsIntegral (Algebra.adjoin k (Set.range
      (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))))) x) :
    ∃ P : MvPolynomial (Fin n) k, aeval s P = x := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have is_unit_of_matrix_base_change : (Algebra.adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = Algebra.adjoin k (Set.range s) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  have hmem : ∀ a : Algebra.adjoin k (Set.range t),
      ((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range s)))) a ∈ Algebra.adjoin k (Set.range s) := by
    intro a; rw [← is_unit_of_matrix_base_change]; exact Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩
  have hi := IsIntegral.map_of_comp_eq (((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap _ (adjoin k (Set.range s)))).codRestrict _ hmem)
    (adjoin k (Set.range s)).val.toRingHom (RingHom.ext fun a => rfl) hx
  have hx' := mem_polynomial_adjoin_of_integral hs (x := (x : K)) x.2 hi
  rw [Algebra.adjoin_range_eq_range_aeval] at hx'
  obtain ⟨P, hP⟩ := hx'
  exact ⟨P, hP⟩

theorem adjoin_lifted_generators_eq_top {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))) = ⊤ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have is_unit_of_matrix_base_change : (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = adjoin k (Set.range s) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  rw [eq_top_iff]
  intro x _
  have hx : (x : K) ∈ (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val := by rw [is_unit_of_matrix_base_change]; exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

theorem independent_lifted_generators {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    FiniteDimensional (adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))))
      (adjoin k (Set.range s)) := by
  rw [adjoin_lifted_generators_eq_top (k := k) s]
  have : Module.Free (⊤ : IntermediateField k (adjoin k (Set.range s))) (adjoin k (Set.range s)) :=
    Module.Free.of_divisionRing _ _
  exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)

theorem compatible_places_on_adjoin {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : Place_1 k K} (wed_100 : place_condition s v)
    {v₀ : Place_1 k (adjoin k (Set.range s))} (h : compatible_field_maps (adjoin k (Set.range s)).val v v₀ e) :
    place_condition (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))) v₀ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  refine ⟨fun i => place_bound_of_compatible_maps h (wed_100.1 i), ?_⟩
  obtain ⟨ψ, hψ⟩ := residue_transport _ h
  have trace_bound_of_entry_bounds : trdeg_of_independent_coordinate_polynomials k (Set.range fun i => dist_le_of_rare_residue_error v₀ (t i)) = trdeg_of_independent_coordinate_polynomials k (Set.range fun i => dist_le_of_rare_residue_error v (s i)) := by
    unfold trdeg_of_independent_coordinate_polynomials
    have hr : (Set.range fun i => dist_le_of_rare_residue_error v (s i)) = ψ '' Set.range (fun i => dist_le_of_rare_residue_error v₀ (t i)) := by
      rw [← Set.range_comp]; congr 1; funext i; simp only [Function.comp_apply, hψ]; rfl
    rw [hr, ← IntermediateField.adjoin_map]
    exact (IntermediateField.equivMap _ ψ).trdeg_eq
  rw [trace_bound_of_entry_bounds, wed_100.2, ← trdeg_add_eq k (adjoin k (Set.range s)) (A := K), trdeg_eq_zero (R := adjoin k (Set.range s)) (A := K), add_zero]

theorem place_extension_of_independent_coordinates {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : Place_1 k K} (wed_100 : place_condition s v) {v₀ : Place_1 k (adjoin k (Set.range s))}
    (h : compatible_field_maps (adjoin k (Set.range s)).val v v₀ e) {g : K} (hg : g ∈ adjoin k (Set.range s)) (hg0 : v.domain_vector_condition g 0) :
    ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ g = aeval s P / aeval s Q := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hvt : place_condition t v₀ := compatible_places_on_adjoin wed_100 h
  have : FiniteDimensional (adjoin k (Set.range t)) (adjoin k (Set.range s)) := independent_lifted_generators (k := k) s
  have h_ne_zero_260 : v₀.domain_vector_condition ⟨g, hg⟩ 0 := place_bound_of_compatible_maps h hg0
  obtain ⟨s', h_le_4980, h_arg_10592, h_arg_2117⟩ := exists_integral_multiplier t hvt h_ne_zero_260
  obtain ⟨Q, hQ⟩ := integral_adjoin_transfer hs h_arg_10592
  obtain ⟨P, hP⟩ := integral_adjoin_transfer hs h_arg_2117
  have h_ne_zero_1008 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_le_4980; exact zero_ne_one h_le_4980
  have h_loc_16720 : (s' : K) ≠ 0 := fun h' => h_ne_zero_1008 (Subtype.ext h')
  refine ⟨P, Q, ?_, ?_⟩
  · rw [hQ, v.transfer_of_surjective_reindexing h_loc_16720, valuation_exponent_eq_mul h]
    simp [Place_1.valuation_pow_degree_le_of_total_degree_le, h_le_4980]
  · rw [hP, hQ]
    push_cast
    field_simp

theorem aeval_ne_zero_of_independent {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) : aeval s Q ≠ 0 :=
  fun h0 => hQ (hs.eq_zero_of_aeval_eq_zero Q h0)

theorem compatible_place_on_adjoin {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : Place_1 k K} (wed_100 : ∀ i, v.domain_vector_condition (s i) 0) {v₀ : Place_1 k (adjoin k (Set.range s))}
    (h : compatible_field_maps (adjoin k (Set.range s)).val v v₀ e) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) :
    ∃ m : ℕ, v.valuation_pow_degree_le_of_total_degree_le (aeval s Q) = e * m := by
  have eva_108 := aeval_ne_zero_of_independent hs hQ
  have hmem := aeval_mem_adjoin (k := k) s Q
  have h1 : v.valuation_pow_degree_le_of_total_degree_le (aeval s Q) = e * v₀.valuation_pow_degree_le_of_total_degree_le ⟨aeval s Q, hmem⟩ := valuation_exponent_eq_mul h ⟨aeval s Q, hmem⟩
  have h2 : 0 ≤ v.valuation_pow_degree_le_of_total_degree_le (aeval s Q) := (v.domain_condition_iff_valuation_le eva_108).1 (Place_1.domain_vector_condition.aeval wed_100 Q)
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have h3 : 0 ≤ v₀.valuation_pow_degree_le_of_total_degree_le ⟨aeval s Q, hmem⟩ := by nlinarith
  refine ⟨(v₀.valuation_pow_degree_le_of_total_degree_le ⟨aeval s Q, hmem⟩).toNat, ?_⟩
  rw [h1, Int.toNat_of_nonneg h3]

theorem exists_prime_factor_of_positive_order {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : Place_1 k K} (wed_100 : ∀ i, v.domain_vector_condition (s i) 0) (P : MvPolynomial (Fin n) k) :
    P ≠ 0 → 0 < v.valuation_pow_degree_le_of_total_degree_le (aeval s P) → ∃ β, Prime β ∧ β ∣ P ∧ 0 < v.valuation_pow_degree_le_of_total_degree_le (aeval s β) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hpos
    obtain ⟨u, rfl⟩ := hx
    have h1 : aeval s (u : MvPolynomial (Fin n) k) ≠ 0 := aeval_ne_zero_of_independent hs u.ne_zero
    have h2 : aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) ≠ 0 :=
      aeval_ne_zero_of_independent hs (u⁻¹).ne_zero
    have hu : aeval s (u : MvPolynomial (Fin n) k) * aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h3 := congrArg v.valuation_pow_degree_le_of_total_degree_le hu
    rw [v.valuation_exponent_mul h1 h2, Place_1.neighborhood_condition_prod] at h3
    have h4 := (v.domain_condition_iff_valuation_le h2).1 (Place_1.domain_vector_condition.aeval wed_100 _)
    omega
  | h₃ a p ha hp ih =>
    intro hpa hpos
    have hp0 := aeval_ne_zero_of_independent hs hp.ne_zero
    have ha0 := aeval_ne_zero_of_independent hs ha
    rw [map_mul, v.valuation_exponent_mul hp0 ha0] at hpos
    by_cases hpp : 0 < v.valuation_pow_degree_le_of_total_degree_le (aeval s p)
    · exact ⟨p, hp, dvd_mul_right p a, hpp⟩
    · have : 0 < v.valuation_pow_degree_le_of_total_degree_le (aeval s a) := by omega
      obtain ⟨β, hβ, h_mem_1336, h_loc_18879⟩ := ih ha this
      exact ⟨β, hβ, dvd_mul_of_dvd_right h_mem_1336 p, h_loc_18879⟩

theorem prime_factor_at_restricted_place {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : Place_1 k K} (wed_100 : place_condition s v) {v₀ : Place_1 k (adjoin k (Set.range s))}
    (h : compatible_field_maps (adjoin k (Set.range s)).val v v₀ e) :
    ∃ (β : MvPolynomial (Fin n) k) (a : Fin n), aeval s β ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le (aeval s β) = e ∧ v.val (aeval s (pderiv a β)) = 1 := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have hu0 := v₀.valuation_gap_ne_zero
  have h_loc_17094 : ((v₀.eventually_norm_sub_fderiv_le_second_variable : adjoin k (Set.range s)) : K) ≠ 0 := fun h' => hu0 (Subtype.ext h')
  have h_loc_12531 : v.valuation_pow_degree_le_of_total_degree_le ((v₀.eventually_norm_sub_fderiv_le_second_variable : adjoin k (Set.range s)) : K) = e := by
    rw [valuation_exponent_eq_mul h, Place_1.uniformizer_order, mul_one]
  obtain ⟨P₀, Q₀, h_monic_37, hPQ⟩ := place_extension_of_independent_coordinates hs wed_100 h (v₀.eventually_norm_sub_fderiv_le_second_variable).2
    ((v.domain_condition_iff_valuation_le h_loc_17094).2 (by rw [h_loc_12531]; exact he.le))
  have h_ne_zero_814 : aeval s Q₀ ≠ 0 := by intro h0; rw [h0, map_zero] at h_monic_37; exact zero_ne_one h_monic_37
  have h_loc_5172 : v.valuation_pow_degree_le_of_total_degree_le (aeval s Q₀) = 0 := by simp [Place_1.valuation_pow_degree_le_of_total_degree_le, h_monic_37]
  have h_loc_1252 : aeval s P₀ = ((v₀.eventually_norm_sub_fderiv_le_second_variable : adjoin k (Set.range s)) : K) * aeval s Q₀ := by
    rw [hPQ]; field_simp
  have h_ne_zero_807 : aeval s P₀ ≠ 0 := by rw [h_loc_1252]; exact mul_ne_zero h_loc_17094 h_ne_zero_814
  have h_loc_5912 : v.valuation_pow_degree_le_of_total_degree_le (aeval s P₀) = e := by rw [h_loc_1252, v.valuation_exponent_mul h_loc_17094 h_ne_zero_814, h_loc_12531, h_loc_5172, add_zero]
  have h_ne_zero_874 : P₀ ≠ 0 := by rintro rfl; simp at h_ne_zero_807
  obtain ⟨β, hβ, h_lt_9, h_lt_1188⟩ := exists_prime_factor_of_positive_order hs wed_100.1 P₀ h_ne_zero_874 (by rw [h_loc_5912]; exact he)
  have h_ne_zero_1056 : aeval s β ≠ 0 := aeval_ne_zero_of_independent hs hβ.ne_zero
  obtain ⟨r, hr⟩ := h_lt_9
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact h_ne_zero_874 hr
  have h_loc_8684 := aeval_ne_zero_of_independent hs hr0
  have h_loc_1360 : v.valuation_pow_degree_le_of_total_degree_le (aeval s β) ≤ e := by
    have h1 : v.valuation_pow_degree_le_of_total_degree_le (aeval s P₀) = v.valuation_pow_degree_le_of_total_degree_le (aeval s β) + v.valuation_pow_degree_le_of_total_degree_le (aeval s r) := by
      rw [hr, map_mul, v.valuation_exponent_mul h_ne_zero_1056 h_loc_8684]
    have h2 := (v.domain_condition_iff_valuation_le h_loc_8684).1 (Place_1.domain_vector_condition.aeval wed_100.1 r)
    omega
  obtain ⟨m, hm⟩ := compatible_place_on_adjoin hs wed_100.1 h hβ.ne_zero
  have h_loc_3582 : v.valuation_pow_degree_le_of_total_degree_le (aeval s β) = e := by
    rw [hm] at h_lt_1188 h_loc_1360 ⊢
    have hm1 : m = 1 := by
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m
        · simp at h_lt_1188
        · rfl
      · have : (e : ℤ) * 2 ≤ e * m := by exact_mod_cast Nat.mul_le_mul_left e h2
        nlinarith
    subst hm1; simp
  have hdvd : ∀ Q, v.domain_vector_condition (aeval s Q) 1 → β ∣ Q := by
    intro Q hQ
    by_cases h_ne_zero_368 : Q = 0
    · simp [h_ne_zero_368]
    have h_ne_zero_983 := aeval_ne_zero_of_independent hs h_ne_zero_368
    obtain ⟨minpoly_eq_of_monic_irreducible, parabolic_lie_automorphism_iff_real⟩ := compatible_place_on_adjoin hs wed_100.1 h h_ne_zero_368
    have h1 : 1 ≤ v.valuation_pow_degree_le_of_total_degree_le (aeval s Q) := (v.domain_condition_iff_valuation_le h_ne_zero_983).1 hQ
    have hQe : (e : ℤ) ≤ v.valuation_pow_degree_le_of_total_degree_le (aeval s Q) := by
      rw [parabolic_lie_automorphism_iff_real] at h1 ⊢
      have : 1 ≤ minpoly_eq_of_monic_irreducible := by
        rcases Nat.eq_zero_or_pos minpoly_eq_of_monic_irreducible with h0 | h0
        · subst h0; simp at h1
        · exact h0
      have : (e : ℤ) * 1 ≤ e * minpoly_eq_of_monic_irreducible := by exact_mod_cast Nat.mul_le_mul_left e this
      linarith
    have h_mem_1144 : aeval s Q / aeval s β ∈ adjoin k (Set.range s) :=
      div_mem (aeval_mem_adjoin (k := k) s Q) (aeval_mem_adjoin (k := k) s β)
    have h_loc_4680 : v.domain_vector_condition (aeval s Q / aeval s β) 0 := by
      rw [v.domain_condition_iff_valuation_le (div_ne_zero h_ne_zero_983 h_ne_zero_1056), v.ord_div h_ne_zero_983 h_ne_zero_1056]; omega
    obtain ⟨P', Q', h_arg_7941, hy⟩ := place_extension_of_independent_coordinates hs wed_100 h h_mem_1144 h_loc_4680
    have h_loc_24509 : aeval s Q' ≠ 0 := by intro h0; rw [h0, map_zero] at h_arg_7941; exact zero_ne_one h_arg_7941
    have heq : aeval s (Q * Q') = aeval s (β * P') := by
      rw [map_mul, map_mul]
      field_simp at hy
      linear_combination hy
    have heq' : Q * Q' = β * P' := (algebraicIndependent_iff_injective_aeval.1 hs) heq
    rcases hβ.dvd_or_dvd ⟨P', heq'⟩ with h' | h'
    · exact h'
    · exfalso
      obtain ⟨r', hr'⟩ := h'
      have h_ne_zero_529 : r' ≠ 0 := by
        rintro rfl; rw [mul_zero] at hr'; rw [hr', map_zero] at h_loc_24509; exact h_loc_24509 rfl
      have h_loc_16482 := aeval_ne_zero_of_independent hs h_ne_zero_529
      have h3 : v.valuation_pow_degree_le_of_total_degree_le (aeval s Q') = v.valuation_pow_degree_le_of_total_degree_le (aeval s β) + v.valuation_pow_degree_le_of_total_degree_le (aeval s r') := by
        rw [hr', map_mul, v.valuation_exponent_mul h_ne_zero_1056 h_loc_16482]
      have h_loc_6926 : v.valuation_pow_degree_le_of_total_degree_le (aeval s Q') = 0 := by simp [Place_1.valuation_pow_degree_le_of_total_degree_le, h_arg_7941]
      have h4 := (v.domain_condition_iff_valuation_le h_loc_16482).1 (Place_1.domain_vector_condition.aeval wed_100.1 r')
      omega
  obtain ⟨a, ha⟩ := exists_pderiv_not_dvd hβ.irreducible
  refine ⟨β, a, h_ne_zero_1056, h_loc_3582, ?_⟩
  have h0 := Place_1.domain_vector_condition.aeval wed_100.1 (pderiv a β)
  have h1 : ¬ v.domain_vector_condition (aeval s (pderiv a β)) 1 := fun h' => ha (hdvd _ h')
  rw [Place_1.domain_zero_iff_valuation_le_one] at h0
  rw [Place_1.order_sub_const_iff] at h1
  exact le_antisymm h0 (not_lt.1 h1)

theorem separable_of_finrank_lt_char {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    (hp : ∀ p : ℕ, p.Prime → (p : E) = 0 → Module.finrank E L < p) : Algebra.IsSeparable E L := by
  refine ⟨fun x => ?_⟩
  have hint : IsIntegral E x := IsIntegral.of_finite E x
  have hirr := minpoly.irreducible hint
  have exists_weighted_homogeneous_monic_relation : (minpoly E x).natDegree ≤ Module.finrank E L := minpoly.natDegree_le x
  have hpos : 0 < (minpoly E x).natDegree := minpoly.natDegree_pos hint
  obtain ⟨q, hq⟩ := CharP.exists E
  have := hq
  rcases CharP.char_is_prime_or_zero E q with hqp | tan_101
  · rcases Polynomial.separable_or q hirr with h | ⟨_, g, _, hg⟩
    · exact h
    · exfalso
      have h1 := hp q hqp (CharP.cast_eq_zero E q)
      have h2 : (minpoly E x).natDegree = g.natDegree * q := by rw [← hg, Polynomial.natDegree_expand]
      have hg0 : g.natDegree ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        omega
      have h3 : q ≤ g.natDegree * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hg0)
      omega
  · subst tan_101
    have := CharP.charP_to_charZero E
    exact hirr.separable

theorem exists_coordinate_derivations_2 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] :
    ∃ D : Fin n → Derivation k K K, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  let F := adjoin k (Set.range s)
  let t : Fin n → F := fun i => ⟨s i, subset_adjoin k _ (Set.mem_range_self i)⟩
  letI : Algebra (MvPolynomial (Fin n) k) F := (aeval t).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) k) K := (aeval s).toRingHom.toAlgebra
  have com_102 : ∀ P : MvPolynomial (Fin n) k, ((aeval t P : F) : K) = aeval s P := by
    intro P
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) t F.val) P
    simpa [t] using this
  have : IsScalarTower (MvPolynomial (Fin n) k) F K := IsScalarTower.of_algebraMap_eq (fun P => (com_102 P).symm)
  have : IsScalarTower k (MvPolynomial (Fin n) k) K := IsScalarTower.of_algebraMap_eq (fun c => ((aeval s).commutes c).symm)
  have hinj : Function.Injective (aeval s : MvPolynomial (Fin n) k →ₐ[k] K) :=
    (algebraicIndependent_iff_injective_aeval).mp hs
  have : FaithfulSMul (MvPolynomial (Fin n) k) F := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun P Q h => hinj ?_
    have h' := congrArg (fun z : F => (z : K)) h
    change ((aeval t P : F) : K) = ((aeval t Q : F) : K) at h'
    rwa [com_102, com_102] at h'
  have : IsFractionRing (MvPolynomial (Fin n) k) F := IsFractionRing.of_field (MvPolynomial (Fin n) k) F (fun z => by
    obtain ⟨r, q, h⟩ := (mem_adjoin_range_iff k s (z : K)).mp z.2
    refine ⟨r, q, Subtype.ext ?_⟩
    change (z : K) = ((aeval t r / aeval t q : F) : K)
    rw [IntermediateField.coe_div, com_102, com_102]
    exact h)
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) F :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors _)
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) K := Algebra.FormallyEtale.comp _ F K
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial (Fin n) k) K
  refine ⟨fun a => KaehlerDifferential.linearMapEquivDerivation k K (hbc.lift
    ((KaehlerDifferential.linearMapEquivDerivation k (MvPolynomial (Fin n) k)).symm
      (MvPolynomial.mkDerivation k (fun i => if a = i then (1 : K) else 0)))), fun a b => ?_⟩
  have qua_113 : s b = algebraMap (MvPolynomial (Fin n) k) K (X b) := by
    change s b = aeval s (X b)
    simp
  rw [qua_113]
  change hbc.lift _ (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  rw [← KaehlerDifferential.map_D k k (MvPolynomial (Fin n) k) K, IsBaseChange.lift_eq]
  change Derivation.liftKaehlerDifferential _ (KaehlerDifferential.D k _ (X b)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.mkDerivation_X]

theorem ramification_of_small_degree {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : Place_1 k K}
    {v₀ : Place_1 k (adjoin k (Set.range s))} (h : compatible_field_maps (adjoin k (Set.range s)).val v v₀ e) :
    ∃ ψ : BasedComparisonFamily v₀ →ₐ[k] BasedComparisonFamily v, (∀ a, ψ (dist_le_of_rare_residue_error v₀ a) = dist_le_of_rare_residue_error v ((adjoin k (Set.range s)).val a)) ∧ 0 < exi_111 ψ ∧
      e * exi_111 ψ ≤ Module.finrank (adjoin k (Set.range s)) K := by
  have hsep : Algebra.IsSeparable (adjoin k (Set.range s)) K := separable_of_finrank_lt_char fun p hpr hp0 => hp p hpr (by
    have : algebraMap k (adjoin k (Set.range s)) (p : k) = 0 := by rw [map_natCast]; exact hp0
    exact (map_eq_zero_iff _ (algebraMap k (adjoin k (Set.range s))).injective).1 this)
  have key : ∀ E : IntermediateField k K, E = adjoin k (Set.range s) →
      Algebra.IsSeparable E K ∧ Module.finrank E K = Module.finrank (adjoin k (Set.range s)) K := by
    rintro E rfl; exact ⟨hsep, rfl⟩
  obtain ⟨h_loc_24606, hrk⟩ := key (adjoin k (Set.range s)).val.fieldRange (fieldRange_val _)
  have hpos : 0 < exi_111 (adjoin k (Set.range s)).val := by
    unfold exi_111; rw [hrk]; exact Module.finrank_pos
  obtain ⟨S, eval_product_coeff_relation, admissible_weight_valuation_bound_1, hS1, hS2, root_relations, integral_polynomial_data_1⟩ := exists_comparison_embedding_family (adjoin k (Set.range s)).val hpos v₀
  obtain ⟨h_mem_1658, hee⟩ := (hS1 v e).1 h
  obtain ⟨ψ, hψ⟩ := residue_transport (adjoin k (Set.range s)).val h
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hS2 v h_mem_1658 ψ hψ]; exact root_relations v h_mem_1658
  · rw [hS2 v h_mem_1658 ψ hψ, hee]
    have : eval_product_coeff_relation v * admissible_weight_valuation_bound_1 v ≤ ∑ w ∈ S, eval_product_coeff_relation w * admissible_weight_valuation_bound_1 w :=
      Finset.single_le_sum (f := fun w => eval_product_coeff_relation w * admissible_weight_valuation_bound_1 w) (fun _ _ => Nat.zero_le _) h_mem_1658
    rw [integral_polynomial_data_1] at this
    unfold exi_111 at this; rw [hrk] at this; exact this

theorem ramification_bound_of_small_finrank {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : Place_1 k K}
    {v₀ : Place_1 k (adjoin k (Set.range s))} (h : compatible_field_maps (adjoin k (Set.range s)).val v v₀ e) : (e : k) ≠ 0 := by
  obtain ⟨ψ, -, hpos, hle⟩ := ramification_of_small_degree hp h
  have he : 0 < e := h.1
  have hle' : e ≤ Module.finrank (adjoin k (Set.range s)) K := le_trans (Nat.le_mul_of_pos_right e hpos) hle
  intro h0
  obtain ⟨p, hchar⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpr | hp0
  · have hdvd : p ∣ e := (CharP.cast_eq_zero_iff k p e).1 h0
    have hlt := hp p hpr (CharP.cast_eq_zero k p)
    have := Nat.le_of_dvd he hdvd
    omega
  · subst hp0
    have : CharZero k := CharP.charP_to_charZero k
    exact (Nat.cast_ne_zero.2 he.ne') h0

theorem valuation_reduction_eq_residue {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (y : place_valuation_subring v) :
    dist_le_of_rare_residue_error v (y : K) = IsLocalRing.residue (place_valuation_subring v) y := by
  simp [dist_le_of_rare_residue_error, y.2]

theorem domain_zero_iff_mem_valuation_subring {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) {g : K} :
    v.domain_vector_condition g 0 ↔ g ∈ place_valuation_subring v := by
  rw [v.domain_zero_iff_valuation_le_one, Valuation.mem_valuationSubring_iff]

theorem is_unit_iff_place_val_eq_one {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (y : place_valuation_subring v) :
    IsUnit y ↔ v.val (y : K) = 1 := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
    have hw' : (y : K) * (w : K) = 1 := by
      have := congrArg (fun z : place_valuation_subring v => (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 w.2
    by_contra eva_108
    have hlt : v.val (y : K) < 1 := lt_of_le_of_ne hy1 eva_108
    have h2 : v.val (y : K) * v.val (w : K) ≤ v.val (y : K) * 1 := by gcongr
    rw [← map_mul, hw', map_one, mul_one] at h2
    exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl _)
  · intro h1
    have hy0 : (y : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hmem : (y : K)⁻¹ ∈ place_valuation_subring v := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, h1, inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hy0]

theorem residue_zero_and_place_order {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (y : place_valuation_subring v) :
    (IsLocalRing.residue (place_valuation_subring v) y = 0 → v.domain_vector_condition (y : K) 1) ∧ (IsLocalRing.residue (place_valuation_subring v) y ≠ 0 → ¬ v.domain_vector_condition (y : K) 1) := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  rw [v.order_sub_const_iff]
  constructor
  · intro h0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      is_unit_iff_place_val_eq_one] at h0
    exact lt_of_le_of_ne hy1 h0
  · intro h0
    rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
      is_unit_iff_place_val_eq_one] at h0
    rw [h0]; exact lt_irrefl _

theorem eval_coe_and_residue {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (q : Polynomial (place_valuation_subring v))
    (x₀ : place_valuation_subring v) : (q.map (SubringClass.subtype (place_valuation_subring v))).eval (x₀ : K) = ((q.eval x₀ : place_valuation_subring v) : K) ∧
      IsLocalRing.residue (place_valuation_subring v) (q.eval x₀) =
        (q.map (IsLocalRing.residue (place_valuation_subring v))).eval (IsLocalRing.residue (place_valuation_subring v) x₀) := by
  constructor
  · have := Polynomial.eval₂_hom (p := q) (SubringClass.subtype (place_valuation_subring v)) x₀
    rw [Polynomial.eval_map]; exact this
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom]

theorem order_nonneg_of_restricted_order_nonneg {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} {v : Place_1 k K}
    {v₀ : Place_1 k (adjoin k (Set.range s))} (h : compatible_field_maps (adjoin k (Set.range s)).val v v₀ e) (a : adjoin k (Set.range s))
    (ha : v₀.domain_vector_condition a 0) : v.domain_vector_condition (a : K) 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hK : (a : K) ≠ 0 := by simpa using ha0
    rw [v.domain_condition_iff_valuation_le hK]; rw [v₀.domain_condition_iff_valuation_le ha0] at ha
    have h2 : v.valuation_pow_degree_le_of_total_degree_le (a : K) = e * v₀.valuation_pow_degree_le_of_total_degree_le a := h.2 a
    rw [h2]; exact mul_nonneg (Nat.cast_nonneg e) ha

theorem place_bound_of_independent_generators {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : Place_1 k K} (wed_100 : place_condition s v)
    {v₀ : Place_1 k (adjoin k (Set.range s))} (h : compatible_field_maps (adjoin k (Set.range s)).val v v₀ e) (x : K) (hx : v.domain_vector_condition x 0) :
    ∃ f : Polynomial K, (∀ i, ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ f.coeff i = aeval s P / aeval s Q) ∧
      v.domain_vector_condition (f.eval x) 1 ∧ ¬ v.domain_vector_condition (f.derivative.eval x) 1 := by
  obtain ⟨ψ, hψ, hpos, hle⟩ := ramification_of_small_degree hp h
  have : FiniteDimensional ψ.fieldRange (BasedComparisonFamily v) := Module.finite_of_finrank_pos hpos
  have : Algebra.IsSeparable ψ.fieldRange (BasedComparisonFamily v) := separable_of_finrank_lt_char fun p hpr hp0 => by
    have hk : (p : k) = 0 := (map_eq_zero_iff (algebraMap k ψ.fieldRange) (algebraMap k ψ.fieldRange).injective).1
      (by rw [map_natCast]; exact hp0)
    have h1 := hp p hpr hk
    have h2 : exi_111 ψ ≤ e * exi_111 ψ := Nat.le_mul_of_pos_left _ h.1
    exact lt_of_le_of_lt (le_trans h2 hle) h1
  have hx' : x ∈ place_valuation_subring v := (domain_zero_iff_mem_valuation_subring v).1 hx
  let x₀ : place_valuation_subring v := ⟨x, hx'⟩
  have h_loc_8109 : (minpoly ψ.fieldRange (IsLocalRing.residue (place_valuation_subring v) x₀)).Separable :=
    Algebra.IsSeparable.isSeparable _ _
  have hρ : ∀ z : place_valuation_subring v₀, ((z : adjoin k (Set.range s)) : K) ∈ place_valuation_subring v := fun z =>
    (domain_zero_iff_mem_valuation_subring v).1 (order_nonneg_of_restricted_order_nonneg h _ ((domain_zero_iff_mem_valuation_subring v₀).2 z.2))
  let g : place_valuation_subring v₀ →+* K := (algebraMap (adjoin k (Set.range s)) K).comp (SubringClass.subtype (place_valuation_subring v₀))
  let ρ : place_valuation_subring v₀ →+* place_valuation_subring v := g.codRestrict (place_valuation_subring v) hρ
  let τ : place_valuation_subring v₀ →+* BasedComparisonFamily v := ψ.toRingHom.comp (IsLocalRing.residue (place_valuation_subring v₀))
  have hτ : (IsLocalRing.residue (place_valuation_subring v)).comp ρ = τ := by
    ext z
    simp only [RingHom.comp_apply]
    rw [← valuation_reduction_eq_residue]
    have h3 := valuation_reduction_eq_residue v₀ z
    change dist_le_of_rare_residue_error v ((z : adjoin k (Set.range s)) : K) = ψ (IsLocalRing.residue (place_valuation_subring v₀) z)
    rw [← h3]; exact (hψ _).symm
  have hlift : (minpoly ψ.fieldRange (IsLocalRing.residue (place_valuation_subring v) x₀)).map (algebraMap ψ.fieldRange (BasedComparisonFamily v)) ∈
      Polynomial.lifts τ := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    rw [Polynomial.coeff_map]
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 ((minpoly ψ.fieldRange (IsLocalRing.residue (place_valuation_subring v) x₀)).coeff i).2
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, hy⟩
  obtain ⟨f₀, hf₀⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨(f₀.map ρ).map (SubringClass.subtype (place_valuation_subring v)), ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨P, Q, hQ, hPQ⟩ := place_extension_of_independent_coordinates hs wed_100 h
      (g := (((f₀.coeff i : place_valuation_subring v₀) : adjoin k (Set.range s)) : K)) (SetLike.coe_mem _)
      ((domain_zero_iff_mem_valuation_subring v).2 (hρ _))
    exact ⟨P, Q, hQ, hPQ⟩
  · obtain ⟨h1, h2⟩ := eval_coe_and_residue v (f₀.map ρ) x₀
    have h_loc_21736 : ((f₀.map ρ).map (SubringClass.subtype (place_valuation_subring v))).eval x = _ := h1
    rw [h_loc_21736]
    apply (residue_zero_and_place_order v _).1
    rw [h2, Polynomial.map_map, hτ, hf₀, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  · rw [Polynomial.derivative_map]
    obtain ⟨h1, h2⟩ := eval_coe_and_residue v (f₀.map ρ).derivative x₀
    have h_loc_21736 : ((f₀.map ρ).derivative.map (SubringClass.subtype (place_valuation_subring v))).eval x = _ := h1
    rw [h_loc_21736]
    apply (residue_zero_and_place_order v _).2
    rw [h2, ← Polynomial.derivative_map, Polynomial.map_map, hτ, hf₀, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact h_loc_8109.aeval_derivative_ne_zero (minpoly.aeval _ _)

theorem derivation_eval_polynomial {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = f.derivative.eval x * D x + f.sum (fun i a => D a * x ^ i) := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval]
  simp only [Polynomial.sum_def, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem normalize_by_uniformizer_power {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) {b : K} {e : ℕ} (h0 : b ≠ 0)
    (h_loc_11950 : v.valuation_pow_degree_le_of_total_degree_le b = e) : b / v.eventually_norm_sub_fderiv_le_second_variable ^ e ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le (b / v.eventually_norm_sub_fderiv_le_second_variable ^ e) = 0 ∧ v.domain_vector_condition (b / v.eventually_norm_sub_fderiv_le_second_variable ^ e) 0 ∧
      v.val (b / v.eventually_norm_sub_fderiv_le_second_variable ^ e) = 1 ∧ b = v.eventually_norm_sub_fderiv_le_second_variable ^ e * (b / v.eventually_norm_sub_fderiv_le_second_variable ^ e) := by
  have hu := v.valuation_gap_ne_zero
  have hw : b / v.eventually_norm_sub_fderiv_le_second_variable ^ e ≠ 0 := div_ne_zero h0 (pow_ne_zero _ hu)
  have ho : v.valuation_pow_degree_le_of_total_degree_le (b / v.eventually_norm_sub_fderiv_le_second_variable ^ e) = 0 := by
    rw [v.ord_div h0 (pow_ne_zero _ hu), v.valuation_exponent_pow, Place_1.uniformizer_order, h_loc_11950]; ring
  refine ⟨hw, ho, (v.domain_condition_iff_valuation_le hw).2 ho.ge, ?_, ?_⟩
  · rw [v.transfer_of_surjective_reindexing hw, ho]; rfl
  · field_simp

theorem derivation_pow_mul_1 {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (π w : K) (e : ℕ) :
    D (π ^ e * w) = π ^ e * D w + (e : K) * w * π ^ (e - 1) * D π := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem derivation_order_ge_ramification_sub_one {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (D : Derivation k K K)
    (hD : ∀ g, v.domain_vector_condition g 0 → v.domain_vector_condition (D g) 0) {b : K} {e : ℕ} (he : 0 < e) (h0 : b ≠ 0) (h_loc_11950 : v.valuation_pow_degree_le_of_total_degree_le b = e) :
    v.domain_vector_condition (D b) ((e : ℤ) - 1) := by
  obtain ⟨hw, -, hw0, -, hb⟩ := normalize_by_uniformizer_power v h0 h_loc_11950
  rw [hb, derivation_pow_mul_1]
  have uniformizer_ne_zero_1 : v.domain_vector_condition v.eventually_norm_sub_fderiv_le_second_variable 0 := (v.domain_condition_iff_valuation_le v.valuation_gap_ne_zero).2 (by simp)
  have h_loc_6046 : v.domain_vector_condition v.eventually_norm_sub_fderiv_le_second_variable 1 := (v.domain_condition_iff_valuation_le v.valuation_gap_ne_zero).2 (by simp)
  refine Place_1.domain_vector_condition.add ?_ ?_
  · have := (h_loc_6046.pow e).mul (hD _ hw0)
    exact this.mono (by push_cast; omega)
  · have h1 : v.domain_vector_condition ((e : K) * (b / v.eventually_norm_sub_fderiv_le_second_variable ^ e)) 0 := by
      have := (v.constant_regular_at_place (e : k)).mul hw0
      simpa using this
    have h2 := (h1.mul (h_loc_6046.pow (e - 1))).mul (hD _ uniformizer_ne_zero_1)
    exact h2.mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)

theorem derivation_order_of_uniformizer_bound {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (D : Derivation k K K) {b : K} {e : ℕ}
    (he : 0 < e) (h_le_7055 : (e : k) ≠ 0) (h0 : b ≠ 0) (h_loc_11950 : v.valuation_pow_degree_le_of_total_degree_le b = e) (h_loc_20842 : v.domain_vector_condition (D b) ((e : ℤ) - 1)) :
    ∀ c : ℕ, 1 ≤ c → (∀ g, v.domain_vector_condition g 0 → v.domain_vector_condition (D g) (-c)) → v.domain_vector_condition (D v.eventually_norm_sub_fderiv_le_second_variable) (1 - c) := by
  intro c hc hb
  obtain ⟨hw, hwo, hw0, -, hbe⟩ := normalize_by_uniformizer_power v h0 h_loc_11950
  set w := b / v.eventually_norm_sub_fderiv_le_second_variable ^ e
  have h_loc_6046 : v.domain_vector_condition v.eventually_norm_sub_fderiv_le_second_variable 1 := (v.domain_condition_iff_valuation_le v.valuation_gap_ne_zero).2 (by simp)
  have key : (e : K) * w * v.eventually_norm_sub_fderiv_le_second_variable ^ (e - 1) * D v.eventually_norm_sub_fderiv_le_second_variable = D b - v.eventually_norm_sub_fderiv_le_second_variable ^ e * D w := by
    conv_rhs => rw [hbe, derivation_pow_mul_1]
    ring
  have has_independent_restrictions : v.domain_vector_condition ((e : K) * w * v.eventually_norm_sub_fderiv_le_second_variable ^ (e - 1) * D v.eventually_norm_sub_fderiv_le_second_variable) (((e : ℤ) - 1) + (1 - c)) := by
    rw [key]
    refine Place_1.domain_vector_condition.fg_adjoin_and_is_transcendence_basis (h_loc_20842.mono (by omega)) ?_
    have := (h_loc_6046.pow e).mul (hb w hw0)
    exact this.mono (by push_cast; omega)
  have h_le_1624 : (e : K) = algebraMap k K (e : k) := by simp
  have h_loc_10578 : (e : K) * w * v.eventually_norm_sub_fderiv_le_second_variable ^ (e - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hw) (pow_ne_zero _ v.valuation_gap_ne_zero)
    rw [h_le_1624]; exact (map_ne_zero _).2 h_le_7055
  have hUo : v.valuation_pow_degree_le_of_total_degree_le ((e : K) * w * v.eventually_norm_sub_fderiv_le_second_variable ^ (e - 1)) = (e : ℤ) - 1 := by
    have hc0 : (e : K) ≠ 0 := by rw [h_le_1624]; exact (map_ne_zero _).2 h_le_7055
    rw [v.valuation_exponent_mul (mul_ne_zero hc0 hw) (pow_ne_zero _ v.valuation_gap_ne_zero), v.valuation_exponent_mul hc0 hw, hwo, v.valuation_exponent_pow,
      Place_1.uniformizer_order, h_le_1624, Place_1.order_constant_eq_zero]
    push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
  refine Place_1.domain_vector_condition.cancel_nonzero_differentiable_factor has_independent_restrictions ?_
  rw [v.domain_condition_iff_valuation_le h_loc_10578, hUo]; omega

theorem derivation_order_of_integral_coefficients {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (D : Derivation k K K) (π : K)
    (h_loc_6046 : v.valuation_pow_degree_le_of_total_degree_le π = 1)
    (hS : ∀ x, v.domain_vector_condition x 0 → ∃ f : Polynomial K, (∀ i, v.domain_vector_condition (f.coeff i) 0 ∧ v.domain_vector_condition (D (f.coeff i)) 0) ∧ v.domain_vector_condition (f.eval x) 1 ∧
      ¬ v.domain_vector_condition (f.derivative.eval x) 1)
    (hπ : ∀ c : ℕ, 1 ≤ c → (∀ g, v.domain_vector_condition g 0 → v.domain_vector_condition (D g) (-c)) → v.domain_vector_condition (D π) (1 - c))
    (hfin : ∃ c : ℕ, ∀ g, v.domain_vector_condition g 0 → v.domain_vector_condition (D g) (-c)) : ∀ g, v.domain_vector_condition g 0 → v.domain_vector_condition (D g) 0 := by
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    intro h; rw [h, Place_1.valuation_eq_exp_neg_order] at h_loc_6046; exact absurd h_loc_6046 (by decide)
  have step : ∀ c : ℕ, (∀ g, v.domain_vector_condition g 0 → v.domain_vector_condition (D g) (-((c + 1 : ℕ) : ℤ))) → ∀ g, v.domain_vector_condition g 0 → v.domain_vector_condition (D g) (-c) := by
    intro c hb x hx
    obtain ⟨f, hf, hfx, hf'⟩ := hS x hx
    have h_loc_9478 := hπ (c + 1) (by omega) hb
    set y := f.eval x / π
    have hy : v.domain_vector_condition y 0 := by
      by_cases h : f.eval x = 0
      · simp [y, h]
      rw [v.domain_condition_iff_valuation_le h] at hfx
      rw [v.domain_condition_iff_valuation_le (div_ne_zero h uniformizer_ne_zero_1), v.ord_div h uniformizer_ne_zero_1, h_loc_6046]; omega
    have hfy : f.eval x = π * y := by simp only [y]; field_simp
    have hsum : v.domain_vector_condition (f.sum (fun i a => D a * x ^ i)) 0 := by
      rw [Polynomial.sum_def]
      refine Place_1.domain_vector_condition.pol_100 fun i _ => ?_
      simpa using (hf i).2.mul (hx.pow i)
    have h_loc_24210 : v.domain_vector_condition π 1 := (v.domain_condition_iff_valuation_le uniformizer_ne_zero_1).2 h_loc_6046.ge
    have h_loc_18078 : v.domain_vector_condition (D (f.eval x)) (-c) := by
      rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Place_1.domain_vector_condition.add ?_ ?_
      · exact (h_loc_24210.mul (hb y hy)).mono (by push_cast; omega)
      · exact (hy.mul h_loc_9478).mono (by push_cast; omega)
    have h_loc_3471 : v.domain_vector_condition (f.derivative.eval x * D x) (0 + -c) := by
      have e1 : f.derivative.eval x * D x = D (f.eval x) - f.sum (fun i a => D a * x ^ i) := by
        rw [derivation_eval_polynomial]; ring
      rw [e1, zero_add]
      exact h_loc_18078.fg_adjoin_and_is_transcendence_basis (hsum.mono (by omega))
    exact Place_1.domain_vector_condition.cancel_nonzero_differentiable_factor h_loc_3471 (by simpa using hf')
  obtain ⟨c, hc⟩ := hfin
  induction c with
  | zero => simpa using hc
  | succ c ih => exact ih (step c hc)

theorem det_update_col_mul_vec {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (g : Fin n → K)
    (a : Fin n) : (M.updateCol a (M.mulVec g)).det = M.det * g a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec M (M.mulVec g)) a
  rw [Matrix.cramer_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [h]; simp

theorem det_one_update_col_1 {K : Type} [Field K] {n : ℕ} (a : Fin n) (x : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateCol a x).det = x a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec (1 : Matrix (Fin n) (Fin n) K) x) a
  rw [Matrix.cramer_apply, Matrix.adjugate_one, Matrix.one_mulVec] at h
  exact h

theorem det_order_of_column_bound {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (a : Fin n) (m : ℤ) (h1 : ∀ i j, j ≠ a → v.domain_vector_condition (N i j) 0) (h2 : ∀ i, v.domain_vector_condition (N i a) m) :
    v.domain_vector_condition N.det m := by
  rw [Matrix.det_apply]
  refine Place_1.domain_vector_condition.pol_100 fun σ _ => ?_
  have hp : v.domain_vector_condition (∏ i, N (σ i) i) (∑ i, if i = a then m else 0) :=
    Place_1.domain_vector_condition.witt_filtration_finset_prod fun i _ => by
      by_cases h : i = a
      · subst h; simpa using h2 (σ i)
      · simpa [h] using h1 (σ i) i h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hp
  · simpa [h, Units.smul_def] using hp.exi_106

theorem derivation_order_rational_function {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) (D : Derivation k K K) {n : ℕ}
    (s : Fin n → K) (hs0 : ∀ j, v.domain_vector_condition (s j) 0) (hD : ∀ j, v.domain_vector_condition (D (s j)) 0) (P Q : MvPolynomial (Fin n) k)
    (hQ : v.val (aeval s Q) = 1) : v.domain_vector_condition (aeval s P / aeval s Q) 0 ∧ v.domain_vector_condition (D (aeval s P / aeval s Q)) 0 := by
  have h_ne_zero_368 : aeval s Q ≠ 0 := by intro h; rw [h, map_zero] at hQ; exact zero_ne_one hQ
  have hinv : v.domain_vector_condition (aeval s Q)⁻¹ 0 := by
    rw [Place_1.domain_zero_iff_valuation_le_one, map_inv₀, hQ, inv_one]
  have h_loc_19178 : ∀ R : MvPolynomial (Fin n) k, v.domain_vector_condition (D (aeval s R)) 0 := by
    intro R
    rw [derivation_aeval_eq_sum_pderiv_mul_2]
    exact Place_1.domain_vector_condition.pol_100 fun j _ => by simpa using (Place_1.domain_vector_condition.aeval hs0 (pderiv j R)).mul (hD j)
  have hP := Place_1.domain_vector_condition.aeval hs0 P
  have hQ' := Place_1.domain_vector_condition.aeval hs0 Q
  refine ⟨by simpa [div_eq_mul_inv] using hP.mul hinv, ?_⟩
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine Place_1.domain_vector_condition.add ?_ ?_
  · have := hP.mul ((hinv.pow 2).mul (h_loc_19178 Q))
    simpa using this.exi_106
  · simpa using hinv.mul (h_loc_19178 P)

theorem derivation_order_bound_of_small_finrank {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : Place_1 k K} (wed_100 : place_condition s v)
    {v₀} (h : compatible_field_maps (adjoin k (Set.range s)).val v v₀ e) : (∀ D, weighted_witt_matrix_condition v D → v.domain_vector_condition (exists_section_derivative_matrix D s) (e - 1)) ∧
      ∃ D, weighted_witt_matrix_condition v D ∧ exists_section_derivative_matrix D s ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le (exists_section_derivative_matrix D s) = e - 1 := by
  obtain ⟨β, a, h_ne_zero_1056, h_mem_1324, hga⟩ := prime_factor_at_restricted_place hs wed_100 h
  have he : 0 < e := h.1
  have hs0 : ∀ j, v.domain_vector_condition (s j) 0 := wed_100.1
  set g : Fin n → K := fun j => aeval s (pderiv j β) with hg
  have hg0 : ∀ j, v.domain_vector_condition (g j) 0 := fun j => Place_1.domain_vector_condition.aeval hs0 _
  have h_loc_21574 : v.val (g a) = 1 := hga
  have h_ne_zero_927 : g a ≠ 0 := by intro h0; rw [h0, map_zero] at h_loc_21574; exact zero_ne_one h_loc_21574
  have h_loc_453 : v.valuation_pow_degree_le_of_total_degree_le (g a) = 0 := by
    have h1 := (v.domain_condition_iff_valuation_le h_ne_zero_927).1 (hg0 a)
    have h2 : ¬ v.domain_vector_condition (g a) 1 := by rw [Place_1.order_sub_const_iff, h_loc_21574]; exact lt_irrefl _
    rw [v.domain_condition_iff_valuation_le h_ne_zero_927] at h2; omega
  have h_loc_6046 : v.domain_vector_condition v.eventually_norm_sub_fderiv_le_second_variable 1 := (v.domain_condition_iff_valuation_le v.valuation_gap_ne_zero).2 (by simp)
  constructor
  · intro D hD
    have h_loc_20842 : ∀ i, v.domain_vector_condition (D i (aeval s β)) ((e : ℤ) - 1) := fun i =>
      derivation_order_ge_ramification_sub_one v (D i) (fun x hx => hD i x hx) he h_ne_zero_1056 h_mem_1324
    set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D i (s j) with hM
    have hMg : M.mulVec g = fun i => D i (aeval s β) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, M, g, Matrix.of_apply, derivation_aeval_eq_sum_pderiv_mul_2, mul_comm]
    have has_independent_restrictions : v.domain_vector_condition (M.updateCol a (M.mulVec g)).det ((e : ℤ) - 1) := by
      refine det_order_of_column_bound v _ a _ (fun i j hj => ?_) (fun i => ?_)
      · rw [Matrix.updateCol_ne hj]; exact hD i _ (hs0 j)
      · rw [Matrix.updateCol_self, hMg]; exact h_loc_20842 i
    rw [det_update_col_mul_vec] at has_independent_restrictions
    show v.domain_vector_condition M.det _
    refine Place_1.domain_vector_condition.cancel_nonzero_differentiable_factor (m := 0) (u := g a) ?_ ?_
    · rw [zero_add, mul_comm]; exact has_independent_restrictions
    · rw [zero_add, v.domain_condition_iff_valuation_le h_ne_zero_927, h_loc_453]; omega
  · have : Algebra.IsSeparable (adjoin k (Set.range s)) K := separable_of_finrank_lt_char fun p hp' h0 =>
      hp p hp' ((algebraMap k (adjoin k (Set.range s))).injective (by rw [map_natCast, map_zero]; exact h0))
    obtain ⟨d, hd⟩ := exists_coordinate_derivations_2 hs
    have h_le_7055 := ramification_bound_of_small_finrank hp h
    have h_le_4874 : v.domain_vector_condition (g a)⁻¹ 0 := by rw [Place_1.domain_zero_iff_valuation_le_one, map_inv₀, h_loc_21574, inv_one]
    let x : Fin n → K := fun i => if i = a then v.eventually_norm_sub_fderiv_le_second_variable ^ (e - 1) * (g a)⁻¹ else -(g i * (g a)⁻¹)
    let D : Fin n → Derivation k K K := fun i =>
      if i = a then (v.eventually_norm_sub_fderiv_le_second_variable ^ (e - 1) * (g a)⁻¹) • d a else d i - (g i * (g a)⁻¹) • d a
    have hDs : ∀ i j, D i (s j) = (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) K) a x) i j := by
      intro i j
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · subst hi; simp [D, x, hd]
        · simp [D, x, hd, hi]
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        by_cases hi : i = a
        · subst hi; simp [D, hd, Ne.symm hj]
        · simp [D, hd, hi, Ne.symm hj]
    have h_loc_21505 : ∀ i j, v.domain_vector_condition (D i (s j)) 0 := by
      intro i j
      rw [hDs]
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · simp only [x, hi, ite_true]
          exact ((h_loc_6046.pow (e - 1)).mono (by positivity)).mul h_le_4874 |>.mono (by simp)
        · simp only [x, hi, ite_false]
          exact ((hg0 i).mul h_le_4874).exi_106.mono (by simp)
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        split_ifs
        · exact v.order_one_iff_nonunit
        · exact v.local_rank_bound_of_over 0
    have h_loc_19914 : ∀ b, d b (aeval s β) = g b := by
      intro b
      rw [derivation_aeval_eq_sum_pderiv_mul_2]
      simp [hd, g]
    have h_loc_12926 : ∀ i, v.domain_vector_condition (D i (aeval s β)) ((e : ℤ) - 1) := by
      intro i
      by_cases hi : i = a
      · subst hi
        have : D i (aeval s β) = v.eventually_norm_sub_fderiv_le_second_variable ^ (e - 1) := by
          simp only [D, ite_true, Derivation.smul_apply, h_loc_19914, smul_eq_mul]
          field_simp
        rw [this]
        exact (h_loc_6046.pow (e - 1)).mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)
      · have : D i (aeval s β) = 0 := by
          simp only [D, hi, ite_false, Derivation.sub_apply, Derivation.smul_apply, h_loc_19914, smul_eq_mul]
          field_simp; ring
        rw [this]; exact v.local_rank_bound_of_over _
    have h_loc_2086 : exists_section_derivative_matrix D s = v.eventually_norm_sub_fderiv_le_second_variable ^ (e - 1) * (g a)⁻¹ := by
      unfold exists_section_derivative_matrix
      have : (Matrix.of fun i j => D i (s j)) = Matrix.updateCol 1 a x := by
        ext i j; exact hDs i j
      rw [this, det_one_update_col_1]; simp [x]
    refine ⟨D, fun i y hy => ?_, ?_, ?_⟩
    · refine derivation_order_of_integral_coefficients v (D i) v.eventually_norm_sub_fderiv_le_second_variable v.uniformizer_order (fun z hz => ?_)
        (derivation_order_of_uniformizer_bound v (D i) he h_le_7055 h_ne_zero_1056 h_mem_1324 (h_loc_12926 i)) (derivation_order_at_place hs wed_100 (D i) (h_loc_21505 i)) y hy
      obtain ⟨f, h_loc_16179, hfx, hf'⟩ := place_bound_of_independent_generators hs hp wed_100 h z hz
      refine ⟨f, fun l => ?_, hfx, hf'⟩
      obtain ⟨P, Q, hQ, hc⟩ := h_loc_16179 l
      rw [hc]
      exact derivation_order_rational_function v (D i) s hs0 (h_loc_21505 i) P Q hQ
    · rw [h_loc_2086]; exact mul_ne_zero (pow_ne_zero _ v.valuation_gap_ne_zero) (inv_ne_zero h_ne_zero_927)
    · rw [h_loc_2086, v.valuation_exponent_mul (pow_ne_zero _ v.valuation_gap_ne_zero) (inv_ne_zero h_ne_zero_927), v.valuation_exponent_pow, Place_1.uniformizer_order, Place_1.valuation_exponent_inv_3,
        h_loc_453]
      push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
def bigraded_ideal_condition (S : BigradedVariableIdeal k) (δ J : S.R) : Prop := δ ∉ S.I ∧ J ∉ S.I ∧ ∃ (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
  (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R), J = N.det ∧ (∀ s, g s ∈ S.I) ∧ ∀ b i,
    δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i - ∑ s, c b s * pderiv i (g s) ∈ S.I
theorem pderiv_right_rename_left {k : Type} [Field k] {n M : ℕ} (c : MvPolynomial (Fin n) k) (j' : Fin M) :
    pderiv (Sum.inr j') ((rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, rename_X, pderiv_X]
    simp [Pi.single_apply]

theorem aeval_right_variable {k : Type} [Field k] {n M : ℕ} (χ : Polynomial (MvPolynomial (Fin n) k)) (j j' : Fin M) :
    pderiv (Sum.inr j') (χ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom
      (X (Sum.inr j))) = if j = j' then (Polynomial.derivative χ).eval₂
        (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom (X (Sum.inr j)) else 0 := by
  induction χ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
    split_ifs <;> simp
  | monomial m c =>
    rw [Polynomial.eval₂_monomial, Derivation.leibniz]
    have h0 := pderiv_right_rename_left (M := M) c j'
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0 ⊢
    rw [h0, smul_zero, add_zero, Derivation.leibniz_pow, pderiv_X, Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial]
    split_ifs with h
    · subst h
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one, RingHom.coe_coe, map_mul, map_natCast]
      ring
    · simp [Pi.single_apply, Ne.symm h]

theorem exists_separable_coordinate_relation {k : Type} [Field k] [CharZero k] (S : BigradedVariableIdeal k) (j : Fin S.M) :
    ∃ χ : Polynomial (MvPolynomial (Fin S.n) k),
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I ∧
      (Polynomial.derivative χ).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (X (Sum.inr j)) ∉ S.I := by
  classical
  have hex : ∃ m : ℕ, ∃ χ : Polynomial (MvPolynomial (Fin S.n) k), χ ≠ 0 ∧ χ.natDegree = m ∧
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I := by
    obtain ⟨χ, hm, h⟩ := S.integral j
    exact ⟨_, χ, hm.ne_zero, rfl, h⟩
  obtain ⟨χ, eva_108, exists_weighted_homogeneous_monic_relation, hmem⟩ := Nat.find_spec hex
  refine ⟨χ, hmem, fun hd => ?_⟩
  by_cases h0 : χ.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hmem
    have hc := S.indep _ hmem
    apply eva_108
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  · have h_ne_zero_1276 : Polynomial.derivative χ ≠ 0 := by
      intro h
      exact h0 (Polynomial.derivative_eq_zero.mp h)
    have hlt := Polynomial.natDegree_derivative_lt h0
    have stable_subspace_of_commuting_span := Nat.find_min' hex ⟨_, h_ne_zero_1276, rfl, hd⟩
    omega

theorem derivation_aeval_chain_rule_1 {κ σ K : Type} [CommRing κ] [Fintype σ] [CommRing K] [Algebra κ K]
    (D : Derivation κ K K) (y : σ → K) (P : MvPolynomial σ κ) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, pderiv_X, Pi.single_apply]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      map_one, map_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp [pderiv_X]
      · intro b _ hb
        simp [pderiv_X, Pi.single_apply, Ne.symm hb]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem derivation_aeval_4 {κ K : Type} [CommRing κ] [Field K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) (x : K) (p : Polynomial T) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a =>
    have ha : D (algebraMap T K a) = 0 := hT _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

theorem derivation_eq_zero_of_integral_1 {κ K : Type} [CommRing κ] [Field K] [CharZero K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) {x : K} (hx : IsIntegral T x) : D x = 0 := by
  have : CharZero T := ⟨fun a b h => by
    have := congrArg (fun z : T => (z : K)) h
    simpa using this⟩
  have hex : ∃ m : ℕ, ∃ p : Polynomial T, p ≠ 0 ∧ p.natDegree = m ∧ Polynomial.aeval x p = 0 := by
    obtain ⟨p, hm, hp⟩ := hx
    exact ⟨_, p, hm.ne_zero, rfl, hp⟩
  classical
  obtain ⟨p, hp0, hpd, hpx⟩ := Nat.find_spec hex
  by_contra hD
  have h1 := derivation_aeval_4 D T hT x p
  rw [hpx, map_zero] at h1
  have h2 : Polynomial.aeval x (Polynomial.derivative p) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hD
  have exists_weighted_homogeneous_monic_relation : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hpx hp0
    simp only [Polynomial.aeval_C, Polynomial.algebraMap_apply] at hpx
    have : p.coeff 0 = 0 := by
      have : ((p.coeff 0 : T) : K) = 0 := hpx
      exact_mod_cast this
    exact hp0 (by rw [this, map_zero])
  have has_matrix_derivative_at_ratio : Polynomial.derivative p ≠ 0 := by
    intro h
    exact exists_weighted_homogeneous_monic_relation (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative p).natDegree < p.natDegree := Polynomial.natDegree_derivative_lt exists_weighted_homogeneous_monic_relation
  have := Nat.find_min' hex ⟨_, has_matrix_derivative_at_ratio, rfl, h2⟩
  omega

theorem coordinate_mem_subring_closure {k : Type} [Field k] (S : BigradedVariableIdeal k) {K : Type} [Field K] [Algebra k K] (y : S.ι → K)
    (hy : S.power_series_evaluation_condition y) (a : Fin S.n) : IsIntegral (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) (y (.inl a)) := by
  by_contra eva_108
  have hmem : y (.inl a) ∉ (integralClosure (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) K).toSubring := fun h => eva_108 h
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at hmem
  push Not at hmem
  obtain ⟨⟨O, hs⟩, hO⟩ := hmem
  have h_loc_24236 : Over k O := fun c => hs (Or.inr ⟨c, rfl⟩)
  have hp := S.pole K y O h_loc_24236 hy
  have hL : sup_coordinate_valuation O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (hs (Or.inl ⟨i, rfl⟩))
  have h1 : 1 < O.valuation (y (.inl a)) := by
    rw [← not_le, O.valuation_le_one_iff]; exact hO
  have h2 : O.valuation (y (.inl a)) ≤ sup_coordinate_valuation O (fun i => y (.inl i)) :=
    Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ a)
  have h3 : 1 < max 1 (sup_coordinate_valuation O (fun i => y (.inl i))) := lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_max_right _ _)
  have h4 : 1 < max 1 (sup_coordinate_valuation O (fun i => y (.inl i))) ^ S.d := one_lt_pow₀ h3 (by have := S.two_le; omega)
  rw [← hp, max_eq_left hL] at h4
  exact lt_irrefl _ h4

theorem exists_derivation_of_formally_etale {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) K] [IsScalarTower k (MvPolynomial (Fin n) k) K]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) k) K] (a : Fin n) :
    ∃ D : Derivation k K K, ∀ b, D (algebraMap (MvPolynomial (Fin n) k) K (X b)) = if b = a then 1 else 0 := by
  let d : Derivation k (MvPolynomial (Fin n) k) K := MvPolynomial.mkDerivation k (fun b => if b = a then (1 : K) else 0)
  let L : Ω[K⁄k] →ₗ[K] K := (d.liftKaehlerDifferential.liftBaseChange K).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) K).symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D k K), fun b => ?_⟩
  show L (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D, d, MvPolynomial.mkDerivation_X]

theorem integral_extension_injective_map {P A K : Type} [CommRing P] [IsDomain P] [CommRing A] [IsDomain A] [Field K]
    [Algebra P A] [Algebra A K] [IsFractionRing A K] [Algebra P K] [IsScalarTower P A K] [Algebra.IsIntegral P A]
    [CharZero K] (hinj : Function.Injective (algebraMap P A)) : Algebra.FormallyEtale P K := by
  have h_inj_67 : Function.Injective (algebraMap P K) := by
    rw [IsScalarTower.algebraMap_eq P A K]
    exact (IsFractionRing.injective A K).comp hinj
  haveI : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).mpr h_inj_67
  letI := FractionRing.liftAlgebra P K
  haveI := FractionRing.isScalarTower_liftAlgebra P K
  haveI : Algebra.IsAlgebraic (FractionRing P) K := isAlgebraic_of_isFractionRing P A (FractionRing P) K
  haveI : CharZero (FractionRing P) := (algebraMap (FractionRing P) K).charZero
  haveI : Algebra.IsSeparable (FractionRing P) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (FractionRing P) K := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale P (FractionRing P) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  exact Algebra.FormallyEtale.comp P (FractionRing P) K

theorem exists_field_realization {k : Type} [Field k] [CharZero k] (S : BigradedVariableIdeal k)
    [Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)]
    (hρ : ∀ p, algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) p = Ideal.Quotient.mk S.I (rename Sum.inl p)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.GeneralPosition_1 y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  have : S.I.IsPrime := S.prime
  letI : SMul (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := Algebra.toSMul
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => algebraMap (S.R ⧸ S.I) _ (Ideal.Quotient.mk S.I (X i))
  have exi_115 : ∀ Q : S.R, aeval y Q = algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I Q) := by
    intro Q
    have h1 : (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
      ext i; simp [y]
    rw [h1]; rfl
  have hmem : ∀ Q : S.R, aeval y Q = 0 ↔ Q ∈ S.I := by
    intro Q
    rw [exi_115, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨FractionRing (S.R ⧸ S.I), inferInstance, inferInstance, y, ?_, ?_⟩
  · ext Q
    simp only [BigradedVariableIdeal.GeneralPosition_1, eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
    exact hmem Q
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem] at hp
    exact S.indep p hp
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [hρ, MvPolynomial.algebraMap_eq, rename_C]; rfl)
  letI : Algebra (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    ((algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
      (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I))).toAlgebra
  letI : SMul (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) := Algebra.toSMul
  haveI : IsScalarTower (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change _ = algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (algebraMap k _ c))
      rw [← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I),
        ← IsScalarTower.algebraMap_apply k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))])
  haveI : Algebra.IsIntegral (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := by
    constructor
    intro q
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk S.I (C c) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (C c) := by
        rw [hρ, rename_C]
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with b | j
      · have : Ideal.Quotient.mk S.I (X (Sum.inl b)) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b) := by
          rw [hρ, rename_X]
        rw [this]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := S.integral j
        refine ⟨χ, hm, ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem] at hχ
        rw [← hχ, Polynomial.hom_eval₂]
        congr 1
        ext p <;> simp only [RingHom.comp_apply, hρ] <;> rfl
  haveI : CharZero (FractionRing (S.R ⧸ S.I)) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing (S.R ⧸ S.I))).injective
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    integral_extension_injective_map hinj
  intro a
  obtain ⟨D, hD⟩ := exists_derivation_of_formally_etale (K := FractionRing (S.R ⧸ S.I)) (k := k) a
  refine ⟨D, fun b => ?_⟩
  rw [← hD b]
  change _ = D (algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b)))
  rw [hρ, rename_X]

theorem exists_dual_coordinate_derivation {k : Type} [Field k] [CharZero k] (S : BigradedVariableIdeal k) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.GeneralPosition_1 y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  letI : Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) :=
    ((Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)).toRingHom.toAlgebra
  exact exists_field_realization S (fun _ => rfl)

theorem coordinate_derivation_matrix {k : Type} [Field k] (S : BigradedVariableIdeal k) {K : Type} [Field K] [CharZero K] [Algebra k K]
    (y : S.ι → K) (hy : S.power_series_evaluation_condition y) (D : Fin S.n → Derivation k K K)
    (hD : ∀ a b, D a (y (.inl b)) = if b = a then 1 else 0) :
    (Matrix.of fun a b => D a (aeval y (S.F (.inl b)))).det ≠ 0 := by
  intro h0
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  let D' : Derivation k K K := ∑ a, v a • D a
  have hD' : ∀ x, D' x = ∑ a, v a * D a x := by
    intro x
    simp only [D', _root_.sum_apply, Derivation.smul_apply, smul_eq_mul]
  have hz : ∀ b, D' (aeval y (S.F (.inl b))) = 0 := by
    intro b
    have := congrFun wed_100 b
    rw [hD']
    simpa [Matrix.vecMul, dotProduct] using this
  have hT : ∀ x ∈ Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K)), D' x = 0 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · exact hz b
      · exact D'.map_algebraMap c
    | zero => exact D'.map_zero
    | one => exact D'.map_one_eq_zero
    | add x z _ _ hx hz => rw [D'.map_add, hx, hz, add_zero]
    | neg x _ hx => rw [D'.map_neg, hx, neg_zero]
    | mul x z _ _ hx hz => rw [D'.leibniz, hx, hz, smul_zero, smul_zero, add_zero]
  apply height_cons_one_le_sum
  funext a'
  have h1 := derivation_eq_zero_of_integral_1 D' _ hT (coordinate_mem_subring_closure S y hy a')
  rw [hD'] at h1
  simpa [hD] using h1

theorem section_derivative_matrix_relation {k : Type} [Field k] (S : BigradedVariableIdeal k) {K : Type} [Field K] [Algebra k K]
    (y : S.ι → K) (hy : S.power_series_evaluation_condition y) (D : Derivation k K K) (a : Fin S.n)
    (hD : ∀ b, D (y (.inl b)) = if b = a then 1 else 0) (δ : S.R) (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
    (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R) (hg : ∀ s, g s ∈ S.I)
    (h : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I) (b : Fin S.n) :
    aeval y (N a b) = aeval y δ * D (aeval y (S.F (.inl b))) := by
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => hy hP
  have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D (y i) = 0 := by
    intro s
    rw [← derivation_aeval_chain_rule_1, hz _ (hg s), D.map_zero]
  have hi : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
      aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
    intro i
    have := hz _ (h b i)
    simp only [map_sub, map_mul, map_sum] at this
    linear_combination this
  rw [derivation_aeval_chain_rule_1, Finset.mul_sum]
  have : ∑ i, aeval y δ * (aeval y (pderiv i (S.F (.inl b))) * D (y i)) =
      ∑ i, aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) * D (y i) +
        ∑ s, aeval y (c b s) * ∑ i, aeval y (pderiv i (g s)) * D (y i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun s i => aeval y (c b s) * (aeval y (pderiv i (g s)) * D (y i))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hi i, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [this]
  simp only [hgs, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    map_zero, zero_mul, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem exists_bigraded_matrix_data [CharZero k] (S : BigradedVariableIdeal k) : ∃ δ J, bigraded_ideal_condition S δ J := by
  obtain ⟨K, _, _, y, hy, hD⟩ := exists_dual_coordinate_derivation S
  choose D hD using hD
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose χ h_loc_9316 h_loc_20861 using exists_separable_coordinate_relation S
  let g : Fin S.M → S.R := fun j =>
    (χ j).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j))
  let e : Fin S.M → S.R := fun j =>
    (Polynomial.derivative (χ j)).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (X (Sum.inr j))
  let δ : S.R := ∏ j, e j
  let c : Fin S.n → Fin S.M → S.R := fun b j =>
    (∏ j' ∈ Finset.univ.erase j, e j') * pderiv (Sum.inr j) (S.F (Sum.inl b))
  let N : Matrix (Fin S.n) (Fin S.n) S.R := Matrix.of fun a b =>
    δ * pderiv (Sum.inl a) (S.F (Sum.inl b)) - ∑ j, c b j * pderiv (Sum.inl a) (g j)
  have hprime := S.prime
  have hδ : δ ∉ S.I := by
    intro h
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact h_loc_20861 j hj
  have hcong : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I := by
    intro b i
    rcases i with a | j'
    · simp only [Sum.elim_inl, N, Matrix.of_apply, sub_sub_cancel, sub_self]
      exact S.I.zero_mem
    · have hpd : ∀ j, pderiv (Sum.inr j') (g j) = if j = j' then e j else 0 :=
        fun j => aeval_right_variable (χ j) j j'
      simp only [Sum.elim_inr, sub_zero, hpd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : δ = (∏ j'' ∈ Finset.univ.erase j', e j'') * e j' := (Finset.prod_erase_mul _ _ (Finset.mem_univ j')).symm
      have h0 : δ * pderiv (Sum.inr j') (S.F (Sum.inl b)) - c b j' * e j' = 0 := by
        simp only [c]; rw [this]; ring
      rw [h0]; exact S.I.zero_mem
  have h_loc_6318 : ∀ s, g s ∈ S.I := h_loc_9316
  refine ⟨δ, N.det, hδ, ?_, N, S.M, g, c, rfl, h_loc_6318, hcong⟩
  have hyI : ∀ P, P ∈ S.I ↔ aeval y P = 0 := by
    intro P
    rw [← hy]
    rfl
  rw [hyI]
  have is_unit_of_matrix_base_change : (aeval y : S.R →ₐ[k] K).toRingHom.mapMatrix N =
      aeval y δ • Matrix.of fun a b => D a (aeval y (S.F (.inl b))) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact section_derivative_matrix_relation S y (le_of_eq hy.symm) (D a) a (hD a) δ N S.M g c h_loc_6318 hcong b
  have dif_105 := RingHom.map_det (aeval y : S.R →ₐ[k] K).toRingHom N
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at dif_105
  rw [dif_105]
  simp only [AlgHom.toRingHom_eq_coe] at is_unit_of_matrix_base_change
  rw [is_unit_of_matrix_base_change, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ ?_) (coordinate_derivation_matrix S y (le_of_eq hy.symm) D hD)
  exact fun h => hδ ((hyI δ).mpr h)
def PlaneCurveParametrizationData (O : ValuationSubring Ω) (E : Set Ω) (β : Ω) : Prop := β ∈ E ∧ β ≠ 0 ∧ O.valuation β < 1 ∧
  ∀ a ∈ E, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation β ^ n
variable {S : BigradedVariableIdeal k} {δ J : S.R} {y y' : S.ι → Ω} {O : ValuationSubring Ω} {D D' : Ideal S.R}
theorem valuation_lt_one_iff_zero_or_inv_not_mem_2 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, not_le, A.valuation.one_lt_val_iff (inv_ne_zero hx), inv_inv]

theorem comap_valuation_lt_one_iff_map_lt_one {K L : Type} [Field K] [Field L] (f : K →+* L) (A : ValuationSubring L) (x : K) :
    (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_zero_or_inv_not_mem_2, valuation_lt_one_iff_zero_or_inv_not_mem_2, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuation_eq_of_mutual_quotients {K : Type} [Field K] (A : ValuationSubring K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a / b ∈ A) (h2 : b / a ∈ A) : A.valuation a = A.valuation b := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀] at h1 h2
  have ha' : A.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  exact le_antisymm ((div_le_one₀ (zero_lt_iff.2 hb')).1 h1) ((div_le_one₀ (zero_lt_iff.2 ha')).1 h2)

theorem adjoin_coordinate_subtypes_eq_top {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (s : ι → Ω) :
    adjoin k (Set.range fun a => (⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ : adjoin k (Set.range s))) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨x, hx⟩ -
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact subset_adjoin _ _ ⟨a, rfl⟩
  | algebraMap c => exact _root_.algebraMap_mem _ c
  | add x y hx hy ihx ihy => exact add_mem ihx ihy
  | inv x hx ih => exact inv_mem ih
  | mul x y hx hy ihx ihy => exact mul_mem ihx ihy

theorem finite_dimensional_of_eq_top_1 {k E : Type} [Field k] [Field E] [Algebra k E] (L : IntermediateField k E) (h : L = ⊤) :
    FiniteDimensional L E := by
  subst h
  exact Module.finite_of_finrank_eq_succ IntermediateField.finrank_top

open IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_adjoin_independent_1 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} (s : Fin n → Ω)
    (hs : AlgebraicIndependent k s) : Algebra.trdeg k (adjoin k (Set.range s)) = n := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range s)) k (Algebra.adjoin k (Set.range s))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range s)) (A := adjoin k (Set.range s)), add_zero] at h1
  rw [← h1, ← hs.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp
theorem aeval_quotient_left_coordinates {k : Type} [Field k] (S : BigradedVariableIdeal k) (D : Ideal S.R) (hD : D.IsPrime) (hI : S.I ≤ D) :
    Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸ RingHom.ker
      (aeval (fun a => Ideal.Quotient.mk D (X (Sum.inl a) : S.R)) : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) =
      Algebra.trdeg k (S.R ⧸ D) := by
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  set A := Algebra.adjoin k (Set.range f) with hA
  have e1 : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) = Algebra.trdeg k A :=
    ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq
  rw [e1]
  have : IsDomain (S.R ⧸ D) := Ideal.Quotient.isDomain D
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A (S.R ⧸ D) := (faithfulSMul_iff_algebraMap_injective A _).mpr Subtype.val_injective
  let g : MvPolynomial (Fin S.n) k →+* A :=
    (aeval fun a => (⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A)).toRingHom
  have hg : (algebraMap A (S.R ⧸ D)).comp g =
      (Ideal.Quotient.mk D).comp (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [g]
      rfl
    · intro a
      simp [g, f]
  have hx : ∀ i : S.ι, IsIntegral A (Ideal.Quotient.mk D (X i : S.R)) := by
    rintro (a | j)
    · show IsIntegral A (algebraMap A (S.R ⧸ D) ⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
      exact isIntegral_algebraMap
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map g, hm.map g, ?_⟩
      rw [Polynomial.eval₂_map, hg, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hI hχ
  have : Algebra.IsIntegral A (S.R ⧸ D) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk D (C c : S.R) = algebraMap A (S.R ⧸ D) (algebraMap k A c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hx i)
  have h2 := trdeg_add_eq k A (A := S.R ⧸ D)
  rw [trdeg_eq_zero (R := A) (A := S.R ⧸ D), add_zero] at h2
  exact h2
theorem exists_plane_curve_parametrization (hy : S.GeneralPosition_1 y) (hD : S.is_metric_interpolant D) (hc : valuation_relation_condition O y D) :
    ∃ β, PlaneCurveParametrizationData O (adjoin k (Set.range fun a => y (.inl a))) β := by
  set s : Fin S.n → Ω := fun a => y (.inl a) with hs
  set E := adjoin k (Set.range s) with hE
  set t : Fin S.n → E := fun a => ⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ with ht
  have : FiniteDimensional (adjoin k (Set.range t)) E := finite_dimensional_of_eq_top_1 _ (adjoin_coordinate_subtypes_eq_top s)
  set O' := O.comap (algebraMap E Ω) with h_loc_12522
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  have exists_det_difference_representation : ∀ P, P ∈ RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) ↔
      rename Sum.inl P ∈ D := by
    intro P
    have : (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) = (Ideal.Quotient.mkₐ k D).comp (rename Sum.inl) :=
      MvPolynomial.algHom_ext fun a => by simp [f]
    rw [RingHom.mem_ker, this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hcoe : ∀ P : MvPolynomial (Fin S.n) k, algebraMap E Ω (aeval t P) = aeval s P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]; rfl
  have h_mem_2130 : valuation_relation_condition O' t (RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) := by
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hc.1 c
    · rw [ValuationSubring.mem_comap]
      exact hc.2.1 (.inl i)
    · rw [exists_det_difference_representation, hc.2.2, aeval_rename, comap_valuation_lt_one_iff_map_lt_one, hcoe]
      exact Iff.rfl
  have hind : AlgebraicIndependent k s := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h1 : rename Sum.inl P ∈ eval_eq_zero_of_mapped_theta_vanishing k y := by
      rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, aeval_rename]
      exact hP
    rw [hy] at h1
    exact S.indep P h1
  have trace_bound_of_entry_bounds : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) + 1 = Algebra.trdeg k E := by
    rw [aeval_quotient_left_coordinates S D hD.1 hD.2.1, hD.2.2, trdeg_adjoin_independent_1 s hind]
  obtain ⟨v, wed_100, -⟩ := exists_place_of_valuation_subring_1 t O' _ h_mem_2130 trace_bound_of_entry_bounds
  have hmem : ∀ x : E, x ∈ O' ↔ v.domain_vector_condition x 0 := by
    intro x
    rw [← wed_100, Place_1.domain_zero_iff_valuation_le_one]
    exact Iff.rfl
  have hu : (v.eventually_norm_sub_fderiv_le_second_variable : E) ≠ 0 := v.valuation_gap_ne_zero
  refine ⟨algebraMap E Ω v.eventually_norm_sub_fderiv_le_second_variable, v.eventually_norm_sub_fderiv_le_second_variable.2, (map_ne_zero _).2 hu, ?_, ?_⟩
  · rw [← comap_valuation_lt_one_iff_map_lt_one (algebraMap E Ω) O, valuation_lt_one_iff_zero_or_inv_not_mem_2]
    right
    rw [hmem, v.domain_condition_iff_valuation_le (inv_ne_zero hu), Place_1.valuation_exponent_inv_3, Place_1.uniformizer_order]
    norm_num
  · intro a ha ha0
    set a' : E := ⟨a, ha⟩
    have ha' : a' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
    refine ⟨v.valuation_pow_degree_le_of_total_degree_le a', ?_⟩
    have hz : v.eventually_norm_sub_fderiv_le_second_variable ^ v.valuation_pow_degree_le_of_total_degree_le a' ≠ 0 := zpow_ne_zero _ hu
    have key : ∀ b c : E, b ≠ 0 → c ≠ 0 → v.valuation_pow_degree_le_of_total_degree_le b = v.valuation_pow_degree_le_of_total_degree_le c → algebraMap E Ω b / algebraMap E Ω c ∈ O := by
      intro b c hb hc' h
      rw [← map_div₀, ← ValuationSubring.mem_comap, hmem, v.domain_condition_iff_valuation_le (div_ne_zero hb hc'), Place_1.ord_div _ hb hc', h,
        sub_self]
    have h_loc_11950 : v.valuation_pow_degree_le_of_total_degree_le a' = v.valuation_pow_degree_le_of_total_degree_le (v.eventually_norm_sub_fderiv_le_second_variable ^ v.valuation_pow_degree_le_of_total_degree_le a') := by rw [Place_1.valuation_exponent_zpow_1, Place_1.uniformizer_order, mul_one]
    rw [← map_zpow₀, ← map_zpow₀ (algebraMap E Ω)]
    show O.valuation (algebraMap E Ω a') = _
    exact valuation_eq_of_mutual_quotients O ((map_ne_zero _).2 ha') ((map_ne_zero _).2 hz) (key _ _ ha' hz h_loc_11950)
      (key _ _ hz ha' h_loc_11950.symm)
theorem integral_of_subalgebra_le {A B : Subalgebra k Ω} (h : A ≤ B) {x : Ω} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem aeval_mem_adjoin_range {n : ℕ} (t : Fin n → Ω) (P : MvPolynomial (Fin n) k) :
    aeval t P ∈ Algebra.adjoin k (Set.range t) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

theorem integral_coordinates_and_positive_degree (S : BigradedVariableIdeal k) (y : S.ι → Ω) (hy : S.GeneralPosition_1 y) :
    AlgebraicIndependent k (fun a => y (.inl a)) ∧
    (∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => y (.inl a))) (y i)) ∧
    0 < (adjoin k (Set.range fun a => y (.inl a))).relfinrank (S.exists_bounded_conjugate_fields y) := by
  set t : Fin S.n → Ω := fun a => y (.inl a) with ht
  have field_condition_of_dehomogenization_1 : (aeval y).comp (rename (Sum.inl : Fin S.n → S.ι)) = (aeval t : MvPolynomial (Fin S.n) k →ₐ[k] Ω) := by
    ext a; simp [ht]
  have hind : AlgebraicIndependent k t := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← hy]
    change aeval y (rename Sum.inl P) = 0
    rw [← AlgHom.comp_apply, field_condition_of_dehomogenization_1]
    exact hP
  have hint : ∀ i, IsIntegral (Algebra.adjoin k (Set.range t)) (y i) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := Ω)
        (x := (⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin k (Set.range t)))
    · obtain ⟨χ, hχ, h_mem_743⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range t) :=
        (aeval t).codRestrict _ (aeval_mem_adjoin_range t)
      refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := by
        rw [← hy] at h_mem_743
        exact h_mem_743
      have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom
        (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j))
      have e : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ.toRingHom =
          (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom.comp
            (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom := by
        refine RingHom.ext fun P => ?_
        change aeval t P = aeval y (rename Sum.inl P)
        rw [← AlgHom.comp_apply, field_condition_of_dehomogenization_1]
      rw [e]
      have h2 : (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
      rw [← h2, ← h1]
      exact h0
  refine ⟨hind, hint, ?_⟩
  have hle : adjoin k (Set.range t) ≤ S.exists_bounded_conjugate_fields y :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
  rw [relfinrank_eq_finrank_of_le hle]
  have hE : extendScalars hle = adjoin (adjoin k (Set.range t)) (Set.range y) := extendScalars_adjoin hle
  have hfd : FiniteDimensional (adjoin k (Set.range t)) (adjoin (adjoin k (Set.range t)) (Set.range y)) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact integral_of_subalgebra_le (algebra_adjoin_le_adjoin k _) (hint i)
  have : FiniteDimensional (adjoin k (Set.range t)) (extendScalars hle) := by rw [hE]; exact hfd
  exact Module.finrank_pos

theorem place_extension_of_small_degree {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) (v : Place_1 k K)
    (wed_100 : place_condition s v) (β : K) (hβ : β ∈ adjoin k (Set.range s)) (h_ne_zero_1056 : β ≠ 0) (h_le_1699 : v.val β < 1)
    (hgen : ∀ a ∈ adjoin k (Set.range s), a ≠ 0 → ∃ m : ℤ, v.val a = v.val β ^ m) :
    (∀ D : Fin n → Derivation k K K, weighted_witt_matrix_condition v D → v.domain_vector_condition (exists_section_derivative_matrix D s) (v.valuation_pow_degree_le_of_total_degree_le β - 1)) ∧
      ∃ D : Fin n → Derivation k K K, weighted_witt_matrix_condition v D ∧ exists_section_derivative_matrix D s ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le (exists_section_derivative_matrix D s) = v.valuation_pow_degree_le_of_total_degree_le β - 1 := by
  set E := adjoin k (Set.range s) with hE
  have hrk : 0 < exi_111 E.val := by
    unfold exi_111
    rw [IntermediateField.fieldRange_val]
    exact Module.finrank_pos
  obtain ⟨⟨v₀, e⟩, hL, -⟩ := exists_uniform_section_delta E.val hrk v
  have hft := derivation_order_bound_of_small_finrank hs hp wed_100 hL
  have he : 0 < e := hL.1
  have h_loc_11950 : v.valuation_pow_degree_le_of_total_degree_le β = e := by
    set a : E := v₀.eventually_norm_sub_fderiv_le_second_variable
    have ha0 : (a : K) ≠ 0 := fun h0 => v₀.valuation_gap_ne_zero (Subtype.ext h0)
    obtain ⟨m, hm⟩ := hgen (a : K) a.2 ha0
    have h1 : v.valuation_pow_degree_le_of_total_degree_le (a : K) = m * v.valuation_pow_degree_le_of_total_degree_le β := by
      rw [Place_1.valuation_pow_degree_le_of_total_degree_le, hm, WithZero.log_zpow, Place_1.valuation_pow_degree_le_of_total_degree_le, smul_eq_mul]
      ring
    have h2 : v.valuation_pow_degree_le_of_total_degree_le (a : K) = e * v₀.valuation_pow_degree_le_of_total_degree_le a := hL.2 a
    rw [Place_1.uniformizer_order, mul_one] at h2
    set b : E := ⟨β, hβ⟩
    have h3 : v.valuation_pow_degree_le_of_total_degree_le β = e * v₀.valuation_pow_degree_le_of_total_degree_le b := hL.2 b
    have h4 : 1 ≤ v.valuation_pow_degree_le_of_total_degree_le β := by
      have := (v.order_sub_const_iff (u := β)).2 h_le_1699
      exact (v.domain_condition_iff_valuation_le h_ne_zero_1056).1 this
    have lie_bracket_eq_zero_of_ne : (0 : ℤ) < e := by exact_mod_cast he
    have h5 : 1 ≤ v₀.valuation_pow_degree_le_of_total_degree_le b := by
      by_contra hc
      push Not at hc
      have : (e : ℤ) * v₀.valuation_pow_degree_le_of_total_degree_le b ≤ 0 := by nlinarith
      omega
    have abv_100 : (e : ℤ) * (m * v₀.valuation_pow_degree_le_of_total_degree_le b) = e * 1 := by
      linear_combination (-1 : ℤ) * h1 + h2 - m * h3
    have h7 : m * v₀.valuation_pow_degree_le_of_total_degree_le b = 1 := mul_left_cancel₀ (ne_of_gt lie_bracket_eq_zero_of_ne) abv_100
    have h_loc_9582 : v₀.valuation_pow_degree_le_of_total_degree_le b = 1 := Int.eq_one_of_mul_eq_one_left (by omega) h7
    rw [h3, h_loc_9582, mul_one]
  rw [h_loc_11950]
  exact hft

theorem place_residue_eq_local_residue {K : Type} [Field K] [Algebra k K] (v : Place_1 k K) {a : K} (h : a ∈ place_valuation_subring v) :
    dist_le_of_rare_residue_error v a = IsLocalRing.residue (place_valuation_subring v) ⟨a, h⟩ := by
  unfold dist_le_of_rare_residue_error; rw [dite_cond_eq_true (eq_true h)]

theorem aeval_mem_and_residue_eq {K ι : Type} [Field K] [Algebra k K] (v : Place_1 k K) (x : ι → K)
    (hx : ∀ i, x i ∈ place_valuation_subring v) (P : MvPolynomial ι k) :
    ∃ h : aeval x P ∈ place_valuation_subring v, dist_le_of_rare_residue_error v (aeval x P) = aeval (fun i => dist_le_of_rare_residue_error v (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : aeval x (C c : MvPolynomial ι k) ∈ place_valuation_subring v := by simpa using algebra_map_mem_of_abs_le_one v c
    refine ⟨h0, ?_⟩
    rw [place_residue_eq_local_residue v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h3 : aeval x (p + q) ∈ place_valuation_subring v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h3, ?_⟩
    rw [place_residue_eq_local_residue v h3, map_add (aeval fun i => dist_le_of_rare_residue_error v (x i)), ← e1, ← e2,
      place_residue_eq_local_residue v h1, place_residue_eq_local_residue v h2, ← map_add]
    congr 1
    ext
    simp
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h3 : aeval x (p * X i) ∈ place_valuation_subring v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hx i)
    refine ⟨h3, ?_⟩
    rw [place_residue_eq_local_residue v h3, map_mul (aeval fun i => dist_le_of_rare_residue_error v (x i)), ← e1, aeval_X,
      place_residue_eq_local_residue v h1, place_residue_eq_local_residue v (hx i), ← map_mul]
    congr 1
    ext
    simp

theorem valuation_bound_congr_1 {L : Type} [Field L] [Algebra k L] (S T : Set L) (hST : S ⊆ adjoin k T)
    (hT : ∀ t ∈ T, IsAlgebraic (adjoin k S) t) : trdeg_of_independent_coordinate_polynomials k S = trdeg_of_independent_coordinate_polynomials k T := by
  have hAB : adjoin k S ≤ adjoin k T := adjoin_le_iff.2 hST
  have hle : adjoin k T ≤ (algebraicClosure (adjoin k S) L).restrictScalars k :=
    adjoin_le_iff.2 fun t ht => (mem_algebraicClosure_iff).2 (hT t ht)
  have halg : Algebra.IsAlgebraic (adjoin k S) (extendScalars hAB) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).2 ((mem_algebraicClosure_iff).1 (hle x.2))⟩
  have : FaithfulSMul (adjoin k S) (extendScalars hAB) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have log_height_add_le_of_finrank_le := trdeg_add_eq k (adjoin k S) (A := extendScalars hAB)
  have h0 : Algebra.trdeg (adjoin k S) (extendScalars hAB) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at log_height_add_le_of_finrank_le
  unfold trdeg_of_independent_coordinate_polynomials
  rw [log_height_add_le_of_finrank_le]
  exact AlgEquiv.trdeg_eq
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

theorem integral_over_lifted_adjoin {K ι' : Type} [Field K] [Algebra k K] (v : Place_1 k K) (s : ι' → K)
    (hs0 : ∀ i, s i ∈ place_valuation_subring v) (x : K) (hx0 : x ∈ place_valuation_subring v) (hx : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    IsIntegral (adjoin k (Set.range fun i => dist_le_of_rare_residue_error v (s i))) (dist_le_of_rare_residue_error v x) := by
  set local_pair_relation := Algebra.adjoin k (Set.range s) with h_arg_13705
  have hlo_118 : ∀ c : local_pair_relation, ∃ h : (c : K) ∈ place_valuation_subring v, dist_le_of_rare_residue_error v c ∈ adjoin k (Set.range fun i => dist_le_of_rare_residue_error v (s i)) := by
    intro c
    have hc : (c : K) ∈ Algebra.adjoin k (Set.range s) := c.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨P, hP⟩ := hc
    change aeval s P = (c : K) at hP
    obtain ⟨h1, h2⟩ := aeval_mem_and_residue_eq v s hs0 P
    rw [hP] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  let j : local_pair_relation →+* place_valuation_subring v :=
    { toFun := fun c => ⟨c, (hlo_118 c).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : local_pair_relation →+* IsLocalRing.ResidueField (place_valuation_subring v) := (IsLocalRing.residue (place_valuation_subring v)).comp j
  have hφ : ∀ c, φ c ∈ adjoin k (Set.range fun i => dist_le_of_rare_residue_error v (s i)) := by
    intro c
    obtain ⟨h1, h2⟩ := hlo_118 c
    rw [place_residue_eq_local_residue v h1] at h2
    exact h2
  let ψ := φ.codRestrict (adjoin k (Set.range fun i => dist_le_of_rare_residue_error v (s i))) hφ
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hx
  refine ⟨p.map ψ, projection_intertwines_matrix.map ψ, ?_⟩
  have hj : (p.eval₂ j ⟨x, hx0⟩ : place_valuation_subring v) = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ p j (place_valuation_subring v).subtype ⟨x, hx0⟩
    have e : (place_valuation_subring v).subtype.comp j = algebraMap local_pair_relation K := rfl
    rw [e] at this
    exact this.trans hp
  rw [Polynomial.eval₂_map, place_residue_eq_local_residue v hx0]
  have e1 : (algebraMap (adjoin k (Set.range fun i => dist_le_of_rare_residue_error v (s i))) (BasedComparisonFamily v)).comp ψ =
      (IsLocalRing.residue (place_valuation_subring v)).comp j := rfl
  rw [e1, ← Polynomial.hom_eval₂, hj, map_zero]

theorem place_condition_of_integral_coordinates_1 {K ι ι' : Type} [Field K] [Algebra k K] [Fintype ι] [Fintype ι'] (y : ι → K)
    (s : ι' → K) (v : Place_1 k K) (wed_100 : place_condition y v) (hs : ∀ i, s i ∈ Algebra.adjoin k (Set.range y))
    (hy : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (y i)) : place_condition s v := by
  obtain ⟨hyv, trace_bound_of_entry_bounds⟩ := wed_100
  have exists_bounded_polynomial_coefficients : ∀ g : K, v.domain_vector_condition g 0 ↔ g ∈ place_valuation_subring v := fun g =>
    (Place_1.domain_zero_iff_valuation_le_one v).trans (Valuation.mem_valuationSubring_iff _ _).symm
  have hy0 : ∀ i, y i ∈ place_valuation_subring v := fun i => (exists_bounded_polynomial_coefficients _).1 (hyv i)
  have hsP : ∀ i, ∃ P : MvPolynomial ι k, aeval y P = s i := fun i => by
    have := hs i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hsP
  have hs0 : ∀ i, s i ∈ place_valuation_subring v := fun i => by
    obtain ⟨h1, _⟩ := aeval_mem_and_residue_eq v y hy0 (P i)
    rwa [hP i] at h1
  have hsr : ∀ i, dist_le_of_rare_residue_error v (s i) = aeval (fun j => dist_le_of_rare_residue_error v (y j)) (P i) := fun i => by
    obtain ⟨_, h2⟩ := aeval_mem_and_residue_eq v y hy0 (P i)
    rwa [hP i] at h2
  refine ⟨fun i => (exists_bounded_polynomial_coefficients _).2 (hs0 i), ?_⟩
  rw [← trace_bound_of_entry_bounds]
  congr 1
  apply valuation_bound_congr_1
  · rintro _ ⟨i, rfl⟩
    show dist_le_of_rare_residue_error v (s i) ∈ _
    rw [hsr i]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact (integral_over_lifted_adjoin v s hs0 (y i) (hy0 i) (hy i)).isAlgebraic

theorem derivation_aeval_eq_sum_pderiv_mul {K σ : Type} [Field K] [Algebra k K] [Fintype σ] (y : σ → K)
    (D : Derivation k K K) (P : MvPolynomial σ k) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, map_add, map_mul, pderiv_X, aeval_X, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    · simp [Pi.single_apply]
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem iterate_coordinate_derivative {K : Type} [Field K] [Algebra k K] (S : BigradedVariableIdeal k) {δ J : S.R} (h : bigraded_ideal_condition S δ J)
    (y : S.ι → K) (hy : S.GeneralPosition_1 y) (D : Fin S.n → Derivation k K K) :
    aeval y δ ^ S.n * exists_section_derivative_matrix D (fun b => S.cont_diff_at_complex_linear_apply y (.inl b)) = exists_section_derivative_matrix D (fun a => y (.inl a)) * aeval y J := by
  classical
  obtain ⟨-, -, N, r, g, c, h_le_3282, hg, hmem⟩ := h
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => by
    have h1 : P ∈ eval_eq_zero_of_mapped_theta_vanishing k y := by rw [hy]; exact hP
    exact (RingHom.mem_ker).1 h1
  have key : ∀ a b, aeval y δ * D a (S.cont_diff_at_complex_linear_apply y (.inl b)) =
      ∑ c', D a (y (.inl c')) * aeval y (N c' b) := by
    intro a b
    have hb : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
        aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
      intro i
      have e := hz _ (hmem b i)
      simp only [map_sub, map_mul, map_sum] at e
      rw [sub_sub, sub_eq_zero] at e
      rw [e]
    have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      intro s
      rw [← derivation_aeval_eq_sum_pderiv_mul, hz _ (hg s), map_zero]
    rw [BigradedVariableIdeal.cont_diff_at_complex_linear_apply, derivation_aeval_eq_sum_pderiv_mul, Finset.mul_sum]
    simp_rw [← mul_assoc, hb, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i s => aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i))]
    have h0 : ∑ s, ∑ i, aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hgs s, mul_zero]
    rw [h0, add_zero, Fintype.sum_sum_type]
    simp [mul_comm]
  have h_loc_21243 : aeval y δ • (Matrix.of fun a b => D a (S.cont_diff_at_complex_linear_apply y (.inl b))) =
      (Matrix.of fun a b => D a (y (.inl b))) * (N.map (aeval y)) := by
    ext a b
    simp [Matrix.mul_apply, key]
  have dif_105 := congrArg Matrix.det h_loc_21243
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at dif_105
  unfold exists_section_derivative_matrix
  rw [dif_105, h_le_3282, AlgHom.map_det]
  rfl

theorem coe_aeval_intermediate_field_1 {σ : Type} (F : IntermediateField k Ω) (x : σ → F) (P : MvPolynomial σ k) :
    ((aeval x P : F) : Ω) = aeval (fun i => (x i : Ω)) P := by
  simp

theorem comap_valuation_equiv_1 (F : IntermediateField k Ω) (O : ValuationSubring Ω) :
    (O.comap F.val.toRingHom).valuation.IsEquiv (O.valuation.comap F.val.toRingHom) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  ext x
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

theorem exists_plane_curve_parametrization_2 (F : IntermediateField k Ω) (O : ValuationSubring Ω) {m : ℕ} (u : Fin m → F) {β : Ω}
    (h : PlaneCurveParametrizationData O (adjoin k (Set.range fun a => (u a : Ω))) β) :
    ∃ b : F, (b : Ω) = β ∧ PlaneCurveParametrizationData (O.comap F.val.toRingHom) (adjoin k (Set.range u)) b := by
  have hl : adjoin k (Set.range fun a => (u a : Ω)) = lift (adjoin k (Set.range u)) := by
    rw [lift_adjoin, ← Set.range_comp]; rfl
  have e := comap_valuation_equiv_1 F O
  obtain ⟨hm, h0, h1, hg⟩ := h
  rw [hl] at hm hg
  have h_ne_zero_376 : β ∈ F := lift_le _ hm
  set b : F := ⟨β, h_ne_zero_376⟩ with hb
  have h_loc_16184 : b ∈ adjoin k (Set.range u) := (mem_lift b).1 hm
  refine ⟨b, rfl, h_loc_16184, fun h => h0 (by simpa [hb] using congrArg Subtype.val h), ?_, ?_⟩
  · have := (e.lt_iff_lt (x := b) (y := 1)).2 (by
      rw [Valuation.comap_apply, Valuation.comap_apply, map_one, map_one]; exact h1)
    rwa [map_one] at this
  · intro a ha ha0
    have h_ne_zero_72 : (a : Ω) ∈ lift (adjoin k (Set.range u)) := (mem_lift a).2 ha
    have h_loc_12293 : (a : Ω) ≠ 0 := fun h => ha0 (Subtype.ext h)
    obtain ⟨n, hn⟩ := hg _ h_ne_zero_72 h_loc_12293
    refine ⟨n, ?_⟩
    rw [← map_zpow₀]
    refine (e.eq_iff (r := a) (s := b ^ n)).2 ?_
    rw [Valuation.comap_apply, Valuation.comap_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_zpow₀]
    rw [hn]


theorem exists_conjugate_point (hy : S.GeneralPosition_1 y') (hc : valuation_relation_condition O y' D) {β β' : Ω}
    (hβ : PlaneCurveParametrizationData O (adjoin k (Set.range fun a => y' (.inl a))) β)
    (hβ' : PlaneCurveParametrizationData O (adjoin k (Set.range fun a => S.cont_diff_at_complex_linear_apply y' (.inl a))) β') :
    ∃ (z : S.ι → ↥(S.exists_bounded_conjugate_fields y')) (PolynomialBranchConditions : ValuationSubring ↥(S.exists_bounded_conjugate_fields y')) (b b' : ↥(S.exists_bounded_conjugate_fields y')), S.GeneralPosition_1 z ∧ valuation_relation_condition PolynomialBranchConditions z D ∧
      S.exists_bounded_conjugate_fields z = ⊤ ∧ PlaneCurveParametrizationData PolynomialBranchConditions (adjoin k (Set.range fun a => z (.inl a))) b ∧
      PlaneCurveParametrizationData PolynomialBranchConditions (adjoin k (Set.range fun a => S.cont_diff_at_complex_linear_apply z (.inl a))) b' ∧
      (PolynomialBranchConditions.valuation (aeval z J / aeval z δ ^ S.n) * PolynomialBranchConditions.valuation b = PolynomialBranchConditions.valuation b' →
        O.valuation (aeval y' J / aeval y' δ ^ S.n) * O.valuation β = O.valuation β') := by
  set F := S.exists_bounded_conjugate_fields y' with hF
  let z : S.ι → F := fun i => ⟨y' i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have h_loc_3506 : ∀ P : MvPolynomial S.ι k, ((aeval z P : F) : Ω) = aeval y' P := fun P => by
    rw [coe_aeval_intermediate_field_1]
  have e := comap_valuation_equiv_1 F O
  obtain ⟨b, hb, hbG⟩ := exists_plane_curve_parametrization_2 F O (fun a => z (.inl a)) (β := β) hβ
  obtain ⟨b', hb', h_arg_12613⟩ := exists_plane_curve_parametrization_2 F O (fun a => S.cont_diff_at_complex_linear_apply z (.inl a)) (β := β') (by
    have : (fun a => ((S.cont_diff_at_complex_linear_apply z (.inl a) : F) : Ω)) = fun a => S.cont_diff_at_complex_linear_apply y' (.inl a) := by
      funext a; exact h_loc_3506 _
    rw [this]; exact hβ')
  refine ⟨z, O.comap F.val.toRingHom, b, b', ?_, ?_, ?_, hbG, h_arg_12613, ?_⟩
  · unfold BigradedVariableIdeal.GeneralPosition_1 at hy ⊢
    rw [← hy]
    ext P
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
    exact ⟨fun h => by rw [← h_loc_3506, h]; rfl, fun h => Subtype.ext (by rw [h_loc_3506, h]; rfl)⟩
  · obtain ⟨hO, h_mem_1530, hD⟩ := hc
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap]; simpa using hO c
    · rw [ValuationSubring.mem_comap]; exact h_mem_1530 i
    · rw [hD P]
      have := e.lt_iff_lt (x := aeval z P) (y := 1)
      simp only [Valuation.comap_apply, map_one] at this
      rw [this, ← h_loc_3506 P]
      rfl
  · apply lift_injective
    rw [BigradedVariableIdeal.exists_bounded_conjugate_fields, lift_adjoin, lift_top, ← Set.range_comp]; rfl
  · intro H
    have H2 : (O.comap F.val.toRingHom).valuation ((aeval z J / aeval z δ ^ S.n) * b) =
        (O.comap F.val.toRingHom).valuation b' := by rw [map_mul, H]
    have binary_cubic_covariant := (e.eq_iff).1 H2
    simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_mul, map_div₀,
      map_pow] at binary_cubic_covariant
    rw [← map_mul, ← hb, ← hb', ← h_loc_3506, ← h_loc_3506]
    convert binary_cubic_covariant using 2
    simp

theorem compare_plane_curve_parameters (h : bigraded_ideal_condition S δ J) (hS : S.SublatticeShiftAndTailConditions) (hy : S.GeneralPosition_1 y) (hD : S.is_metric_interpolant D) (hc : valuation_relation_condition O y D)
    (htop : S.exists_bounded_conjugate_fields y = ⊤) {β β' : Ω}
    (hβ : PlaneCurveParametrizationData O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : PlaneCurveParametrizationData O (adjoin k (Set.range fun a => S.cont_diff_at_complex_linear_apply y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  have h_mem_1067 : S.power_series_evaluation_condition y := by unfold BigradedVariableIdeal.power_series_evaluation_condition; rw [hy]
  have hy' : S.GeneralPosition_1 (S.cont_diff_at_complex_linear_apply y) := (S.general_position_transform_iff h_mem_1067).2 hy
  obtain ⟨hind, hint, hpos⟩ := integral_coordinates_and_positive_degree S y hy
  obtain ⟨h_inj_21, hint', h_lt_1150⟩ := integral_coordinates_and_positive_degree S (S.cont_diff_at_complex_linear_apply y) hy'
  set E := adjoin k (Set.range fun a => y (.inl a)) with hE
  set E' := adjoin k (Set.range fun a => S.cont_diff_at_complex_linear_apply y (.inl a)) with hle_121
  have h_le_7954 : E' ≤ S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) := adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨.inl a, rfl⟩)
  have happ : S.exists_bounded_conjugate_fields (S.cont_diff_at_complex_linear_apply y) ≤ S.exists_bounded_conjugate_fields y := by rw [htop]; exact le_top
  have hmul := relfinrank_mul_relfinrank h_le_7954 happ
  rw [S.relative_rank_eq_degree_pow hy] at hmul
  have hfE : Module.finrank E Ω = E.relfinrank (S.exists_bounded_conjugate_fields y) := by rw [htop, relfinrank_top_right]
  have h_loc_20822 : Module.finrank E' Ω = E'.relfinrank (S.exists_bounded_conjugate_fields y) := by rw [htop, relfinrank_top_right]
  have h_loc_19534 : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω y hy
    rw [hfE]
    have h1 : 1 ≤ S.d ^ S.n := Nat.one_le_pow _ _ (by have := S.two_le; omega)
    calc E.relfinrank (S.exists_bounded_conjugate_fields y) ≤ E.relfinrank (S.exists_bounded_conjugate_fields y) * S.d ^ S.n := Nat.le_mul_of_pos_right _ h1
      _ < p := this
  have h_loc_690 : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E' Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω (S.cont_diff_at_complex_linear_apply y) hy'
    rw [h_loc_20822, ← hmul]
    exact this
  haveI : FiniteDimensional E Ω := Module.finite_of_finrank_pos (by rw [hfE]; exact hpos)
  haveI : FiniteDimensional E' Ω := Module.finite_of_finrank_pos (by rw [h_loc_20822, ← hmul]; exact Nat.mul_pos h_lt_1150 (by
    have := S.two_le; positivity))

  have trace_bound_of_entry_bounds : Algebra.trdeg k Ω = S.n := by
    have h1 := (S.general_position_iff h_mem_1067).1 hy
    unfold trdeg_of_independent_coordinate_polynomials at h1
    rw [← (topEquiv (F := k) (E := Ω)).trdeg_eq, ← h1]
    show Algebra.trdeg k (⊤ : IntermediateField k Ω) = Algebra.trdeg k (S.exists_bounded_conjugate_fields y)
    rw [htop]
  haveI : FiniteDimensional (adjoin k (Set.range y)) Ω := by
    have h1 : adjoin k (Set.range y) = ⊤ := htop
    rw [h1]
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  obtain ⟨v, h_iff_47, hvy⟩ := exists_place_of_valuation_subring_1 y O D hc (by rw [trace_bound_of_entry_bounds, ← hD.2.2])
  have hequiv : v.val.IsEquiv O.valuation := by
    have := Valuation.isEquiv_valuation_valuationSubring v.val
    rw [show v.val.valuationSubring = O from h_iff_47] at this
    exact this

  have hvt : place_condition (fun a => y (.inl a)) v :=
    place_condition_of_integral_coordinates_1 y _ v hvy (fun a => Algebra.subset_adjoin ⟨.inl a, rfl⟩) hint
  have h_loc_1500 : place_condition (fun a => S.cont_diff_at_complex_linear_apply y (.inl a)) v := by
    refine place_condition_of_integral_coordinates_1 y _ v hvy (fun a => ?_) (fun i => ?_)
    · rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    · rw [ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion]
      intro O' h_loc_12522
      have h1 : ∀ j, S.cont_diff_at_complex_linear_apply y j ∈ O' := fun j => (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ _).1 (hint' j) O' h_loc_12522
      have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.cont_diff_at_complex_linear_apply y)), a ∈ O' := by
        intro a ha
        rw [Algebra.adjoin_range_eq_range_aeval] at ha
        obtain ⟨P, rfl⟩ := ha
        have hC : ∀ c : k, algebraMap k Ω c ∈ O' := fun c =>
          h_loc_12522 _ (Subalgebra.algebraMap_mem _ c)
        induction P using MvPolynomial.induction_on with
        | C a => simpa using hC a
        | add p q hp hq => simpa using O'.add_mem _ _ hp hq
        | mul_X p i hp => simpa using O'.mul_mem _ _ hp (h1 i)
      exact (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion _ _).1 (S.coordinate_algebraic_over_generated_algebra h_mem_1067 i) O' h2
  have hgen : ∀ {F : IntermediateField k Ω} {b : Ω}, PlaneCurveParametrizationData O F b → v.val b < 1 ∧
      ∀ a ∈ F, a ≠ 0 → ∃ m : ℤ, v.val a = v.val b ^ m := by
    intro F b hb
    refine ⟨?_, fun a ha ha0 => ?_⟩
    · have := (hequiv.lt_iff_lt (x := b) (y := 1)).2 (by simpa using hb.2.2.1)
      simpa using this
    · obtain ⟨m, hm⟩ := hb.2.2.2 a ha ha0
      refine ⟨m, ?_⟩
      rw [← map_zpow₀]
      exact hequiv.eq_iff.2 (by rw [map_zpow₀]; exact hm)
  obtain ⟨A1, padic_field_derivation, hK0, hj0, h_le_1001⟩ := place_extension_of_small_degree (fun a => y (.inl a)) hind h_loc_19534 v hvt β hβ.1 hβ.2.1
    (hgen hβ).1 (hgen hβ).2
  obtain ⟨vector_submodule_of_matrix, D1, hK1, hj1, h_le_1058⟩ := place_extension_of_small_degree (fun a => S.cont_diff_at_complex_linear_apply y (.inl a)) h_inj_21 h_loc_690 v h_loc_1500 β' hβ'.1
    hβ'.2.1 (hgen hβ').1 (hgen hβ').2
  have hδ : aeval y δ ≠ 0 := by
    intro h0
    apply h.1
    rw [← hy]
    exact h0
  set r := aeval y J / aeval y δ ^ S.n with hr
  have hch : ∀ D : Fin S.n → Derivation k Ω Ω, exists_section_derivative_matrix D (fun b => S.cont_diff_at_complex_linear_apply y (.inl b)) = exists_section_derivative_matrix D (fun a => y (.inl a)) * r := by
    intro D
    have := iterate_coordinate_derivative S h y hy D
    rw [hr, mul_div_assoc', eq_div_iff (pow_ne_zero _ hδ), mul_comm _ (aeval y δ ^ S.n), this]
  have h_lt_759 := hch D1
  have h_loc_21538 := hch padic_field_derivation
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h_lt_759; exact hj1 h_lt_759
  have h_loc_10598 : exists_section_derivative_matrix D1 (fun a => y (.inl a)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h_lt_759; exact hj1 h_lt_759
  have h_loc_13679 : exists_section_derivative_matrix padic_field_derivation (fun b => S.cont_diff_at_complex_linear_apply y (.inl b)) ≠ 0 := by
    rw [h_loc_21538]; exact mul_ne_zero hj0 hr0
  have e1 := (v.domain_condition_iff_valuation_le h_loc_10598).1 (A1 D1 hK1)
  have e2 := (v.domain_condition_iff_valuation_le h_loc_13679).1 (vector_submodule_of_matrix padic_field_derivation hK0)
  rw [h_lt_759, v.valuation_exponent_mul h_loc_10598 hr0] at h_le_1058
  rw [h_loc_21538, v.valuation_exponent_mul hj0 hr0, h_le_1001] at e2
  have h_loc_11950 : v.valuation_pow_degree_le_of_total_degree_le (r * β) = v.valuation_pow_degree_le_of_total_degree_le β' := by
    rw [v.valuation_exponent_mul hr0 hβ.2.1]; omega
  have com_102 : v.val (r * β) = v.val β' := by
    rw [v.transfer_of_surjective_reindexing (mul_ne_zero hr0 hβ.2.1), v.transfer_of_surjective_reindexing hβ'.2.1, h_loc_11950]
  rw [← map_mul]
  exact hequiv.eq_iff.1 com_102

theorem bigraded_ideal_condition.val (h : bigraded_ideal_condition S δ J) (hS : S.SublatticeShiftAndTailConditions) (hy : S.GeneralPosition_1 y) (hD : S.is_metric_interpolant D) (hc : valuation_relation_condition O y D) {β β' : Ω}
    (hβ : PlaneCurveParametrizationData O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : PlaneCurveParametrizationData O (adjoin k (Set.range fun a => S.cont_diff_at_complex_linear_apply y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  obtain ⟨z, PolynomialBranchConditions, b, b', h1, h2, h3, h4, h5, abv_100⟩ := exists_conjugate_point hy hc hβ hβ'
  exact abv_100 (compare_plane_curve_parameters h hS h1 hD h2 h3 h4 h5)
def ad_intertwine_mul_vec (S : BigradedVariableIdeal k) (δ J : S.R) (l : ℕ) (y : S.ι → Ω) : Ω :=
  ∏ i ∈ Finset.range l, aeval (S.cont_diff_at_complex_linear_apply^[i] y) J / aeval (S.cont_diff_at_complex_linear_apply^[i] y) δ ^ S.n
theorem exists_dense_interval (p : ℕ → Prop) [DecidablePred p] (n c L l : ℕ)
    (hl : 2 * c + 2 * n * L < l) (hV : l ≤ n * ((Finset.range l).filter p).card + c) :
    ∃ m, m + L ≤ l ∧ ∀ u ≤ L, u ≤ 2 * n * ((Finset.range u).filter fun i => p (m + i)).card := by
  classical
  set g : ℕ → ℕ := fun i => if p i then 1 else 0 with hg
  have hcard : ∀ a u, ((Finset.range u).filter fun i => p (a + i)).card = ∑ i ∈ Finset.range u, g (a + i) := by
    intro a u; rw [Finset.card_filter]
  have hcard0 : ∀ u, ((Finset.range u).filter p).card = ∑ i ∈ Finset.range u, g i := by
    intro u; rw [Finset.card_filter]
  have gen_le_of_range_subset : ∀ i, g i ≤ 1 := by intro i; simp only [hg]; split_ifs <;> omega
  have h_loc_8207 : ∀ a u, ∑ i ∈ Finset.range u, g (a + i) ≤ u := by
    intro a u
    calc ∑ i ∈ Finset.range u, g (a + i) ≤ ∑ _i ∈ Finset.range u, 1 := Finset.sum_le_sum fun i _ => gen_le_of_range_subset _
      _ = u := by simp
  set V : ℕ → ℕ := fun i => ∑ t ∈ Finset.range i, g t with h_arg_13208
  have h_loc_6252 : ∀ a u, V (a + u) = V a + ∑ i ∈ Finset.range u, g (a + i) := fun a u => Finset.sum_range_add _ _ _
  set f : ℕ → ℤ := fun i => 2 * n * (V i : ℤ) - i with h_arg_5757
  obtain ⟨m, hm, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image (Finset.range (l + 1)) f ⟨0, by simp⟩
  have hm' : m ≤ l := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
  have eq_zero_of_rat_mul_integral : f 0 = 0 := by simp [h_arg_5757, h_arg_13208]
  have hfm : f m ≤ 0 := eq_zero_of_rat_mul_integral ▸ stable_subspace_of_commuting_span 0 (by simp)
  have h_loc_6119 : 2 * (n : ℤ) * (V m : ℤ) - m ≤ 0 := by simpa [h_arg_5757] using hfm
  have hVl : l ≤ n * V l + c := by rw [hcard0] at hV; exact hV
  refine ⟨m, ?_, ?_⟩
  · by_contra hcon
    obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
    have h_lt_1324 : r < L := by omega
    have h1 := h_loc_6252 m r
    have h2 := h_loc_8207 m r
    rw [← hr] at h1
    set s := ∑ i ∈ Finset.range r, g (m + i)
    have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
    have h_loc_18601 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
      have := hVl; rw [h1] at this; exact_mod_cast this
    have h_loc_24669 : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
    have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
    have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
    nlinarith
  · intro u hu
    have h_loc_24055 : m + u ∈ Finset.range (l + 1) := by
      by_contra hcon
      have : l < m + u := by simpa [Finset.mem_range] using hcon
      exact absurd this (by
        have key : m + L ≤ l := by
          by_contra nor_101
          obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
          have h_lt_1324 : r < L := by omega
          have h1 := h_loc_6252 m r
          have h2 := h_loc_8207 m r
          rw [← hr] at h1
          set s := ∑ i ∈ Finset.range r, g (m + i)
          have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
          have h_loc_18601 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
            have := hVl; rw [h1] at this; exact_mod_cast this
          have h_loc_24669 : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
          have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
          have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
          nlinarith
        omega)
    have hle := stable_subspace_of_commuting_span _ h_loc_24055
    have h1 := h_loc_6252 m u
    rw [hcard]
    set s := ∑ i ∈ Finset.range u, g (m + i)
    have : f m ≤ 2 * n * ((V m : ℤ) + s) - (m + u : ℕ) := by
      have := hle; simp only [h_arg_5757] at this ⊢; rw [h1] at this; push_cast at this ⊢; linarith
    simp only [h_arg_5757] at this
    have : (u : ℤ) ≤ 2 * n * s := by push_cast at this; linarith
    exact_mod_cast this


open Classical in
theorem orbit_vanishing_count_bound (S : BigradedVariableIdeal k) (Δ : S.R) (z : S.ι → k) (C : ℕ)
    (h_loc_15676 : ∀ l, ∃ y, S.power_series_evaluation_condition y ∧ S.cont_diff_at_complex_linear_apply^[l] y = z ∧ S.d ^ l ≤
      C * S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[i] y) Δ = 0).card)) (L : ℕ) :
    ∃ (w : ℕ → S.ι → k) (j : ℕ), S.cont_diff_at_complex_linear_apply^[j] (w 0) = z ∧ ∀ u ≤ L, S.cont_diff_at_complex_linear_apply (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ MvPolynomial.eval (w i) Δ = 0}.ncard := by
  obtain ⟨y, hy, hyz, h_loc_14963⟩ := h_loc_15676 (2 * C + 2 * S.n * (L + 2) + 1)
  set l := 2 * C + 2 * S.n * (L + 2) + 1 with hl
  set V := ((Finset.range l).filter fun i => MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[i] y) Δ = 0).card with h_arg_13208
  have h_le_8551 : l ≤ S.n * V + C := by
    by_contra hcon
    have h2 : 1 < S.d := by have := S.two_le; omega
    have h3 : C + 1 < S.d ^ (C + 1) := Nat.lt_pow_self h2
    have h4 : S.d ^ (S.n * V) * S.d ^ (C + 1) ≤ S.d ^ l := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hX : 0 < S.d ^ (S.n * V) := by positivity
    nlinarith
  have hrefl : ((Finset.range l).filter fun i => MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[l - 1 - i] y) Δ = 0).card = V := by
    rw [h_arg_13208, Finset.card_filter, Finset.card_filter]
    exact Finset.sum_range_reflect (fun j => if MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[j] y) Δ = 0 then 1 else 0) l
  obtain ⟨m, hm, h_loc_11894⟩ := exists_dense_interval (fun i => MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[l - 1 - i] y) Δ = 0) S.n C (L + 2) l
    (by omega) (by rw [hrefl]; exact h_le_8551)
  refine ⟨fun i => S.cont_diff_at_complex_linear_apply^[l - 1 - (m + i)] y, m + 1, ?_, ?_⟩
  · show S.cont_diff_at_complex_linear_apply^[m + 1] (S.cont_diff_at_complex_linear_apply^[l - 1 - (m + 0)] y) = z
    rw [← Function.iterate_add_apply, ← hyz]
    congr 1
    omega
  · intro u hu
    refine ⟨?_, ?_⟩
    · show S.cont_diff_at_complex_linear_apply (S.cont_diff_at_complex_linear_apply^[l - 1 - (m + (u + 1))] y) = S.cont_diff_at_complex_linear_apply^[l - 1 - (m + u)] y
      rw [← Function.iterate_succ_apply' S.cont_diff_at_complex_linear_apply]
      congr 1
      omega
    · have hc := h_loc_11894 u (by omega)
      have hs : {i | i < u ∧ MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[l - 1 - (m + i)] y) Δ = 0} =
          ↑((Finset.range u).filter fun i => MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[l - 1 - (m + i)] y) Δ = 0) := by
        ext i; simp
      rw [hs, Set.ncard_coe_finset]
      exact hc

open Classical in
theorem ramification_le_degree_pow_vanishing_count (S : BigradedVariableIdeal k) (hS : S.SublatticeShiftAndTailConditions) (Δ : S.R) (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) :
    ∀ (l : ℕ) (y : S.ι → k), S.power_series_evaluation_condition y → ∃ e, S.Loc l (eval_eq_zero_of_mapped_theta_vanishing k y) e ∧
      e ≤ S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[i] y) Δ = 0).card) := by
  have hprime : ∀ y : S.ι → k, (eval_eq_zero_of_mapped_theta_vanishing k y).IsPrime := fun y => by unfold eval_eq_zero_of_mapped_theta_vanishing; exact RingHom.ker_isPrime _
  intro l
  induction l with
  | zero =>
    intro y hy
    obtain ⟨e, -, he, hl, -⟩ := S.exists_ratfunc_local_filtration hS 0 (hprime y) hy
    exact ⟨e, hl, by simpa using he⟩
  | succ l ih =>
    intro y hy
    obtain ⟨e', lie_bracket_eq_zero_of_ne, hb'⟩ := ih (S.cont_diff_at_complex_linear_apply y) hy.cont_diff_at_complex_linear_apply
    have h_loc_12400 : S.push^[1] (eval_eq_zero_of_mapped_theta_vanishing k y) = eval_eq_zero_of_mapped_theta_vanishing k (S.cont_diff_at_complex_linear_apply y) := by rw [Function.iterate_one, S.annihilation_of_stable_ideal]
    have he'' : S.Loc l (S.push^[1] (eval_eq_zero_of_mapped_theta_vanishing k y)) e' := by rw [h_loc_12400]; exact lie_bracket_eq_zero_of_ne
    have hc : ((Finset.range (l + 1)).filter fun i => MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[i] y) Δ = 0).card =
        (if MvPolynomial.eval y Δ = 0 then 1 else 0) +
          ((Finset.range l).filter fun i => MvPolynomial.eval (S.cont_diff_at_complex_linear_apply^[i] (S.cont_diff_at_complex_linear_apply y)) Δ = 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
      congr 1
    by_cases hz : MvPolynomial.eval y Δ = 0
    · obtain ⟨e1, -, he1, level_ne_one, -⟩ := S.exists_ratfunc_local_filtration hS 1 (hprime y) hy
      refine ⟨e1 * e', ?_, ?_⟩
      · have := S.local_degree_add hS level_ne_one he''
        rwa [add_comm] at this
      · rw [hc, if_pos hz, mul_add, pow_add, mul_one]
        exact Nat.mul_le_mul (by simpa using he1) hb'
    · have h1 : S.Loc 1 (eval_eq_zero_of_mapped_theta_vanishing k y) 1 := hΔ _ (by
        simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval]; exact hz)
      refine ⟨1 * e', ?_, ?_⟩
      · have := S.local_degree_add hS h1 he''
        rwa [add_comm] at this
      · rw [hc, if_neg hz]
        simpa using hb'

theorem exists_backward_iterate_chain (hS : S.SublatticeShiftAndTailConditions) {Δ : S.R} (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) {z : S.ι → k} (hz : S.power_series_evaluation_condition z)
    (h : ¬ S.admissible_coordinates z) (L : ℕ) : ∃ (w : ℕ → S.ι → k) (j : ℕ), S.cont_diff_at_complex_linear_apply^[j] (w 0) = z ∧ ∀ u ≤ L, S.cont_diff_at_complex_linear_apply (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ eval (w i) Δ = 0}.ncard := by
  obtain ⟨P, hP, hPz⟩ : ∃ P ∉ S.I, ∀ (j : ℕ) (z' : S.ι → k), S.power_series_evaluation_condition z' → S.cont_diff_at_complex_linear_apply^[j] z' = z → eval z' P = 0 := by
    by_contra hc
    apply h
    intro P hP
    by_contra nor_101
    apply hc
    refine ⟨P, hP, fun j z' h1 h2 => ?_⟩
    by_contra h3
    exact nor_101 ⟨j, z', h1, h2, h3⟩
  obtain ⟨C, hC⟩ := S.fiber_zero_count_bound hP
  refine orbit_vanishing_count_bound S Δ z C ?_ L
  intro l
  obtain ⟨y, e, hy, hyz, hloc, hbl⟩ := S.iterate_fiber_cardinality_bound (Ω := k) hS l hz
  obtain ⟨e', h_loc_12753, hb'⟩ := ramification_le_degree_pow_vanishing_count S hS Δ hΔ l y hy
  obtain ⟨e0, -, -, -, huniq⟩ := S.exists_ratfunc_local_filtration hS l (D := eval_eq_zero_of_mapped_theta_vanishing k y) (by unfold eval_eq_zero_of_mapped_theta_vanishing; exact RingHom.ker_isPrime _) hy
  have hee : e = e' := (huniq e hloc).trans (huniq e' h_loc_12753).symm
  have hlo_133 : {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = z ∧ aeval y' P = 0} = {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = z} := by
    ext y'
    simp only [Set.mem_setOf_eq]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      exact ⟨h.1, h.2, by simpa [MvPolynomial.coe_aeval_eq_eval] using hPz l y' h.1 h.2⟩
  have h_le_1259 := hC k l z
  rw [hlo_133] at h_le_1259
  refine ⟨y, hy, hyz, ?_⟩
  have hpos : 0 < S.d ^ (l * S.n) := by have := S.two_le; positivity
  have hm : S.d ^ (l * S.n) * S.d ^ l ≤ S.d ^ (l * S.n) * (C * e) := by
    calc S.d ^ (l * S.n) * S.d ^ l ≤ e * {y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = z}.ncard * S.d ^ l :=
          Nat.mul_le_mul_right _ hbl
      _ = e * ({y' | S.power_series_evaluation_condition y' ∧ S.cont_diff_at_complex_linear_apply^[l] y' = z}.ncard * S.d ^ l) := by ring
      _ ≤ e * (C * S.d ^ (l * S.n)) := Nat.mul_le_mul_left _ h_le_1259
      _ = S.d ^ (l * S.n) * (C * e) := by ring
  calc S.d ^ l ≤ C * e := Nat.le_of_mul_le_mul_left hm hpos
    _ ≤ _ := Nat.mul_le_mul_left _ (hee ▸ hb')
end

theorem iterate_mem_of_comap_eq {R : Type} [CommRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) (b : ℕ) : ∀ (n : ℕ) (a : R), a ∈ p n → φ^[b] a ∈ p (n + b) := by
  induction b with
  | zero => intro n a ha; simpa using ha
  | succ b ih =>
    intro n a ha
    have h1 : φ a ∈ p (n + 1) := by
      have : a ∈ (p (n + 1)).comap φ := by rw [hφ n]; exact ha
      exact this
    have h2 := ih (n + 1) (φ a) h1
    rw [Function.iterate_succ_apply]
    have e : n + 1 + b = n + (b + 1) := by omega
    rw [e] at h2
    exact h2

theorem exists_ideal_of_incompatible_operator {R : Type} [CommRing R] [IsNoetherianRing R] (φ : R →+* R) (p : ℕ → Ideal R) (hp : ∀ u, (p u).IsPrime)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) {g : R} (h : ¬ operator_compatibility {u | g ∈ p u}) : ∃ (Y : Ideal R) (b u : ℕ), 0 < b ∧ g ∈ Y ∧
      (∀ a ∈ Y, φ^[b] a ∈ Y) ∧ Y ≤ p u := by
  obtain ⟨Y, h_arg_12235, hL, hmax⟩ := exists_prime_of_incompatible p hp {u | g ∈ p u} h
  have h_loc_2516 : g ∈ Y := by
    by_contra hg
    apply hL
    refine operator_compatibility.mono (hmax g hg) ?_
    intro u hu
    exact ⟨hu.1, hu.2, hu.1⟩
  obtain ⟨b, hb, hT⟩ := exists_positive_recurrence_sequence hL
  have eva_108 : ({u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u} : Set ℕ).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    apply hL
    rw [he]
    exact operator_compatibility.operator_compatibility_of_finite Set.finite_empty
  obtain ⟨u, h_arg_14490, hu2⟩ := eva_108
  refine ⟨Y, b, u, hb, h_loc_2516, ?_, hu2⟩
  intro a ha
  by_contra hab
  apply hT
  have hA := (operator_compatibility_shift {u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u ∧ φ^[b] a ∈ p u} b).2 (hmax _ hab)
  refine operator_compatibility.mono hA ?_
  intro n hn
  obtain ⟨hn1, hn2⟩ := hn
  exact ⟨hn2.1, hn2.2, iterate_mem_of_comap_eq φ p hφ b n a (hn1.2 ha)⟩
def pad_100 {Ω ι : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω) (t : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι base_field, coeffs_in_valuation_subring V P → aeval t P ∈ W ∧ (W.valuation (aeval t P) < 1 ↔ reduce_polynomial V P = 0)
theorem aeval_mem_subring_closure {Ω ι : Type} [Field Ω] [Algebra base_field Ω] [Fintype ι] (V : ValuationSubring base_field)
    (t : ι → Ω) (P : MvPolynomial ι base_field) (hP : coeffs_in_valuation_subring V P) :
    aeval t P ∈ Subring.closure (algebraMap base_field Ω '' V ∪ Set.range t) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Or.inl ⟨_, hP d, rfl⟩)
  · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)

theorem valuation_reduction_zero_1 (V : ValuationSubring base_field) : valuation_submodule_element V 0 = 0 := by
  rw [valuation_submodule_element, dite_cond_eq_true (eq_true V.zero_mem)]
  exact map_zero (IsLocalRing.residue V)

theorem reduction_coeff_formula {ι : Type} (V : ValuationSubring base_field) (P : MvPolynomial ι base_field)
    (m : ι →₀ ℕ) : (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]
    exact (valuation_reduction_zero_1 V).symm

theorem reduction_eq_zero_iff {c : base_field} (V : ValuationSubring base_field) (hc : c ∈ V) :
    valuation_submodule_element V c = 0 ↔ V.valuation c < 1 := by
  simp only [valuation_submodule_element, hc, dite_true]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem valuation_lt_one_iff_inv_not_mem_1 {K : Type} [Field K] (O : ValuationSubring K) {y : K} (hy : y ≠ 0) :
    O.valuation y < 1 ↔ y⁻¹ ∉ O := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  simp [hy]

theorem valuation_algebra_map_lt_one_iff {Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap base_field Ω) = V) (c : base_field) :
    O.valuation (algebraMap base_field Ω c) < 1 ↔ V.valuation c < 1 := by
  by_cases h0 : c = 0
  · subst h0; simp
  have h1 : algebraMap base_field Ω c ≠ 0 := (map_ne_zero _).2 h0
  rw [valuation_lt_one_iff_inv_not_mem_1 O h1, valuation_lt_one_iff_inv_not_mem_1 V h0, ← map_inv₀, ← hO,
    ValuationSubring.mem_comap]

theorem valuation_algebra_map_le_one_iff_1 {Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap base_field Ω) = V) (c : base_field) :
    O.valuation (algebraMap base_field Ω c) ≤ 1 ↔ c ∈ V := by
  rw [ValuationSubring.valuation_le_one_iff, ← hO, ValuationSubring.mem_comap]

theorem valuation_aeval_of_extension {Ω ι : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap base_field Ω) = V) (t : ι → Ω)
    (com_102 : ∀ P : MvPolynomial ι base_field,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap base_field Ω (P.coeff α)))
    (P : MvPolynomial ι base_field) : O.valuation (aeval t P) ≤ 1 ↔ coeffs_in_valuation_subring V P := by
  rw [com_102, Finset.sup_le_iff]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (valuation_algebra_map_le_one_iff_1 V O hO _).1 (h m hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact V.zero_mem
  · intro h m _
    exact (valuation_algebra_map_le_one_iff_1 V O hO _).2 (h m)

theorem valuation_comparison_on_polynomials {Ω ι : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap base_field Ω) = V) (t : ι → Ω)
    (com_102 : ∀ P : MvPolynomial ι base_field,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap base_field Ω (P.coeff α)))
    (P : MvPolynomial ι base_field) (hP : coeffs_in_valuation_subring V P) : O.valuation (aeval t P) < 1 ↔ reduce_polynomial V P = 0 := by
  rw [com_102, Finset.sup_lt_iff (by rw [bot_eq_zero'']; exact zero_lt_iff.2 one_ne_zero)]
  rw [MvPolynomial.ext_iff]
  simp only [reduction_coeff_formula, AddMonoidAlgebra.coeff_zero]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (reduction_eq_zero_iff V (hP m)).2 ((valuation_algebra_map_lt_one_iff V O hO _).1 (h m hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact valuation_reduction_zero_1 V
  · intro h m _
    exact (valuation_algebra_map_lt_one_iff V O hO _).2 ((reduction_eq_zero_iff V (hP m)).1 (h m))

theorem coeff_to_mv_polynomial {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    (p.toMvPolynomial ()).coeff (Finsupp.single () n) = p.coeff n := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    simp only [(Finsupp.single_injective ()).eq_iff]

theorem coeff_mem_of_integral_product {K : Type} [Field K] (O : ValuationSubring K) (F Q G : Polynomial K)
    (hF : F.Monic) (hG : G = F * Q) (hco_100 : ∀ n, G.coeff n ∈ O) (hlo_200 : G.leadingCoeff ≠ 0)
    (hl : G.leadingCoeff⁻¹ ∈ O) (n : ℕ) : F.coeff n ∈ O := by
  classical
  let L := FractionRing (MvPolynomial Unit K)
  let x : Unit → L := fun s => algebraMap (MvPolynomial Unit K) L (MvPolynomial.X s)
  have hx : AlgebraicIndependent K x :=
    (MvPolynomial.algebraicIndependent_X _ _ :
      AlgebraicIndependent K (MvPolynomial.X : Unit → MvPolynomial Unit K)).map'
      (f := IsScalarTower.toAlgHom K (MvPolynomial Unit K) L) (IsFractionRing.injective _ _)
  obtain ⟨O', hcomap, h_loc_12522⟩ := exists_valuation_extension_of_independent O x hx
  have hmem : ∀ c : K, algebraMap K L c ∈ O' ↔ c ∈ O := fun c => by
    rw [← ValuationSubring.mem_comap, hcomap]
  let ν : Polynomial K → O'.ValueGroup := fun p => O'.valuation (Polynomial.aeval (x ()) p)
  have hν : ∀ p : Polynomial K, ν p = (p.toMvPolynomial ()).support.sup
      fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α)) := fun p => by
    show O'.valuation (Polynomial.aeval (x ()) p) = _
    rw [← MvPolynomial.aeval_toMvPolynomial x () p, h_loc_12522]
  have h_loc_16179 : ∀ (p : Polynomial K) (k : ℕ), O'.valuation (algebraMap K L (p.coeff k)) ≤ ν p := fun p k => by
    rw [hν]
    by_cases hk : p.coeff k = 0
    · rw [hk, map_zero, map_zero]; exact zero_le'
    · have hα : Finsupp.single () k ∈ (p.toMvPolynomial ()).support := by
        rw [MvPolynomial.mem_support_iff, coeff_to_mv_polynomial]; exact hk
      have := Finset.le_sup (f := fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α))) hα
      rwa [coeff_to_mv_polynomial] at this
  have continuous_matrix_eq : ν G ≤ 1 := by
    rw [hν]
    refine Finset.sup_le fun α _ => ?_
    rw [ValuationSubring.valuation_le_one_iff, hmem,
      show α = Finsupp.single () (α ()) from Finsupp.unique_single α, coeff_to_mv_polynomial]
    exact hco_100 _
  have hlc : G.leadingCoeff = Q.leadingCoeff := by
    rw [hG, Polynomial.leadingCoeff_mul, hF.leadingCoeff, one_mul]
  have h_loc_3705 : 1 ≤ ν Q := by
    refine le_trans ?_ (h_loc_16179 Q Q.natDegree)
    have e1 : Q.coeff Q.natDegree = G.leadingCoeff := hlc.symm
    rw [e1]
    have h2 : (algebraMap K L G.leadingCoeff)⁻¹ ∈ O' := by rw [← map_inv₀, hmem]; exact hl
    have h3 := O'.valuation.map_mul (algebraMap K L G.leadingCoeff) (algebraMap K L G.leadingCoeff)⁻¹
    rw [mul_inv_cancel₀ ((map_ne_zero _).2 hlo_200), map_one] at h3
    calc (1 : O'.ValueGroup) = _ := h3
      _ ≤ _ := mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 h2)
  have dimension_eq : ν F ≤ 1 := by
    have hm : ν G = ν F * ν Q := by
      show O'.valuation (Polynomial.aeval (x ()) G) =
        O'.valuation (Polynomial.aeval (x ()) F) * O'.valuation (Polynomial.aeval (x ()) Q)
      rw [hG, map_mul, map_mul]
    calc ν F ≤ ν F * ν Q := le_mul_of_one_le_right' h_loc_3705
      _ = ν G := hm.symm
      _ ≤ 1 := continuous_matrix_eq
  rw [← hmem, ← ValuationSubring.valuation_le_one_iff]
  exact (h_loc_16179 F n).trans dimension_eq

theorem valuation_aeval_of_restriction {Ω ι : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap base_field Ω) = V) (t : ι → Ω)
    (com_102 : ∀ P : MvPolynomial ι base_field,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap base_field Ω (P.coeff α))) :
    ∀ y ∈ Subring.closure (algebraMap base_field Ω '' V ∪ Set.range t), y ∈ O := by
  classical
  have : Subring.closure (algebraMap base_field Ω '' V ∪ Set.range t) ≤ O.toSubring := by
    rw [Subring.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · show _ ∈ O
      rw [← ValuationSubring.valuation_le_one_iff, valuation_algebra_map_le_one_iff_1 V O hO]
      exact hc
    · show _ ∈ O
      rw [← MvPolynomial.aeval_X (R := base_field) t i, ← ValuationSubring.valuation_le_one_iff,
        valuation_aeval_of_extension V O hO t com_102]
      intro m
      rw [MvPolynomial.coeff_X']
      split_ifs
      exacts [V.one_mem, V.zero_mem]
  exact fun y hy => this hy

theorem integral_element_valuation_bound {Ω ι : Type} [Field Ω] [Algebra base_field Ω] [Fintype ι] (V : ValuationSubring base_field)
    {t : ι → Ω} (ht : AlgebraicIndependent base_field t) {a : Ω} (ha : IsIntegral (Algebra.adjoin base_field (Set.range t)) a)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap base_field Ω) = V)
    (com_102 : ∀ P : MvPolynomial ι base_field,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap base_field Ω (P.coeff α)))
    (G : Polynomial Ω) (hco_100 : ∀ n, G.coeff n ∈ Subring.closure (algebraMap base_field Ω '' V ∪ Set.range t))
    (h_le_2568 : Polynomial.eval a G = 0) (hlo_200 : G.leadingCoeff ≠ 0) (hl : G.leadingCoeff⁻¹ ∈ O) :
    IsIntegral (Subring.closure (algebraMap base_field Ω '' V ∪ Set.range t)) a := by
  classical
  set B := Subring.closure (algebraMap base_field Ω '' V ∪ Set.range t) with hB
  let _ : Algebra (MvPolynomial ι base_field) Ω := (aeval t : MvPolynomial ι base_field →ₐ[base_field] Ω).toRingHom.toAlgebra
  have ham : ∀ P : MvPolynomial ι base_field, algebraMap (MvPolynomial ι base_field) Ω P = aeval t P := fun _ => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial ι base_field) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 ht
  have : Module.IsTorsionFree (MvPolynomial ι base_field) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have h_mem_925 : IsIntegral (MvPolynomial ι base_field) a := by
    obtain ⟨p, projection_intertwines_matrix, hp⟩ := ha
    refine ⟨p.map (ht.aevalEquiv.symm : Algebra.adjoin base_field (Set.range t) ≃ₐ[base_field] MvPolynomial ι base_field).toRingEquiv.toRingHom,
      projection_intertwines_matrix.map _, ?_⟩
    have e : (algebraMap (MvPolynomial ι base_field) Ω).comp
        (ht.aevalEquiv.symm : Algebra.adjoin base_field (Set.range t) ≃ₐ[base_field] MvPolynomial ι base_field).toRingEquiv.toRingHom =
        algebraMap (Algebra.adjoin base_field (Set.range t)) Ω := RingHom.ext fun y => ht.aeval_repr y
    rw [Polynomial.eval₂_map, e]
    exact hp
  have h_loc_22355 : ∀ y ∈ B, y ∈ Set.range (algebraMap (MvPolynomial ι base_field) Ω) := by
    have : B ≤ (algebraMap (MvPolynomial ι base_field) Ω).range := by
      rw [hB, Subring.closure_le]
      rintro _ (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C c, by rw [ham, MvPolynomial.aeval_C]⟩
      · exact ⟨MvPolynomial.X i, by rw [ham, MvPolynomial.aeval_X]⟩
    intro y hy
    exact RingHom.mem_range.1 (this hy)
  obtain ⟨growth_subalgebra, h_loc_24413⟩ := (Polynomial.mem_lifts G).1 ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => h_loc_22355 _ (hco_100 n))
  have h_loc_9521 : Polynomial.aeval a growth_subalgebra = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_loc_24413]
    exact h_le_2568
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd h_mem_925 h_loc_9521
  have h_loc_21923 := valuation_aeval_of_restriction V O hO t com_102
  have hFc : ∀ n, ((minpoly (MvPolynomial ι base_field) a).map (algebraMap (MvPolynomial ι base_field) Ω)).coeff n ∈ O :=
    fun n => coeff_mem_of_integral_product O _ (Q.map (algebraMap (MvPolynomial ι base_field) Ω)) G
      ((minpoly.monic h_mem_925).map _) (by rw [← h_loc_24413, hQ, Polynomial.map_mul]) (fun n => h_loc_21923 _ (hco_100 n)) hlo_200 hl n
  have h_le_6850 : ∀ n, ((minpoly (MvPolynomial ι base_field) a).map (algebraMap (MvPolynomial ι base_field) Ω)).coeff n ∈ B := by
    intro n
    have h1 := hFc n
    rw [Polynomial.coeff_map, ham] at h1 ⊢
    exact aeval_mem_subring_closure V t _ ((valuation_aeval_of_extension V O hO t com_102 _).1
      ((ValuationSubring.valuation_le_one_iff _ _).2 h1))
  set F' := (minpoly (MvPolynomial ι base_field) a).map (algebraMap (MvPolynomial ι base_field) Ω) with hF'
  have hsub : (↑F'.coeffs : Set Ω) ⊆ B := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact h_le_6850 n
  refine ⟨F'.toSubring B hsub, (Polynomial.monic_toSubring _ _ _).2 ((minpoly.monic h_mem_925).map _), ?_⟩
  have e2 : (algebraMap B Ω) = B.subtype := rfl
  rw [e2, ← Polynomial.eval_map, Polynomial.map_toSubring, hF', Polynomial.eval_map, ← Polynomial.aeval_def,
    minpoly.aeval]

theorem integral_adjoin_valuation_condition {Ω ι : Type} [Field Ω] [Algebra base_field Ω] [IsAlgClosed Ω] [Fintype ι] (V : ValuationSubring base_field)
    {t : ι → Ω} (ht : AlgebraicIndependent base_field t) {a : Ω} (ha : IsIntegral (Algebra.adjoin base_field (Set.range t)) a)
    (h : ∀ W : ValuationSubring Ω, pad_100 V W t → a ∈ W) :
    IsIntegral (Subring.closure (algebraMap base_field Ω '' V ∪ Set.range t)) a := by
  classical
  obtain ⟨O, hO, com_102⟩ := exists_valuation_extension_of_independent V t ht
  set B := Subring.closure (algebraMap base_field Ω '' V ∪ Set.range t) with hB
  have h_loc_21923 := valuation_aeval_of_restriction V O hO t com_102
  by_contra hni
  have ha0 : a ≠ 0 := by rintro rfl; exact hni isIntegral_zero
  let h_loc_25129 : B →+* O := B.subtype.codRestrict O (fun y => h_loc_21923 y y.2)
  let P0 : Ideal B := (IsLocalRing.maximalIdeal O).comap h_loc_25129
  have hP0 : ∀ y : B, y ∈ P0 ↔ O.valuation (y : Ω) < 1 := fun y => by
    show h_loc_25129 y ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  let local_pair_relation := LocalSubring.ofPrime B P0
  have h_le_959 : B ≤ local_pair_relation.toSubring := LocalSubring.le_ofPrime B P0
  have hS1 : ∀ y : B, y ∉ P0 → O.valuation (y : Ω) = 1 := fun y hy =>
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (h_loc_21923 _ y.2))
      (not_lt.1 fun h' => hy ((hP0 y).2 h'))
  have h_loc_6640 : ∀ r : local_pair_relation.toSubring, (r : Ω) ∈ O := by
    intro r
    obtain ⟨⟨y, s⟩, uniform_points_of_torsion_orbit_sum⟩ := IsLocalization.surj P0.primeCompl r
    have e : (r : Ω) * ((s : B) : Ω) = (y : Ω) := congrArg Subtype.val uniform_points_of_torsion_orbit_sum
    rw [← ValuationSubring.valuation_le_one_iff]
    have h1 := congrArg O.valuation e
    rw [map_mul, hS1 s s.2, mul_one] at h1
    rw [h1]
    exact (ValuationSubring.valuation_le_one_iff _ _).2 (h_loc_21923 _ y.2)
  have hinv : ∀ r : local_pair_relation.toSubring, IsUnit r → ∃ s : local_pair_relation.toSubring, (r : Ω) * (s : Ω) = 1 := by
    rintro r ⟨u, rfl⟩
    exact ⟨((u⁻¹ : local_pair_relation.toSubringˣ) : local_pair_relation.toSubring), congrArg Subtype.val u.mul_inv⟩
  have h_loc_7660 : ∀ r : local_pair_relation.toSubring, IsUnit r → (r : Ω)⁻¹ ∈ O := by
    intro r hr
    obtain ⟨s, hs⟩ := hinv r hr
    rw [inv_eq_of_mul_eq_one_right hs]
    exact h_loc_6640 s
  let _ : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha0)
  let B' := Algebra.adjoin local_pair_relation.toSubring {a⁻¹}
  let xinv : B' := ⟨a⁻¹, Algebra.subset_adjoin rfl⟩
  by_cases htop : (IsLocalRing.maximalIdeal local_pair_relation.toSubring).map (algebraMap local_pair_relation.toSubring B') ⊔
      Ideal.span {xinv} = ⊤
  · obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top (a⁻¹) _
      (IsLocalRing.maximalIdeal.isMaximal local_pair_relation.toSubring).ne_top htop
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    have hpa : Polynomial.aeval a p = 0 := by simpa [invOf_eq_inv] using hpx
    obtain ⟨b, hb, h_lt_377⟩ := IsLocalization.integerNormalization_spec P0.primeCompl p
    set lie_germ_condition := IsLocalization.integerNormalization P0.primeCompl p
    let G : Polynomial Ω := lie_germ_condition.map B.subtype
    have h_loc_10555 : G = Polynomial.C (b : Ω) * p.map local_pair_relation.toSubring.subtype := by
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
      have := congrArg (fun q => q.coeff n) h_lt_377
      simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at this
      have := congrArg Subtype.val this
      rw [Algebra.smul_def] at this
      exact this
    have hco_100 : ∀ n, G.coeff n ∈ B := fun n => by
      rw [Polynomial.coeff_map]
      exact (lie_germ_condition.coeff n).2
    have hpe : Polynomial.eval a (p.map local_pair_relation.toSubring.subtype) = Polynomial.aeval a p := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
      rfl
    have h_le_2568 : Polynomial.eval a G = 0 := by
      rw [h_loc_10555, Polynomial.eval_mul, Polynomial.eval_C, hpe, hpa, mul_zero]
    have hlc : G.leadingCoeff = (b : Ω) * (p.leadingCoeff : Ω) := by
      rw [h_loc_10555, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_map_of_injective local_pair_relation.toSubring.subtype_injective]
      rfl
    have hbu : IsUnit (algebraMap B local_pair_relation.toSubring b) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff local_pair_relation.toSubring P0 b).2 hb
    obtain ⟨exists_subst_hom_preserving_constant, qua_113⟩ := hinv _ hbu
    obtain ⟨sp, commuting_matrix_polynomial_relation⟩ := hinv _ H
    have analytic_polynomial_condition_of_special_linear : (b : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one qua_113
    have hp0 : (p.leadingCoeff : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one commuting_matrix_polynomial_relation
    refine hni (integral_element_valuation_bound V ht ha O hO com_102 G hco_100 h_le_2568 ?_ ?_)
    · rw [hlc]; exact mul_ne_zero analytic_polynomial_condition_of_special_linear hp0
    · rw [hlc, mul_inv]
      exact O.mul_mem _ _ (h_loc_7660 _ hbu) (h_loc_7660 _ H)
  · obtain ⟨W, hW⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B'.toSubring) _ htop
    have h_loc_11090 : a ∉ W := (W.inv_mem_nonunits_iff.mp
      (hW.2 ⟨_, le_sup_right (a := (IsLocalRing.maximalIdeal local_pair_relation.toSubring).map (algebraMap local_pair_relation.toSubring B'))
        (Ideal.subset_span rfl), rfl⟩)).resolve_left ha0
    apply h_loc_11090
    apply h W
    intro P hP
    have hmem : aeval t P ∈ B := aeval_mem_subring_closure V t P hP
    have h_mem_1654 : ∀ y ∈ local_pair_relation.toSubring, y ∈ W := fun y hy => hW.1 (B'.algebraMap_mem ⟨y, hy⟩)
    refine ⟨h_mem_1654 _ (h_le_959 hmem), ?_⟩
    rw [← valuation_comparison_on_polynomials V O hO t com_102 P hP]
    let y : B := ⟨aeval t P, hmem⟩
    change W.valuation (y : Ω) < 1 ↔ O.valuation (y : Ω) < 1
    rw [← hP0 y]
    constructor
    · intro h_loc_10029
      by_contra hy
      have hu : IsUnit (algebraMap B local_pair_relation.toSubring y) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff local_pair_relation.toSubring P0 y).2 hy
      obtain ⟨s, hs⟩ := hinv _ hu
      have h3 := congrArg W.valuation hs
      rw [map_mul, map_one] at h3
      have h4 : W.valuation (s : Ω) ≤ 1 := (W.valuation_le_one_iff _).2 (h_mem_1654 _ s.2)
      have h5 : (1 : W.ValueGroup) ≤ W.valuation (y : Ω) := h3 ▸ mul_le_of_le_one_right' h4
      exact absurd h_loc_10029 (not_lt.2 h5)
    · intro hy
      have h1 : algebraMap B local_pair_relation.toSubring y ∈ IsLocalRing.maximalIdeal local_pair_relation.toSubring := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ((IsLocalization.AtPrime.isUnit_to_map_iff local_pair_relation.toSubring P0 y).1 hu) hy
      have h2 := hW.2 ⟨_, le_sup_left (b := Ideal.span {xinv}) (Ideal.mem_map_of_mem _ h1), rfl⟩
      exact (W.mem_nonunits_iff).1 h2

variable (S : DerivationEmbeddingInvariance base_field)
theorem generically_prime_theta_relation : valuation_subring_predicate_condition fun V => (theta_relation_ideal_1 S V).IsPrime := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := exists_siegel_combination_matrix S 0
  have hr : ∀ a, Δ * a ∈ S.I → a ∈ S.I := fun a ha =>
    (S.prime.mem_or_mem ha).resolve_left hc.ne
  obtain ⟨m, hm, h⟩ := valuation_subring_predicate_condition.eve_100 (AnalyticLocalSection.dist_le_of_rare_residue_error hc) (regular_mod_reduced_ideal hr)
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV => ?_⟩
  obtain ⟨h1, h2⟩ := h p hp projection_intertwines_matrix V hV
  rw [theta_relation_ideal_eq_valuation_model]
  exact AnalyticLocalSection.pol_102 h1 h2
theorem reduce_polynomial_map_subtype_2 {σ : Type} (V : ValuationSubring base_field) (Q : MvPolynomial σ V) :
    reduce_polynomial V (MvPolynomial.map V.subtype Q) = MvPolynomial.map (IsLocalRing.residue V) Q := by
  classical
  ext m
  have h1 : (reduce_polynomial V (MvPolynomial.map V.subtype Q)).coeff m = valuation_submodule_element V ((MvPolynomial.map V.subtype Q).coeff m) := by
    unfold reduce_polynomial
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp only [valuation_submodule_element, ZeroMemClass.zero_mem, ↓reduceDIte]
      exact (map_zero (IsLocalRing.residue V)).symm
  rw [h1, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  simp [valuation_submodule_element]

theorem exists_lift_of_valuation_coeffs {σ : Type} (V : ValuationSubring base_field) {P : MvPolynomial σ base_field} (h : coeffs_in_valuation_subring V P) :
    ∃ Q : MvPolynomial σ V, MvPolynomial.map V.subtype Q = P := by
  have : P ∈ Set.range (MvPolynomial.map (σ := σ) V.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, h m⟩, rfl⟩
  exact this

theorem coeffs_in_valuation_subring_map {σ : Type} (V : ValuationSubring base_field) (Q : MvPolynomial σ V) :
    coeffs_in_valuation_subring V (MvPolynomial.map V.subtype Q) := by
  intro m
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem reduce_sum_mul {σ ι : Type} (V : ValuationSubring base_field) (s : Finset ι)
    (a b : ι → MvPolynomial σ base_field) (ha : ∀ i ∈ s, coeffs_in_valuation_subring V (a i)) (hb : ∀ i ∈ s, coeffs_in_valuation_subring V (b i)) :
    reduce_polynomial V (∑ i ∈ s, a i * b i) = ∑ i ∈ s, reduce_polynomial V (a i) * reduce_polynomial V (b i) := by
  classical
  have key : ∀ i ∈ s, ∃ A B : MvPolynomial σ V, MvPolynomial.map V.subtype A = a i ∧
      MvPolynomial.map V.subtype B = b i := fun i hi =>
    let ⟨A, hA⟩ := exists_lift_of_valuation_coeffs V (ha i hi)
    let ⟨B, hB⟩ := exists_lift_of_valuation_coeffs V (hb i hi)
    ⟨A, B, hA, hB⟩
  choose! A B hA hB using key
  have e1 : ∑ i ∈ s, a i * b i = MvPolynomial.map V.subtype (∑ i ∈ s, A i * B i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, hA i hi, hB i hi]
  rw [e1, reduce_polynomial_map_subtype_2, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, ← hA i hi, ← hB i hi, reduce_polynomial_map_subtype_2, reduce_polynomial_map_subtype_2]

theorem trdeg_quotient_lt_of_nonzero_prime {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (hA : Algebra.trdeg k A < Cardinal.aleph0) (Q : Ideal A) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Algebra.trdeg k (A ⧸ Q) < Algebra.trdeg k A := by
  have hle : Algebra.trdeg k (A ⧸ Q) ≤ Algebra.trdeg k A :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ k Q) Ideal.Quotient.mk_surjective
  refine lt_of_le_of_ne hle fun heq => ?_
  have : FaithfulSMul k (A ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k (A ⧸ Q)).mpr (algebraMap k (A ⧸ Q)).injective
  obtain ⟨ι, filtration_height_data, hxb⟩ := exists_isTranscendenceBasis' k (A ⧸ Q)
  have hcard : Cardinal.mk ι = Algebra.trdeg k (A ⧸ Q) := hxb.cardinalMk_eq_trdeg
  have hfin : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ heq ▸ hA)
  choose x hx using fun i => Ideal.Quotient.mk_surjective (I := Q) (filtration_height_data i)
  have hcomp : (Ideal.Quotient.mkₐ k Q) ∘ x = filtration_height_data := funext fun i => hx i
  have hxi : AlgebraicIndependent k x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k Q) (by rw [hcomp]; exact hxb.1)
  have hbasis : IsTranscendenceBasis k x :=
    hxi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← heq, hcard])
  have halg := hbasis.isAlgebraic
  obtain ⟨a, h_loc_11852, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  obtain ⟨p, hp0, hpa⟩ := halg.isAlgebraic a
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hpq hq
  have tan_101 : q.coeff 0 ≠ 0 := fun h => hq (Polynomial.X_dvd_iff.mpr h)
  have hqa : Polynomial.aeval a q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hpa
    exact (mul_eq_zero.mp hpa).resolve_left (pow_ne_zero _ ha0)
  have h_loc_16318 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) ∈ Q := by
    have h2 := congrArg (Polynomial.aeval a) (Polynomial.X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqa] at h2
    have h3 : algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) = -(a * Polynomial.aeval a q.divX) :=
      eq_neg_of_add_eq_zero_right h2
    have h4 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) =
        algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) := rfl
    rw [h4, h3]
    exact Q.neg_mem (Q.mul_mem_right _ h_loc_11852)
  have abv_100 : ∀ z ∈ Algebra.adjoin k (Set.range x), ∃ P : MvPolynomial ι k, MvPolynomial.aeval x P = z := by
    intro z hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    exact hz
  obtain ⟨P, hP⟩ := abv_100 _ (q.coeff 0).2
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply tan_101
    apply Subtype.ext
    rw [← hP, map_zero]
    rfl
  apply hP0
  have h5 : MvPolynomial.aeval filtration_height_data P = 0 := by
    have h7 : (Ideal.Quotient.mkₐ k Q).comp (MvPolynomial.aeval x) = MvPolynomial.aeval filtration_height_data :=
      MvPolynomial.algHom_ext fun i => by simp [← hx i]
    rw [← h7, AlgHom.comp_apply, hP, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h_loc_16318
  exact hxb.1 (h5.trans (map_zero _).symm)

theorem trdeg_quotient_lt_of_lt {k σ : Type} [Field k] [Fintype σ] {P D : Ideal (MvPolynomial σ k)}
    [P.IsPrime] [D.IsPrime] (hle : P ≤ D) (eva_108 : P ≠ D) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ D) < Algebra.trdeg k (MvPolynomial σ k ⧸ P) := by
  have hA : Algebra.trdeg k (MvPolynomial σ k ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hQ : (D.map (Ideal.Quotient.mkₐ k P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      intro z hz
      rw [RingHom.mem_ker] at hz
      exact hle (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have h_ne_zero_368 : D.map (Ideal.Quotient.mkₐ k P) ≠ ⊥ := by
    obtain ⟨d, h_loc_20489, hdP⟩ : ∃ d ∈ D, d ∉ P := by
      by_contra hc
      push Not at hc
      exact eva_108 (le_antisymm hle hc)
    intro hb
    have : Ideal.Quotient.mkₐ k P d ∈ D.map (Ideal.Quotient.mkₐ k P) := Ideal.mem_map_of_mem _ h_loc_20489
    rw [hb, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk] at this
    exact hdP (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have h := trdeg_quotient_lt_of_nonzero_prime hA _ h_ne_zero_368
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ k hle).trdeg_eq] at h

theorem trdeg_coordinate_ring_le {k : Type} [Field k] (valuative_approximation : BigradedVariableIdeal k) :
    Algebra.trdeg k (valuative_approximation.R ⧸ valuative_approximation.I) ≤ valuative_approximation.n := by
  have hprime := valuative_approximation.prime
  let s : Set (valuative_approximation.R ⧸ valuative_approximation.I) := Set.range fun a : Fin valuative_approximation.n => Ideal.Quotient.mk valuative_approximation.I (X (Sum.inl a))
  let period_map_absolute_value_bound := Algebra.adjoin k s
  have hgen : ∀ i : valuative_approximation.ι, IsIntegral period_map_absolute_value_bound (Ideal.Quotient.mk valuative_approximation.I (X i)) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := period_map_absolute_value_bound) (x := ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
    · obtain ⟨χ, h_monic_17, hχ⟩ := valuative_approximation.integral j
      let φ : MvPolynomial (Fin valuative_approximation.n) k →+* period_map_absolute_value_bound :=
        (MvPolynomial.aeval fun a : Fin valuative_approximation.n => (⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : period_map_absolute_value_bound)).toRingHom
      have hφ : (algebraMap period_map_absolute_value_bound (valuative_approximation.R ⧸ valuative_approximation.I)).comp φ =
          (Ideal.Quotient.mk valuative_approximation.I).comp (rename Sum.inl : MvPolynomial (Fin valuative_approximation.n) k →ₐ[k] valuative_approximation.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [φ]
          rfl
        · intro a
          simp [φ]
      refine ⟨χ.map φ, h_monic_17.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hχ
  have hint : Algebra.IsIntegral period_map_absolute_value_bound (valuative_approximation.R ⧸ valuative_approximation.I) := by
    constructor
    intro z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk valuative_approximation.I (C c) = algebraMap period_map_absolute_value_bound (valuative_approximation.R ⧸ valuative_approximation.I) (algebraMap k period_map_absolute_value_bound c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add P Q hP hQ => rw [map_add]; exact hP.add hQ
    | mul_X P i hP => rw [map_mul]; exact hP.mul (hgen i)
  have : Algebra.IsAlgebraic period_map_absolute_value_bound (valuative_approximation.R ⧸ valuative_approximation.I) := inferInstance
  calc Algebra.trdeg k (valuative_approximation.R ⧸ valuative_approximation.I) ≤ Cardinal.mk s := Algebra.IsAlgebraic.trdeg_le_cardinalMk k s
    _ ≤ Cardinal.mk (Fin valuative_approximation.n) := Cardinal.mk_range_le
    _ = valuative_approximation.n := Cardinal.mk_fin _

theorem mem_minimal_primes_of_hypersurface {k : Type} [Field k] (valuative_approximation : BigradedVariableIdeal k) {f : valuative_approximation.R} (hf : f ∉ valuative_approximation.I) {D : Ideal valuative_approximation.R}
    (hD : valuative_approximation.is_metric_interpolant D) (h_loc_4093 : f ∈ D) : D ∈ (valuative_approximation.I ⊔ Ideal.span {f}).minimalPrimes := by
  obtain ⟨h_loc_6066, hID, trace_bound_of_entry_bounds⟩ := hD
  refine ⟨⟨h_loc_6066, sup_le hID ((Ideal.span_singleton_le_iff_mem D).mpr h_loc_4093)⟩, ?_⟩
  rintro P ⟨hPp, hIP⟩ h_loc_22298
  by_contra h_loc_19178
  have eva_108 : P ≠ D := fun h => h_loc_19178 (h ▸ le_refl P)
  have h_le_8773 : valuative_approximation.I ≤ P := le_trans le_sup_left hIP
  have hfP : f ∈ P := hIP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  have hne' : valuative_approximation.I ≠ P := fun h => hf (h ▸ hfP)
  have hp := valuative_approximation.prime
  have h1 := trdeg_quotient_lt_of_lt h_loc_22298 eva_108
  have h2 := trdeg_quotient_lt_of_lt h_le_8773 hne'
  have h3 := trdeg_coordinate_ring_le valuative_approximation
  have hc : Algebra.trdeg k (valuative_approximation.R ⧸ P) < Cardinal.aleph0 := lt_of_lt_of_le h2 (le_trans h3 (Cardinal.natCast_lt_aleph0).le)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp hc
  have hc' : Algebra.trdeg k (valuative_approximation.R ⧸ D) < Cardinal.aleph0 := lt_trans h1 hc
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp hc'
  have combined_constant_le : Algebra.trdeg k (valuative_approximation.R ⧸ valuative_approximation.I) < Cardinal.aleph0 := lt_of_le_of_lt h3 (Cardinal.natCast_lt_aleph0)
  obtain ⟨c, hcc⟩ := Cardinal.lt_aleph0.mp combined_constant_le
  rw [ha, hb] at h1
  rw [hb, hcc] at h2
  rw [hcc] at h3
  rw [ha] at trace_bound_of_entry_bounds
  norm_cast at h1 h2 h3 trace_bound_of_entry_bounds
  omega

theorem exists_analytic_local_section {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (valuative_approximation : BigradedVariableIdeal k) {f : valuative_approximation.R}
    (hf : f ∉ valuative_approximation.I) : ∃ g ∈ Ideal.span {Δ : valuative_approximation.R | ∃ (u : Fin valuative_approximation.n → valuative_approximation.R) (θ : valuative_approximation.R) (N : ℕ), AnalyticLocalSection valuative_approximation.I u θ Δ N},
      ∀ D, valuative_approximation.is_metric_interpolant D → f ∈ D → g ∉ D := by
  classical
  set T : Set valuative_approximation.R := {Δ : valuative_approximation.R | ∃ (u : Fin valuative_approximation.n → valuative_approximation.R) (θ : valuative_approximation.R) (N : ℕ), AnalyticLocalSection valuative_approximation.I u θ Δ N}
  set Qs : Set (Ideal valuative_approximation.R) := {D | D ∈ (valuative_approximation.I ⊔ Ideal.span {f}).minimalPrimes ∧ valuative_approximation.is_metric_interpolant D}
  have hQs : Qs.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (valuative_approximation.I ⊔ Ideal.span {f})).subset fun D hD => hD.1
  have hnot : ∀ D ∈ Qs, ¬ Ideal.span T ≤ D := by
    intro D hD hle
    obtain ⟨u, θ, Δ, N, hch, hΔ⟩ := exists_valuation_factorization valuative_approximation hD.2
    exact hΔ (hle (Ideal.subset_span ⟨u, θ, N, hch⟩))
  have hav : ∃ g ∈ Ideal.span T, ∀ D ∈ Qs, g ∉ D := by
    by_contra hc
    push Not at hc
    have hsub : (Ideal.span T : Set valuative_approximation.R) ⊆ ⋃ D ∈ (hQs.toFinset : Set (Ideal valuative_approximation.R)), (id D : Set valuative_approximation.R) := by
      intro z hz
      obtain ⟨D, hD, h_loc_5154⟩ := hc z hz
      exact Set.mem_biUnion (by simpa using hD) h_loc_5154
    obtain ⟨D, hD, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun D hD _ _ => (by simpa using hD : D ∈ Qs).2.1)).mp hsub
    exact hnot D (by simpa using hD) hle
  obtain ⟨g, hg, h_mem_12⟩ := hav
  exact ⟨g, hg, fun D hD h_loc_4093 => h_mem_12 D ⟨mem_minimal_primes_of_hypersurface valuative_approximation hf hD h_loc_4093, hD⟩⟩

theorem local_section_fraction_field {κ σ : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {Δ : MvPolynomial σ κ}
    (h : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), AnalyticLocalSection J u θ Δ N)
    (c : FractionRing (MvPolynomial σ κ ⧸ J)) (hc : IsIntegral (MvPolynomial σ κ ⧸ J) c) :
    Ideal.Quotient.mk J Δ • c ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
  let y : σ → (FractionRing (MvPolynomial σ κ ⧸ J)) := fun i => algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J (X i))
  have h_loc_22316 : ∀ P, MvPolynomial.aeval y P = algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J P) := by
    intro P
    have e : (IsScalarTower.toAlgHom κ (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).comp (Ideal.Quotient.mkₐ κ J) = MvPolynomial.aeval y :=
      MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]; rfl
    rw [← e]
    rfl
  have hidl : eval_eq_zero_of_mapped_theta_vanishing κ y = J := by
    ext P
    rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, h_loc_22316,
      IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hadj : ∀ z, z ∈ Algebra.adjoin κ (Set.range y) ↔ z ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
    intro z
    rw [Algebra.adjoin_range_eq_range_aeval]
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨Ideal.Quotient.mk J P, (h_loc_22316 P).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨P, h_loc_22316 P⟩
  have hcF : c ∈ IntermediateField.adjoin κ (Set.range y) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := (MvPolynomial σ κ ⧸ J)) c
    have hs : ∀ x : (MvPolynomial σ κ ⧸ J), algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) x ∈ IntermediateField.adjoin κ (Set.range y) := fun x =>
      IntermediateField.algebra_adjoin_le_adjoin κ _ ((hadj _).mpr ⟨x, rfl⟩)
    exact div_mem (hs a) (hs b)
  have h_mem_2316 : IsIntegral (Algebra.adjoin κ (Set.range y)) c := by
    let φ : (MvPolynomial σ κ ⧸ J) →+* Algebra.adjoin κ (Set.range y) :=
      (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).codRestrict (Algebra.adjoin κ (Set.range y)) (fun b => (hadj _).mpr ⟨b, rfl⟩)
    exact IsIntegral.map_of_comp_eq φ (RingHom.id (FractionRing (MvPolynomial σ κ ⧸ J))) (RingHom.ext fun b => rfl) hc
  obtain ⟨n, u, θ, N, hC⟩ := h
  have key := (hC.cond_1 hidl).2 c hcF h_mem_2316
  rw [h_loc_22316] at key
  obtain ⟨b, hb⟩ := (hadj _).mp key
  exact ⟨b, by rw [hb, Algebra.smul_def]⟩

theorem specialize_analytic_local_section {κ σ ι : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {f g : MvPolynomial σ κ} (hf : f ∉ J)
    (hfC : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), AnalyticLocalSection J u θ f N)
    (s : Finset ι) (a Δ : ι → MvPolynomial σ κ)
    (hΔ : ∀ i ∈ s, ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), AnalyticLocalSection J u θ (Δ i) N)
    (hg : g = ∑ i ∈ s, a i * Δ i)
    (hreg : ∀ b, g * b ∈ J ⊔ Ideal.span {f} → b ∈ J ⊔ Ideal.span {f}) :
    IsIntegrallyClosed (MvPolynomial σ κ ⧸ J) := by
  refine common_scalar_denominator (K := FractionRing (MvPolynomial σ κ ⧸ J)) (f := Ideal.Quotient.mk J f) (g := Ideal.Quotient.mk J g)
    (fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mp h)) (fun c hc => ⟨local_section_fraction_field J hfC c hc, ?_⟩) ?_
  · rw [hg, map_sum, Finset.sum_smul]
    refine Subring.sum_mem _ fun i hi => ?_
    obtain ⟨b, hb⟩ := local_section_fraction_field J (hΔ i hi) c hc
    refine ⟨Ideal.Quotient.mk J (a i) * b, ?_⟩
    rw [map_mul, map_mul, mul_smul, ← hb, Algebra.smul_def]
  · intro x hx
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hy
    have h1 : g * x' ∈ J ⊔ Ideal.span {f} := by
      have : g * x' = (g * x' - f * y') + f * y' := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hy)
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)))
    obtain ⟨j, hj, z, hz, h_loc_6635⟩ := Submodule.mem_sup.mp (hreg x' h1)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨Ideal.Quotient.mk J r, ?_⟩
    rw [← h_loc_6635, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add, map_mul, mul_comm]

theorem theta_quotient_condition : valuation_subring_predicate_condition fun V => IsIntegrallyClosed (MvPolynomial S.ι (weierstrass_rational_function_3 V) ⧸ theta_relation_ideal_1 S V) := by
  classical
  obtain ⟨θ, f, N, e, hch, -⟩ := exists_siegel_combination_matrix S 0
  have hf : f ∉ S.I := hch.ne
  obtain ⟨g, h_loc_1514, hg⟩ := exists_analytic_local_section S.toBigradedVariableIdeal hf
  have hcol := mem_sup_span_of_mul_mem S.toBigradedVariableIdeal hf hg
  obtain ⟨adjoint_relation_of_local_coordinates, adj_101, h_arg_12574⟩ := Submodule.mem_span_finite_of_mem_span h_loc_1514
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h_arg_12574
  have h_loc_8855 : ∀ t : adjoint_relation_of_local_coordinates, ∃ (u : Fin S.n → S.R) (θ : S.R) (N : ℕ), AnalyticLocalSection S.I u θ (t : S.R) N := fun t => adj_101 t.2
  choose u θ' N' h_loc_9530 using h_loc_8855
  obtain ⟨m, hm, H⟩ := ((((((generically_prime_theta_relation S).eve_100 (exists_reduction_not_mem_ideal hf)).eve_100 (AnalyticLocalSection.dist_le_of_rare_residue_error hch)).eve_100
    (valuation_subring_predicate_condition.all fun t : adjoint_relation_of_local_coordinates => AnalyticLocalSection.dist_le_of_rare_residue_error (h_loc_9530 t))).eve_100 (valuation_subring_predicate_condition.all fun t : adjoint_relation_of_local_coordinates => valuation_subring_predicate_condition.poly_prime_of_valuation_test (c t))).eve_100
    (valuation_subring_predicate_condition.all fun t : adjoint_relation_of_local_coordinates => valuation_subring_predicate_condition.poly_prime_of_valuation_test (t : S.R))).eve_100
    ((regular_mod_reduced_ideal (J := S.I ⊔ Ideal.span {f}) (g := g) fun a ha => hcol a ha).eve_100 (relation_finset_sup S.I f))
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hprime, -, h_ne_zero_128⟩, h_arg_13047⟩, h_le_1635⟩, hvc⟩, hvt⟩, hreg, hsup⟩ := H p hp projection_intertwines_matrix V hV
  rw [theta_relation_ideal_eq_valuation_model] at hprime ⊢
  have h_loc_1094 : reduce_polynomial V g = ∑ t ∈ adjoint_relation_of_local_coordinates, reduce_polynomial V (c t) * reduce_polynomial V t := by
    rw [← hc]
    simp only [smul_eq_mul]
    exact reduce_sum_mul V adjoint_relation_of_local_coordinates c id (fun t ht => hvc ⟨t, ht⟩) (fun t ht => hvt ⟨t, ht⟩)
  refine specialize_analytic_local_section (valuation_ideal_model V S.I) h_ne_zero_128 ⟨_, _, _, _, h_arg_13047⟩ adjoint_relation_of_local_coordinates (fun t => reduce_polynomial V (c t)) (fun t => reduce_polynomial V t)
    (fun t ht => ⟨_, _, _, _, h_le_1635 ⟨t, ht⟩⟩) h_loc_1094 ?_
  rw [← hsup]
  exact hreg
theorem reduce_polynomial_variable {ι : Type} (V : ValuationSubring base_field) (i : ι) :
    reduce_polynomial V (X i : MvPolynomial ι base_field) = X i := by
  classical
  have h1 : valuation_submodule_element V 1 = 1 := by
    unfold valuation_submodule_element
    split_ifs with h
    exacts [map_one (IsLocalRing.residue V), absurd V.one_mem h]
  unfold reduce_polynomial
  simp only [support_X, Finset.sum_singleton, coeff_X, ↓reduceIte, h1]
  rfl
theorem normal_theta_reduction_bounded_sum : valuation_subring_predicate_condition fun V => ∀ h : NormalThetaReduction S V, (reduced_theta_ideal S V h).SublatticeShiftAndTailConditions := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := exists_siegel_combination_matrix (k := base_field) S 0
  obtain ⟨m, hm, szp_100⟩ := (AnalyticLocalSection.dist_le_of_rare_residue_error hc).eve_100 (valuation_subring_predicate_condition.exi_138 (N * S.d ^ S.n))
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV hg => ?_⟩
  obtain ⟨hC, hB⟩ := szp_100 p hp projection_intertwines_matrix V hV
  intro q hq tan_101 Ω _ _ (y : S.ι → Ω) hy
  have h_exists_120 := (hC.cond_1 (Ω := Ω) (y := y) hy).1
  have h_loc_24996 : (fun a : Fin S.n => aeval y (reduce_polynomial V ((bind₁ S.F)^[0] (X (Sum.inl a) : MvPolynomial S.ι base_field)))) =
      fun a => y (Sum.inl a) := by
    funext a
    rw [Function.iterate_zero, id, reduce_polynomial_variable, aeval_X]
  rw [h_loc_24996] at h_exists_120
  change (IntermediateField.adjoin (weierstrass_rational_function_3 V) (Set.range fun i => y (Sum.inl i))).relfinrank
    (IntermediateField.adjoin (weierstrass_rational_function_3 V) (Set.range y)) * S.d ^ S.n < q
  rw [h_exists_120]
  exact hB q hq tan_101
theorem coeff_reduce_eq_reduced_coeff {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ base_field) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm]
    unfold valuation_submodule_element
    simp only [zero_mem, dite_true]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem reduce_map_eq_map_residue {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ V) :
    reduce_polynomial V (map (algebraMap V base_field) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [coeff_reduce_eq_reduced_coeff, coeff_map, coeff_map]
  have hm : algebraMap V base_field (P.coeff m) ∈ V := (P.coeff m).2
  simp only [valuation_submodule_element, hm, dite_true]
  rfl

theorem exists_lift_of_integral_coeffs_1 {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ base_field) (h : coeffs_in_valuation_subring V P) :
    ∃ P' : MvPolynomial σ V, map (algebraMap V base_field) P' = P := by
  have : P ∈ Set.range (map (σ := σ) (algebraMap V base_field)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨n, -, rfl⟩ := hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem bigraded_ideal_condition.dist_le_of_rare_residue_error {δ J} (h : bigraded_ideal_condition S.toBigradedVariableIdeal δ J) : valuation_subring_predicate_condition fun V => coeffs_in_valuation_subring V δ ∧ coeffs_in_valuation_subring V J ∧
    ∀ h' : NormalThetaReduction S V, bigraded_ideal_condition (reduced_theta_ideal S V h') (reduce_polynomial V δ) (reduce_polynomial V J) := by
  obtain ⟨hδ, blo_104, N, r, g, c, h_le_3282, hg, hc⟩ := h
  have h1 := exists_reduction_not_mem_ideal (J := S.I) hδ
  have h2 := exists_reduction_not_mem_ideal (J := S.I) blo_104
  have h3 := valuation_subring_predicate_condition.all fun a => valuation_subring_predicate_condition.all fun b => valuation_subring_predicate_condition.poly_prime_of_valuation_test (N a b)
  have h4 := valuation_subring_predicate_condition.all fun s => valuation_subring_predicate_condition.poly_prime_of_valuation_test (g s)
  have h5 := valuation_subring_predicate_condition.all fun b => valuation_subring_predicate_condition.all fun s => valuation_subring_predicate_condition.poly_prime_of_valuation_test (c b s)
  have abv_100 := valuation_subring_predicate_condition.all fun i => valuation_subring_predicate_condition.poly_prime_of_valuation_test (S.F i)
  obtain ⟨m, hm, hq⟩ := ((((h1.eve_100 h2).eve_100 h3).eve_100 h4).eve_100 h5).eve_100 abv_100
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨h_exists_41, h_le_1268⟩, lift_eq_neg_adjoint_transpose, polynomial_expression_bound_neg_j⟩, infinite_place_nat_cast_5⟩, eq_of_power_products_eq⟩, valuation_nat_eq_one_of_comap_eq⟩, weighted_residue_average⟩ := hq p hp projection_intertwines_matrix V hV
  refine ⟨h_exists_41, lift_eq_neg_adjoint_transpose, fun h' => ⟨h_le_1268, polynomial_expression_bound_neg_j, ?_⟩⟩
  obtain ⟨δ', rfl⟩ := exists_lift_of_integral_coeffs_1 V _ h_exists_41
  choose N' hN' using fun a b => exists_lift_of_integral_coeffs_1 V (N a b) (infinite_place_nat_cast_5 a b)
  choose g' hg' using fun s => exists_lift_of_integral_coeffs_1 V (g s) (eq_of_power_products_eq s)
  choose c' hc' using fun b s => exists_lift_of_integral_coeffs_1 V (c b s) (valuation_nat_eq_one_of_comap_eq b s)
  choose F' hF' using fun i => exists_lift_of_integral_coeffs_1 V (S.F i) (weighted_residue_average i)
  have lie_adjoint_matrix : N = (Matrix.of N').map (map (algebraMap V base_field)) := by
    funext a b
    exact (hN' a b).symm
  have eg : g = fun s => map (algebraMap V base_field) (g' s) := funext fun s => (hg' s).symm
  have aeval_tower_eq_eval_map : c = fun b s => map (algebraMap V base_field) (c' b s) := funext fun b => funext fun s => (hc' b s).symm
  subst lie_adjoint_matrix eg aeval_tower_eq_eval_map h_le_3282
  refine ⟨(Matrix.of N').map (map (IsLocalRing.residue V)), r, fun s => map (IsLocalRing.residue V) (g' s),
    fun b s => map (IsLocalRing.residue V) (c' b s), ?_, ?_, ?_⟩
  · rw [show ((Matrix.of N').map (map (algebraMap V base_field))).det = map (algebraMap V base_field) (Matrix.of N').det from
      (RingHom.map_det _ _).symm]
    exact (reduce_map_eq_map_residue V _).trans (RingHom.map_det _ _)
  · intro s
    have hx : reduce_polynomial V (map (algebraMap V base_field) (g' s)) ∈ theta_relation_ideal_1 S V := Ideal.subset_span ⟨_, ⟨hg s, eq_of_power_products_eq s⟩, rfl⟩
    rw [reduce_map_eq_map_residue] at hx
    exact hx
  · intro b₀ i₀
    obtain ⟨b, rfl⟩ : ∃ b : Fin S.n, b = b₀ := ⟨b₀, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i : S.ι, i = i₀ := ⟨i₀, rfl⟩
    have key := hc b i
    set E' : MvPolynomial S.ι V := δ' * pderiv i (F' (.inl b)) - Sum.elim (fun a => N' a b) (fun _ => 0) i -
      ∑ s, c' b s * pderiv i (g' s) with hle_121
    have hmem : map (algebraMap V base_field) E' ∈ S.I := by
      convert key using 1
      rcases i with a | j <;> simp [E', pderiv_map, ← hF']
    have h_mem_378 : reduce_polynomial V (map (algebraMap V base_field) E') ∈ theta_relation_ideal_1 S V :=
      Ideal.subset_span ⟨_, ⟨hmem, fun m => by rw [coeff_map]; exact SetLike.coe_mem _⟩, rfl⟩
    rw [reduce_map_eq_map_residue] at h_mem_378
    have e1 : reduce_polynomial V (map (algebraMap V base_field) δ') = map (IsLocalRing.residue V) δ' := reduce_map_eq_map_residue V δ'
    have e2 : RingOperationFiltration S V (.inl b) = map (IsLocalRing.residue V) (F' (.inl b)) := by
      rw [RingOperationFiltration, ← hF' (.inl b)]
      exact reduce_map_eq_map_residue V _
    show reduce_polynomial V (map (algebraMap V base_field) δ') * pderiv i (RingOperationFiltration S V (.inl b)) -
      Sum.elim (fun a => ((Matrix.of N').map (map (IsLocalRing.residue V))) a b) (fun _ => 0) i -
      ∑ s, map (IsLocalRing.residue V) (c' b s) * pderiv i (map (IsLocalRing.residue V) (g' s)) ∈ theta_relation_ideal_1 S V
    rw [e1, e2]
    convert h_mem_378 using 1
    rcases i with a | j <;> simp [E', pderiv_map]
theorem valuation_eval_integral_bound {σ Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap base_field Ω c ∈ W) (P : MvPolynomial σ base_field) (hP : coeffs_in_valuation_subring V P) (y : σ → Ω) (μ : W.ValueGroup)
    (hμ : 1 ≤ μ) (hy : ∀ i, W.valuation (y i) ≤ μ) : W.valuation (aeval y P) ≤ μ ^ P.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun s hs => ?_
  rw [Valuation.map_mul]
  have h1 : W.valuation (algebraMap base_field Ω (P.coeff s)) ≤ 1 :=
    (W.valuation_le_one_iff _).2 (hVW _ (hP s))
  have h2 : W.valuation (∏ i ∈ s.support, y i ^ s i) ≤ μ ^ P.totalDegree := by
    rw [map_prod]
    calc ∏ i ∈ s.support, W.valuation (y i ^ s i) ≤ ∏ i ∈ s.support, μ ^ s i := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hy i) _
      _ = μ ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ P.totalDegree := pow_le_pow_right₀ hμ (MvPolynomial.le_totalDegree hs)
  calc W.valuation (algebraMap base_field Ω (P.coeff s)) * W.valuation (∏ i ∈ s.support, y i ^ s i)
      ≤ 1 * μ ^ P.totalDegree := mul_le_mul' h1 h2
    _ = μ ^ P.totalDegree := one_mul _

theorem aeval_integral_of_coeffs_mem {σ Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap base_field Ω c ∈ W) (P : MvPolynomial σ base_field) (hP : coeffs_in_valuation_subring V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    aeval y P ∈ W := by
  rw [← W.valuation_le_one_iff]
  have := valuation_eval_integral_bound V W hVW P hP y 1 le_rfl (fun i => (W.valuation_le_one_iff _).2 (hy i))
  simpa using this

theorem power_series_valuation_bound {Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap base_field Ω c ∈ W) (y : S.ι → Ω) (hy : S.power_series_evaluation_condition y) (j : Fin S.M) (e : ℕ)
    (a : ℕ → MvPolynomial (Fin S.n) base_field) (ha : ∀ k, (a k).IsHomogeneous k) (hav : ∀ k ≤ e, coeffs_in_valuation_subring V (a k))
    (hrel : (X (Sum.inr j) : MvPolynomial S.ι base_field) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι base_field) ^ l ∈ S.I)
    (μ : W.ValueGroup) (hμ : 1 ≤ μ) (hb : ∀ i, W.valuation (y (Sum.inl i)) ≤ μ) : W.valuation (y (Sum.inr j)) ≤ μ := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set x := y (Sum.inr j) with hx
  have hz : aeval y ((X (Sum.inr j) : MvPolynomial S.ι base_field) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι base_field) ^ l) = 0 := hy hrel
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_rename] at hz
  have hvx : 0 < W.valuation x := lt_of_le_of_lt zero_le hlt
  have hsum : W.valuation (∑ l ∈ Finset.range e, aeval (y ∘ Sum.inl) (a (e - l)) * x ^ l) < W.valuation (x ^ e) := by
    refine Valuation.map_sum_lt _ ?_ fun l hl => ?_
    · rw [map_pow]; exact pow_ne_zero _ hvx.ne'
    have hl' : l < e := Finset.mem_range.1 hl
    rw [map_mul, map_pow, map_pow]
    have hA : W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) ≤ μ ^ (e - l) :=
      (valuation_eval_integral_bound V W hVW (a (e - l)) (hav _ (Nat.sub_le _ _)) _ μ hμ fun i => hb i).trans
        (pow_le_pow_right₀ hμ (ha (e - l)).totalDegree_le)
    have hB : μ ^ (e - l) < W.valuation x ^ (e - l) := pow_lt_pow_left₀ hlt zero_le (by omega)
    calc W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) * W.valuation x ^ l
        ≤ μ ^ (e - l) * W.valuation x ^ l := by gcongr
      _ < W.valuation x ^ (e - l) * W.valuation x ^ l := mul_lt_mul_of_pos_right hB (pow_pos hvx _)
      _ = W.valuation x ^ e := by rw [← pow_add, Nat.sub_add_cancel hl'.le]
  have := Valuation.map_add_eq_of_lt_left W.valuation hsum
  rw [hz, map_zero, map_pow] at this
  exact (pow_ne_zero _ hvx.ne') this.symm

theorem exists_right_coordinate_relation {Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap base_field Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) base_field), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, coeffs_in_valuation_subring V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι base_field) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι base_field) ^ l ∈ S.I)
    (h_loc_13536 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι base_field,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, coeffs_in_valuation_subring V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι base_field) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (y : S.ι → Ω) (hy : S.power_series_evaluation_condition y) (h1 : ∃ a, 1 < W.valuation (y (Sum.inl a))) :
    ∃ b, 1 < W.valuation (S.cont_diff_at_complex_linear_apply y (Sum.inl b)) := by
  obtain ⟨a0, ha0⟩ := h1
  have : Nonempty (Fin S.n) := ⟨a0⟩
  obtain ⟨a1, harnack_imaginary_part⟩ := Finite.exists_max fun a => W.valuation (y (Sum.inl a))
  set μ := W.valuation (y (Sum.inl a1)) with h_arg_11858
  have hμ1 : 1 < μ := lt_of_lt_of_le ha0 (harnack_imaginary_part a0)
  have szp_100 : ∀ i : S.ι, W.valuation (y i) ≤ μ := by
    intro i
    rcases i with i | j
    · exact harnack_imaginary_part i
    · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
      exact power_series_valuation_bound S V W hVW y hy j e a ha hav hrel μ hμ1.le harnack_imaginary_part
  obtain ⟨N, h_le_4383, hc⟩ := h_loc_13536
  obtain ⟨c, hch, h_le_1258, hrel⟩ := hc a1
  by_contra hno
  have h_le_5983 : ∀ b, W.valuation (S.cont_diff_at_complex_linear_apply y (Sum.inl b)) ≤ 1 := fun b => not_lt.1 fun hb => hno ⟨b, hb⟩
  have hz : aeval y ((X (Sum.inl a1) : MvPolynomial S.ι base_field) ^ N - ∑ j, c j * S.F (Sum.inl j)) = 0 := hy hrel
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X] at hz
  have heq : y (Sum.inl a1) ^ N = ∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j)) := sub_eq_zero.1 hz
  have hle : W.valuation (∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) := by
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]
    have hA : W.valuation (aeval y (c j)) ≤ μ ^ (N - S.d) :=
      (valuation_eval_integral_bound V W hVW (c j) (h_le_1258 j) y μ hμ1.le szp_100).trans
        (pow_le_pow_right₀ hμ1.le (hch j).totalDegree_le)
    have hB : W.valuation (aeval y (S.F (Sum.inl j))) ≤ 1 := h_le_5983 j
    calc W.valuation (aeval y (c j)) * W.valuation (aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) * 1 := by gcongr
      _ = μ ^ (N - S.d) := mul_one _
  rw [← heq, map_pow] at hle
  have h2 := S.two_le
  have hlt : μ ^ (N - S.d) < μ ^ N := pow_lt_pow_right₀ hμ1 (by omega)
  exact absurd hle (not_le.2 hlt)

theorem exists_coordinate_polynomial_coefficients {Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap base_field Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) base_field), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, coeffs_in_valuation_subring V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι base_field) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι base_field) ^ l ∈ S.I)
    (h_loc_13536 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι base_field,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, coeffs_in_valuation_subring V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι base_field) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (w : S.ι → Ω) (hw : S.power_series_evaluation_condition w) (l : ℕ) (ht : ∀ a, S.cont_diff_at_complex_linear_apply^[l] w (Sum.inl a) ∈ W) : ∀ i, w i ∈ W := by
  have key : ∀ (m : ℕ) (y : S.ι → Ω), S.power_series_evaluation_condition y → (∃ a, 1 < W.valuation (y (Sum.inl a))) →
      ∃ b, 1 < W.valuation (S.cont_diff_at_complex_linear_apply^[m] y (Sum.inl b)) := by
    intro m
    induction m with
    | zero => intro y _ h; simpa using h
    | succ m ih =>
      intro y hy h
      rw [Function.iterate_succ_apply]
      exact ih _ (BigradedVariableIdeal.power_series_evaluation_condition.cont_diff_at_complex_linear_apply hy) (exists_right_coordinate_relation S V W hVW hint h_loc_13536 y hy h)
  have hinl : ∀ a, W.valuation (w (Sum.inl a)) ≤ 1 := by
    intro a
    by_contra ha
    obtain ⟨b, hb⟩ := key l w hw ⟨a, not_le.1 ha⟩
    exact absurd ((W.valuation_le_one_iff _).2 (ht b)) (not_le.2 hb)
  intro i
  rw [← W.valuation_le_one_iff]
  rcases i with i | j
  · exact hinl i
  · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
    exact power_series_valuation_bound S V W hVW w hw j e a ha hav hrel 1 le_rfl hinl


theorem general_position_of_aeval_injective {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (T : BigradedVariableIdeal k) (z : T.ι → Ω) (hz : T.power_series_evaluation_condition z)
    (hi : ∀ Q : MvPolynomial (Fin T.n) k, aeval (fun a => z (Sum.inl a)) Q = 0 → Q = 0) : T.GeneralPosition_1 z := by
  have := T.prime
  let _ : Algebra (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) :=
    ((Ideal.Quotient.mk T.I).comp (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom).toAlgebra
  have hA : ∀ Q : MvPolynomial (Fin T.n) k, algebraMap (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) Q =
      Ideal.Quotient.mk T.I (rename Sum.inl Q) := fun Q => by
    rw [RingHom.algebraMap_toAlgebra]; rfl
  have : Algebra.IsIntegral (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have h : Ideal.Quotient.mk T.I (C c) = algebraMap (MvPolynomial (Fin T.n) k) _ (C c) := by
        rw [hA, rename_C]
      rw [h]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]; refine hp.mul ?_
      rcases i with a | j
      · have h : Ideal.Quotient.mk T.I (X (Sum.inl a)) = algebraMap (MvPolynomial (Fin T.n) k) _ (X a) := by
          rw [hA, rename_X]
        rw [h]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := T.integral j
        refine ⟨χ, hm, ?_⟩
        have h := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom
          (Ideal.Quotient.mk T.I) (X (Sum.inr j))
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hχ] at h
        rw [RingHom.algebraMap_toAlgebra]
        exact h.symm
  let f : (MvPolynomial T.ι k ⧸ T.I) →+* Ω := Ideal.Quotient.lift T.I (aeval z : MvPolynomial T.ι k →ₐ[k] Ω).toRingHom
    (fun a ha => (RingHom.mem_ker).1 (hz ha))
  have hf : ∀ P, f (Ideal.Quotient.mk T.I P) = aeval z P := fun P => by
    simp only [f, Ideal.Quotient.lift_mk]; rfl
  have blo_104 : RingHom.ker f = ⊥ := by
    apply Ideal.eq_bot_of_under_eq_bot (R := MvPolynomial (Fin T.n) k)
    rw [eq_bot_iff]
    intro Q hQ
    have hQ' : f (algebraMap (MvPolynomial (Fin T.n) k) _ Q) = 0 := (RingHom.mem_ker).1 hQ
    rw [hA, hf, aeval_rename] at hQ'
    exact (Ideal.mem_bot).2 (hi Q hQ')
  refine le_antisymm (fun P hP => ?_) hz
  have h0 : f (Ideal.Quotient.mk T.I P) = 0 := by rw [hf]; exact (RingHom.mem_ker).1 hP
  have h1 : Ideal.Quotient.mk T.I P ∈ RingHom.ker f := (RingHom.mem_ker).2 h0
  rw [blo_104, Ideal.mem_bot] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1


theorem residue_element_zero (V : ValuationSubring base_field) : valuation_submodule_element V 0 = 0 := by
  unfold valuation_submodule_element
  split_ifs with h
  · exact map_zero _
  · rfl

theorem residue_element_coe (V : ValuationSubring base_field) (c : V) : valuation_submodule_element V (c : base_field) = IsLocalRing.residue V c := by
  unfold valuation_submodule_element
  split_ifs with h
  · rfl
  · exact absurd c.2 h

theorem reduce_coe_eq_residue {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : W) :
    residue_value W (x : Ω) = IsLocalRing.residue W x := by
  unfold residue_value
  split_ifs with h
  · rfl
  · exact absurd x.2 h

theorem residue_zero_iff_valuation_lt_one_1 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : Ω) (hx : x ∈ W) :
    residue_value W x = 0 ↔ W.valuation x < 1 := by
  rw [show x = ((⟨x, hx⟩ : W) : Ω) from rfl, reduce_coe_eq_residue, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]

theorem coeff_reduce_polynomial {σ : Type} (V : ValuationSubring base_field) (P : MvPolynomial σ base_field) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, residue_element_zero]

theorem exists_integral_polynomial_lift_6 {σ : Type} (V : ValuationSubring base_field) (Q : MvPolynomial σ (weierstrass_rational_function_3 V)) :
    ∃ P : MvPolynomial σ base_field, coeffs_in_valuation_subring V P ∧ reduce_polynomial V P = Q := by
  classical
  have hs : ∀ r : weierstrass_rational_function_3 V, ∃ c : V, IsLocalRing.residue V c = r := fun r => IsLocalRing.residue_surjective r
  choose L hL using hs
  refine ⟨∑ m ∈ Q.support, monomial m ((L (Q.coeff m) : V) : base_field), ?_, ?_⟩
  · intro m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (L _).2
    · exact V.zero_mem
  · ext m
    rw [coeff_reduce_polynomial, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rw [residue_element_coe, hL]
    · rw [residue_element_zero]
      exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem residue_compatible_extension {σ Ω : Type} [Field Ω] [Algebra base_field Ω] (V : ValuationSubring base_field) (W : ValuationSubring Ω)
    (φ : weierstrass_rational_function_3 V →+* IsLocalRing.ResidueField W)
    (hφ : ∀ c ∈ V, algebraMap base_field Ω c ∈ W ∧ φ (valuation_submodule_element V c) = residue_value W (algebraMap base_field Ω c))
    (P : MvPolynomial σ base_field) (hP : coeffs_in_valuation_subring V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    eval₂ φ (fun i => residue_value W (y i)) (reduce_polynomial V P) = residue_value W (aeval y P) := by
  classical
  have hx : aeval y P = ((∑ m ∈ P.support, (⟨algebraMap base_field Ω (P.coeff m), (hφ _ (hP m)).1⟩ : W) *
      ∏ i ∈ m.support, (⟨y i, hy i⟩ : W) ^ m i : W) : Ω) := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    push_cast
    rfl
  rw [hx, reduce_coe_eq_residue]
  unfold reduce_polynomial
  rw [map_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial, map_mul, map_prod]
  congr 1
  · exact (hφ _ (hP m)).2.trans (reduce_coe_eq_residue W ⟨_, (hφ _ (hP m)).1⟩)
  · unfold Finsupp.prod
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (· ^ m i) (reduce_coe_eq_residue W ⟨y i, hy i⟩)
theorem integrality_along_iterated_orbit (V : ValuationSubring base_field) (h : NormalThetaReduction S V) {Ω : Type} [Field Ω] [Algebra base_field Ω]
    (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ) (hw : S.power_series_evaluation_condition w)
    (hG : pad_100 V W (fun a => S.cont_diff_at_complex_linear_apply^[l] w (.inl a)))
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) base_field), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, coeffs_in_valuation_subring V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι base_field) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι base_field) ^ l ∈ S.I)
    (h_loc_13536 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι base_field,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, coeffs_in_valuation_subring V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι base_field) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I) :
    theta_valuation_compatibility S V W w := by
  classical
  have := residue_field_is_alg_closed_2 V
  have hC : ∀ c ∈ V, algebraMap base_field Ω c ∈ W ∧ (W.valuation (algebraMap base_field Ω c) < 1 ↔ valuation_submodule_element V c = 0) := by
    intro c hc
    have h_loc_18471 : coeffs_in_valuation_subring V (C c : MvPolynomial (Fin S.n) base_field) := by
      intro m
      rw [coeff_C]
      split_ifs
      · exact hc
      · exact V.zero_mem
    obtain ⟨h1, h2⟩ := hG _ h_loc_18471
    rw [aeval_C] at h1 h2
    refine ⟨h1, h2.trans ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · have := congrArg (fun Q => Q.coeff 0) h0
      simpa [coeff_reduce_polynomial] using this
    · ext m
      rw [coeff_reduce_polynomial, coeff_C]
      split_ifs
      · simp [h0]
      · simp [residue_element_zero]
  have hVW : ∀ c ∈ V, algebraMap base_field Ω c ∈ W := fun c hc => (hC c hc).1
  have h_loc_7434 : ∀ i, w i ∈ W := by
    refine exists_coordinate_polynomial_coefficients S V W hVW hint h_loc_13536 w hw l fun a => ?_
    have h_loc_18471 : coeffs_in_valuation_subring V (X a : MvPolynomial (Fin S.n) base_field) := by
      intro m
      rw [show (X a : MvPolynomial (Fin S.n) base_field) = monomial (Finsupp.single a 1) 1 from rfl, coeff_monomial]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    simpa using (hG _ h_loc_18471).1
  let hlo_145 : V →+* W := ((algebraMap base_field Ω).comp V.subtype).codRestrict W fun c => hVW c c.2
  let φ : weierstrass_rational_function_3 V →+* IsLocalRing.ResidueField W :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V) ((IsLocalRing.residue W).comp hlo_145) fun c hc => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      refine ((hC c c.2).2).2 ?_
      rw [residue_element_coe, IsLocalRing.residue_eq_zero_iff]
      exact hc
  have hφ : ∀ c ∈ V, algebraMap base_field Ω c ∈ W ∧ φ (valuation_submodule_element V c) = residue_value W (algebraMap base_field Ω c) := by
    intro c hc
    refine ⟨hVW c hc, ?_⟩
    rw [show c = ((⟨c, hc⟩ : V) : base_field) from rfl, residue_element_coe]
    rw [show algebraMap base_field Ω ((⟨c, hc⟩ : V) : base_field) = ((hlo_145 ⟨c, hc⟩ : W) : Ω) from rfl, reduce_coe_eq_residue]
    rfl
  let _ : Algebra (weierstrass_rational_function_3 V) (IsLocalRing.ResidueField W) := φ.toAlgebra
  have lie_word_bound_condition : ∀ {σ : Type} (P : MvPolynomial σ base_field), coeffs_in_valuation_subring V P → ∀ y : σ → Ω, (∀ i, y i ∈ W) →
      aeval (fun i => residue_value W (y i)) (reduce_polynomial V P) = residue_value W (aeval y P) := by
    intro σ P hP y hy
    rw [aeval_def, RingHom.algebraMap_toAlgebra]
    exact residue_compatible_extension V W φ hφ P hP y hy
  have h_mem_1521 : ∀ j i, S.cont_diff_at_complex_linear_apply^[j] w i ∈ W := by
    intro j
    induction j with
    | zero => simpa using h_loc_7434
    | succ j ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact aeval_integral_of_coeffs_mem V W hVW _ (h.coef i) _ ih
  let T := reduced_theta_ideal S V h
  let exists_diagonalizing_matrix : T.ι → IsLocalRing.ResidueField W := fun i => residue_value W (w i)
  have h_loc_11490 : ∀ j, T.cont_diff_at_complex_linear_apply^[j] exists_diagonalizing_matrix = fun i => residue_value W (S.cont_diff_at_complex_linear_apply^[j] w i) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext i
      exact lie_word_bound_condition (S.F i) (h.coef i) _ (h_mem_1521 j)
  have h_mem_1067 : T.power_series_evaluation_condition exists_diagonalizing_matrix := by
    show theta_relation_ideal_1 S V ≤ eval_eq_zero_of_mapped_theta_vanishing (weierstrass_rational_function_3 V) exists_diagonalizing_matrix
    refine Ideal.span_le.2 ?_
    rintro _ ⟨Q, ⟨h_mem_1752, h_le_5864⟩, rfl⟩
    show aeval (fun i => residue_value W (w i)) (reduce_polynomial V Q) = 0
    rw [lie_word_bound_condition Q h_le_5864 w h_loc_7434, (RingHom.mem_ker).1 (hw h_mem_1752)]
    exact (residue_zero_iff_valuation_lt_one_1 W 0 W.zero_mem).2 (by simp)
  have h_loc_7094 : ∀ j, T.power_series_evaluation_condition (T.cont_diff_at_complex_linear_apply^[j] exists_diagonalizing_matrix) := by
    intro j
    induction j with
    | zero => exact h_mem_1067
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact BigradedVariableIdeal.power_series_evaluation_condition.cont_diff_at_complex_linear_apply ih
  have h_loc_3456 : T.GeneralPosition_1 (T.cont_diff_at_complex_linear_apply^[l] exists_diagonalizing_matrix) := by
    refine general_position_of_aeval_injective T _ (h_loc_7094 l) fun Q hQ => ?_
    obtain ⟨P, h_loc_4065, rfl⟩ := exists_integral_polynomial_lift_6 V Q
    refine ((hG P h_loc_4065).2).1 ?_
    have hz := lie_word_bound_condition P h_loc_4065 (fun a => S.cont_diff_at_complex_linear_apply^[l] w (.inl a)) fun a => h_mem_1521 l _
    rw [h_loc_11490 l] at hQ
    exact (residue_zero_iff_valuation_lt_one_1 W _ (aeval_integral_of_coeffs_mem V W hVW P h_loc_4065 _ fun a => h_mem_1521 l _)).1 (hz.symm.trans hQ)
  have h_loc_8050 : T.GeneralPosition_1 exists_diagonalizing_matrix := by
    have key : ∀ j (y : T.ι → IsLocalRing.ResidueField W), T.power_series_evaluation_condition y → T.GeneralPosition_1 (T.cont_diff_at_complex_linear_apply^[j] y) → T.GeneralPosition_1 y := by
      intro j
      induction j with
      | zero => intro y _ hy; exact hy
      | succ j ih =>
        intro y hy hg
        rw [Function.iterate_succ_apply] at hg
        exact (BigradedVariableIdeal.general_position_transform_iff T hy).1 (ih _ (BigradedVariableIdeal.power_series_evaluation_condition.cont_diff_at_complex_linear_apply hy) hg)
    exact key l exists_diagonalizing_matrix h_mem_1067 h_loc_3456
  refine ⟨h_loc_7434, fun P hP => ⟨fun hlt => ?_, fun hmem => ?_⟩⟩
  · have h0 : aeval (fun i => residue_value W (w i)) (reduce_polynomial V P) = 0 := by
      rw [lie_word_bound_condition P hP w h_loc_7434]
      exact (residue_zero_iff_valuation_lt_one_1 W _ (aeval_integral_of_coeffs_mem V W hVW P hP w h_loc_7434)).2 hlt
    have h1 : reduce_polynomial V P ∈ eval_eq_zero_of_mapped_theta_vanishing (weierstrass_rational_function_3 V) exists_diagonalizing_matrix := (RingHom.mem_ker).2 h0
    rw [h_loc_8050] at h1
    exact h1
  · have h1 : aeval (fun i => residue_value W (w i)) (reduce_polynomial V P) = 0 := (RingHom.mem_ker).1 (h_mem_1067 hmem)
    rw [lie_word_bound_condition P hP w h_loc_7434] at h1
    exact (residue_zero_iff_valuation_lt_one_1 W _ (aeval_integral_of_coeffs_mem V W hVW P hP w h_loc_7434)).1 h1

theorem valuation_condition_of_iterate_comparison : valuation_subring_predicate_condition fun V => NormalThetaReduction S V → ∀ (Ω : Type) [Field Ω] [Algebra base_field Ω] (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ),
    S.power_series_evaluation_condition w → pad_100 V W (fun a => S.cont_diff_at_complex_linear_apply^[l] w (.inl a)) → theta_valuation_compatibility S V W w := by
  obtain ⟨_, h_loc_5832, h_arg_9654⟩ := induced_homogeneous_polynomial_system S
  choose e a ha hrel using h_loc_5832
  obtain ⟨N, hN, hc⟩ := h_arg_9654
  choose c hch h_arg_9712 using hc
  have h1 : valuation_subring_predicate_condition fun V => ∀ j : Fin S.M, ∀ k : Fin (e j + 1), coeffs_in_valuation_subring V (a j k) :=
    valuation_subring_predicate_condition.all (q := fun j V => ∀ k : Fin (e j + 1), coeffs_in_valuation_subring V (a j k)) fun j =>
      valuation_subring_predicate_condition.all (q := fun (k : Fin (e j + 1)) V => coeffs_in_valuation_subring V (a j k)) fun k => valuation_subring_predicate_condition.poly_prime_of_valuation_test _
  have h2 : valuation_subring_predicate_condition fun V => ∀ i : Fin S.n, ∀ j : Fin S.n, coeffs_in_valuation_subring V (c i j) :=
    valuation_subring_predicate_condition.all (q := fun i V => ∀ j : Fin S.n, coeffs_in_valuation_subring V (c i j)) fun i =>
      valuation_subring_predicate_condition.all (q := fun j V => coeffs_in_valuation_subring V (c i j)) fun j => valuation_subring_predicate_condition.poly_prime_of_valuation_test _
  obtain ⟨m, hm, hq⟩ := valuation_subring_predicate_condition.eve_100 h1 h2
  refine ⟨m, hm, fun p hp projection_intertwines_matrix V hV hlo_168 Ω _ _ W w l hw hG => ?_⟩
  obtain ⟨hv1, polynomial_span_condition_holds⟩ := hq p hp projection_intertwines_matrix V hV
  exact integrality_along_iterated_orbit S V hlo_168 W w l hw hG
    (fun j => ⟨e j, a j, ha j, fun k hk => hv1 j ⟨k, by omega⟩, hrel j⟩)
    ⟨N, hN, fun i => ⟨c i, hch i, polynomial_span_condition_holds i, h_arg_9712 i⟩⟩
theorem valuation_submodule_element_zero (V : ValuationSubring base_field) : valuation_submodule_element V 0 = 0 := by
  unfold valuation_submodule_element
  rw [dif_pos V.zero_mem]
  exact map_zero _

theorem coeff_reduce_polynomial_eq_valuation_element {ι : Type} (V : ValuationSubring base_field) (P : MvPolynomial ι base_field) (m : ι →₀ ℕ) :
    (reduce_polynomial V P).coeff m = valuation_submodule_element V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, valuation_submodule_element_zero]

theorem integral_coeffs_rename {σ τ : Type} (V : ValuationSubring base_field) (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ base_field) : reduce_polynomial V (rename f P) = rename f (reduce_polynomial V P) ∧ (coeffs_in_valuation_subring V P → coeffs_in_valuation_subring V (rename f P)) := by
  have key : ∀ d : τ →₀ ℕ, (∃ u : σ →₀ ℕ, u.mapDomain f = d ∧ (rename f P).coeff d = P.coeff u ∧
      (rename f (reduce_polynomial V P)).coeff d = (reduce_polynomial V P).coeff u) ∨
      ((rename f P).coeff d = 0 ∧ (rename f (reduce_polynomial V P)).coeff d = 0) := by
    intro d
    by_cases h : ∃ u : σ →₀ ℕ, u.mapDomain f = d
    · obtain ⟨u, rfl⟩ := h
      exact Or.inl ⟨u, rfl, coeff_rename_mapDomain f hf P u, coeff_rename_mapDomain f hf _ u⟩
    · push Not at h
      exact Or.inr ⟨coeff_rename_eq_zero f P d (fun u hu => absurd hu (h u)),
        coeff_rename_eq_zero f _ d (fun u hu => absurd hu (h u))⟩
  refine ⟨?_, ?_⟩
  · ext d
    rw [coeff_reduce_polynomial_eq_valuation_element]
    rcases key d with ⟨u, -, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, coeff_reduce_polynomial_eq_valuation_element]
    · rw [h1, h2, valuation_submodule_element_zero]
  · intro hP d
    rcases key d with ⟨u, -, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact hP u
    · rw [h1]; exact V.zero_mem

theorem theta_valuation_compatibility.padic_condition_of_valuation_condition {S : DerivationEmbeddingInvariance base_field} {V} (h : NormalThetaReduction S V) {Ω : Type} [Field Ω] [Algebra base_field Ω] {W : ValuationSubring Ω}
    (hW : ∀ c ∈ V, algebraMap base_field Ω c ∈ W) {w : S.ι → Ω} (hw : theta_valuation_compatibility S V W w) : pad_100 V W fun a => w (.inl a) := by
  intro P hP
  have he : aeval (fun a => w (.inl a)) P = aeval w (rename Sum.inl P) := by
    rw [aeval_rename]; rfl
  obtain ⟨hr, wed_100⟩ := integral_coeffs_rename V Sum.inl Sum.inl_injective P
  refine ⟨?_, ?_⟩
  · rw [aeval_def, eval₂_eq]
    exact sum_mem fun d _ => mul_mem (hW _ (hP d)) (prod_mem fun i _ => pow_mem (hw.1 _) _)
  · rw [he, hw.2 _ (wed_100 hP), hr]
    constructor
    · exact h.indep _
    · intro h0; rw [h0, map_zero]; exact (theta_relation_ideal_1 S V).zero_mem
end
end ValuedFieldExtensions_6
