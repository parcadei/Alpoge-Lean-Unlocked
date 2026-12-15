module
public import P.BoundedDegreeValues_M35595

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial

section h_arg_4119

private theorem zpow_antitone_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (tan_101 : q ≠ 0) (tangent_size_one_of_height_axioms : q < 1) {a b : ℤ} (h : a ≤ b) : q ^ b ≤ q ^ a := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  rw [zpow_add₀ tan_101, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' tangent_size_one_of_height_axioms.le n)

private theorem zpow_strict_anti_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (tan_101 : q ≠ 0) (tangent_size_one_of_height_axioms : q < 1) {a b : ℤ} (h : a < b) : q ^ b < q ^ a := by
  calc q ^ b ≤ q ^ (a + 1) := zpow_antitone_of_lt_one tan_101 tangent_size_one_of_height_axioms (Int.add_one_le_iff.2 h)
    _ = q * q ^ a := by rw [zpow_add_one₀ tan_101, mul_comm]
    _ < 1 * q ^ a := mul_lt_mul_of_pos_right tangent_size_one_of_height_axioms (zero_lt_iff.2 (zpow_ne_zero a tan_101))
    _ = q ^ a := one_mul _

private theorem le_of_zpow_le_zpow_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (tan_101 : q ≠ 0) (tangent_size_one_of_height_axioms : q < 1) {a b : ℤ} (h : q ^ b ≤ q ^ a) : a ≤ b :=
  not_lt.1 fun hba => (zpow_strict_anti_of_lt_one tan_101 tangent_size_one_of_height_axioms hba).not_ge h

private theorem lt_of_zpow_lt_zpow_of_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {q : Γ}
    (tan_101 : q ≠ 0) (tangent_size_one_of_height_axioms : q < 1) {a b : ℤ} (h : q ^ b < q ^ a) : a < b :=
  not_le.1 fun hba => (zpow_antitone_of_lt_one tan_101 tangent_size_one_of_height_axioms hba).not_gt h

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem mem_valuation_rings_iff_integral (t x : K) :
    (∀ O : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ O) → t ∈ O → x ∈ O) ↔
      IsIntegral (Algebra.adjoin F {t}) x := by
  have key : x ∈ (integralClosure (Subring.closure (Set.range (algebraMap F K) ∪ {t})) K).toSubring
      ↔ IsIntegral (Algebra.adjoin F {t}) x := by
    rw [← Algebra.adjoin_eq_ring_closure, Subalgebra.mem_toSubring, mem_integralClosure_iff]
    exact Iff.rfl
  rw [← key, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  constructor
  · intro h V
    have hV := V.2
    simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff] at hV
    exact h V.1 hV.1 hV.2
  · intro h O hc ht
    refine h ⟨O, ?_⟩
    simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
    exact ⟨hc, ht⟩

private theorem aeval_mem_of_integral_coeffs {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K}
    (ht : t ∈ O) (p : F[X]) : aeval t p ∈ O := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hc _) (pow_mem ht _)

private theorem mem_valuation_subring_of_generators {P : F[X][X]} {t y : K} (hP : P.Monic)
    (hy : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0) {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) : y ∈ O := by
  refine (mem_valuation_rings_iff_integral (F := F) t y).2 ?_ O hc ht
  let φ : F[X] →+* Algebra.adjoin F {t} :=
    (aeval (⟨t, Algebra.self_mem_adjoin_singleton F t⟩ : Algebra.adjoin F {t})).toRingHom
  have hφ : (algebraMap (Algebra.adjoin F {t}) K).comp φ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext <;> intros <;> simp [φ]
  refine ⟨P.map φ, hP.map φ, ?_⟩
  rw [eval₂_map, hφ, hy]

private theorem eval₂_mem {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) {t y : K}
    (ht : t ∈ O) (hy : y ∈ O) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (aeval_mem_of_integral_coeffs hc ht (A.coeff i)) (pow_mem hy _)

private theorem valuation_coprime_eq_one_1 {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) {p s : F[X]}
    (hps : IsCoprime p s) (hp : O.valuation (aeval t p) < 1) :
    O.valuation (aeval t s) = 1 := by
  obtain ⟨u, w, huw⟩ := hps
  have hle : ∀ q : F[X], O.valuation (aeval t q) ≤ 1 := fun q =>
    (O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs hc ht q)
  refine le_antisymm (hle s) (not_lt.1 fun hs => ?_)
  have h1 : O.valuation (aeval t (u * p + w * s)) < 1 := by
    rw [map_add, map_mul, map_mul]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left' (hle u)).trans_lt hp
    · rw [map_mul]; exact (mul_le_of_le_one_left' (hle w)).trans_lt hs
  rw [huw, map_one, map_one] at h1
  exact lt_irrefl _ h1

private theorem exists_irreducible_dvd_of_valuation_lt_one {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) (r : F[X]) :
    r ≠ 0 → O.valuation (aeval t r) < 1 →
      ∃ p : F[X], Irreducible p ∧ p ∣ r ∧ O.valuation (aeval t p) < 1 := by
  refine UniqueFactorizationMonoid.induction_on_prime r ?_ ?_ ?_
  · intro h; exact absurd rfl h
  · intro x hx _ hlt
    exact absurd (valuation_coprime_eq_one_1 hc ht (isCoprime_self.2 hx) hlt) hlt.ne
  · intro a p ha hp ih _ hlt
    rw [map_mul, map_mul] at hlt
    by_cases mat_106 : O.valuation (aeval t p) < 1
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, mat_106⟩
    · have hp1 : O.valuation (aeval t p) = 1 :=
        le_antisymm ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs hc ht p)) (not_lt.1 mat_106)
      rw [hp1, one_mul] at hlt
      obtain ⟨q, hq, hqa, h_loc_8304⟩ := ih ha hlt
      exact ⟨q, hq, hqa.mul_left p, h_loc_8304⟩

private theorem exists_order_le_nat_degree {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {t : K} (ht : t ∈ O) {r : F[X]} (hr : Squarefree r)
    (hlt : O.valuation (aeval t r) < 1) {Δ : F[X]} (hΔ : Δ ≠ 0) :
    ∃ a : ℕ, a ≤ Δ.natDegree ∧ O.valuation (aeval t Δ) = O.valuation (aeval t r) ^ a := by
  obtain ⟨p, hp, hpr, mat_106⟩ := exists_irreducible_dvd_of_valuation_lt_one hc ht r hr.ne_zero hlt
  obtain ⟨s', rfl⟩ := hpr
  have h_loc_10721 : ¬ p ∣ s' := fun h => hp.not_isUnit (hr p (mul_dvd_mul_left p h))
  have hrv : O.valuation (aeval t (p * s')) = O.valuation (aeval t p) := by
    rw [map_mul, map_mul,
      valuation_coprime_eq_one_1 hc ht ((hp.coprime_iff_not_dvd).2 h_loc_10721) mat_106, mul_one]
  obtain ⟨a, s, hps, rfl⟩ := WfDvdMonoid.max_power_factor hΔ hp
  refine ⟨a, ?_, ?_⟩
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hΔ
    rw [natDegree_mul (pow_ne_zero _ hp.ne_zero) hs0, natDegree_pow]
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hp)
    nlinarith
  · rw [hrv, map_mul, map_mul,
      valuation_coprime_eq_one_1 hc ht ((hp.coprime_iff_not_dvd).2 hps) mat_106, mul_one,
      map_pow, map_pow]

variable {D : Derivation F K K} {t : K} {r : F[X]}

private theorem valuation_induction {S : Set K} {i : ℕ}
    (hS : ∀ (e' : ℕ) (g : K), g ∈ S → weighted_derivative_term D t r e' i g ∈ S) :
    ∀ (n : ℕ) (g : K), g ∈ S → iterate_weighted_derivative D t r i n g ∈ S
  | 0, _, hg => hg
  | n + 1, g, hg => hS (n + 1) _ (valuation_induction hS n g hg)

private theorem iterated_derivation_mem_1 {S : Set K} {n : ℕ}
    (hS : ∀ (e' i : ℕ) (g : K), g ∈ S → weighted_derivative_term D t r e' i g ∈ S) :
    ∀ (M : ℕ) (g : K), g ∈ S → valuation_transition D t r n M g ∈ S
  | 0, _, hg => hg
  | M + 1, g, hg =>
    iterated_derivation_mem_1 hS M _ (valuation_induction (fun e' g hg => hS e' (M + 1) g hg) n g hg)

private theorem valuation_le_pow_succ_of_lt {O : ValuationSubring K} {π : K} (uniformizer_ne_zero_1 : π ≠ 0)
    (h_loc_6046 : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) {x : K} {j : ℤ}
    (hx : O.valuation x < O.valuation π ^ j) : O.valuation x ≤ O.valuation π ^ (j + 1) := by
  have tan_101 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := hdisc x hx0
  rw [hm] at hx ⊢
  exact zpow_antitone_of_lt_one tan_101 h_loc_6046 (Int.add_one_le_iff.2 (lt_of_zpow_lt_zpow_of_lt_one tan_101 h_loc_6046 hx))

private theorem discrete_valuation_integrality [CharZero K] {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {e : ℕ} {π : K} (he0 : 0 < e)
    (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_6046 : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hlead : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
        O.valuation f)
    (e' i : ℕ) (j : ℤ) (g : K) (hg : O.valuation g ≤ O.valuation π ^ j) :
    O.valuation (weighted_derivative_term D t r e' i g) ≤ O.valuation π ^ j ∧
      (e' = e → (i : ℤ) = -j →
        O.valuation (weighted_derivative_term D t r e' i g) ≤ O.valuation π ^ (j + 1)) := by
  have tan_101 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1
  by_cases hg0 : g = 0
  · have h0 : weighted_derivative_term D t r e' i g = 0 := by simp [weighted_derivative_term, hg0]
    rw [h0, map_zero]
    exact ⟨zero_le, fun _ _ => zero_le⟩
  obtain ⟨m, hm⟩ := hdisc g hg0
  have hjm : j ≤ m := le_of_zpow_le_zpow_of_lt_one tan_101 h_loc_6046 (by rw [← hm]; exact hg)
  have hlt := hlead g m hg0 hm
  set h := aeval t r * D g - (m : K) / e * (aeval t (derivative r) * g) with hh
  set c : K := (e' : K) * ((m : K) / e) + i with hc'
  have hsplit : weighted_derivative_term D t r e' i g = (e' : K) * h + c * (aeval t (derivative r) * g) := by
    simp only [weighted_derivative_term, hh, hc']; ring
  have h_mem_1318 : O.valuation c ≤ 1 := by
    rw [O.valuation_le_one_iff]
    have : c = algebraMap F K ((e' : F) * ((m : F) / e) + i) := by simp [hc']
    rw [this]; exact hc _
  have h_loc_5921 : O.valuation (e' : K) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O e')
  have h_mem_238 : O.valuation (aeval t (derivative r)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs hc ht _)
  have h1 : O.valuation ((e' : K) * h) < O.valuation g := by
    rw [map_mul]; exact (mul_le_of_le_one_left' h_loc_5921).trans_lt hlt
  have h2 : O.valuation (c * (aeval t (derivative r) * g)) ≤ O.valuation g := by
    rw [map_mul, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left' (mul_le_one' h_mem_1318 h_mem_238)
  have h_loc_3471 : O.valuation (weighted_derivative_term D t r e' i g) ≤ O.valuation g := by
    rw [hsplit]; exact Valuation.map_add_le _ h1.le h2
  refine ⟨h_loc_3471.trans hg, fun hee hij => valuation_le_pow_succ_of_lt uniformizer_ne_zero_1 h_loc_6046 hdisc ?_⟩
  rcases hjm.lt_or_eq with hjm | hjm
  · exact h_loc_3471.trans_lt (hm ▸ zpow_strict_anti_of_lt_one tan_101 h_loc_6046 hjm)
  · have he : (e : K) ≠ 0 := Nat.cast_ne_zero.2 he0.ne'
    have h_loc_21171 : ((i : ℤ) : K) = ((-m : ℤ) : K) := by rw [hij, hjm]
    push_cast at h_loc_21171
    have hc0 : c = 0 := by rw [hc', hee, h_loc_21171]; field_simp; ring
    rw [hsplit, hc0, zero_mul, add_zero]
    exact h1.trans_le hg

private theorem uniformizer_valuation_bound [CharZero K] {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {e : ℕ} {π : K} (he0 : 0 < e)
    (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_6046 : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hlead : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
        O.valuation f) (i : ℕ) :
    ∀ n : ℕ, e ≤ n → ∀ g : K, O.valuation g ≤ O.valuation π ^ (-(i : ℤ)) →
      O.valuation (iterate_weighted_derivative D t r i n g) ≤ O.valuation π ^ (-(i : ℤ) + 1)
  | 0, hn, _, _ => absurd he0 (by omega)
  | n + 1, hn, g, hg => by
    have hfac := discrete_valuation_integrality (D := D) hc ht he0 uniformizer_ne_zero_1 h_loc_6046 hdisc hlead (n + 1) i
    rcases Nat.lt_or_ge n e with eva_108 | eva_108
    · have heq : n + 1 = e := by omega
      have combine_arithmetic_bounds : iterate_weighted_derivative D t r i n g ∈ {x : K | O.valuation x ≤ O.valuation π ^ (-(i : ℤ))} :=
        valuation_induction (fun e' x         hx => (discrete_valuation_integrality (D := D) hc ht he0 uniformizer_ne_zero_1 h_loc_6046 hdisc hlead
          e' i _ x hx).1) n g hg
      exact (hfac _ _ combine_arithmetic_bounds).2 heq (by ring)
    · exact (hfac _ _ (uniformizer_valuation_bound hc ht he0 uniformizer_ne_zero_1 h_loc_6046 hdisc hlead i n eva_108 g hg)).1

private theorem discrete_valuation_power_representation [CharZero K] {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {e n : ℕ} {π : K} (he0 : 0 < e)
    (smo_100 : e ≤ n) (uniformizer_ne_zero_1 : π ≠ 0) (h_loc_6046 : O.valuation π < 1)
    (hdisc : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hlead : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
        O.valuation f) :
    ∀ (M : ℕ) (g : K), O.valuation g ≤ O.valuation π ^ (-(M : ℤ)) →
      O.valuation (valuation_transition D t r n M g) ≤ 1
  | 0, g, hg => by
    change O.valuation g ≤ 1
    simpa using hg
  | M + 1, g, hg => by
    refine discrete_valuation_power_representation hc ht he0 smo_100 uniformizer_ne_zero_1 h_loc_6046 hdisc hlead M _ ?_
    have h := uniformizer_valuation_bound hc ht he0 uniformizer_ne_zero_1 h_loc_6046 hdisc hlead (M + 1) n smo_100 g hg
    have hM : -((M + 1 : ℕ) : ℤ) + 1 = -(M : ℤ) := by push_cast; ring
    rw [hM] at h
    exact h

theorem integral_valuation_criterion_1 : valuation_approximation_property := by
  intro h_loc_23921 F K _ _ _ _ P t y r D k M hK orbit_height h_monic_17 h_loc_9617 hr hdvd hM f A hf
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  refine (mem_valuation_rings_iff_integral (F := F) t _).1 ?_
  intro O hc ht
  obtain ⟨hunit, h_loc_2301⟩ := h_loc_23921 F K P t y r D k O hK orbit_height h_monic_17 h_loc_9617 hr hdvd hc ht
  have h_loc_7295 := eval₂_mem hc ht (mem_valuation_subring_of_generators h_monic_17 orbit_height.root hc ht) A
  have hle : ∀ q : F[X], O.valuation (aeval t q) ≤ 1 := fun q =>
    (O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs hc ht q)
  have h_ne_zero_829 : P.discr ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hdvd
    exact pow_ne_zero k hr.ne_zero hdvd
  rcases (hle r).lt_or_eq with hlt | heq
  · obtain ⟨e, π, he0, h_mem_2474, uniformizer_ne_zero_1, h_loc_6046, hdisc, twisted_real_part_cosine_bound, hlead⟩ := h_loc_2301 hlt
    obtain ⟨a, h_arg_11028, hva⟩ := exists_order_le_nat_degree hc ht hr hlt h_ne_zero_829
    have tan_101 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1
    have hN : O.valuation (aeval t P.discr) = O.valuation π ^ ((e * a : ℕ) : ℤ) := by
      rw [hva, twisted_real_part_cosine_bound, zpow_natCast, pow_mul]
    have height_bound_prod : O.valuation π ^ ((e * a : ℕ) : ℤ) * O.valuation f ≤ 1 := by
      rw [← hN, ← map_mul, hf]
      exact (O.valuation_le_one_iff _).2 h_loc_7295
    have hf1 : O.valuation f ≤ O.valuation π ^ (-((e * a : ℕ) : ℤ)) := by
      calc O.valuation f = O.valuation π ^ (-((e * a : ℕ) : ℤ)) *
            (O.valuation π ^ ((e * a : ℕ) : ℤ) * O.valuation f) := by
            rw [← mul_assoc, ← zpow_add₀ tan_101, neg_add_cancel, zpow_zero, one_mul]
        _ ≤ O.valuation π ^ (-((e * a : ℕ) : ℤ)) * 1 := by gcongr
        _ = _ := mul_one _
    have h_loc_7203 : ((e * a : ℕ) : ℤ) ≤ M := by
      exact_mod_cast (Nat.mul_le_mul h_mem_2474 h_arg_11028).trans hM
    have hf' : O.valuation f ≤ O.valuation π ^ (-(M : ℤ)) :=
      hf1.trans (zpow_antitone_of_lt_one tan_101 h_loc_6046 (neg_le_neg h_loc_7203))
    rw [← O.valuation_le_one_iff]
    exact discrete_valuation_power_representation hc ht he0 h_mem_2474 uniformizer_ne_zero_1 h_loc_6046 hdisc hlead M f hf'
  · have hD := hunit heq
    obtain ⟨w, hw⟩ := hdvd
    have h1 : O.valuation (aeval t P.discr) * O.valuation (aeval t w) = 1 := by
      rw [← map_mul, ← map_mul, ← hw, map_pow, map_pow, heq, one_pow]
    have h_loc_7337 : O.valuation (aeval t P.discr) = 1 := by
      refine le_antisymm (hle _) (not_lt.1 fun h => ?_)
      have h2 := (mul_le_of_le_one_right' (hle w)).trans_lt h
      rw [h1] at h2
      exact lt_irrefl _ h2
    have h_mem_1140 : f ∈ O := by
      rw [← O.valuation_le_one_iff]
      have h3 := (O.valuation_le_one_iff _).2 h_loc_7295
      rw [← hf, map_mul, h_loc_7337, one_mul] at h3
      exact h3
    refine iterated_derivation_mem_1 (S := (O : Set K)) (fun e' i g hg => ?_) M f h_mem_1140
    exact add_mem (mul_mem (natCast_mem O e') (mul_mem (aeval_mem_of_integral_coeffs hc ht r) (hD g hg)))
      (mul_mem (natCast_mem O i) (mul_mem (aeval_mem_of_integral_coeffs hc ht _) hg))

end h_arg_4119

end Corollaries_1.Curves_1
