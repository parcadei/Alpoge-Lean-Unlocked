module
public import P.JacobianPowMulMemIdealOfVanishing_M51566
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MonomialOrder

variable {σ : Type*}

private def polynomial_support_condition_3 {R J : Type*} [CommSemiring R] (d : J → σ →₀ ℕ)
    (r : MvPolynomial σ R) : Prop :=
  ∀ c j, d j ≤ c → r.coeff c = 0

private lemma polynomial_support_condition_3.fg_adjoin_and_is_transcendence_basis {R J : Type*} [CommRing R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : polynomial_support_condition_3 d a) (hb : polynomial_support_condition_3 d b) :
    polynomial_support_condition_3 d (a - b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma polynomial_support_condition_3.add {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : polynomial_support_condition_3 d a) (hb : polynomial_support_condition_3 d b) :
    polynomial_support_condition_3 d (a + b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma polynomial_support_condition_3.smul {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : polynomial_support_condition_3 d a) (c : R) :
    polynomial_support_condition_3 d (c • a) := fun e j h => by simp [ha e j h]

private lemma polynomial_support_condition_3.map {R S J : Type*} [CommSemiring R] [CommSemiring S]
    {d : J → σ →₀ ℕ} {a : MvPolynomial σ R} (ha : polynomial_support_condition_3 d a) (φ : R →+* S) :
    polynomial_support_condition_3 d (MvPolynomial.map φ a) := fun e j h => by simp [coeff_map, ha e j h]

private lemma reduced_monomial_of_not_le {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {n : σ →₀ ℕ} (hn : ∀ j, ¬ d j ≤ n) (c : R) : polynomial_support_condition_3 d (monomial n c) := by
  classical
  intro e j h
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd h (hn j)

private lemma polynomial_support_condition_3.not_le_of_mem_reduced_support {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : polynomial_support_condition_3 d a) {c : σ →₀ ℕ} (hc : c ∈ a.support) (j : J) :
    ¬ d j ≤ c := fun h => (mem_support_iff.1 hc) (ha c j h)

private lemma exists_polynomial_division_remainder {R J : Type*} [CommRing R] [Fintype J]
    (m : MonomialOrder σ) {g : J → MvPolynomial σ R} (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (f : MvPolynomial σ R) :
    ∃ q : J → MvPolynomial σ R, ∃ r, f = ∑ j, q j * g j + r ∧
      (∀ j, m.degree (g j * q j) ≼[m] m.degree f) ∧
        polynomial_support_condition_3 (fun j => m.degree (g j)) r := by
  classical
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hg f
  refine ⟨fun j => q j, r, ?_, hq, fun c j h => ?_⟩
  · rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [smul_eq_mul]
  · by_contra hc
    exact hr c (mem_support_iff.2 hc) j h

private lemma division_of_unit_leading_coeffs {R K J κ : Type*} [CommRing R] [Field K] [Finite J]
    (φ : R →+* K) (m : MonomialOrder σ) (G : κ → MvPolynomial σ R)
    (g : J → MvPolynomial σ R) (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (h_loc_6318 : ∀ j, g j ∈ Ideal.span (Set.range G))
    (hR : ∀ v ∈ Ideal.span (Set.range G), polynomial_support_condition_3 (fun j => m.degree (g j)) v → v = 0)
    {r : MvPolynomial σ K} (hr : r ∈ Ideal.span (Set.range fun k => map φ (G k)))
    (h_loc_10644 : polynomial_support_condition_3 (fun j => m.degree (g j)) r) : r = 0 := by
  classical
  have := Fintype.ofFinite J
  set d : J → σ →₀ ℕ := fun j => m.degree (g j) with hd
  have height_ratio_le : ∀ n : σ →₀ ℕ, ∃ s : MvPolynomial σ R,
      monomial n 1 - s ∈ Ideal.span (Set.range G) ∧ polynomial_support_condition_3 d s := by
    intro n
    obtain ⟨q, s, hf, -, hs⟩ := exists_polynomial_division_remainder m hg (monomial n (1 : R))
    refine ⟨s, ?_, hs⟩
    rw [hf, add_sub_cancel_right]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_loc_6318 j)
  choose s h_mem_2399 h_lt_54 using height_ratio_le
  have h_le_5428 : ∀ n, (∀ j, ¬ d j ≤ n) → s n = monomial n 1 := by
    intro n hn
    have h0 := hR _ (h_mem_2399 n) ((reduced_monomial_of_not_le hn 1).fg_adjoin_and_is_transcendence_basis (h_lt_54 n))
    exact (sub_eq_zero.1 h0).symm
  let T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R := (basisMonomials σ R).constr R s
  let π : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
    (basisMonomials σ K).constr K fun n => map φ (s n)
  have hT : ∀ n c, T (monomial n c) = c • s n := by
    intro n c
    have : monomial n c = c • (basisMonomials σ R n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have hπ : ∀ n c, π (monomial n c) = c • map φ (s n) := by
    intro n c
    have : monomial n c = c • (basisMonomials σ K n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have h_loc_16457 : ∀ v, π (map φ v) = map φ (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [map_monomial, hπ, hT, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have h_loc_23421 : ∀ v, polynomial_support_condition_3 d (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [hT]; exact (h_lt_54 n).smul c
    | add a b ha hb => rw [map_add]; exact ha.add hb
  have h_mem_2282 : ∀ v, v - T v ∈ Ideal.span (Set.range G) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c - T (monomial n c) = C c * (monomial n 1 - s n) := by
        rw [hT, mul_sub, C_mul_monomial, mul_one, smul_eq_C_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (h_mem_2399 n)
    | add a b ha hb =>
      have : a + b - T (a + b) = (a - T a) + (b - T b) := by rw [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ ha hb
  have adj_101 : ∀ v ∈ Ideal.span (Set.range G), T v = 0 := by
    intro v wed_100
    refine hR _ ?_ (h_loc_23421 v)
    have := Ideal.sub_mem _ wed_100 (h_mem_2282 v)
    rwa [sub_sub_cancel] at this
  have h_loc_13851 : ∀ k a, π (a * map φ (G k)) = 0 := by
    intro k a
    induction a using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c * map φ (G k) = c • map φ (monomial n 1 * G k) := by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      rw [this, map_smul, h_loc_16457,
        adj_101 _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)), map_zero, smul_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  have h_loc_7964 : ∀ x ∈ Ideal.span (Set.range fun k => map φ (G k)), ∀ a, π (a * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact h_loc_13851 k
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have h_loc_23130 : π r = r := by
    conv_rhs => rw [r.as_sum]
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hπ, h_le_5428 n (h_loc_10644.not_le_of_mem_reduced_support hn), map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
  rw [← h_loc_23130, ← one_mul r, h_loc_7964 r hr]

private lemma degree_map_of_leading_coeff_ne_zero {R S : Type*} [CommSemiring R] [CommSemiring S] (m : MonomialOrder σ)
    (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.degree (map φ f) = m.degree f := by
  apply m.toSyn.injective
  apply le_antisymm
  · exact m.degree_le_iff.2 fun c hc => m.le_degree (support_map_subset _ _ hc)
  · exact m.le_degree (by rwa [mem_support_iff, coeff_map])

private lemma leading_coeff_map_of_ne_zero {R S : Type*} [CommSemiring R] [CommSemiring S]
    (m : MonomialOrder σ) (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
  rw [MonomialOrder.leadingCoeff, degree_map_of_leading_coeff_ne_zero m φ hf, coeff_map, MonomialOrder.leadingCoeff]

private lemma exists_finite_monic_groebner_basis {F : Type*} [Field F] [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) :
    ∃ (s : Finset (σ →₀ ℕ)) (g : s → MvPolynomial σ F), (∀ j, g j ∈ I) ∧
      (∀ j, m.leadingCoeff (g j) = 1) ∧
      ∀ v ∈ I, v ≠ 0 → ∃ j, m.degree (g j) ≤ m.degree v := by
  classical
  set S : Set (σ →₀ ℕ) := {d | ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d} with hS
  set M : Set (σ →₀ ℕ) := {d | d ∈ S ∧ ∀ e ∈ S, e ≤ d → e = d} with hM
  have hanti : IsAntichain (· ≤ ·) M := fun a ha b hb hab hle => hab (hb.2 a ha.1 hle)
  have hfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  have stable_subspace_of_commuting_span : ∀ d ∈ S, ∃ e ∈ M, e ≤ d := by
    intro d hd
    obtain ⟨e, ⟨bra_100, hed⟩, stable_subspace_of_commuting_span⟩ :=
      wellFounded_lt.has_min {e | e ∈ S ∧ e ≤ d} ⟨d, hd, le_rfl⟩
    refine ⟨e, ⟨bra_100, fun x hx hxe => ?_⟩, hed⟩
    by_contra eva_108
    exact stable_subspace_of_commuting_span x ⟨hx, hxe.trans hed⟩ (lt_of_le_of_ne hxe eva_108)
  have wed_100 : ∀ d : hfin.toFinset, ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d := fun d =>
    ((hfin.mem_toFinset.1 d.2).1)
  choose v h_mem_1099 height_cons_one_le_sum h_loc_15804 using wed_100
  have hlc : ∀ d, m.leadingCoeff (v d) ≠ 0 := fun d => m.leadingCoeff_ne_zero_iff.2 (height_cons_one_le_sum d)
  have exists_weighted_homogeneous_monic_relation : ∀ d, m.degree (C (m.leadingCoeff (v d))⁻¹ * v d) = m.degree (v d) := by
    intro d
    rw [m.degree_mul (by simpa using hlc d) (height_cons_one_le_sum d), m.degree_C, zero_add]
  refine ⟨hfin.toFinset, fun d => C (m.leadingCoeff (v d))⁻¹ * v d,
    fun d => I.mul_mem_left _ (h_mem_1099 d), fun d => ?_, fun w hw hw0 => ?_⟩
  · rw [m.leadingCoeff_mul, MonomialOrder.leadingCoeff, m.degree_C, coeff_zero_C,
      inv_mul_cancel₀ (hlc d)]
  · obtain ⟨e, h_mem_1342, h_loc_21868⟩ := stable_subspace_of_commuting_span _ ⟨w, hw, hw0, rfl⟩
    refine ⟨⟨e, hfin.mem_toFinset.2 h_mem_1342⟩, ?_⟩
    rw [exists_weighted_homogeneous_monic_relation, h_loc_15804]
    exact h_loc_21868

private lemma div_den_mul_num_eq_mul_rat {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (((D / q.den : ℕ) : ℤ) : ℚ) * q.num = D * q := by
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Int.cast_natCast, Nat.cast_div h hq]
  nth_rewrite 3 [← Rat.num_div_den q]
  field_simp

private lemma exists_common_denominator_of_log_height {J κ : Type*} [Finite J] [Finite κ]
    (b : J → κ → MvPolynomial σ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : J → κ → MvPolynomial σ ℤ,
      ∀ j k, map (Int.castRingHom ℚ) (B j k) = C (D : ℚ) * b j k := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite κ
  set s : Finset ℚ := Finset.univ.biUnion fun j => Finset.univ.biUnion fun k =>
    (b j k).support.image (b j k).coeff with hs
  refine ⟨∏ q ∈ s, q.den, Finset.prod_pos fun q _ => q.den_pos, fun j k =>
    ∑ n ∈ (b j k).support, monomial n
      ((((∏ q ∈ s, q.den) / ((b j k).coeff n).den : ℕ) : ℤ) * ((b j k).coeff n).num),
    fun j k => ?_⟩
  conv_rhs => rw [(b j k).as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, Int.cast_mul]
  congr 1
  apply div_den_mul_num_eq_mul_rat
  apply Finset.dvd_prod_of_mem
  simp only [hs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨j, k, n, hn, rfl⟩

private lemma mv_polynomial_total_degree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial σ R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private lemma ideal_membership_large_characteristic [LinearOrder σ] [WellFoundedGT σ] [Finite σ] {κ : Type*}
    [Fintype κ] (G : κ → MvPolynomial σ ℤ) : ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial σ K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial σ K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i) := by
  classical
  set m : MonomialOrder σ := MonomialOrder.degLex
  set rational_transform_condition_1 : κ → MvPolynomial σ ℚ := fun k => map (Int.castRingHom ℚ) (G k) with h_loc_5163
  obtain ⟨s, g, h_loc_6318, hg1, h_le_7478⟩ := exists_finite_monic_groebner_basis m (Ideal.span (Set.range rational_transform_condition_1))
  have hb : ∀ j, ∃ b : κ → MvPolynomial σ ℚ, ∑ k, b k * rational_transform_condition_1 k = g j := fun j =>
    Ideal.mem_span_range_iff_exists_fun.1 (h_loc_6318 j)
  choose b hb using hb
  obtain ⟨D, hD, B, hB⟩ := exists_common_denominator_of_log_height b
  set R := Localization.Away (D : ℤ)
  have h_loc_16574 : IsUnit ((Int.castRingHom ℚ) (D : ℤ)) := by
    simpa using (Nat.cast_ne_zero.2 hD.ne' : (D : ℚ) ≠ 0)
  set ψ : R →+* ℚ := IsLocalization.Away.lift (D : ℤ) h_loc_16574 with hψ
  have h_loc_9247 : ψ.comp (algebraMap ℤ R) = Int.castRingHom ℚ := RingHom.ext_int _ _
  have h_inj_116 : Function.Injective ψ := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (D : ℤ))]
    intro x y
    have hinj : Function.Injective (algebraMap ℤ R) :=
      IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors
        (show (D : ℤ) ≠ 0 by exact_mod_cast hD.ne'))
    rw [hinj.eq_iff, hψ, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    simp
  set u : R := IsLocalization.Away.invSelf (D : ℤ)
  have h_integrable_36 : ψ u * D = 1 := by
    have := congrArg ψ (IsLocalization.Away.mul_invSelf (S := R) (D : ℤ))
    rw [map_mul, map_one, hψ, IsLocalization.Away.lift_eq] at this
    simpa [mul_comm] using this
  set h_loc_15100 : s → κ → MvPolynomial σ R := fun j k => C u * map (algebraMap ℤ R) (B j k) with h_mem_1178
  set growth_subalgebra : κ → MvPolynomial σ R := fun k => map (algebraMap ℤ R) (G k) with h_loc_24413
  set directional_data_of_sequence : s → MvPolynomial σ R := fun j => ∑ k, h_loc_15100 j k * growth_subalgebra k with h_loc_23712
  have h_loc_554 : ∀ j k, map ψ (h_loc_15100 j k) = b j k := by
    intro j k
    rw [h_mem_1178, map_mul, map_C, map_map, h_loc_9247, hB, ← mul_assoc, ← C_mul, h_integrable_36, C_1, one_mul]
  have h_loc_17426 : ∀ k, map ψ (growth_subalgebra k) = rational_transform_condition_1 k := fun k => by rw [h_loc_24413, h_loc_5163, map_map, h_loc_9247]
  have h_loc_25103 : ∀ j, map ψ (directional_data_of_sequence j) = g j := by
    intro j
    rw [h_loc_23712, ← hb j, map_sum]
    simp only [map_mul, h_loc_554, h_loc_17426]
  have h_loc_8213 : ∀ j, ψ (m.leadingCoeff (directional_data_of_sequence j)) = 1 := by
    intro j
    have eva_108 : directional_data_of_sequence j ≠ 0 := by
      intro hz
      have := hg1 j
      rw [← h_loc_25103 j, hz, map_zero, m.leadingCoeff_zero] at this
      exact zero_ne_one this
    have h0 : ψ (m.leadingCoeff (directional_data_of_sequence j)) ≠ 0 := by
      rw [← map_zero ψ]
      exact fun h => (m.leadingCoeff_ne_zero_iff.2 eva_108) (h_inj_116 h)
    have h := hg1 j
    rw [← h_loc_25103 j, leading_coeff_map_of_ne_zero m ψ h0] at h
    exact h
  have h_loc_21288 : ∀ j, m.degree (g j) = m.degree (directional_data_of_sequence j) := fun j => by
    rw [← h_loc_25103 j, degree_map_of_leading_coeff_ne_zero m ψ (by rw [h_loc_8213 j]; exact one_ne_zero)]
  have h_loc_6347 : ∀ j, m.leadingCoeff (directional_data_of_sequence j) = 1 := fun j => h_inj_116 (by rw [h_loc_8213 j, map_one])
  have hR : ∀ v ∈ Ideal.span (Set.range growth_subalgebra), polynomial_support_condition_3 (fun j => m.degree (directional_data_of_sequence j)) v → v = 0 := by
    intro v wed_100 h_loc_10644
    have h_loc_18550 : map ψ v ∈ Ideal.span (Set.range rational_transform_condition_1) := by
      have hle : Ideal.span (Set.range growth_subalgebra) ≤
          (Ideal.span (Set.range rational_transform_condition_1)).comap (MvPolynomial.map ψ) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_comap]
        rw [h_loc_17426]
        exact Ideal.subset_span ⟨k, rfl⟩
      exact hle wed_100
    by_contra height_cons_one_le_sum
    have h_ne_zero_1212 : map ψ v ≠ 0 := fun h => height_cons_one_le_sum (map_injective ψ h_inj_116 (by rw [h, map_zero]))
    obtain ⟨j, hj⟩ := h_le_7478 _ h_loc_18550 h_ne_zero_1212
    have h_loc_13533 := h_loc_10644.map ψ (m.degree (map ψ v)) j
      (show m.degree (directional_data_of_sequence j) ≤ _ by rw [← h_loc_21288]; exact hj)
    exact (m.degree_mem_support_iff _).2 h_ne_zero_1212 |> mem_support_iff.1 <| h_loc_13533
  refine ⟨Finset.univ.sup fun jacobian_matrix_identity : s × κ => (h_loc_15100 jacobian_matrix_identity.1 jacobian_matrix_identity.2).totalDegree, D,
    fun p _ hp K _ _ f hf => ?_⟩
  have h_loc_18421 : IsUnit ((Int.castRingHom K) (D : ℤ)) := by
    rw [eq_intCast, Int.cast_natCast, isUnit_iff_ne_zero]
    intro h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd hD h0) (not_le.2 hp)
  set φ : R →+* K := IsLocalization.Away.lift (D : ℤ) h_loc_18421 with hφ
  have hφc : φ.comp (algebraMap ℤ R) = Int.castRingHom K := RingHom.ext_int _ _
  have h_loc_24627 : ∀ k, map φ (growth_subalgebra k) = map (Int.castRingHom K) (G k) := fun k => by
    rw [h_loc_24413, map_map, hφc]
  have h_loc_3773 : ∀ j, φ (m.leadingCoeff (directional_data_of_sequence j)) = 1 := fun j => by rw [h_loc_6347, map_one]
  have h_loc_4770 : ∀ j, m.degree (map φ (directional_data_of_sequence j)) = m.degree (directional_data_of_sequence j) := fun j =>
    degree_map_of_leading_coeff_ne_zero m φ (by rw [h_loc_3773]; exact one_ne_zero)
  have h_loc_24309 : ∀ j, m.leadingCoeff (map φ (directional_data_of_sequence j)) = 1 := fun j => by
    rw [leading_coeff_map_of_ne_zero m φ (by rw [h_loc_3773]; exact one_ne_zero), h_loc_3773]
  obtain ⟨q, r, h_arg_12883, h_loc_14663, h_arg_7856⟩ :=
    exists_polynomial_division_remainder m (g := fun j => map φ (directional_data_of_sequence j))
      (fun j => by rw [h_loc_24309]; exact isUnit_one) f
  have hIK : Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) =
      Ideal.span (Set.range fun k => map φ (growth_subalgebra k)) := by
    simp only [h_loc_24627]
  have h_loc_8429 : ∀ j, map φ (directional_data_of_sequence j) = ∑ k, map φ (h_loc_15100 j k) * map (Int.castRingHom K) (G k) := by
    intro j
    rw [h_loc_23712, map_sum]
    simp only [map_mul, h_loc_24627]
  have h_loc_23396 : ∀ j,
      map φ (directional_data_of_sequence j) ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) := by
    intro j
    rw [h_loc_8429]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hr0 : r = 0 := by
    apply division_of_unit_leading_coeffs φ m growth_subalgebra directional_data_of_sequence (fun j => by rw [h_loc_6347]; exact isUnit_one)
      (fun j => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
      hR
    · rw [← hIK]
      have hr : r = f - ∑ j, q j * map φ (directional_data_of_sequence j) := by rw [h_arg_12883]; ring
      rw [hr]
      exact Ideal.sub_mem _ hf (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_loc_23396 j))
    · intro c j h
      exact h_arg_7856 c j (show m.degree (map φ (directional_data_of_sequence j)) ≤ c by rw [h_loc_4770]; exact h)
  refine ⟨fun k => ∑ j, q j * map φ (h_loc_15100 j k), fun k => ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · by_cases tan_101 : q j = 0
      · simp [tan_101]
      have hg0 : map φ (directional_data_of_sequence j) ≠ 0 := by
        intro h0
        have := h_loc_24309 j
        rw [h0, m.leadingCoeff_zero] at this
        exact zero_ne_one this
      have h1 := degLex_totalDegree_monotone (h_loc_14663 j)
      rw [totalDegree_mul_of_isDomain hg0 tan_101] at h1
      omega
    · exact (mv_polynomial_total_degree_map_le φ _).trans
        (Finset.le_sup (f := fun jacobian_matrix_identity : s × κ => (h_loc_15100 jacobian_matrix_identity.1 jacobian_matrix_identity.2).totalDegree) (Finset.mem_univ (j, k)))
  · rw [h_arg_12883, hr0, add_zero]
    simp only [Finset.sum_mul, h_loc_8429, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

public theorem polynomial_reduction_condition_33 : polynomial_complexity_condition_13 := by
  intro ι κ _ _ G
  obtain ⟨_, _⟩ := exists_wellFoundedGT ι
  exact ideal_membership_large_characteristic G

end w_arith.AbelianHeights_1
