import Mathlib
import P.BoundedCoefficientFamily_M44476
import P.ExistsColumnChoiceForDetProduct_M62630
import P.EqZeroOfInverseEval_M13901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.L.WeierstrassReduction_3

open Polynomial IntermediateField

noncomputable section

section Val

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem transcendental_ne_zero {l : E} (hl : Transcendental F l) : l ≠ 0 := by
  rintro rfl; exact hl isAlgebraic_zero

theorem transcendental_ne_one {l : E} (hl : Transcendental F l) : l ≠ 1 := by
  rintro rfl; exact hl isAlgebraic_one

theorem val_eq_hom {w : AddValuation E (WithTop ℤ)} {x : E} (hx : x ≠ 0) : ∃ z : ℤ, w x = z := by
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (fun h => hx ((AddValuation.top_iff w).1 h))
  exact ⟨z, hz.symm⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem exists_nonzero_algebraic_specialization {l : E} (hl : Transcendental F l) (hK : FiniteDimensional F⟮l⟯ E) :
    ∃ (w : AddValuation E (WithTop ℤ)) (π : E), residue_matrix_condition_6.G.uniformizer_condition_2 (κ := F) l w π ∧ 0 < w l := by
  classical
  let A := Algebra.adjoin F {l}
  have hsurj : Function.Surjective
      (aeval (⟨l, Algebra.self_mem_adjoin_singleton F l⟩ : A) : F[X] →ₐ[F] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {l} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : IsDedekindDomain (integralClosure A E) := integralClosure.isDedekindDomain A F⟮l⟯ E
  haveI : IsFractionRing (integralClosure A E) E :=
    integralClosure.isFractionRing_of_finite_extension F⟮l⟯ E
  have hlo_200 : l ≠ 0 := transcendental_ne_zero hl
  let legendre_parameter : A := ⟨l, Algebra.self_mem_adjoin_singleton F l⟩
  let h_le_5680 : integralClosure A E := ⟨l, isIntegral_algebraMap (R := A) (x := legendre_parameter)⟩
  have h_loc_6260 : ¬ IsUnit h_le_5680 := by
    rintro ⟨u, hu⟩
    have hmul : ((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) * h_le_5680 = 1 := by
      rw [← hu]; exact u.inv_mul
    have hmulE : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) * l = 1 :=
      congrArg Subtype.val hmul
    have h_loc_22188 : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) = l⁻¹ :=
      eq_inv_of_mul_eq_one_left hmulE
    have h_loc_22635 : IsIntegral A (l⁻¹) := h_loc_22188 ▸ (((u⁻¹ : (integralClosure A E)ˣ) :
      integralClosure A E)).2
    let y : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹
    have h_loc_18099 : (IsScalarTower.toAlgHom A F⟮l⟯ E) y = l⁻¹ := by
      simp [y, AdjoinSimple.coe_gen]
    have hyI : IsIntegral A y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A F⟮l⟯ E)
        (algebraMap F⟮l⟯ E).injective).1 (h_loc_18099 ▸ h_loc_22635)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyI
    have h_mem_2379 : (a : E) = l⁻¹ := by
      rw [← h_loc_18099, ← ha]; rfl
    have h_loc_16329 : (a : E) ∈ Algebra.adjoin F {l} := a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h_loc_16329
    obtain ⟨p, hp⟩ := h_loc_16329
    have h1 : l ^ 1 * aeval l p = aeval l⁻¹ (Polynomial.C (1 : F)) := by
      rw [pow_one, show (aeval l) p = (a : E) from hp, h_mem_2379, mul_inv_cancel₀ hlo_200]; simp
    have hp0 := residue_matrix_condition_6.M.PolynomialValuation_7.eq_zero_of_inverse_eval hl hlo_200 Nat.one_pos p _ h1
    rw [hp0, map_zero, mul_zero] at h1
    simp at h1
  obtain ⟨P, h_loc_1119, h_loc_11775⟩ := Ideal.exists_le_maximal (Ideal.span {h_le_5680})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have h_mem_1487 : h_le_5680 ∈ P := h_loc_11775 (Ideal.mem_span_singleton_self h_le_5680)
  let v : HeightOneSpectrum (integralClosure A E) := ⟨P, h_loc_1119.isPrime, fun h => by
    rw [h, Ideal.mem_bot] at h_mem_1487
    exact hlo_200 (congrArg Subtype.val h_mem_1487)⟩
  have h_loc_241 : ∀ a : A, v.valuation E (a : E) ≤ 1 := fun a =>
    v.valuation_le_one (K := E) (⟨(a : E), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A E)
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer E
  have h_ne_zero_17 : v.valuation E l < 1 := (v.valuation_lt_one_iff_mem (K := E) h_le_5680).2 h_mem_1487
  have h_ne_zero_12 : v.valuation E l ≠ 0 := by
    rw [Ne, map_eq_zero]; exact hlo_200
  refine ⟨residue_matrix_condition_6.M.PolynomialValuation_7.to_add_valuation (v.valuation E), π, ⟨fun c hc => ?_, ?_, ?_⟩, ?_⟩
  · have h1 := h_loc_241 (algebraMap F A c)
    have h2 := h_loc_241 (algebraMap F A c⁻¹)
    simp only [Subalgebra.coe_algebraMap] at h1 h2
    have hm : v.valuation E (algebraMap F E c) * v.valuation E (algebraMap F E c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have : v.valuation E (algebraMap F E c) = 1 :=
      le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
    rw [residue_matrix_condition_6.M.PolynomialValuation_7.valuation_eq_standard, residue_matrix_condition_6.M.PolynomialValuation_7.additive_valuation, this]; simp
  · rw [residue_matrix_condition_6.M.PolynomialValuation_7.to_add_valuation_nonneg_iff]
    exact h_loc_241 legendre_parameter
  · rw [residue_matrix_condition_6.M.PolynomialValuation_7.valuation_eq_standard, residue_matrix_condition_6.M.PolynomialValuation_7.additive_valuation, hπ]; simp
  · rw [residue_matrix_condition_6.M.PolynomialValuation_7.valuation_eq_standard, residue_matrix_condition_6.M.PolynomialValuation_7.additive_valuation, if_neg h_ne_zero_12]
    have : (v.valuation E l).log < 0 := (WithZero.log_lt_iff_lt_exp h_ne_zero_12).2 (by simpa using h_ne_zero_17)
    exact_mod_cast (by omega : (0 : ℤ) < -(v.valuation E l).log)

variable {l : E} {w : AddValuation E (WithTop ℤ)} {h_loc_21154 : E}

theorem uniformizer_criterion (hw : residue_matrix_condition_6.G.uniformizer_condition_2 (κ := F) l w h_loc_21154) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (h_lt_1295 : 0 < wl) (p : F[X]) (hp : p ≠ 0) :
    ∃ k ≤ p.natDegree, w (aeval l p) = (((k * wl : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hq hnd
  have tan_101 : q.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.2 h)
  have h_ne_zero_80 : q ≠ 0 := fun h => tan_101 (by simp [h])
  set k := rootMultiplicity 0 p
  have hwq : w (aeval l q) = 0 := by
    have e1 : aeval l q = algebraMap F E (q.coeff 0) + l * aeval l q.divX := by
      nth_rewrite 1 [← X_mul_divX_add q]
      rw [map_add, map_mul, aeval_X, aeval_C]; ring
    rw [e1, AddValuation.map_add_eq_of_lt_left, hw.1 _ tan_101]
    rw [hw.1 _ tan_101, AddValuation.map_mul, hwl]
    have h2 := residue_matrix_condition_6.G.DedekindDomains_1.valuation_aeval_nonnegative w l hw.1 hw.2.1 q.divX
    have h3 : (0 : WithTop ℤ) < ((wl : ℤ) : WithTop ℤ) := by exact_mod_cast h_lt_1295
    exact lt_of_lt_of_le h3 (le_add_of_nonneg_right h2)
  refine ⟨k, ?_, ?_⟩
  · have := congrArg natDegree hq
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h_ne_zero_80, natDegree_X_pow] at this
    omega
  · rw [hq, map_mul, map_pow, aeval_X, AddValuation.map_mul, AddValuation.map_pow, hwq, add_zero,
      hwl, ← WithTop.coe_nsmul]
    norm_cast

theorem uniformizer_ideal_relation (hw : residue_matrix_condition_6.G.uniformizer_condition_2 (κ := F) l w h_loc_21154) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (h_lt_1295 : 0 < wl) (c : E) (hc : c ∈ F⟮l⟯) (hc0 : c ≠ 0) :
    ∃ z : ℤ, w c = ((z * wl : ℤ) : WithTop ℤ) := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F c).1 hc
  have hs : aeval l s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval l r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hr0 : r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  obtain ⟨a, -, ha⟩ := uniformizer_criterion hw hwl h_lt_1295 r hr0
  obtain ⟨b, -, hb⟩ := uniformizer_criterion hw hwl h_lt_1295 s hs0
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [AddValuation.map_div, ha, hb, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  congr 1
  push_cast; ring

theorem exists_mul_prime_pow_le_of_minimal (hw : residue_matrix_condition_6.G.uniformizer_condition_2 (κ := F) l w h_loc_21154) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (h_lt_1295 : 0 < wl) (K0 : IntermediateField F⟮l⟯ E) :
    ∃ e : ℕ, 0 < e ∧ (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) ∧
      ∃ π ∈ K0, π ≠ 0 ∧ w π = ((e : ℤ) : WithTop ℤ) := by
  classical
  have hlo_200 : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  have h_loc_4966 : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ K0, x ≠ 0 ∧ w x = ((n : ℤ) : WithTop ℤ) :=
    ⟨wl, h_lt_1295, l, h_loc_4966, hlo_200, hwl⟩
  obtain ⟨he0, π, h_loc_12275, uniformizer_ne_zero_1, hπ⟩ := Nat.find_spec hex
  set e := Nat.find hex with he
  refine ⟨e, he0, ?_, π, h_loc_12275, uniformizer_ne_zero_1, hπ⟩
  intro x hx hx0
  obtain ⟨prime_ideal_matrix_lift, hm⟩ := val_eq_hom (w := w) hx0
  set q := prime_ideal_matrix_lift / (e : ℤ)
  set r := prime_ideal_matrix_lift % (e : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast he0.ne')
  have hr1 : r < e := Int.emod_lt_of_pos _ (by exact_mod_cast he0)
  have hqr : prime_ideal_matrix_lift = e * q + r := (Int.mul_ediv_add_emod prime_ideal_matrix_lift e).symm
  set a := q.toNat
  set b := (-q).toNat
  have hab : q = a - b := (Int.toNat_sub_toNat_neg q).symm
  set x' := x * π ^ b * (π ^ a)⁻¹
  have h_loc_13448 : x' ∈ K0 := K0.mul_mem (K0.mul_mem hx (pow_mem h_loc_12275 b)) (K0.inv_mem (pow_mem h_loc_12275 a))
  have h_le_2045 : x' ≠ 0 := mul_ne_zero (mul_ne_zero hx0 (pow_ne_zero _ uniformizer_ne_zero_1)) (inv_ne_zero (pow_ne_zero _ uniformizer_ne_zero_1))
  have hwx' : w x' = ((r : ℤ) : WithTop ℤ) := by
    simp only [x', AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hm, hπ,
      ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    congr 1
    simp only [nsmul_eq_mul]
    rw [hqr, hab]; ring
  by_contra eva_108
  apply eva_108
  refine ⟨q, ?_⟩
  have h_loc_24420 : r = 0 := by
    by_contra hr
    have hrp : 0 < r.toNat := by omega
    have := Nat.find_min hex (show r.toNat < e by omega)
    exact this ⟨hrp, x', h_loc_13448, h_le_2045, by rw [hwx', Int.toNat_of_nonneg hr0]⟩
  rw [hm, hqr, h_loc_24420, add_zero]

theorem uniformizer_factorization (hw : residue_matrix_condition_6.G.uniformizer_condition_2 (κ := F) l w h_loc_21154) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (h_lt_1295 : 0 < wl) (K0 : IntermediateField F⟮l⟯ E)
    [FiniteDimensional F⟮l⟯ K0] (e : ℕ) (he0 : 0 < e)
    (com_102 : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (π : E) (h_loc_12275 : π ∈ K0) (uniformizer_ne_zero_1 : π ≠ 0) (hπ : w π = ((e : ℤ) : WithTop ℤ)) :
    wl ≤ e * Module.finrank F⟮l⟯ K0 := by
  classical
  have h_loc_4966 : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hlo_200 : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  obtain ⟨kl, exists_compatible_local_transform⟩ := com_102 l h_loc_4966 hlo_200
  rw [hwl] at exists_compatible_local_transform
  have h_le_4465 : (wl : ℤ) = e * kl := WithTop.coe_inj.1 exists_compatible_local_transform
  set k := wl / e
  have hwk : wl = e * k := by
    have : (e : ℤ) ∣ wl := ⟨kl, h_le_4465⟩
    exact (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.1 this)).symm
  let h_loc_23050 : K0 := ⟨π, h_loc_12275⟩
  have hli : LinearIndependent F⟮l⟯ (fun j : Fin k => h_loc_23050 ^ (j : ℕ)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    let t : Fin k → E := fun j => algebraMap F⟮l⟯ E (g j) * π ^ (j : ℕ)
    have h_mem_2128 : ∑ j ∈ s, t j = 0 := by
      have := congrArg (fun z : K0 => (z : E)) hsum
      simpa [t, Algebra.smul_def] using this
    have hvt : ∀ j, g j ≠ 0 → ∃ z : ℤ, w (t j) = ((e * (k * z + j) : ℤ) : WithTop ℤ) := by
      intro j hj
      have h_loc_2252 : algebraMap F⟮l⟯ E (g j) ≠ 0 := by simpa using hj
      obtain ⟨z, hz⟩ := uniformizer_ideal_relation hw hwl h_lt_1295 _ (by simp) h_loc_2252
      refine ⟨z, ?_⟩
      simp only [t, AddValuation.map_mul, AddValuation.map_pow, hz, hπ, ← WithTop.coe_nsmul,
        ← WithTop.coe_add]
      congr 1
      rw [nsmul_eq_mul, hwk]; push_cast; ring
    let s' := s.filter (fun j => g j ≠ 0)
    have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    obtain ⟨eventually_eq_of_equal_invariants, hj0, stable_subspace_of_commuting_span⟩ := s'.exists_min_image (fun j => w (t j)) hs'
    have h_loc_13630 := (Finset.mem_filter.1 hj0).1
    have h_loc_9920 := (Finset.mem_filter.1 hj0).2
    obtain ⟨z0, h_loc_8439⟩ := hvt eventually_eq_of_equal_invariants h_loc_9920
    have htop : w (t eventually_eq_of_equal_invariants) ≠ ⊤ := by rw [h_loc_8439]; exact WithTop.coe_ne_top
    have key : w (∑ j ∈ s, t j) = w (t eventually_eq_of_equal_invariants) := by
      rw [← Finset.add_sum_erase s t h_loc_13630]
      apply AddValuation.map_add_eq_of_lt_left
      refine AddValuation.map_lt_sum w htop fun j hj => ?_
      have hjs := Finset.mem_of_mem_erase hj
      have h_loc_18113 := Finset.ne_of_mem_erase hj
      by_cases h_ne_zero_181 : g j = 0
      · have : t j = 0 := by simp [t, h_ne_zero_181]
        rw [this, AddValuation.map_zero]; exact lt_top_iff_ne_top.2 htop
      · have hle := stable_subspace_of_commuting_span j (Finset.mem_filter.2 ⟨hjs, h_ne_zero_181⟩)
        refine lt_of_le_of_ne hle fun heq => h_loc_18113 ?_
        obtain ⟨map_zeta_ratio_inv_action, coordinate_height_bound_one⟩ := hvt j h_ne_zero_181
        rw [h_loc_8439, coordinate_height_bound_one, WithTop.coe_inj] at heq
        have h2 : (k : ℤ) * z0 + eventually_eq_of_equal_invariants = k * map_zeta_ratio_inv_action + j :=
          mul_left_cancel₀ (by exact_mod_cast he0.ne') heq
        have h_loc_10390 : ((eventually_eq_of_equal_invariants : ℕ) : ℤ) < k := by exact_mod_cast eventually_eq_of_equal_invariants.2
        have hjk : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have m1 : ((k : ℤ) * z0 + eventually_eq_of_equal_invariants) % k = eventually_eq_of_equal_invariants := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) h_loc_10390
        have dot_product_singleton_words : ((k : ℤ) * map_zeta_ratio_inv_action + j) % k = j := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) hjk
        rw [h2, dot_product_singleton_words] at m1
        exact Fin.ext (by exact_mod_cast m1)
    rw [h_mem_2128, AddValuation.map_zero] at key
    exact htop key.symm
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [hwk]
  exact Nat.mul_le_mul_left e this


theorem is_integral_of_mem_all_valuation_subrings_1 {l x : E}
    (hx : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → x ∈ V) :
    IsIntegral (Algebra.adjoin F {l}) x := by
  have h := iInf_valuationSubring_superset (K := E) (s := Set.range (algebraMap F E) ∪ {l})
  have hmem : x ∈ (⨅ V : {V : ValuationSubring E //
      Set.range (algebraMap F E) ∪ {l} ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hx V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  rw [h, ← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

theorem nat_degree_le_of_reciprocal_identity {l : E} (hl : Transcendental F l) (n : ℕ) (p q : F[X])
    (h : l⁻¹ ^ n * aeval l p = aeval l⁻¹ q) : p.natDegree ≤ n := by
  have hlo_200 := transcendental_ne_zero hl
  by_cases hp : p = 0
  · simp [hp]
  set d := q.natDegree
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero hlo_200)
  have hr := eval₂_reflect_mul_pow (algebraMap F E) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have hr' : aeval l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
    rw [aeval_def, aeval_def, ← hr, mul_comm (l ^ d), mul_assoc, ← mul_pow, inv_mul_cancel₀ hlo_200,
      one_pow, mul_one]
  have key : aeval l (X ^ d * p) = aeval l (X ^ n * q.reflect d) := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, hr', ← h,
      show l ^ n * (l ^ d * (l⁻¹ ^ n * aeval l p)) = (l ^ n * l⁻¹ ^ n) * (l ^ d * aeval l p) by ring,
      ← mul_pow, mul_inv_cancel₀ hlo_200, one_pow, one_mul]
  have hinj := (transcendental_iff_injective.1 hl) key
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul d hp] at h1
  have h2 : (X ^ n * q.reflect d).natDegree ≤ n + d := by
    refine (natDegree_mul_le).trans (add_le_add (natDegree_X_pow_le n) ?_)
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem is_principal_ideal_ring_adjoin_singleton (s : E) : IsPrincipalIdealRing (Algebra.adjoin F {s}) := by
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton F s⟩ : Algebra.adjoin F {s}) :
        F[X] →ₐ[F] Algebra.adjoin F {s}) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  exact IsPrincipalIdealRing.of_surjective _ hsurj

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem nested_coefficient_eq {s : E} (z : E) (hint : IsIntegral (Algebra.adjoin F {s}) z) (i : ℕ) :
    ∃ p : F[X], (((minpoly F⟮s⟯ z).coeff i : F⟮s⟯) : E) = aeval s p := by
  haveI := is_principal_ideal_ring_adjoin_singleton (F := F) s
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F⟮s⟯ hint, coeff_map]
  set c := (minpoly (Algebra.adjoin F {s}) z).coeff i
  have hc : (c : E) ∈ (aeval s : F[X] →ₐ[F] E).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact c.2
  obtain ⟨p, hp⟩ := hc
  exact ⟨p, by rw [show (aeval s) p = (c : E) from hp]; rfl⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem weight_le_of_valuation_le (hl : Transcendental F l) (hw : residue_matrix_condition_6.G.uniformizer_condition_2 (κ := F) l w h_loc_21154) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (h_lt_1295 : 0 < wl) (γ : E) (h_ne_zero_669 : γ ≠ 0)
    (hint : IsIntegral (Algebra.adjoin F {l}) γ)
    (hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ))
    (a : ℕ) (h_loc_14456 : w γ = (((a * wl : ℕ) : ℤ) : WithTop ℤ)) :
    a ≤ 2 * (minpoly F⟮l⟯ γ).natDegree := by
  classical
  have hlo_200 := transcendental_ne_zero hl
  haveI := is_principal_ideal_ring_adjoin_singleton (F := F) l
  set μ := minpoly F⟮l⟯ γ
  have h_loc_5490 : IsIntegral F⟮l⟯ γ := hint.tower_top
  have hc0 : μ.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero h_loc_5490 h_ne_zero_669
  obtain ⟨p0, hp0⟩ := nested_coefficient_eq γ hint 0
  have h_le_6749 : 0 ≤ w γ := by rw [h_loc_14456]; exact_mod_cast Nat.zero_le _
  have has_independent_restrictions : w γ ≤ w ((μ.coeff 0 : F⟮l⟯) : E) := by
    have exi_115 := minpoly.aeval F⟮l⟯ γ
    rw [aeval_eq_sum_range, Finset.sum_range_succ'] at exi_115
    have e1 : ((μ.coeff 0 : F⟮l⟯) : E) =
        -∑ i ∈ Finset.range μ.natDegree, μ.coeff (i + 1) • γ ^ (i + 1) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← exi_115]
      simp [Algebra.smul_def, μ]
    rw [e1, AddValuation.map_neg]
    apply AddValuation.map_le_sum
    intro i _
    rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
    obtain ⟨pi, hpi⟩ := nested_coefficient_eq γ hint (i + 1)
    have h1 : 0 ≤ w (algebraMap F⟮l⟯ E (μ.coeff (i + 1))) := by
      rw [show algebraMap F⟮l⟯ E (μ.coeff (i + 1)) = ((μ.coeff (i + 1) : F⟮l⟯) : E) from rfl, hpi]
      exact residue_matrix_condition_6.G.DedekindDomains_1.valuation_aeval_nonnegative w l hw.1 hw.2.1 pi
    rw [succ_nsmul]
    exact le_add_of_nonneg_of_le h1 (le_add_of_nonneg_left (nsmul_nonneg h_le_6749 i))
  set g : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹ ^ 2
  have hg0 : g ≠ 0 := pow_ne_zero _ (inv_ne_zero (fun h => hlo_200 (by
    have := congrArg (fun z : F⟮l⟯ => (z : E)) h; simpa [AdjoinSimple.coe_gen] using this)))
  have eval2_smul_of_is_homogeneous : g • γ = l⁻¹ ^ 2 * γ := by
    simp [g, Algebra.smul_def, AdjoinSimple.coe_gen]
  have hμ' : minpoly F⟮l⟯ (g • γ) = μ.scaleRoots g := IsIntegrallyClosed.minpoly_smul hg0 h_loc_5490
  have h_loc_20454 : F⟮l⁻¹⟯ = F⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self F l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self F l⁻¹)))
  have trace_bound_of_entry_bounds : ∀ (constraint_indicator_product joint_observable_filtration : IntermediateField F E), constraint_indicator_product = joint_observable_filtration → ∀ z : E,
      (((minpoly constraint_indicator_product z).coeff 0 : constraint_indicator_product) : E) = (((minpoly joint_observable_filtration z).coeff 0 : joint_observable_filtration) : E) := by
    rintro constraint_indicator_product joint_observable_filtration rfl z; rfl
  obtain ⟨q0, tan_101⟩ := nested_coefficient_eq (l⁻¹ ^ 2 * γ) hint' 0
  have hrel : l⁻¹ ^ (2 * μ.natDegree) * aeval l p0 = aeval l⁻¹ q0 := by
    rw [← tan_101, trace_bound_of_entry_bounds _ _ h_loc_20454, ← eval2_smul_of_is_homogeneous, hμ', coeff_scaleRoots, Nat.sub_zero, IntermediateField.coe_mul,
      hp0, IntermediateField.coe_pow]
    simp only [g, IntermediateField.coe_pow, IntermediateField.coe_inv, AdjoinSimple.coe_gen]
    ring
  have exists_weighted_homogeneous_monic_relation := nat_degree_le_of_reciprocal_identity hl _ p0 q0 hrel
  have h_ne_zero_175 : p0 ≠ 0 := by
    rintro rfl
    apply hc0
    have : ((μ.coeff 0 : F⟮l⟯) : E) = 0 := by rw [hp0, map_zero]
    exact_mod_cast this
  obtain ⟨k, hk, hwk⟩ := uniformizer_criterion hw hwl h_lt_1295 p0 h_ne_zero_175
  rw [hp0, hwk, h_loc_14456] at has_independent_restrictions
  have h3 : a * wl ≤ k * wl := by exact_mod_cast has_independent_restrictions
  have := Nat.le_of_mul_le_mul_right h3 h_lt_1295
  omega

end Val

end

end residue_matrix_condition_6.L.WeierstrassReduction_3
