module
public import P.IntermediateValuationCondition_M26827
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Module

@[expose] public section
noncomputable section

namespace w_arith.tower_pairing_criterion
open Polynomial IntermediateField

namespace intermediate_valuation_extension_condition_2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev polynomial_place_ideal (k : Type) [Field k] : Ideal k[X] := Ideal.span {X}

instance distinguished_ideal_prime : (polynomial_place_ideal k).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

abbrev valuation_ring_data_1 (k : Type) [Field k] := Localization.AtPrime (polynomial_place_ideal k)

instance valuation_ring_discrete : IsDiscreteValuationRing (valuation_ring_data_1 k) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := polynomial_place_ideal k) (by simp [polynomial_place_ideal]) _

theorem mem_prime_compl_iff_coeff_ne_zero {q : k[X]} : q ∈ (polynomial_place_ideal k).primeCompl ↔ q.coeff 0 ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff, polynomial_place_ideal, Ideal.mem_span_singleton, X_dvd_iff]

theorem prime_compl_ne_zero {q : k[X]} (hq : q ∈ (polynomial_place_ideal k).primeCompl) : q ≠ 0 := by
  rintro rfl
  exact mem_prime_compl_iff_coeff_ne_zero.mp hq (coeff_zero _)

theorem aeval_inv_reflect {x : K} (hx : x ≠ 0) {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    aeval x⁻¹ (reflect N p) * x ^ N = aeval x p := by
  let _ := invertibleOfNonzero hx
  simpa only [aeval_def, invOf_eq_inv] using eval₂_reflect_mul_pow (algebraMap k K) x N p hp

theorem reflect_coeff_zero (N : ℕ) (p : k[X]) : (reflect N p).coeff 0 = p.coeff N := by
  rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]

theorem reflect_coeff_top (N : ℕ) (p : k[X]) : (reflect N p).coeff N = p.coeff 0 := by
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]

theorem nat_degree_reflect_le {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl hp)

theorem derivation_ne_zero_of_transcendental_1 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

theorem transcendental_inv {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := by
  rintro ⟨q, tan_101, hq⟩
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  apply ht
  refine ⟨reflect q.natDegree q, by rwa [Ne, reflect_eq_zero_iff], ?_⟩
  have h := aeval_inv_reflect (inv_ne_zero exc_101) (le_refl q.natDegree)
  rw [inv_inv, hq] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero exc_101))

def adjoined_generator_1 (t : K) : k⟮t⟯ := (AdjoinSimple.gen k t)⁻¹

theorem adjoin_parameter (t : K) : (adjoined_generator_1 (k := k) t : K) = t⁻¹ := by
  simp [adjoined_generator_1]

theorem coe_aeval_adjoin (t : K) (p : k[X]) : ((aeval (adjoined_generator_1 (k := k) t) p : k⟮t⟯) : K) = aeval t⁻¹ p := by
  rw [← adjoin_parameter (k := k) t]
  exact (aeval_algebraMap_apply K (adjoined_generator_1 (k := k) t) p).symm

theorem is_unit_aeval_prime_compl {t : K} (ht : Transcendental k t) (q : (polynomial_place_ideal k).primeCompl) :
    IsUnit (aeval (adjoined_generator_1 (k := k) t) (q : k[X])) := by
  rw [isUnit_iff_ne_zero]
  intro h
  have h' := congrArg (fun z : k⟮t⟯ => (z : K)) h
  simp only [coe_aeval_adjoin, ZeroMemClass.coe_zero] at h'
  exact transcendental_inv ht ⟨q, prime_compl_ne_zero q.2, h'⟩

def subalgebra_to_adjoin {t : K} (ht : Transcendental k t) : valuation_ring_data_1 k →+* k⟮t⟯ :=
  IsLocalization.lift (M := (polynomial_place_ideal k).primeCompl) (g := (aeval (adjoined_generator_1 (k := k) t)).toRingHom)
    (is_unit_aeval_prime_compl ht)

def integer_matrix_to_field {t : K} (ht : Transcendental k t) : valuation_ring_data_1 k →+* K :=
  (algebraMap k⟮t⟯ K).comp (subalgebra_to_adjoin ht)

@[instance_reducible]
def transcendental_valuation_algebra {t : K} (ht : Transcendental k t) : Algebra (valuation_ring_data_1 k) k⟮t⟯ :=
  (subalgebra_to_adjoin ht).toAlgebra

theorem localization_map_fraction {t : K} (ht : Transcendental k t) (p : k[X]) (q : (polynomial_place_ideal k).primeCompl) :
    (subalgebra_to_adjoin ht (IsLocalization.mk' (valuation_ring_data_1 k) p q) : K) = aeval t⁻¹ p / aeval t⁻¹ (q : k[X]) := by
  have hq := is_unit_aeval_prime_compl ht q
  have h : subalgebra_to_adjoin ht (IsLocalization.mk' _ p q) = aeval (adjoined_generator_1 (k := k) t) p / aeval (adjoined_generator_1 (k := k) t) (q : k[X]) := by
    rw [subalgebra_to_adjoin, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp [hq.ne_zero]
  rw [h, IntermediateField.coe_div, coe_aeval_adjoin, coe_aeval_adjoin]

theorem subalgebra_to_adjoin_poly {t : K} (ht : Transcendental k t) (p : k[X]) :
    (subalgebra_to_adjoin ht (algebraMap k[X] (valuation_ring_data_1 k) p) : K) = aeval t⁻¹ p := by
  rw [subalgebra_to_adjoin, IsLocalization.lift_eq]
  exact coe_aeval_adjoin t p

theorem subalgebra_to_adjoin_const {t : K} (ht : Transcendental k t) (c : k) :
    (subalgebra_to_adjoin ht (algebraMap k[X] (valuation_ring_data_1 k) (C c)) : K) = algebraMap k K c := by
  rw [subalgebra_to_adjoin_poly, aeval_C]

theorem exists_separable_polynomial_relation {t : K} (ht : Transcendental k t) (r : valuation_ring_data_1 k) :
    ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ (subalgebra_to_adjoin ht r : K) = aeval t a / aeval t b := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (polynomial_place_ideal k).primeCompl r
  have exc_101 := inv_ne_zero (derivation_ne_zero_of_transcendental_1 ht)
  set N := max p.natDegree (q : k[X]).natDegree
  have tan_101 : (reflect N (q : k[X])).coeff N ≠ 0 := by
    rw [reflect_coeff_top]
    exact mem_prime_compl_iff_coeff_ne_zero.mp q.2
  refine ⟨reflect N p, reflect N q, fun h => tan_101 (by rw [h, coeff_zero]),
    (nat_degree_reflect_le (le_max_left _ _)).trans (le_natDegree_of_ne_zero tan_101), ?_⟩
  rw [localization_map_fraction, ← aeval_inv_reflect exc_101 (le_max_left _ _ : p.natDegree ≤ N),
    ← aeval_inv_reflect exc_101 (le_max_right _ _ : (q : k[X]).natDegree ≤ N), inv_inv,
    mul_div_mul_right _ _ (pow_ne_zero _ exc_101)]

theorem exists_localization_of_degree_le {t : K} (ht : Transcendental k t) {a b : k[X]} (hb : b ≠ 0)
    (hab : a.natDegree ≤ b.natDegree) :
    ∃ r : valuation_ring_data_1 k, (subalgebra_to_adjoin ht r : K) = aeval t a / aeval t b := by
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  have hq : reflect b.natDegree b ∈ (polynomial_place_ideal k).primeCompl := by
    rw [mem_prime_compl_iff_coeff_ne_zero, reflect_coeff_zero]
    exact leadingCoeff_ne_zero.mpr hb
  refine ⟨IsLocalization.mk' _ (reflect b.natDegree a) ⟨_, hq⟩, ?_⟩
  rw [localization_map_fraction, ← aeval_inv_reflect exc_101 hab, ← aeval_inv_reflect exc_101 le_rfl]
  exact (mul_div_mul_right _ _ (pow_ne_zero _ exc_101)).symm

theorem subalgebra_to_adjoin_injective {t : K} (ht : Transcendental k t) : Function.Injective (subalgebra_to_adjoin ht) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (polynomial_place_ideal k).primeCompl r
  have h := congrArg (fun z : k⟮t⟯ => (z : K)) hr
  simp only [localization_map_fraction, ZeroMemClass.coe_zero, div_eq_zero_iff] at h
  have hp : p = 0 := by
    by_contra hp
    rcases h with h | h
    · exact transcendental_inv ht ⟨p, hp, h⟩
    · exact transcendental_inv ht ⟨q, prime_compl_ne_zero q.2, h⟩
  rw [hp, IsLocalization.mk'_zero]

theorem monic_irreducible_fraction_field_criterion {t : K} (ht : Transcendental k t) :
    letI := transcendental_valuation_algebra ht; IsFractionRing (valuation_ring_data_1 k) k⟮t⟯ := by
  let _ := transcendental_valuation_algebra ht
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  have : FaithfulSMul (valuation_ring_data_1 k) k⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (subalgebra_to_adjoin_injective ht)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, hz⟩ := (mem_adjoin_simple_iff k (z : K)).mp z.2
  set N := max p.natDegree q.natDegree
  have hX : (X ^ N : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  obtain ⟨x, hx⟩ := exists_localization_of_degree_le ht (a := p) hX (by rw [natDegree_X_pow]; exact le_max_left _ _)
  obtain ⟨y, hy⟩ := exists_localization_of_degree_le ht (a := q) hX (by rw [natDegree_X_pow]; exact le_max_right _ _)
  refine ⟨x, y, Subtype.ext ?_⟩
  change (z : K) = (subalgebra_to_adjoin ht x : K) / (subalgebra_to_adjoin ht y : K) at *
  rw [hz, hx, hy, map_pow, aeval_X, div_div_div_cancel_right₀ (pow_ne_zero _ exc_101)]

theorem is_algebraic_over_adjoin_transcendence_basis (hK : RegularFunctionField k K) {t : K} (ht : Transcendental k t) :
    Algebra.IsAlgebraic k⟮t⟯ K := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [hK.trdeg]; simp)
  have h := hb.isAlgebraic_field
  rwa [Set.range_const] at h

theorem finite_dimensional_adjoin_transcendental_2 (hK : RegularFunctionField k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  have := is_algebraic_over_adjoin_transcendence_basis hK ht
  have : Algebra.EssFiniteType k K := fg_top_iff.mp hK.fg
  have : Algebra.EssFiniteType k⟮t⟯ K := Algebra.EssFiniteType.of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem aeval_mem_of_integral_coeffs {V : ValuationSubring K} (hk : valuation_subring_condition_1 k K V) {y : K} (hy : y ∈ V) (p : k[X]) :
    aeval y p ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hk _) (pow_mem hy _)

theorem valuation_algebra_map_1 {V : ValuationSubring K} (hk : valuation_subring_condition_1 k K V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k K c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).mpr (hk c)
  have h2 := (V.valuation_le_one_iff _).mpr (hk c⁻¹)
  have eva_108 : V.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr eva_108)).mp h2)

theorem subalgebra_mem_of_not_mem {t : K} (ht : Transcendental k t) {V : ValuationSubring K} (hk : valuation_subring_condition_1 k K V)
    (htV : t ∉ V) (r : valuation_ring_data_1 k) : (subalgebra_to_adjoin ht r : K) ∈ V := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (polynomial_place_ideal k).primeCompl r
  have hu : t⁻¹ ∈ V := (V.mem_or_inv_mem t).resolve_left htV
  have hvu : V.valuation t⁻¹ < 1 := by
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr hu) fun h => htV ?_
    rw [← V.valuation_le_one_iff, ← inv_inv t, map_inv₀, h, inv_one]
  have hc := valuation_algebra_map_1 hk (mem_prime_compl_iff_coeff_ne_zero.mp q.2)
  have hq : V.valuation (aeval t⁻¹ (q : k[X])) = 1 := by
    rw [← divX_mul_X_add (q : k[X]), map_add, map_mul, aeval_X, aeval_C, add_comm,
      Valuation.map_add_eq_of_lt_left _ ?_, hc]
    rw [hc, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (aeval_mem_of_integral_coeffs hk hu _))).trans_lt hvu
  rw [localization_map_fraction, div_eq_mul_inv]
  refine mul_mem (aeval_mem_of_integral_coeffs hk hu p) ?_
  rw [← V.valuation_le_one_iff, map_inv₀, hq, inv_one]

theorem mem_valuation_rings_iff_integral (s : Set K) (x : K) :
    (∀ V : ValuationSubring K, s ⊆ V → x ∈ V) ↔ IsIntegral (Subring.closure s) x := by
  have h := congrArg (x ∈ ·) (iInf_valuationSubring_superset (s := s))
  simp only [eq_iff_iff, Subring.mem_iInf, Subtype.forall, Subalgebra.mem_toSubring,
    mem_integralClosure_iff] at h
  exact h

theorem integral_closure_range_iff {R : Type} [CommRing R] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (x : K) :
    IsIntegral (Subring.closure (Set.range (algebraMap R K))) x ↔ IsIntegral R x := by
  rw [← RingHom.coe_range, Subring.closure_eq]
  let e := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap R K).rangeRestrict_surjective⟩
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id K)
      (RingHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)) h
  · intro h
    exact IsIntegral.map_of_comp_eq (algebraMap R K).rangeRestrict (RingHom.id K) rfl h

theorem mem_of_adjoin_subset_valuation (hK : RegularFunctionField k K) {t : K} (ht : Transcendental k t)
    {V : ValuationSubring K} (hV : (k⟮t⟯ : Set K) ⊆ V) (y : K) : y ∈ V := by
  have := is_algebraic_over_adjoin_transcendence_basis hK ht
  have hy : IsIntegral k⟮t⟯ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  refine (mem_valuation_rings_iff_integral _ y).mpr ?_ V hV
  exact IsIntegral.map_of_comp_eq
    ((algebraMap k⟮t⟯ K).codRestrict _ fun z => Subring.subset_closure z.2) (RingHom.id K) rfl hy

theorem adjoin_subset_of_inverse_chart {t : K} (ht : Transcendental k t) {V : ValuationSubring K}
    (hV : ∀ r, (subalgebra_to_adjoin ht r : K) ∈ V) (htV : t ∈ V) : (k⟮t⟯ : Set K) ⊆ V := by
  intro z hz
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k z).mp hz
  have hk : valuation_subring_condition_1 k K V := fun c => by
    simpa only [subalgebra_to_adjoin_const] using hV (algebraMap k[X] _ (C c))
  rw [div_eq_mul_inv]
  refine mul_mem (aeval_mem_of_integral_coeffs hk htV p) ?_
  by_cases hq : q = 0
  · simp [hq]
  · obtain ⟨r, hr⟩ := exists_localization_of_degree_le ht (a := 1) hq (by simp)
    rw [map_one, one_div] at hr
    exact hr ▸ hV r

theorem mem_iff_forall_valuation (hK : RegularFunctionField k K) {t : K} (ht : Transcendental k t) (x : K) :
    x ∈ valuation_parameter_set k K t ↔ ∀ V : ValuationSubring K, Set.range (integer_matrix_to_field ht) ⊆ V → x ∈ V := by
  simp only [valuation_parameter_set, Set.mem_ofPred_eq]
  constructor
  · intro hx V hV
    have hV' : ∀ r, (subalgebra_to_adjoin ht r : K) ∈ V := fun r => hV ⟨r, rfl⟩
    by_cases htV : t ∈ V
    · exact mem_of_adjoin_subset_valuation hK ht (adjoin_subset_of_inverse_chart ht hV' htV) x
    · exact hx V (fun c => by simpa only [subalgebra_to_adjoin_const] using hV' (algebraMap k[X] _ (C c))) htV
  · intro hx O hk h_mem_1748
    exact hx O (Set.range_subset_iff.mpr (subalgebra_mem_of_not_mem ht hk h_mem_1748))

end intermediate_valuation_extension_condition_2

open intermediate_valuation_extension_condition_2 in
theorem valuation_extension_holds_2 : intermediate_valuation_extension_condition_2 := by
  intro k K _ _ _ _ hK t ht
  let _ := transcendental_valuation_algebra ht
  let _ : Algebra (valuation_ring_data_1 k) K := (integer_matrix_to_field ht).toAlgebra
  have : IsScalarTower (valuation_ring_data_1 k) k⟮t⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := monic_irreducible_fraction_field_criterion ht
  have := finite_dimensional_adjoin_transcendental_2 hK ht
  have := is_algebraic_over_adjoin_transcendence_basis hK ht
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Module.IsTorsionFree (valuation_ring_data_1 k) K := .trans_faithfulSMul (valuation_ring_data_1 k) k⟮t⟯ K
  have : Module.Free (valuation_ring_data_1 k) (integralClosure (valuation_ring_data_1 k) K) :=
    IsIntegralClosure.module_free (valuation_ring_data_1 k) k⟮t⟯ K _
  have : Module.Finite (valuation_ring_data_1 k) (integralClosure (valuation_ring_data_1 k) K) :=
    IsIntegralClosure.finite (valuation_ring_data_1 k) k⟮t⟯ K _
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure (valuation_ring_data_1 k) K)
      (nonZeroDivisors (valuation_ring_data_1 k))) K :=
    IsIntegralClosure.isLocalization (valuation_ring_data_1 k) k⟮t⟯ K _
  let b := (Module.Free.chooseBasis (valuation_ring_data_1 k) (integralClosure (valuation_ring_data_1 k) K)).reindex
    (Fintype.equivFin _)
  let augmented_witt_coordinate := b.localizationLocalization k⟮t⟯ (nonZeroDivisors (valuation_ring_data_1 k)) K
  have h_le_7069 : ⇑augmented_witt_coordinate = fun l => (b l : K) := funext fun l => b.localizationLocalization_apply _ _ _ l
  have hinj : Function.Injective (algebraMap (valuation_ring_data_1 k) K) :=
    (algebraMap k⟮t⟯ K).injective.comp (subalgebra_to_adjoin_injective ht)
  refine ⟨_, fun l => (b l : K), h_le_7069 ▸ augmented_witt_coordinate.linearIndependent, h_le_7069 ▸ augmented_witt_coordinate.span_eq, fun x => ?_⟩
  have hmem : x ∈ valuation_parameter_set k K t ↔ x ∈ integralClosure (valuation_ring_data_1 k) K := by
    rw [mem_iff_forall_valuation hK ht, mem_valuation_rings_iff_integral, mem_integralClosure_iff]
    exact integral_closure_range_iff hinj x
  rw [hmem]
  constructor
  · intro hx
    choose a c hc0 exists_weighted_homogeneous_monic_relation heq using fun l => exists_separable_polynomial_relation ht (b.repr ⟨x, hx⟩ l)
    refine ⟨a, c, hc0, exists_weighted_homogeneous_monic_relation, ?_⟩
    refine (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm.trans ?_
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, ← heq l]
    rfl
  · rintro ⟨a, c, hc0, exists_weighted_homogeneous_monic_relation, rfl⟩
    refine sum_mem fun l _ => ?_
    obtain ⟨r, hr⟩ := exists_localization_of_degree_le ht (hc0 l) (exists_weighted_homogeneous_monic_relation l)
    rw [← hr]
    exact mul_mem (Subalgebra.algebraMap_mem _ r) (b l).2

end w_arith.tower_pairing_criterion
