module
public import P.FgAdjoinAndIsTranscendenceBasis_M38282
public import P.EntryDegreeLeWeight_M49292
public import P.FgTopOfFiniteExtension_M60066
public import P.MemIffExistsPolynomialSum_M34278
public import P.ExistsFilteredSectionPair_M23781
public import P.PrincipalIdealRingAdjoinTranscendental_M83310
public import P.DerivationNeZeroOfTranscendental_M31752
public import P.ExistsRealizationWithPrescribedBasis_M34739
public import P.ExistsBoundedLocalIdealExpansion_M06403
public import P.IsIntegralOfSubalgebraInclusion_M17648

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial IntermediateField w_arith.tower_pairing_criterion w_arith.tower_pairing_criterion.intermediate_field_valuation_restriction

namespace absolute_value_valuation_compatibility_5

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem weighted_family_reindex {ι κ : Type} [Fintype ι] [Fintype κ] {t : K} {ω : ι → K} {d : ι → ℤ} {l₀ : ι}
    (h : NormalizedWeightedFamily k K t ω d l₀) (e : κ ≃ ι) : NormalizedWeightedFamily k K t (ω ∘ e) (d ∘ e) (e.symm l₀) where
  indep := h.indep.comp e e.injective
  span := by rw [Set.range_comp, e.range_eq_univ, Set.image_univ, h.span]
  fin x := by
    rw [h.fin]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e, (e.sum_comp fun l => aeval t (p l) * ω l).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e.symm, by rw [← e.sum_comp]; simp⟩
  inf x := by
    rw [h.inf]
    constructor
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e, b ∘ e, fun l => hb _, fun l => hab _,
        (e.sum_comp fun l => aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))).symm⟩
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e.symm, b ∘ e.symm, fun l => hb _, fun l => hab _, by rw [← e.sum_comp]; simp⟩
  one := by simp [h.one]
  zero := by simp [h.zero]
  pos l hl := h.pos _ fun h' => hl (by rw [← h', e.symm_apply_apply])
  trace_zero l hl := h.trace_zero _ fun h' => hl (by rw [← h', e.symm_apply_apply])

theorem ideal_membership_of_rename_span {t : K} (ht : t ≠ 0) {a : K} (ha : a ∈ Algebra.adjoin k ({t⁻¹} : Set K)) :
    ∃ M : ℕ, ∀ n, M ≤ n → t ^ n * a ∈ Algebra.adjoin k ({t} : Set K) := by
  have htm : t ∈ Algebra.adjoin k ({t} : Set K) := Algebra.subset_adjoin rfl
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    exact pow_mem htm _
  | algebraMap c => exact ⟨0, fun n _ => mul_mem (pow_mem htm _) (Subalgebra.algebraMap_mem _ c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    exact ⟨max M N, fun n hn => by
      rw [mul_add]; exact add_mem (hM n (le_of_max_le_left hn)) (hN n (le_of_max_le_right hn))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e : t ^ (M + N + j) * (x * y) = t ^ M * x * (t ^ (N + j) * y) := by ring
    rw [e]
    exact mul_mem (hM M le_rfl) (hN _ (by omega))

theorem exists_integral_pow_mul {t : K} (ht : t ≠ 0) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ N : ℕ, IsIntegral (Algebra.adjoin k ({t} : Set K)) (t ^ N * f) := by
  obtain ⟨p, hp, hpf⟩ := hf
  choose M hM using fun i => ideal_membership_of_rename_span (k := k) ht (p.coeff i).2
  have hMN : ∀ i ≤ p.natDegree, M i ≤ ∑ j ∈ Finset.range (p.natDegree + 1), M j := fun i hi =>
    Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set N := ∑ j ∈ Finset.range (p.natDegree + 1), M j
  have exists_weighted_homogeneous_monic_relation : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).natDegree = p.natDegree :=
    hp.natDegree_map _
  have hlift : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).scaleRoots (t ^ N) ∈
      lifts (algebraMap (Algebra.adjoin k ({t} : Set K)) K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, exists_weighted_homogeneous_monic_relation, coeff_map]
    have hmem : algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K (p.coeff i) * (t ^ N) ^ (p.natDegree - i) ∈
        Algebra.adjoin k ({t} : Set K) := by
      rcases lt_trichotomy i p.natDegree with hi | rfl | hi
      · rw [mul_comm, ← pow_mul]
        exact hM i _ (le_trans (hMN i hi.le) (Nat.le_mul_of_pos_right _ (by omega)))
      · simp [hp.coeff_natDegree]
      · simp [coeff_eq_zero_of_natDegree_lt hi]
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q, h_loc_3965, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift ((monic_scaleRoots_iff _).2 (hp.map _))
  refine ⟨N, q, hqm, ?_⟩
  have key := scaleRoots_eval₂_mul (p := p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K))
    (RingHom.id K) f (t ^ N)
  simp only [RingHom.id_apply, eval₂_id, eval_map, hpf, mul_zero] at key
  rw [eval₂_eq_eval_map, h_loc_3965]
  exact key

theorem mem_lattice_of_mem_inverse_lattice {t x : K} (hx : x ∈ valuation_neighborhood_1 k K t⁻¹) : x ∈ valuation_parameter_set k K t :=
  fun O hO ht => hx O hO ((O.mem_or_inv_mem t).resolve_left ht)

theorem weighted_coordinate_degree_le {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : WeightedLatticeBasis k K t ω d) {l l' a : ι} {p : ι → k[X]} (hp : ω l * ω l' = ∑ j, aeval t (p j) * ω j)
    (hpa : p a ≠ 0) : ((p a).natDegree : ℤ) ≤ d l + d l' - d a := by
  classical
  have exc_101 : t ≠ 0 := derivation_ne_zero_of_transcendental_1 ht
  obtain ⟨r, hr, hrx⟩ := (exists_fraction_sum_iff_ratfunc h _).1 (valuation_subring_mul_mem (normalized_basis_mem_valuation_ring h l) (normalized_basis_mem_valuation_ring h l'))
  have hx : ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ∑ j, aeval t (p j) * t ^ (-(d l + d l')) * ω j := by
    rw [show ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ω l * ω l' * t ^ (-(d l + d l')) by
      rw [neg_add, zpow_add₀ exc_101]; ring, hp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc := local_approximation_of_place_bounds h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(d l + d l')))
    (fun j => sub_mem (mul_mem (hr j).pow_mul_mem_of_span_mul_le (zpow_mem_adjoin (k := k) t _))
      (mul_mem (aeval_mem_intermediate_field t _) (zpow_mem_adjoin (k := k) t _))) (by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hx, sub_eq_zero, hrx]
      exact Finset.sum_congr rfl fun j _ => by ring) a
  rw [sub_eq_zero] at hc
  have key : aeval t (p a) * t ^ (-(d l + d l' - d a)) = r a := by
    rw [show -(d l + d l' - d a) = -(d l + d l') + d a by ring, zpow_add₀ exc_101, ← mul_assoc, ← hc, mul_assoc,
      ← zpow_add₀ exc_101, neg_add_cancel, zpow_zero, mul_one]
  exact nat_degree_le_of_local_value ht hpa (by rw [key]; exact hr a)

theorem exists_inverse_parameter_expansion {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : WeightedLatticeBasis k K t ω d) (hd : ∀ l, 0 ≤ d l) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ (d l).toNat) := by
  classical
  have exc_101 : t ≠ 0 := derivation_ne_zero_of_transcendental_1 ht
  obtain ⟨N, hN⟩ := exists_integral_pow_mul exc_101 hf
  obtain ⟨p, hp⟩ := (h.fin _).1 ((integrality_membership_criterion k K t _).2 hN)
  obtain ⟨r, hr, hrf⟩ := (exists_fraction_sum_iff_ratfunc h f).1 (mem_lattice_of_mem_inverse_lattice ((integrality_membership_criterion k K t⁻¹ f).2 hf))
  have hfp : f = ∑ l, aeval t (p l) * t ^ (-(N : ℤ)) * ω l := by
    apply mul_left_cancel₀ (pow_ne_zero N exc_101)
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [zpow_neg, zpow_natCast]
    field_simp
  have exists_weighted_homogeneous_monic_relation : ∀ l, p l ≠ 0 → (p l).natDegree + (d l).toNat ≤ N := fun l hl => by
    have hc := local_approximation_of_place_bounds h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(N : ℤ)))
      (fun j => sub_mem (mul_mem (hr j).pow_mul_mem_of_span_mul_le (zpow_mem_adjoin (k := k) t _))
        (mul_mem (aeval_mem_intermediate_field t _) (zpow_mem_adjoin (k := k) t _))) (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hfp, sub_eq_zero]
        conv_rhs => rw [hrf]
        exact Finset.sum_congr rfl fun j _ => by ring) l
    rw [sub_eq_zero] at hc
    have key : aeval t (p l) * t ^ (-((N : ℤ) - d l)) = r l := by
      rw [show -((N : ℤ) - d l) = -(N : ℤ) + d l by ring, zpow_add₀ exc_101, ← mul_assoc, ← hc, mul_assoc,
        ← zpow_add₀ exc_101, neg_add_cancel, zpow_zero, mul_one]
    have := nat_degree_le_of_local_value ht hl (by rw [key]; exact hr l)
    have := hd l
    omega
  refine ⟨fun l => reflect (N - (d l).toNat) (p l), ?_⟩
  rw [hfp]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : p l = 0
  · simp [hl]
  dsimp only
  have hle := exists_weighted_homogeneous_monic_relation l hl
  obtain ⟨M, hM⟩ : ∃ M, N = M + (d l).toNat := ⟨N - (d l).toNat, by omega⟩
  rw [show N - (d l).toNat = M by omega, zpow_neg, zpow_natCast, hM, pow_add,
    ← intermediate_valuation_extension_condition_2.aeval_inv_reflect exc_101 (by omega : (p l).natDegree ≤ M)]
  have := pow_ne_zero M exc_101
  have := pow_ne_zero (d l).toNat exc_101
  field_simp

theorem exists_integral_trace_denominator [CharZero k] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}
    (B : Module.Basis ι k⟮t⟯ K) :
    ∃ δ : ι → K, ∀ l l', Algebra.trace k⟮t⟯ K (B l * δ l') = if l = l' then 1 else 0 := by
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : FiniteDimensional k⟮t⟯ K := Module.Finite.of_basis B
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  refine ⟨fun l => (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) B l, fun l l' => ?_⟩
  have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate k⟮t⟯ K) B l' l
  rw [Algebra.traceForm_apply, mul_comm] at this
  exact this

theorem exists_normalized_derivation [CharZero k] (hK : RegularFunctionField k K) {t : K} (ht : Transcendental k t) :
    ∃ D : Derivation k K K, D t = 1 := by
  have h0 := (valuation_descent_condition_9 k K hK t ht).1
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K Ω[K⁄k], φ (KaehlerDifferential.D k K t) ≠ 0 := by
    by_contra hc
    exact h0 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => not_not.1 fun h => hc ⟨φ, h⟩)
  refine ⟨((φ (KaehlerDifferential.D k K t))⁻¹ • φ).compDer (KaehlerDifferential.D k K), ?_⟩
  simp [hφ]

theorem exists_reduced_period_matrix [CharZero k] (hK : RegularFunctionField k K) {t : K} (ht : Transcendental k t) {m : ℕ}
    {ω : Fin (m + 1) → K} {d : Fin (m + 1) → ℤ} (h : NormalizedWeightedFamily k K t ω d 0) :
    ∃ 𝓑 : Corollaries_1.Curves_1.Med_100 k K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l) := by
  have hd : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = 0
    · rw [hl, h.zero]
    · exact (h.pos l hl).le
  let B : Module.Basis (Fin (m + 1)) k⟮t⟯ K := .mk h.indep h.span.ge
  have hB : ∀ l, B l = ω l := fun l => Module.Basis.mk_apply _ _ _
  choose table htable using fun l l' => (h.fin (ω l * ω l')).1
    (valuation_domain_mul_mem (weighted_basis_mem h.toWeightedLatticeBasis l) (weighted_basis_mem h.toWeightedLatticeBasis l'))
  obtain ⟨δ, hδ⟩ := exists_integral_trace_denominator B
  obtain ⟨D, hD⟩ := exists_normalized_derivation hK ht
  refine ⟨{
      t := t
      transcendental := ht
      m := m
      ω := B
      d := fun l => (d l).toNat
      pow_zero_eq := by rw [hB, h.one]
      d_zero := by simp [h.zero]
      d_pos := fun l hl => by have := h.pos l hl; omega
      trace_power_specialization := fun l hl => by rw [hB]; exact h.trace_zero l hl
      table := table
      mul_eq := fun l l' => by simp only [hB]; exact htable l l'
      transition_compatibility := fun l l' a ha => by
        have := weighted_coordinate_degree_le ht h.toWeightedLatticeBasis (htable l l') ha
        have := hd l
        have := hd l'
        have := hd a
        omega
      dual := δ
      trace_dual_basis_mul := hδ
      D := D
      derivation_eq := hD }, rfl, ?_, ?_⟩
  · intro f hf
    simp only [hB]
    exact (h.fin f).1 ((integrality_membership_criterion k K t f).2 hf)
  · intro f hf
    simp only [hB]
    exact exists_inverse_parameter_expansion ht h.toWeightedLatticeBasis hd hf

end absolute_value_valuation_compatibility_5

theorem curve_absolute_value_compatibility : Corollaries_1.Curves_1.absolute_value_valuation_compatibility_5 := by
  intro k K _ _ _ _ hK t ht
  have h_loc_8778 : RegularFunctionField k K := intermediate_field_integer_property k K hK
  obtain ⟨n, e, he, uniform_points_of_dehomogenization, hef⟩ := intermediate_valuation_holds k K h_loc_8778 t ht
  obtain ⟨n', f, hf, pairing_sub_left, hfi⟩ := valuation_extension_holds_2 k K h_loc_8778 t ht
  obtain rfl : n' = n := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk he uniform_points_of_dehomogenization.ge)
    have h2 := Module.finrank_eq_card_basis (Module.Basis.mk hf pairing_sub_left.ge)
    simp only [Fintype.card_fin] at h1 h2
    omega
  obtain ⟨ω, d, hω⟩ := exists_adapted_basis_holds series_determinant_degree_bound_holds k K h_loc_8778 t ht n' e f he uniform_points_of_dehomogenization hef hf pairing_sub_left hfi
  obtain ⟨ω', d', l₀, hN⟩ := valuation_restriction_condition_holds_4 valuation_compatibility_holds k K h_loc_8778 t ht n' ω d hω
  obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := l₀.pos; omega⟩
  have h0 := absolute_value_valuation_compatibility_5.weighted_family_reindex hN (Equiv.swap 0 l₀)
  rw [Equiv.symm_swap, Equiv.swap_apply_right] at h0
  exact absolute_value_valuation_compatibility_5.exists_reduced_period_matrix h_loc_8778 ht h0

end Corollaries_1.Curves_1
