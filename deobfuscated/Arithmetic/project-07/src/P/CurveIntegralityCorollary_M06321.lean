module
public import P.FgAdjoinAndIsTranscendenceBasis_M38282
public import P.IntermediateFieldPolynomialCondition_M53106
public import P.MemIffExistsPolynomialSum_M34278
public import P.ValuationEqOneOfOffBoundary_M85986
public import P.TranscendenceDegreeEqOne_M49078
public import P.ExistsValuationParameter_M55220
public import P.RankPreservingEvaluationBound_M21616
public import P.TranscendenceDegreeEqOne_M41288
public import P.DedekindDomainConditionHolds_M21428
public import P.MemOfIntegralFraction_M75495

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace dedekind_extension_property

open Polynomial IntermediateField w_arith.tower_pairing_criterion

variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}

theorem eq_zero_of_injective_weight_eval (ht : Transcendental k t) {p : k[X]} (h : aeval t p = 0) : p = 0 := by
  by_contra hp
  exact ht ⟨p, hp, h⟩

theorem aeval_injective_of_transcendental (ht : Transcendental k t) {p q : k[X]} (h : aeval t p = aeval t q) : p = q :=
  sub_eq_zero.mp (eq_zero_of_injective_weight_eval ht (by rw [map_sub, h, sub_self]))

theorem fraction_mem_adjoin_of_degree (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) (n : ℕ) :
    ∀ a b : k[X], b ≠ 0 → b.natDegree = n → q = aeval t a / aeval t b → q ∈ Algebra.adjoin k ({t} : Set K) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b analytic_polynomial_condition_of_special_linear hn hq
  have eva_108 : ∀ {p : k[X]}, p ≠ 0 → aeval t p ≠ 0 := fun hp h0 => hp (eq_zero_of_injective_weight_eval ht h0)
  by_cases hu : IsUnit b
  · obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨C c⁻¹ * a, ?_⟩
    rw [hq]
    simp [div_eq_mul_inv, mul_comm]
  · obtain ⟨P, hP, b₁, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu analytic_polynomial_condition_of_special_linear
    obtain ⟨a', b', hb', hq'⟩ := h P hP
    have h_ne_zero_1146 : b' ≠ 0 := fun h0 => hb' (h0 ▸ dvd_zero P)
    have hP0 : P ≠ 0 := left_ne_zero_of_mul analytic_polynomial_condition_of_special_linear
    have h_le_2550 : b₁ ≠ 0 := right_ne_zero_of_mul analytic_polynomial_condition_of_special_linear
    have heq : a * b' = a' * (P * b₁) := by
      apply aeval_injective_of_transcendental ht
      rw [hq, div_eq_div_iff (eva_108 analytic_polynomial_condition_of_special_linear) (eva_108 h_ne_zero_1146)] at hq'
      rw [map_mul, map_mul, hq']
    have hPa : P ∣ a := by
      have hd : P ∣ a * b' := ⟨a' * b₁, by rw [heq]; ring⟩
      exact (hP.prime.dvd_or_dvd hd).resolve_right hb'
    obtain ⟨a₁, rfl⟩ := hPa
    refine ih b₁.natDegree ?_ a₁ b₁ h_le_2550 rfl ?_
    · rw [← hn, natDegree_mul hP0 h_le_2550]
      have := hP.natDegree_pos
      omega
    · rw [hq, map_mul, map_mul, mul_div_mul_left _ _ (eva_108 hP0)]

theorem fraction_mem_adjoin (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) :
    q ∈ Algebra.adjoin k ({t} : Set K) := by
  obtain ⟨a, b, hb, hq⟩ := h X irreducible_X
  exact fraction_mem_adjoin_of_degree ht h _ a b (fun h0 => hb (h0 ▸ dvd_zero X)) rfl hq

theorem exists_polynomial_integral_multiple (hfin : FiniteDimensional k⟮t⟯ K) (x : K) :
    ∃ g : k[X], g ≠ 0 ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t g * x) := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨y, hy, hint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k ({t} : Set K)) x).exists_integral_multiple
  obtain ⟨g, hg⟩ : (y : K) ∈ (aeval (R := k) t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact y.2
  replace hg : aeval t g = (y : K) := hg
  refine ⟨g, ?_, ?_⟩
  · rintro rfl
    exact hy (Subtype.ext (by simpa using hg.symm))
  · rw [hg]
    simpa [Algebra.smul_def] using hint

theorem valuation_aeval_eq_one_5 {O : ValuationSubring K} (hk : valuation_subring_condition_1 k K O) (h_mem_1748 : t ∈ O)
    (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) {g : k[X]} (hg : g ≠ 0) :
    O.valuation (aeval t g) = 1 := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hg
  | unit u hu =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [aeval_C]
    refine dedekind_different_ideal_condition.valuation_eq_one_of_off_boundary ((_root_.map_ne_zero _).mpr hc.ne_zero) (hk c) ?_
    rw [← map_inv₀]
    exact hk _
  | mul a p ha hp ih =>
    rw [map_mul, Valuation.map_mul, ih ha, mul_one]
    exact le_antisymm ((O.valuation_le_one_iff _).mpr (dedekind_different_ideal_condition.aeval_mem_of_integral_coeffs hk h_mem_1748 p))
      (not_lt.mp (hP p hp))

theorem mem_valuation_ring_of_no_finite_zero (hfin : FiniteDimensional k⟮t⟯ K) {O : ValuationSubring K} (hk : valuation_subring_condition_1 k K O)
    (h_mem_1748 : t ∈ O) (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) (x : K) : x ∈ O := by
  obtain ⟨g, hg, hint⟩ := exists_polynomial_integral_multiple hfin x
  have h1 : aeval t g * x ∈ O := (integrality_membership_criterion k K t _).mpr hint O hk h_mem_1748
  have wed_100 := valuation_aeval_eq_one_5 hk h_mem_1748 hP hg
  have hg0 : aeval t g ≠ 0 := fun h0 => by
    rw [h0, map_zero] at wed_100
    exact zero_ne_one wed_100
  have hinv : (aeval t g)⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, wed_100, inv_one])
  have hm := mul_mem hinv h1
  rwa [← mul_assoc, inv_mul_cancel₀ hg0, one_mul] at hm

theorem exists_integral_polynomial_multiple (hfin : FiniteDimensional k⟮t⟯ K) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : x ∈ valuation_fiber k K t P) :
    ∃ b : k[X], ¬ P ∣ b ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t b * x) := by
  obtain ⟨g, hg, hint⟩ := exists_polynomial_integral_multiple hfin x
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hg hP
  refine ⟨b, hb, (integrality_membership_criterion k K t _).mp fun O hk h_mem_1748 => ?_⟩
  have hgx : aeval t (P ^ n * b) * x ∈ O := (integrality_membership_criterion k K t _).mpr hint O hk h_mem_1748
  by_cases hlt : O.valuation (aeval t P) < 1
  · exact mul_mem (dedekind_different_ideal_condition.aeval_mem_of_integral_coeffs hk h_mem_1748 b) (hx O ⟨hk, h_mem_1748, hlt⟩)
  · have h1 : O.valuation (aeval t P) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (dedekind_different_ideal_condition.aeval_mem_of_integral_coeffs hk h_mem_1748 P)) (not_lt.mp hlt)
    have e : aeval t (P ^ n * b) * x = aeval t P ^ n * (aeval t b * x) := by
      rw [map_mul, map_pow]
      ring
    rw [← O.valuation_le_one_iff] at hgx ⊢
    rwa [e, Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul] at hgx

theorem trace_mul_aeval (s x : K) (b : k[X]) :
    (Algebra.trace k⟮t⟯ K (s * (aeval t b * x)) : K) = aeval t b * Algebra.trace k⟮t⟯ K (s * x) := by
  have hb : aeval t b = algebraMap k⟮t⟯ K (aeval (AdjoinSimple.gen k t) b) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [hb, mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  rfl

theorem intermediate_field_polynomial_bound_16 : polynomial_extension_condition_29 := by
  intro hD k K _ _ _ _ t s ht hfin
  constructor
  · intro hreg f hf
    refine fraction_mem_adjoin ht fun P hP => ?_
    have hloc := (hD k K t P ht hfin hP s).mp fun O hO => hreg O hO.1 hO.2.1
    exact hloc f fun O hO => (integrality_membership_criterion k K t f).mpr hf O hO.1 hO.2.1
  · intro trace_bound_of_entry_bounds O hk h_mem_1748
    by_cases hP : ∃ P : k[X], Irreducible P ∧ O.valuation (aeval t P) < 1
    · obtain ⟨P, hP, hlt⟩ := hP
      refine (hD k K t P ht hfin hP s).mpr (fun x hx => ?_) O ⟨hk, h_mem_1748, hlt⟩
      obtain ⟨b, hb, hint⟩ := exists_integral_polynomial_multiple hfin hP hx
      have hmem := trace_bound_of_entry_bounds _ hint
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨a, ha⟩ := hmem
      refine ⟨a, b, hb, ?_⟩
      have analytic_polynomial_condition_of_special_linear : aeval t b ≠ 0 := fun h0 => hb (eq_zero_of_injective_weight_eval ht h0 ▸ dvd_zero P)
      rw [trace_mul_aeval] at ha
      rw [eq_div_iff analytic_polynomial_condition_of_special_linear, mul_comm]
      exact ha.symm
    · push Not at hP
      have hs := mem_valuation_ring_of_no_finite_zero hfin hk h_mem_1748 (fun P hP' => not_lt.mpr (hP P hP')) s
      exact Submodule.subset_span ⟨s, hs, t, h_mem_1748, rfl⟩

end dedekind_extension_property

open w_arith.tower_pairing_criterion in
theorem curve_integrality_corollary : dedekind_extension_property :=
  dedekind_extension_property.intermediate_field_polynomial_bound_16 (local_different_ideal_condition different_ideal_condition_holds_1 uniformizer_derivative_integral_holds different_ideal_condition_3 different_ideal_property
    dedekind_domain_condition_holds_1 different_ideal_condition_holds)

end Corollaries_1.Curves_1
