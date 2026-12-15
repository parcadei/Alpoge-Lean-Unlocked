import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.GaloisCharacterOnIdealMul_M43736
import P.IdealPowerOfIndexDvd_M13626
import P.ExistsModulusOfFaithfulCharacter_M04772

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

private lemma prod_sub_one_mem {R ι : Type} [CommRing R] (I : Ideal R) (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, f i - 1 ∈ I) : (∏ i ∈ s, f i) - 1 ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have h1 : f x - 1 ∈ I := h x (Finset.mem_insert_self x s)
    have h2 : (∏ i ∈ s, f i) - 1 ∈ I := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have : f x * ∏ i ∈ s, f i - 1 = f x * ((∏ i ∈ s, f i) - 1) + (f x - 1) := by ring
    rw [this]
    exact I.add_mem (I.mul_mem_left _ h2) h1

private lemma galois_character_span_prod (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ) {ι : Type} (s : Finset ι)
    (a : 𝓞 K) (b : ι → 𝓞 K) (ha : a ≠ 0) (hb : ∀ i ∈ s, b i ≠ 0) :
    galois_character_on_ideal K M ψ (Ideal.span {a * ∏ i ∈ s, b i}) =
      galois_character_on_ideal K M ψ (Ideal.span {a}) * ∏ i ∈ s, galois_character_on_ideal K M ψ (Ideal.span {b i}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hb' : ∀ i ∈ s, b i ≠ 0 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hbx : b x ≠ 0 := hb x (Finset.mem_insert_self x s)
    have hP : a * ∏ i ∈ s, b i ≠ 0 := mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr hb')
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a * (b x * ∏ i ∈ s, b i) = (a * ∏ i ∈ s, b i) * b x := by ring
    rw [e, ← Ideal.span_singleton_mul_span_singleton,
      galois_character_on_ideal_mul (K := K) (M := M) ψ (by rwa [ne_eq, Ideal.span_singleton_eq_bot])
        (by rwa [ne_eq, Ideal.span_singleton_eq_bot]), ih hb']
    ring

theorem ideal_bound_of_injective_character (hH : ideal_character_series_continuation) (h₁ : galois_measure_principle) (h₂ : galois_coefficient_condition) (K M : Type) [Field K]
    [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ)
    (hψ : Function.Injective ψ) : galois_character_condition K M ψ := by
  classical
  obtain ⟨m₁, hm₁, hs₁, hk⟩ := exists_modulus_of_faithful_character hH h₁ h₂ ψ hψ
  obtain ⟨m₂, hm₂, hs₂, hn⟩ := exists_modulus_of_faithful_character_1 hH h₁ h₂ ψ hψ
  have hm : m₁ * m₂ ≠ ⊥ := mul_ne_zero hm₁ hm₂
  have hle₁ : m₁ * m₂ ≤ m₁ := Ideal.mul_le_left
  have hle₂ : m₁ * m₂ ≤ m₂ := Ideal.mul_le_right
  refine ⟨m₁ * m₂, hm, ?_, ?_⟩
  · intro p hp
    rw [Ideal.IsPrime.mul_le hp.isPrime, hs₁ p hp, hs₂ p hp, or_self]
  intro a ha0 harnack_imaginary_part
  set m := m₁ * m₂ with h_arg_5314
  let E : {v : InfinitePlace K // v.IsReal} → 𝓞 K → ℝ := fun v x => embedding_of_isReal v.2 (x : K)
  have h_mem_301 : ∀ v x y, E v (x * y) = E v x * E v y := fun v x y => by
    simp only [E]
    push_cast
    exact map_mul _ _ _
  have h_loc_13347 : ∀ v (s : Finset {v : InfinitePlace K // v.IsReal}) (f : _ → 𝓞 K),
      E v (∏ i ∈ s, f i) = ∏ i ∈ s, E v (f i) := fun v s f => by
    induction s using Finset.induction_on with
    | empty => simp [E]
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, h_mem_301, ih]
  have Ene : ∀ v x, x ≠ 0 → E v x ≠ 0 := fun v x hx => by
    simp only [E, ne_eq, map_eq_zero, RingOfIntegers.coe_eq_zero_iff]
    exact hx
  let map_polynomial_family_comp : {v : InfinitePlace K // v.IsReal} → 𝓞 K := fun v =>
    if wed_100 : v ∈ real_places_1 K M then (hn m hm hle₂ v wed_100).choose else 1
  have hb : ∀ v ∈ real_places_1 K M, map_polynomial_family_comp v ≠ 0 ∧ map_polynomial_family_comp v - 1 ∈ m ∧ E v (map_polynomial_family_comp v) < 0 ∧
      (∀ w ∈ real_places_1 K M, w ≠ v → 0 < E w (map_polynomial_family_comp v)) ∧
      galois_character_on_ideal K M ψ (Ideal.span {map_polynomial_family_comp v}) = -1 := fun v wed_100 => by
    simp only [map_polynomial_family_comp, dite_eq_left, wed_100]
    exact (hn m hm hle₂ v wed_100).choose_spec
  let N := (real_places_1 K M).filter fun v => ¬ 0 < E v a
  have h_loc_21682 : ∀ v ∈ N, v ∈ real_places_1 K M := fun v wed_100 => (Finset.mem_filter.mp wed_100).1
  let c := a * ∏ v ∈ N, map_polynomial_family_comp v
  have hc0 : c ≠ 0 := mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun v wed_100 => (hb v (h_loc_21682 v wed_100)).1)
  have hc1 : c - 1 ∈ m := by
    have hP := prod_sub_one_mem m N map_polynomial_family_comp fun v wed_100 => (hb v (h_loc_21682 v wed_100)).2.1
    have : c - 1 = a * ((∏ v ∈ N, map_polynomial_family_comp v) - 1) + (a - 1) := by simp only [c]; ring
    rw [this]
    exact m.add_mem (m.mul_mem_left _ hP) harnack_imaginary_part
  have hcpos : ∀ w ∈ real_places_1 K M, 0 < E w c := by
    intro w hw
    simp only [c, h_mem_301, h_loc_13347]
    by_cases h_le_5601 : w ∈ N
    · have haw : E w a < 0 := by
        have h1 : ¬ 0 < E w a := (Finset.mem_filter.mp h_le_5601).2
        exact lt_of_le_of_ne (not_lt.mp h1) (Ene w a ha0)
      rw [← Finset.mul_prod_erase N _ h_le_5601, ← mul_assoc]
      refine mul_pos (mul_pos_of_neg_of_neg haw (hb w hw).2.2.1) (Finset.prod_pos fun v wed_100 => ?_)
      have hvw : v ≠ w := Finset.ne_of_mem_erase wed_100
      exact (hb v (h_loc_21682 v (Finset.mem_of_mem_erase wed_100))).2.2.2.1 w hw (Ne.symm hvw)
    · have haw : 0 < E w a := by
        by_contra h
        exact h_le_5601 (Finset.mem_filter.mpr ⟨hw, h⟩)
      refine mul_pos haw (Finset.prod_pos fun v wed_100 => ?_)
      have hvw : w ≠ v := fun h => h_le_5601 (h ▸ wed_100)
      exact (hb v (h_loc_21682 v wed_100)).2.2.2.1 w hw hvw
  have h_loc_20322 : ideal_element_condition_3 K M m 1 := ⟨one_ne_zero, by simp, fun v _ => by simp⟩
  have h_loc_23347 : ideal_element_condition_3 K M m c := ⟨hc0, hc1, fun v wed_100 => hcpos v wed_100⟩
  have htop : (⊤ : Ideal (𝓞 M)) ≠ ⊥ := top_ne_bot
  have h_loc_16809 : IsCoprime (⊤ : Ideal (𝓞 M)) (m.map (algebraMap (𝓞 K) (𝓞 M))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have hrel : ideal_congruent K M m (Ideal.span {c}) ⊤ := by
    refine ⟨1, c, ⊤, ⊤, h_loc_20322, h_loc_23347, htop, htop, h_loc_16809, h_loc_16809, ?_⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul, mul_one, mul_comm]
  have h_loc_22273 : Ideal.span {c} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hcop : IsCoprime (Ideal.span {c}) m := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have : (1 : 𝓞 K) = c - (c - 1) := by ring
    rw [this]
    exact Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self c))
      (Ideal.mem_sup_right hc1)
  have bounded_field_representation_one : galois_character_on_ideal K M ψ (Ideal.span {c}) = 1 := (hk m hm hle₁ _ h_loc_22273 hcop).mpr hrel
  have hsplit : galois_character_on_ideal K M ψ (Ideal.span {c}) =
      galois_character_on_ideal K M ψ (Ideal.span {a}) * (-1) ^ N.card := by
    rw [galois_character_span_prod K M ψ N a map_polynomial_family_comp ha0 fun v wed_100 => (hb v (h_loc_21682 v wed_100)).1,
      Finset.prod_congr rfl fun v wed_100 => (hb v (h_loc_21682 v wed_100)).2.2.2.2, Finset.prod_const]
  have hrhs : ∏ v ∈ real_places_1 K M, complex_phase_2 (embedding_of_isReal v.2 (a : K)) = (-1) ^ N.card := by
    simp only [complex_phase_2]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hss : ((-1 : ℂ) ^ N.card) * (-1) ^ N.card = 1 := by
    rw [← mul_pow]; norm_num
  rw [hrhs]
  calc galois_character_on_ideal K M ψ (Ideal.span {a})
      = galois_character_on_ideal K M ψ (Ideal.span {a}) * ((-1) ^ N.card * (-1) ^ N.card) := by rw [hss, mul_one]
    _ = (galois_character_on_ideal K M ψ (Ideal.span {a}) * (-1) ^ N.card) * (-1) ^ N.card := by ring
    _ = (-1) ^ N.card := by rw [← hsplit, bounded_field_representation_one, one_mul]

end two_operator_vanishing_principle

end Deduction_1
