import Mathlib
import P.InvariantSiegelFamily_M82902

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace finite_scale_index.IntegralValuations
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators

variable {κ : Type} [Field κ]

theorem is_unit_of_mul_eq_one {M : Type} [CommMonoid M] (a b : M) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩

def localization_at_prime (B : Subring κ) (P : Ideal B) (hP : P.IsPrime) : Subring κ where
  carrier := {q | ∃ s : B, s ∉ P ∧ q * s ∈ B}
  mul_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have e : a * b * ((s * t : B) : κ) = (a * s) * (b * t) := by push_cast; ring
    rw [e]; exact B.mul_mem ha hb
  one_mem' := ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using B.one_mem⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have e : (a + b) * ((s * t : B) : κ) = (a * s) * t + (b * t) * s := by push_cast; ring
    rw [e]; exact B.add_mem (B.mul_mem ha t.2) (B.mul_mem hb s.2)
  zero_mem' := ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using B.zero_mem⟩
  neg_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s, hs, by rw [neg_mul]; exact B.neg_mem ha⟩

section
variable {B : Subring κ} {P : Ideal B} {hP : P.IsPrime}

theorem mem_localization_at_prime_iff {q : κ} : q ∈ localization_at_prime B P hP ↔ ∃ s : B, s ∉ P ∧ q * s ∈ B := Iff.rfl

theorem cast_ne_zero_of_not_mem_prime {s : B} (hs : s ∉ P) : (s : κ) ≠ 0 := by
  intro h; apply hs; have : s = 0 := Subtype.ext h; rw [this]; exact P.zero_mem

theorem le_localization_at_prime : B ≤ localization_at_prime B P hP := fun q hq =>
  ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simpa using hq⟩

theorem inverse_mem_prime_localization {s : B} (hs : s ∉ P) : (s : κ)⁻¹ ∈ localization_at_prime B P hP :=
  ⟨s, hs, by rw [inv_mul_cancel₀ (cast_ne_zero_of_not_mem_prime hs)]; exact B.one_mem⟩

theorem is_unit_localization_iff (q : localization_at_prime B P hP) : IsUnit q ↔ (q : κ) ≠ 0 ∧ (q : κ)⁻¹ ∈ localization_at_prime B P hP := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : localization_at_prime B P hP) : κ) * ((↑u⁻¹ : localization_at_prime B P hP) : κ) = 1 := by
      first
        | (rw [← Subring.coe_mul, u.mul_inv, Subring.coe_one])
        | exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact (↑u⁻¹ : localization_at_prime B P hP).2
  · rintro ⟨h0, hi⟩
    exact is_unit_of_mul_eq_one q ⟨_, hi⟩ (Subtype.ext (by
      show (q : κ) * (q : κ)⁻¹ = 1
      exact mul_inv_cancel₀ h0))

theorem localization_at_prime_is_local : IsLocalRing (localization_at_prime B P hP) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q => ?_
  obtain ⟨s, hs, hq⟩ := mem_localization_at_prime_iff.1 q.2
  by_cases hc : (⟨_, hq⟩ : B) ∈ P
  · right
    rw [is_unit_localization_iff]
    have aev_102 : (s - ⟨_, hq⟩ : B) ∉ P := fun h => hs (by simpa using P.add_mem h hc)
    have e : ((1 - q : localization_at_prime B P hP) : κ) * s = ((s - ⟨_, hq⟩ : B) : κ) := by
      push_cast; ring
    have h0 : ((1 - q : localization_at_prime B P hP) : κ) ≠ 0 := by
      intro h; rw [h, zero_mul] at e; exact cast_ne_zero_of_not_mem_prime aev_102 e.symm
    refine ⟨h0, s - ⟨_, hq⟩, aev_102, ?_⟩
    rw [← e, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2
  · left
    rw [is_unit_localization_iff]
    have h0 : (q : κ) ≠ 0 := by
      intro h; apply hc; have : (⟨_, hq⟩ : B) = 0 := Subtype.ext (by simp [h])
      rw [this]; exact P.zero_mem
    refine ⟨h0, ⟨_, hq⟩, hc, ?_⟩
    show (q : κ)⁻¹ * ((q : κ) * s) ∈ B
    rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2

theorem localization_at_prime_noetherian [IsNoetherianRing B] : IsNoetherianRing (localization_at_prime B P hP) := by
  refine ⟨fun J => ?_⟩
  let i : B →+* localization_at_prime B P hP := Subring.inclusion le_localization_at_prime
  have blo_104 : J = Ideal.map i (Ideal.comap i J) := by
    refine le_antisymm (fun q hq => ?_) Ideal.map_comap_le
    obtain ⟨s, hs, hqs⟩ := mem_localization_at_prime_iff.1 q.2
    have hc : (⟨_, hqs⟩ : B) ∈ Ideal.comap i J := by
      rw [Ideal.mem_comap]
      have : i ⟨_, hqs⟩ = q * i s := Subtype.ext rfl
      rw [this]; exact Ideal.mul_mem_right _ J hq
    have : q = i ⟨_, hqs⟩ * ⟨_, inverse_mem_prime_localization hs⟩ := Subtype.ext (by
      show (q : κ) = (q : κ) * s * (s : κ)⁻¹
      rw [mul_assoc, mul_inv_cancel₀ (cast_ne_zero_of_not_mem_prime hs), mul_one])
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem i hc)
  rw [blo_104]; exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap i J)) i
end

theorem quotient_colon_membership_iff {B : Type} [CommRing B] (Y W r : B) :
    r ∈ (⊥ : Submodule B (B ⧸ Ideal.span {Y})).colon {Submodule.Quotient.mk W} ↔ ∃ c : B, c * Y = r * W := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    smul_eq_mul, Ideal.mem_span_singleton']

theorem valuation_subring_denominator_criterion (B : Subring κ) [IsNoetherianRing B] (hic : ∀ q : κ, IsIntegral B q → q ∈ B)
    (hfr : ∀ q : κ, ∃ a ∈ B, ∃ c ∈ B, q = a / c) (b : κ)
    (hb : ∀ O : ValuationSubring κ, (∀ q ∈ B, q ∈ O) → (∀ q ∈ O, ∃ t ∈ B, O.valuation t = 1 ∧ q * t ∈ B) → b ∈ O) :
    b ∈ B := by
  by_contra h_le_1937
  obtain ⟨x, hx, y, hy, rfl⟩ := hfr b
  have hy0 : y ≠ 0 := by rintro rfl; apply h_le_1937; rw [div_zero]; exact B.zero_mem
  set X : B := ⟨x, hx⟩
  set Y : B := ⟨y, hy⟩
  have hX : (Submodule.Quotient.mk X : B ⧸ Ideal.span {Y}) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton'] at h
    obtain ⟨c, hc⟩ := h
    apply h_le_1937
    have e : x / y = c := by
      rw [div_eq_iff hy0]; exact (congrArg Subtype.val hc).symm.trans (by push_cast; rfl)
    rw [e]; exact c.2
  obtain ⟨P, hPa, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B _ hX
  obtain ⟨hPp, adjoint_conjugate_bracket_coordinates, hPz⟩ := isAssociatedPrime_iff.1 hPa
  obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ adjoint_conjugate_bracket_coordinates
  have hP : ∀ r : B, r ∈ P ↔ ∃ c : B, (c : κ) * y = r * Z := by
    intro r; rw [hPz, quotient_colon_membership_iff]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩
    · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext (by push_cast; exact hc)⟩
  have h_le_8345 : ∀ s : B, (∃ c : B, (c : κ) * y = s * x) → s ∈ P := by
    rintro s ⟨c, hc⟩; apply hle; rw [quotient_colon_membership_iff]; exact ⟨c, Subtype.ext (by push_cast; exact hc)⟩
  have h1P : (1 : B) ∉ P := (Ideal.ne_top_iff_one P).1 hPp.ne_top
  have h_diff : (Z : κ) ≠ 0 := by
    intro h; apply h1P; rw [hP]; exact ⟨0, by simp [h]⟩
  have h_loc_12612 : Y ∈ P := (hP Y).2 ⟨Z, by ring⟩
  by_cases h_mem_2233 : ∃ p ∈ P, ∃ c : B, (c : κ) * y = p * Z ∧ c ∉ P
  · obtain ⟨p, hp, c, hcp, hc⟩ := h_mem_2233
    haveI : IsLocalRing (localization_at_prime B P hPp) := localization_at_prime_is_local
    haveI : IsNoetherianRing (localization_at_prime B P hPp) := localization_at_prime_noetherian
    have hπ : y / Z ∈ localization_at_prime B P hPp := ⟨c, hc, by
      have e : y / Z * c = p := by field_simp; linear_combination hcp
      rw [e]; exact p.2⟩
    have hβ : Z / y ∉ localization_at_prime B P hPp := by
      rintro ⟨s, hs, hm⟩
      apply hs; rw [hP]; refine ⟨⟨_, hm⟩, ?_⟩
      show Z / y * s * y = s * Z
      field_simp
    let π : localization_at_prime B P hPp := ⟨y / Z, hπ⟩
    have h_loc_13844 : ¬ IsUnit π := by
      rw [is_unit_localization_iff]; rintro ⟨-, h⟩; apply hβ
      have e : ((π : localization_at_prime B P hPp) : κ)⁻¹ = Z / y := by show (y / Z)⁻¹ = Z / y; rw [inv_div]
      rw [← e]; exact h
    have uniformizer_ne_zero_1 : π ≠ 0 := by
      intro h; have := congrArg Subtype.val h
      change y / Z = 0 at this
      exact div_ne_zero hy0 h_diff this
    have exists_bounded_lattice_generators_1 : ¬ IsField (localization_at_prime B P hPp) := by
      intro hf; obtain ⟨w, hw⟩ := hf.mul_inv_cancel uniformizer_ne_zero_1; exact h_loc_13844 (is_unit_of_mul_eq_one _ _ hw)
    have h_loc_7585 : Submodule.IsPrincipal (IsLocalRing.maximalIdeal (localization_at_prime B P hPp)) := by
      refine ⟨⟨π, le_antisymm (fun q hq => ?_) ?_⟩⟩
      · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hq
        obtain ⟨s, hs, hqs⟩ := mem_localization_at_prime_iff.1 q.2
        have hC : (⟨_, hqs⟩ : B) ∈ P := by
          by_contra hC
          apply hq; rw [is_unit_localization_iff]
          have h0 : (q : κ) ≠ 0 := by
            intro h; apply hC; have : (⟨_, hqs⟩ : B) = 0 := Subtype.ext (by simp [h])
            rw [this]; exact P.zero_mem
          refine ⟨h0, ⟨_, hqs⟩, hC, ?_⟩
          show (q : κ)⁻¹ * ((q : κ) * s) ∈ B
          rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]; exact s.2
        obtain ⟨c₂, hc₂⟩ := (hP _).1 hC
        have h_lt_1021 : (q : κ) * (Z / y) ∈ localization_at_prime B P hPp := ⟨s, hs, by
          have e : (q : κ) * (Z / y) * s = c₂ := by
            field_simp; linear_combination (-1 : κ) * hc₂
          rw [e]; exact c₂.2⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨⟨_, h_lt_1021⟩, Subtype.ext ?_⟩
        show (q : κ) * (Z / y) * (y / Z) = q
        field_simp
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact (IsLocalRing.mem_maximalIdeal _).2 h_loc_13844
    have key := (IsDiscreteValuationRing.TFAE (localization_at_prime B P hPp) exists_bounded_lattice_generators_1).out 5 2 (by rfl) (by rfl)
    have h_loc_306 : ValuationRing (localization_at_prime B P hPp) := key.1 h_loc_7585
    have com_102 : ∀ q : κ, q ∈ localization_at_prime B P hPp ∨ q⁻¹ ∈ localization_at_prime B P hPp := by
      intro q
      obtain ⟨a, ha, d, hd, rfl⟩ := hfr q
      by_cases ha0 : a = 0
      · left; rw [ha0, zero_div]; exact Subring.zero_mem _
      by_cases has_matrix_derivative_at_ratio : d = 0
      · left; rw [has_matrix_derivative_at_ratio, div_zero]; exact Subring.zero_mem _
      obtain ⟨w, hw | hw⟩ := PreValuationRing.cond (⟨a, le_localization_at_prime ha⟩ : localization_at_prime B P hPp) ⟨d, le_localization_at_prime hd⟩
      · right
        have e : (a / d)⁻¹ = w := by
          have := congrArg Subtype.val hw
          change a * (w : κ) = d at this
          rw [inv_div, div_eq_iff ha0, ← this]; ring
        rw [e]; exact w.2
      · left
        have e : a / d = w := by
          have := congrArg Subtype.val hw
          change d * (w : κ) = a at this
          rw [div_eq_iff has_matrix_derivative_at_ratio, ← this]; ring
        rw [e]; exact w.2
    let O : ValuationSubring κ := { localization_at_prime B P hPp with mem_or_inv_mem' := com_102 }
    have h_loc_15053 : ∀ q ∈ B, q ∈ O := fun q hq => show q ∈ localization_at_prime B P hPp from le_localization_at_prime hq
    have h_loc_2182 : ∀ q ∈ O, ∃ t ∈ B, O.valuation t = 1 ∧ q * t ∈ B := by
      intro q hq
      obtain ⟨t, ht, hqt⟩ := (mem_localization_at_prime_iff (B := B) (P := P) (hP := hPp)).1 hq
      have h_mem_1748 : (t : κ) ∈ O := show (t : κ) ∈ localization_at_prime B P hPp from le_localization_at_prime t.2
      have h_loc_24470 : (t : κ)⁻¹ ∈ O := show (t : κ)⁻¹ ∈ localization_at_prime B P hPp from inverse_mem_prime_localization ht
      have hu : IsUnit (⟨t, h_mem_1748⟩ : O) :=
        is_unit_of_mul_eq_one _ ⟨(t : κ)⁻¹, h_loc_24470⟩ (Subtype.ext (by
          show (t : κ) * (t : κ)⁻¹ = 1
          exact mul_inv_cancel₀ (cast_ne_zero_of_not_mem_prime ht)))
      have wed_100 : O.valuation (t : κ) = 1 := (O.valuation_eq_one_iff ⟨t, h_mem_1748⟩).1 hu
      exact ⟨t, t.2, wed_100, hqt⟩
    have hbO := hb O h_loc_15053 h_loc_2182
    obtain ⟨s, hs, hm⟩ := (mem_localization_at_prime_iff (B := B) (P := P) (hP := hPp)).1 hbO
    exact hs (h_le_8345 s ⟨⟨_, hm⟩, by show x / y * s * y = s * x; field_simp⟩)
  · simp only [not_exists, not_and, not_not] at h_mem_2233
    let N : Submodule B κ := Submodule.map (Algebra.linearMap B κ) P
    have lie_103 : N ≠ ⊥ := by
      intro h
      have : (y : κ) ∈ N := Submodule.mem_map_of_mem (f := Algebra.linearMap B κ) h_loc_12612
      rw [h, Submodule.mem_bot] at this; exact hy0 this
    have h_loc_23636 : N.FG := Submodule.FG.map (Algebra.linearMap B κ) (IsNoetherian.noetherian P)
    have hint : IsIntegral B (Z / y : κ) := by
      refine isIntegral_of_smul_mem_submodule N lie_103 h_loc_23636 _ fun n hn => ?_
      obtain ⟨p, hp, rfl⟩ := (Submodule.mem_map (f := Algebra.linearMap B κ)).1 hn
      obtain ⟨c, hc⟩ := (hP p).1 hp
      have h_loc_21733 := h_mem_2233 p hp c hc
      have e : (Z / y : κ) • (Algebra.linearMap B κ p) = Algebra.linearMap B κ c := by
        show Z / y * p = c
        field_simp; linear_combination (-1 : κ) * hc
      rw [e]; exact Submodule.mem_map_of_mem (f := Algebra.linearMap B κ) h_loc_21733
    have hmem := hic _ hint
    apply h1P; rw [hP]; refine ⟨⟨_, hmem⟩, ?_⟩
    show Z / y * y = 1 * Z
    field_simp

def localized_image_subring {A : Type} [CommRing A] (r : A →+* κ) (h : A) : Subring κ where
  carrier := {q | ∃ N : ℕ, ∃ a, r h ^ N * q = r a}
  mul_mem' := by
    rintro p q ⟨N, a, ha⟩ ⟨M, b, hb⟩
    exact ⟨N + M, a * b, by rw [map_mul, ← ha, ← hb]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro p q ⟨N, a, ha⟩ ⟨M, b, hb⟩
    exact ⟨N + M, h ^ M * a + h ^ N * b, by rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro q ⟨N, a, ha⟩
    exact ⟨N, -a, by rw [map_neg, ← ha]; ring⟩

theorem fraction_representation_bound_1 {A : Type} [CommRing A] (r : A →+* κ) (h : A)
    (hn : r h ≠ 0 → IsNoetherianRing (localized_image_subring r h))
    (hic : r h ≠ 0 → ∀ q : κ, IsIntegral (localized_image_subring r h) q → q ∈ localized_image_subring r h)
    (hfr : ∀ b : κ, ∃ a a', b = r a / r a') (b : κ)
    (hb : ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 →
      (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) → b ∈ O) :
    ∃ (N : ℕ) (a : A), r h ^ (N + 1) * b = r a := by
  by_cases hu : r h = 0
  · exact ⟨0, 0, by simp [hu]⟩
  haveI := hn hu
  have h_mem_1345 : ∀ a, r a ∈ localized_image_subring r h := fun a => ⟨0, a, by simp⟩
  have hinv : (r h)⁻¹ ∈ localized_image_subring r h := ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hu, map_one]⟩
  have h_loc_12983 : ∀ q : κ, ∃ a ∈ localized_image_subring r h, ∃ c ∈ localized_image_subring r h, q = a / c := by
    intro q; obtain ⟨a, a', rfl⟩ := hfr q; exact ⟨_, h_mem_1345 a, _, h_mem_1345 a', rfl⟩
  obtain ⟨N, a, ha⟩ := valuation_subring_denominator_criterion (localized_image_subring r h) (hic hu) h_loc_12983 b (fun O h1 h2 => by
    have hu1 : r h ∈ O := h1 _ (h_mem_1345 h)
    have hu2 : (r h)⁻¹ ∈ O := h1 _ hinv
    have hv1 : O.valuation (r h) = 1 := (O.valuation_eq_one_iff ⟨r h, hu1⟩).1
      (is_unit_of_mul_eq_one _ ⟨(r h)⁻¹, hu2⟩ (Subtype.ext (by
        show r h * (r h)⁻¹ = 1
        exact mul_inv_cancel₀ hu)))
    refine hb O (fun a => h1 _ (h_mem_1345 a)) hv1 fun y hy => ?_
    obtain ⟨t, ⟨N, a', ha'⟩, wed_100, ⟨M, a'', ha''⟩⟩ := h2 y hy
    refine ⟨h ^ N * a'', a' * h ^ M, ?_, ?_⟩
    · rw [map_mul, map_pow, ← ha']
      simp [Valuation.map_mul, Valuation.map_pow, wed_100, hv1]
    · rw [map_mul, map_mul, map_pow, map_pow, ← ha', ← ha'']; ring)
  exact ⟨N, h * a, by rw [map_mul, ← ha]; ring⟩

theorem subring_localization_criterion {R : Type} [CommRing R] (C : Subring R) {ι : Type} [Finite ι] (z : ι → R)
    (r : Subring.closure ((C : Set R) ∪ Set.range z) →+* κ) (h : Subring.closure ((C : Set R) ∪ Set.range z))
    (hu : r h ≠ 0)
    (h_loc_7392 : ∀ a : Subring.closure ((C : Set R) ∪ Set.range z), a.1 ∈ C → r a ≠ 0 →
      ∃ a' : Subring.closure ((C : Set R) ∪ Set.range z), a'.1 ∈ C ∧ r a * r a' = 1) :
    IsNoetherianRing (localized_image_subring r h) := by
  let S0 : Subring κ := (C.comap (Subring.closure ((C : Set R) ∪ Set.range z)).subtype).map r
  have hS0 : ∀ x ∈ S0, x⁻¹ ∈ S0 := by
    rintro x ⟨a, ha, rfl⟩
    by_cases h0 : r a = 0
    · rw [h0, inv_zero]; exact S0.zero_mem
    obtain ⟨a', ha', he⟩ := h_loc_7392 a ha h0
    exact ⟨a', ha', eq_inv_of_mul_eq_one_right he⟩
  let com_109 : Subfield κ := { toSubring := S0, inv_mem' := hS0 }
  let s : Set κ := insert (r h)⁻¹ (Set.range fun i => r ⟨z i, Subring.subset_closure (Or.inr ⟨i, rfl⟩)⟩)
  have hs : s.Finite := (Set.finite_range _).insert _
  let h_loc_22511 : Subalgebra com_109 κ := { localized_image_subring r h with
    algebraMap_mem' := fun x => by
      obtain ⟨a, -, ha⟩ := x.2
      exact ⟨0, a, by rw [pow_zero, one_mul]; exact ha.symm⟩ }
  have key : (Algebra.adjoin com_109 s).toSubring = localized_image_subring r h := by
    refine le_antisymm (fun q hq => ?_) (fun q hq => ?_)
    · have hsub : s ⊆ h_loc_22511 := by
        rw [Set.insert_subset_iff]
        refine ⟨⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hu, map_one]⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact ⟨0, _, by rw [pow_zero, one_mul]⟩
      exact Algebra.adjoin_le hsub hq
    · obtain ⟨N, a, ha⟩ := hq
      have hT : ∀ a : Subring.closure ((C : Set R) ∪ Set.range z), r a ∈ Algebra.adjoin com_109 s := by
        let T : Subring (Subring.closure ((C : Set R) ∪ Set.range z)) := (Algebra.adjoin com_109 s).toSubring.comap r
        have hG : ((C : Set R) ∪ Set.range z) ⊆ T.map (Subring.closure ((C : Set R) ∪ Set.range z)).subtype := by
          intro x hx
          refine ⟨⟨x, Subring.subset_closure hx⟩, ?_, rfl⟩
          rcases hx with hx | ⟨i, rfl⟩
          · exact Subalgebra.algebraMap_mem (Algebra.adjoin com_109 s)
              (⟨r ⟨x, Subring.subset_closure (Or.inl hx)⟩, ⟨x, Subring.subset_closure (Or.inl hx)⟩, hx, rfl⟩ : com_109)
          · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
        intro a
        obtain ⟨a', ha', he⟩ := (Subring.closure_le.2 hG) a.2
        have : a' = a := Subtype.ext he
        rw [← this]; exact ha'
      have e : q = ((r h)⁻¹) ^ N * r a := by
        rw [← ha, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_mul]
      rw [e]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _) (hT a)
  have hfg : (Algebra.adjoin com_109 s).FG := by
    have := Subalgebra.fg_adjoin_finset (R := com_109) hs.toFinset
    rwa [Set.Finite.coe_toFinset] at this
  haveI : Algebra.FiniteType com_109 (Algebra.adjoin com_109 s) := (Subalgebra.fg_iff_finiteType _).1 hfg
  haveI : IsNoetherianRing (Algebra.adjoin com_109 s) := Algebra.FiniteType.isNoetherianRing com_109 _
  haveI : IsNoetherianRing (Algebra.adjoin com_109 s).toSubring := ‹IsNoetherianRing (Algebra.adjoin com_109 s)›
  exact isNoetherianRing_of_ringEquiv (Algebra.adjoin com_109 s).toSubring (RingEquiv.subringCongr key)

open scoped TensorProduct in
theorem integrally_closed_of_etale_1 (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    [Algebra R S] [Algebra.Etale R S] : IsIntegrallyClosed S := by
  let K := FractionRing R
  let M : Submonoid S := Algebra.algebraMapSubmonoid S (nonZeroDivisors R)
  haveI hloc : IsLocalization M (S ⊗[R] K) := inferInstance
  have hM : M ≤ nonZeroDivisors S := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have hreg : IsSMulRegular S a :=
      Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (nonZeroDivisors.ne_zero ha))
    apply one_ne_zero (α := S)
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [Algebra.smul_def, h0, zero_mul, smul_zero]
  haveI : IsDomain (S ⊗[R] K) := IsLocalization.isDomain_of_le_nonZeroDivisors (S ⊗[R] K) hM
  let e := (Algebra.TensorProduct.comm R S K).toRingEquiv
  haveI : IsDomain (K ⊗[R] S) := e.symm.injective.isDomain _
  haveI : Module.Finite K (K ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free K (K ⊗[R] S)
  have hT' : IsField (K ⊗[R] S) := isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K)
  have hT : IsField (S ⊗[R] K) := MulEquiv.isField hT' e.toMulEquiv
  letI : Field (S ⊗[R] K) := hT.toField
  haveI : FaithfulSMul S (S ⊗[R] K) :=
    (faithfulSMul_iff_algebraMap_injective S (S ⊗[R] K)).2 (IsLocalization.injective (S ⊗[R] K) hM)
  haveI : IsFractionRing S (S ⊗[R] K) := IsFractionRing.of_field S (S ⊗[R] K) fun z => by
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj M z
    refine ⟨x, s, ?_⟩
    have hs0 : algebraMap S (S ⊗[R] K) s ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors _ hM (hM s.2)
    rw [eq_div_iff hs0]; exact hs
  have key : ∀ w : S ⊗[R] integralClosure R K, ∃ y : S,
      ((TensorProduct.toIntegralClosure R S K w : integralClosure S (S ⊗[R] K)) : S ⊗[R] K) =
        algebraMap S (S ⊗[R] K) y := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul s c =>
      obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).1 c.2
      refine ⟨a • s, ?_⟩
      show s ⊗ₜ[R] (c : K) = (a • s) ⊗ₜ[R] (1 : K)
      rw [← ha, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add w₁ w₂ h₁ h₂ =>
      obtain ⟨y₁, hy₁⟩ := h₁; obtain ⟨y₂, hy₂⟩ := h₂
      exact ⟨y₁ + y₂, by rw [map_add, Subalgebra.coe_add, hy₁, hy₂, map_add]⟩
  refine (isIntegrallyClosed_iff (S ⊗[R] K)).2 fun {x} hx => ?_
  obtain ⟨w, hw⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S) (B := K)).2 ⟨x, hx⟩
  obtain ⟨y, hy⟩ := key w
  exact ⟨y, by rw [← hy, hw]⟩

open scoped TensorProduct in
theorem etale_polynomial_localization_criterion {O A : Type} [CommRing O] [CommRing A] {ι : Type} [Finite ι] (incl : O →+* A) (y : ι → A)
    (r : A →+* κ) (h : A) (hu : r h ≠ 0)
    (het : ((algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom incl y)).Etale)
    (exists_det_difference_representation : ∀ a, r a = 0 → a ∈ Ideal.map incl (RingHom.ker (r.comp incl)))
    (h_loc_7392 : ∀ o, r (incl o) ≠ 0 → ∃ o', r (incl o) * r (incl o') = 1)
    (hfr : ∀ b : κ, ∃ a a', b = r a / r a') :
    ∀ q : κ, IsIntegral (localized_image_subring r h) q → q ∈ localized_image_subring r h := by
  classical
  let f : MvPolynomial ι O →+* Localization.Away h :=
    (algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom incl y)
  letI : Algebra (MvPolynomial ι O) (Localization.Away h) := f.toAlgebra
  haveI : Algebra.Etale (MvPolynomial ι O) (Localization.Away h) := het
  let 𝔪 : Ideal O := RingHom.ker (r.comp incl)
  have h_mem_2210 : IsField (O ⧸ 𝔪) := by
    refine ⟨⟨0, 1, fun hei_103 => ?_⟩, mul_comm, fun {a} ha => ?_⟩
    · have : (1 : O) ∈ 𝔪 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact hei_103.symm
      rw [RingHom.mem_ker, map_one] at this; exact one_ne_zero this
    · obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective a
      have ho : r (incl o) ≠ 0 := by
        intro h0; apply ha; rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]; exact h0
      obtain ⟨o', ho'⟩ := h_loc_7392 o ho
      refine ⟨Ideal.Quotient.mk 𝔪 o', ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔪), Ideal.Quotient.eq, RingHom.mem_ker]
      simp [ho']
  haveI hmax : 𝔪.IsMaximal := Ideal.Quotient.maximal_of_isField 𝔪 h_mem_2210
  letI : Field (O ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let I₀ : Ideal (MvPolynomial ι O) := Ideal.map MvPolynomial.C 𝔪
  let e₁ := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := ι) 𝔪
  haveI : IsDomain (MvPolynomial ι O ⧸ I₀) := e₁.symm.toRingEquiv.injective.isDomain (e₁.symm.toRingEquiv.toRingHom)
  haveI : UniqueFactorizationMonoid (MvPolynomial ι O ⧸ I₀) :=
    e₁.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let ψ : Localization.Away h →+* κ := IsLocalization.Away.lift h (isUnit_iff_ne_zero.2 hu)
  have hψ : ∀ (a : A) (N : ℕ), ψ (IsLocalization.mk' (Localization.Away h) a
      (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) * r h ^ N = r a := by
    intro a N
    rw [← map_pow, ← IsLocalization.Away.lift_eq (S := Localization.Away h) h (isUnit_iff_ne_zero.2 hu) (h ^ N), ← map_mul,
      IsLocalization.mk'_spec, IsLocalization.Away.lift_eq (S := Localization.Away h)]
  have hfC : ∀ o, f (MvPolynomial.C o) = algebraMap A (Localization.Away h) (incl o) := by
    intro o; simp [f]
  have h_loc_3560 : RingHom.ker ψ = Ideal.map (algebraMap (MvPolynomial ι O) (Localization.Away h)) I₀ := by
    refine le_antisymm (fun s hs => ?_) ?_
    · obtain ⟨a, ⟨_, N, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) s
      have hra : r a = 0 := by
        rw [← hψ a N, RingHom.mem_ker.1 hs, zero_mul]
      have ha := exists_det_difference_representation a hra
      have is_unit_of_matrix_base_change : Ideal.map (algebraMap A (Localization.Away h)) (Ideal.map incl 𝔪) ≤
          Ideal.map (algebraMap (MvPolynomial ι O) (Localization.Away h)) I₀ := by
        rw [Ideal.map_map, Ideal.map_map]
        apply le_of_eq; congr 1
        exact RingHom.ext fun o => (hfC o).symm
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (is_unit_of_matrix_base_change (Ideal.mem_map_of_mem _ ha))
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro o ho
      rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker]
      show ψ (f (MvPolynomial.C o)) = 0
      rw [hfC, IsLocalization.Away.lift_eq (S := Localization.Away h)]
      exact ho
  have hrange : ψ.range = localized_image_subring r h := by
    refine le_antisymm ?_ (fun q hq => ?_)
    · rintro _ ⟨s, rfl⟩
      obtain ⟨a, ⟨_, N, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers h) s
      exact ⟨N, a, by rw [mul_comm]; exact hψ a N⟩
    · obtain ⟨N, a, ha⟩ := hq
      refine ⟨IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h), ?_⟩
      have h1 := hψ a N
      rw [← ha, mul_comm (r h ^ N)] at h1
      exact mul_right_cancel₀ (pow_ne_zero _ hu) h1
  let e : (MvPolynomial ι O ⧸ I₀) ⊗[MvPolynomial ι O] Localization.Away h ≃+* localized_image_subring r h :=
    (Algebra.TensorProduct.comm (MvPolynomial ι O) _ _).toRingEquiv.trans
      (((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization.Away h) I₀).symm.toRingEquiv.trans
        (Ideal.quotEquivOfEq h_loc_3560.symm)).trans
        ((RingHom.quotientKerEquivRange ψ).trans (RingEquiv.subringCongr hrange)))
  letI : Algebra (MvPolynomial ι O ⧸ I₀) (localized_image_subring r h) :=
    (e.toRingHom.comp (algebraMap (MvPolynomial ι O ⧸ I₀) _)).toAlgebra
  haveI : Algebra.Etale (MvPolynomial ι O ⧸ I₀) (localized_image_subring r h) :=
    Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun x => rfl)
  haveI : IsIntegrallyClosed (localized_image_subring r h) := integrally_closed_of_etale_1 (MvPolynomial ι O ⧸ I₀) (localized_image_subring r h)
  haveI : FaithfulSMul (localized_image_subring r h) κ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  haveI : IsFractionRing (localized_image_subring r h) κ := IsFractionRing.of_field _ κ fun z => by
    obtain ⟨a, a', rfl⟩ := hfr z
    exact ⟨⟨r a, 0, a, by simp⟩, ⟨r a', 0, a', by simp⟩, rfl⟩
  intro q hq
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := localized_image_subring r h) (K := κ)).1 hq
  rw [← hw]; exact w.2

theorem nonvanishing_lift_exists {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ}
    (hr : ∀ a, r a = 0 ↔ a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) (a : m.A V ⊤) (ha : a.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤) (hra : r a ≠ 0) :
    ∃ a' : m.A V ⊤, a'.1 ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ ∧ r a * r a' = 1 := by
  obtain ⟨b, hb, hab⟩ := ha
  have h_mem_1614 : ((b : Alg_100) : ℂ) ∈ V := hb.1
  have wed_100 : V.valuation ((b : Alg_100) : ℂ) = 1 := by
    by_contra eva_108
    have hlt : V.valuation ((b : Alg_100) : ℂ) < 1 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 h_mem_1614) eva_108
    apply hra; rw [hr]
    exact Ideal.subset_span ⟨b, hlt, hab.symm⟩
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    rintro rfl; simp at wed_100
  have hiV : ((b⁻¹ : Alg_100) : ℂ) ∈ V := by
    rw [← V.valuation_le_one_iff]
    have e : ((b⁻¹ : Alg_100) : ℂ) = ((b : Alg_100) : ℂ)⁻¹ := by simp
    rw [e, map_inv₀, wed_100, inv_one]
  have hmem : algebraMap Alg_100 T.R b⁻¹ ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ := ⟨b⁻¹, ⟨hiV, by simp⟩, rfl⟩
  refine ⟨⟨_, Subring.subset_closure (Or.inl hmem)⟩, hmem, ?_⟩
  rw [← map_mul]
  have e : a * ⟨_, Subring.subset_closure (Or.inl hmem)⟩ = 1 := Subtype.ext (by
    show a.1 * algebraMap Alg_100 T.R b⁻¹ = 1
    rw [← hab, ← map_mul, mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear, map_one])
  rw [e, map_one]

def valuation_integrality_condition : Prop := holds_in_bounded_towers fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = transfer_derivation_bounds m c I → r h ≠ 0 →
  ∀ q : κ, IsIntegral (localized_image_subring r h) q → q ∈ localized_image_subring r h

theorem matrix_descent_of_integrality (H : valuation_integrality_condition) : matrix_descent_1 := by
  intro T m m' V p κ κ' _ _ r r' hG hG' hR hR' c hc I h hh b hb
  exact fraction_representation_bound_1 r h (fun hu => subring_localization_criterion (T.algebraic_relation_of_cofinite_specializations V ⊤) m.z r h hu (nonvanishing_lift_exists hR.1))
    (H T m m' V p κ κ' r r' hG hG' hR hR' c hc I h hh) hR.2 b hb

theorem integral_integer_criterion_3 : valuation_integrality_condition := by
  intro T m m' V p κ κ' _ _ r r' hG hG' hR hR' c hc I h h_loc_12741 hu
  obtain ⟨-, K, π, s, -, h_loc_21843⟩ := hG
  have l : T.algebraic_relation_of_cofinite_specializations V ⊤ ≤ m.A V ⊤ := fun x hx => Subring.subset_closure (Or.inl hx)
  have het := h_loc_21843.exists_unique_adic_variable_lift ⊤ le_top c hc I h l (fun b => projective_filtration_family m V (I b)) (by rw [h_loc_12741]; rfl) (fun b => rfl)
  refine etale_polynomial_localization_criterion (Subring.inclusion l) (fun b => projective_filtration_family m V (I b)) r h hu het ?_ ?_ hR.2
  · intro a ha
    have commuting_matrix_polynomial_relation : a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := (hR.1 a).1 ha
    refine (Ideal.span_le.2 ?_) commuting_matrix_polynomial_relation
    rintro g ⟨b, hb, hgb⟩
    have h_mem_1614 : ((b : Alg_100) : ℂ) ∈ V := (V.valuation_le_one_iff _).1 hb.le
    have hmem : algebraMap Alg_100 T.R b ∈ T.algebraic_relation_of_cofinite_specializations V ⊤ := ⟨b, ⟨h_mem_1614, by simp⟩, rfl⟩
    have hg : g = Subring.inclusion l ⟨_, hmem⟩ := Subtype.ext hgb
    have hg0 : r g = 0 := (hR.1 g).2 (Ideal.subset_span ⟨b, hb, hgb⟩)
    show g ∈ Ideal.map (Subring.inclusion l) (RingHom.ker (r.comp (Subring.inclusion l)))
    rw [hg]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker, RingHom.comp_apply, ← hg]
    exact hg0
  · intro o ho
    obtain ⟨a', ha', he⟩ := nonvanishing_lift_exists hR.1 (Subring.inclusion l o) o.2 ho
    have e : Subring.inclusion l ⟨a'.1, ha'⟩ = a' := Subtype.ext rfl
    exact ⟨⟨a'.1, ha'⟩, by rw [e]; exact he⟩

theorem matrix_descent_of_analytic_polynomial : matrix_descent_1 := matrix_descent_of_integrality integral_integer_criterion_3

end finite_scale_index.IntegralValuations
