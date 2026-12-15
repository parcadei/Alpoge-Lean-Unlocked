module
public import P.ExistsAnalyticInverseAdd_M69194

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

variable {k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field k] [Field L] [Algebra k L] [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]

section Construction

variable {A : Subring L} (ρ : A →+* ArithmeticCompatibility)

def valuation_subring_carrier : Subring L where
  carrier := {f | ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A}
  mul_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, mem_bot_of_is_algebraic⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : f * g * ((b * c : A) : L) = (f * b) * (g * c) := by push_cast; ring
    rw [e]
    exact mul_mem hfb mem_bot_of_is_algebraic
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, mem_bot_of_is_algebraic⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : (f + g) * ((b * c : A) : L) = (f * b) * c + (g * c) * b := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem hfb c.2) (mul_mem mem_bot_of_is_algebraic b.2)
  zero_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨b, hb, hfb⟩
    exact ⟨b, hb, by rw [neg_mul]; exact neg_mem hfb⟩

theorem mem_localization_iff {f : L} : f ∈ valuation_subring_carrier ρ ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A :=
  Iff.rfl

def arithmetic_compatibility_1 (f : valuation_subring_carrier ρ) : ArithmeticCompatibility :=
  ρ ⟨f * (mem_localization_iff ρ |>.1 f.2).choose, (mem_localization_iff ρ |>.1 f.2).choose_spec.2⟩ /
    ρ (mem_localization_iff ρ |>.1 f.2).choose

theorem extend_eq_div (f : valuation_subring_carrier ρ) (b : A) (hb : ρ b ≠ 0) (h : (f : L) * b ∈ A) :
    arithmetic_compatibility_1 ρ f = ρ ⟨f * b, h⟩ / ρ b := by
  obtain ⟨hb₀, h₀⟩ := (mem_localization_iff ρ |>.1 f.2).choose_spec
  set b₀ := (mem_localization_iff ρ |>.1 f.2).choose
  have e : (⟨f * b₀, h₀⟩ : A) * b = ⟨f * b, h⟩ * b₀ := Subtype.ext (by push_cast; ring)
  have e' := congrArg ρ e
  rw [map_mul, map_mul] at e'
  rw [arithmetic_compatibility_1, div_eq_div_iff hb₀ hb, e']

def valuation_ring_hom : valuation_subring_carrier ρ →+* ArithmeticCompatibility where
  toFun := arithmetic_compatibility_1 ρ
  map_one' := by
    rw [extend_eq_div ρ 1 1 (by simp) (by simp)]
    have e : (⟨((1 : valuation_subring_carrier ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 1 := Subtype.ext (by simp)
    rw [e, map_one, div_one]
  map_mul' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (mem_localization_iff ρ).1 f.2
    obtain ⟨c, hc, mem_bot_of_is_algebraic⟩ := (mem_localization_iff ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f * g : valuation_subring_carrier ρ) : L) * ((b * c : A) : L) = (f * b) * (g * c) := by
      push_cast; ring
    have hm : ((f * g : valuation_subring_carrier ρ) : L) * ((b * c : A) : L) ∈ A := e ▸ mul_mem hfb mem_bot_of_is_algebraic
    rw [extend_eq_div ρ _ _ hbc hm, extend_eq_div ρ f b hb hfb, extend_eq_div ρ g c hc mem_bot_of_is_algebraic,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * ⟨_, mem_bot_of_is_algebraic⟩ from Subtype.ext e, map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [extend_eq_div ρ 0 1 (by simp) (by simp)]
    have e : (⟨((0 : valuation_subring_carrier ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 0 := Subtype.ext (by simp)
    rw [e, map_zero, zero_div]
  map_add' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (mem_localization_iff ρ).1 f.2
    obtain ⟨c, hc, mem_bot_of_is_algebraic⟩ := (mem_localization_iff ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f + g : valuation_subring_carrier ρ) : L) * ((b * c : A) : L) = (f * b) * c + b * (g * c) := by
      push_cast; ring
    have hm : ((f + g : valuation_subring_carrier ρ) : L) * ((b * c : A) : L) ∈ A :=
      e ▸ add_mem (mul_mem hfb c.2) (mul_mem b.2 mem_bot_of_is_algebraic)
    rw [extend_eq_div ρ _ _ hbc hm, extend_eq_div ρ f b hb hfb, extend_eq_div ρ g c hc mem_bot_of_is_algebraic,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * c + b * ⟨_, mem_bot_of_is_algebraic⟩ from Subtype.ext e, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ hb hc]

end Construction

theorem valuation_reduction_compatibility (V : ValuationSubring k) (r : V →+* analytic_growth_bound_of_local_estimates) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) (A : Subring L) (ρ : A →+* ArithmeticCompatibility)
    (h_le_2823 : ∀ a : V, algebraMap k L a ∈ A) (hρ : ∀ a : V, ρ ⟨algebraMap k L a, h_le_2823 a⟩ = algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (r a))
    (hL : ∀ f : L, f ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ f = algebraMap k L c * a / b)
    (h_ne_zero_1086 : ∀ g : ArithmeticCompatibility, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b) :
    ∃ R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility, R.base_valuation_subring = V ∧ (∀ a : V, R.constant_growth_data a = r a) ∧
      ∀ a : A, (a : L) ∈ R.W ∧ R.exists_surjective_residue_map_1 a = ρ a := by
  classical
  have eventually_map_ne_zero : ∀ {b : A}, ρ b ≠ 0 → (b : L) ≠ 0 := fun {b} hb h => hb (by
    rw [show b = 0 from Subtype.ext h, map_zero])
  let W : ValuationSubring L :=
    { toSubring := valuation_subring_carrier ρ
      mem_or_inv_mem' := by
        intro f
        by_cases hf : f = 0
        · left
          rw [hf]
          exact (valuation_subring_carrier ρ).zero_mem
        obtain ⟨c, a, b, ha, hb, rfl⟩ := hL f hf
        have hc0 : c ≠ 0 := by rintro rfl; simp at hf
        rcases V.mem_or_inv_mem c with hc | hc
        · left
          refine ⟨b, hb, ?_⟩
          have e : algebraMap k L c * a / b * b = algebraMap k L ((⟨c, hc⟩ : V) : k) * a := by
            rw [div_mul_cancel₀ _ (eventually_map_ne_zero hb)]
          rw [e]
          exact mul_mem (h_le_2823 _) a.2
        · right
          refine ⟨a, ha, ?_⟩
          have e : (algebraMap k L c * a / b)⁻¹ * a = algebraMap k L ((⟨c⁻¹, hc⟩ : V) : k) * b := by
            have := eventually_map_ne_zero ha
            have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
            simp only [map_inv₀]
            field_simp
          rw [e]
          exact mul_mem (h_le_2823 _) b.2 }
  have h_mem_1344 : ∀ {f : L}, f ∈ W ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A := Iff.rfl
  have h_le_2487 : W.comap (algebraMap k L) = V := by
    ext c
    rw [ValuationSubring.mem_comap]
    constructor
    · rintro ⟨b, hb, hcb⟩
      by_contra hc
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_mem V)
      have hci : c⁻¹ ∈ V := (V.mem_or_inv_mem c).resolve_left hc
      have hr0 : r ⟨c⁻¹, hci⟩ = 0 := (hr₀ _).2 ((V.valuation.one_lt_val_iff hc0).1
        (lt_of_not_ge (fun h => hc ((V.valuation_le_one_iff c).1 h))))
      apply hb
      have e : b = (⟨algebraMap k L ((⟨c⁻¹, hci⟩ : V) : k), h_le_2823 _⟩ : A) * ⟨_, hcb⟩ := Subtype.ext (by
        have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
        simp only [Subring.coe_mul, map_inv₀]
        field_simp)
      rw [e, map_mul, hρ, hr0, map_zero, zero_mul]
    · intro hc
      exact ⟨1, by simp, by simpa using h_le_2823 ⟨c, hc⟩⟩
  have h_loc_21556 : ∀ (a : A) (h : (a : L) ∈ W), valuation_ring_hom ρ ⟨a, h⟩ = ρ a := by
    intro a h
    change arithmetic_compatibility_1 ρ ⟨a, h⟩ = ρ a
    rw [extend_eq_div ρ _ 1 (by simp) (by simp), map_one, div_one]
    congr 1
    exact Subtype.ext (by simp)
  let R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility :=
    { W := W
      prime_power_coordinate_hom := valuation_ring_hom ρ
      integer_to_subring := r.comp (ValuationSubring.inclusion _ _ h_le_2487.le)
      surjective_of_det_one := by
        intro g
        obtain ⟨a, b, hb, rfl⟩ := h_ne_zero_1086 g
        have hm : (a : L) / b * b ∈ A := by rw [div_mul_cancel₀ _ (eventually_map_ne_zero hb)]; exact a.2
        refine ⟨⟨(a : L) / b, b, hb, hm⟩, ?_⟩
        change arithmetic_compatibility_1 ρ ⟨(a : L) / b, b, hb, hm⟩ = _
        rw [extend_eq_div ρ _ b hb hm]
        congr 2
        exact Subtype.ext (div_mul_cancel₀ _ (eventually_map_ne_zero hb))
      valuation_compatibility_1 := by
        intro f
        rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        constructor
        · intro h hu
          exact (hu.map (valuation_ring_hom ρ)).ne_zero h
        · intro hu
          by_contra h
          obtain ⟨b, hb, hfb⟩ := (h_mem_1344).1 f.2
          change arithmetic_compatibility_1 ρ f ≠ 0 at h
          rw [extend_eq_div ρ f b hb hfb] at h
          have ha : ρ ⟨_, hfb⟩ ≠ 0 := fun h' => h (by rw [h', zero_div])
          have eq_zero_of_rat_mul_integral : (f : L) ≠ 0 := fun h' => ha (by
            rw [show (⟨_, hfb⟩ : A) = 0 from Subtype.ext (by simp [h']), map_zero])
          have hinv : (f : L)⁻¹ ∈ W := ⟨⟨_, hfb⟩, ha, by
            rw [show (f : L)⁻¹ * (((⟨_, hfb⟩ : A)) : L) = b by
              simp only; rw [← mul_assoc, inv_mul_cancel₀ eq_zero_of_rat_mul_integral, one_mul]]
            exact b.2⟩
          exact hu (isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ eq_zero_of_rat_mul_integral)⟩)
      intermediate_field_compatibility_2 := by
        intro y
        obtain ⟨x, rfl⟩ := hr y
        exact ⟨⟨x, h_le_2487.ge x.2⟩, rfl⟩
      valuation_compatibility_eq := by
        intro a
        change valuation_ring_hom ρ ⟨_, _⟩ = algebraMap analytic_growth_bound_of_local_estimates ArithmeticCompatibility (r ⟨a, _⟩)
        rw [← hρ ⟨a, h_le_2487.le a.2⟩]
        exact h_loc_21556 ⟨_, h_le_2823 ⟨a, h_le_2487.le a.2⟩⟩ _ }
  refine ⟨R, h_le_2487, fun a => ?_, fun a => ?_⟩
  · have h : (a : k) ∈ R.base_valuation_subring := h_le_2487.ge a.2
    exact ResidueFieldSpecialization.constant_growth_eq_integer_map (R := R) ⟨(a : k), h⟩
  · have h : (a : L) ∈ R.W := ⟨1, by simp, by simp⟩
    refine ⟨h, ?_⟩
    rw [show (a : L) = ((⟨a, h⟩ : R.W) : L) from rfl, ResidueFieldSpecialization.residue_factorization_eq_coordinate_hom]
    exact h_loc_21556 a h

end w_arith.scalar_extension_condition_1
