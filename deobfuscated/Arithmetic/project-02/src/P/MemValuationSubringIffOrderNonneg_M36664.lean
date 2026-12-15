import P.OrderAlgebraMapEqZero_M26786

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem coeff_zero_mul_of_nonnegative {x y : k⸨X⸩} (hx : 0 ≤ x.order) (hy : 0 ≤ y.order) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have h1 := HahnSeries.coeff_mul_order_add_order x y
    rwa [← h, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, show x.order = 0 by omega,
      show y.order = 0 by omega] at h1
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [HahnSeries.coeff_eq_zero_of_lt_order (HahnSeries.order_mul hx0 hy0 ▸ h)]
  rcases show 0 < x.order ∨ 0 < y.order by omega with h | h <;> simp [HahnSeries.coeff_eq_zero_of_lt_order h]

def valuation_subring_of_subalgebra (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K := (exists_valuation_subring_of_order j).choose

theorem mem_valuation_subring_iff_order_nonneg {j : K →ₐ[k] k⸨X⸩} {y : K} : y ∈ valuation_subring_of_subalgebra j ↔ 0 ≤ (j y).order :=
  (exists_valuation_subring_of_order j).choose_spec y

def constant_coeff_hom (j : K →ₐ[k] k⸨X⸩) : valuation_subring_of_subalgebra j →+* k where
  toFun y := (j y).coeff 0
  map_one' := by simp
  map_mul' a b := by simpa using coeff_zero_mul_of_nonnegative (mem_valuation_subring_iff_order_nonneg.1 a.2) (mem_valuation_subring_iff_order_nonneg.1 b.2)
  map_zero' := by simp
  map_add' a b := by simp

@[simp] theorem residue_eq_constant_coeff (j : K →ₐ[k] k⸨X⸩) (y : valuation_subring_of_subalgebra j) : constant_coeff_hom j y = (j y).coeff 0 := rfl

theorem constant_mem_valuation_subring_and_coeff (j : K →ₐ[k] k⸨X⸩) (a : k) :
    algebraMap k K a ∈ valuation_subring_of_subalgebra j ∧ (j (algebraMap k K a)).coeff 0 = a :=
  ⟨mem_valuation_subring_iff_order_nonneg.2 (order_algebra_map_eq_zero j a).ge, by rw [j.commutes, algebra_map_eq_single_zero_3, HahnSeries.coeff_single_same]⟩

theorem order_pos_iff_coeff_zero {y : k⸨X⸩} (h : 0 ≤ y.order) : 0 < y.order ↔ y ≠ 0 ∧ y.coeff 0 = 0 :=
  ⟨fun h' => ⟨fun h0 => by simp [h0] at h', HahnSeries.coeff_eq_zero_of_lt_order h'⟩,
    fun h' => h.lt_of_ne fun h0 => h'.1 (HahnSeries.coeff_order_eq_zero.1 (h0 ▸ h'.2))⟩

theorem local_order_bound_of_unit (j : K →ₐ[k] k⸨X⸩) (R : Subring K) {s u : K} (hR : ∀ f ∈ R, 0 ≤ (j f).order)
    (h_loc_19293 : ∀ y : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ y = a / b) (hs : 0 < (j s).order) (hu : u ∈ R)
    (hu0 : (j u).coeff 0 ≠ 0) (height_ratio_le : ∀ f ∈ R, (j f).coeff 0 = 0 → u * f / s ∈ R) {y : K} (hy : 0 ≤ (j y).order) :
    ∃ a ∈ R, ∃ b ∈ R, (j b).coeff 0 ≠ 0 ∧ y = a / b := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, R.zero_mem, 1, R.one_mem, by simp, by simp⟩
  obtain ⟨a, ha, b, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := h_loc_19293 y
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hu1 : u ≠ 0 := fun h => by simp [h] at hu0
  have huo : (j u).order = 0 := (HahnSeries.order_le_of_coeff_ne_zero hu0).antisymm (hR u hu)
  induction hn : (j b).order.toNat using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases h : (j b).coeff 0 = 0
    · have hpos := (order_pos_iff_coeff_zero (hR b hb)).2 ⟨(map_ne_zero j).2 analytic_polynomial_condition_of_special_linear, h⟩
      have ha' : (j a).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
        rw [← (eq_div_iff analytic_polynomial_condition_of_special_linear).1 hab, order_map_mul_2 j hy0 analytic_polynomial_condition_of_special_linear]
        omega
      have hlt : (j (u * b / s)).order = (j b).order - (j s).order := by
        rw [div_eq_mul_inv, order_map_mul_2 j (mul_ne_zero hu1 analytic_polynomial_condition_of_special_linear) (inv_ne_zero hs0), order_map_mul_2 j hu1 analytic_polynomial_condition_of_special_linear,
          order_inv_eq_neg_order, huo, zero_add, sub_eq_add_neg]
      exact ih _ (by omega) _ (height_ratio_le a ha ha') _ (height_ratio_le b hb h) (div_ne_zero (mul_ne_zero hu1 analytic_polynomial_condition_of_special_linear) hs0)
        (by rw [hab]; field_simp) rfl
    · exact ⟨a, ha, b, hb, h, hab⟩

theorem order_eq_of_unit_multiplier_1 {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h : has_unit_multiplier μ Φ) (y : k⸨X⸩) : (Φ y).order = y.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨h1, h2⟩ := h y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  exact (HahnSeries.order_le_of_coeff_ne_zero (h2 ▸ mul_ne_zero (Units.ne_zero _)
    (HahnSeries.coeff_order_eq_zero.not.2 hy))).antisymm (not_lt.1 fun hlt =>
      (map_ne_zero Φ).2 hy (HahnSeries.coeff_order_eq_zero.1 (h1 _ hlt)))

theorem map_laurent_constant_coeff {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h : has_unit_multiplier μ Φ) {y : k⸨X⸩} (hy : 0 ≤ y.order) :
    (Φ y).coeff 0 = y.coeff 0 := by
  simpa using (h 0 y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (hm.trans_le hy)).2

end w_arith.PolynomialLinearAlgebra_1.Field
