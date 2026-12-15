module
public import P.Value_M15303
public import P.ResidueCongrMul_M92984

@[expose] public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin
open Polynomial IntermediateField Corollaries_1.Curves_1

namespace has_ideal_factorization_1

theorem map_103 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
    (a b : A) (F : ℚ[X][X]) : φ (aevalAeval a b F) = aevalAeval (φ a) (φ b) F := by
  have : φ.comp (aevalAeval a b) = aevalAeval (φ a) (φ b) := algHom_ext' (by ext; simp) (by simp)
  exact congrArg (fun ψ : ℚ[X][X] →ₐ[ℚ] B => ψ F) this

theorem eval_two_eq_iterated_aeval {A : Type*} [CommRing A] [Algebra ℚ A] (a b : A) (F : ℚ[X][X]) :
    F.eval₂ (aeval a : ℚ[X] →ₐ[ℚ] A).toRingHom b = aevalAeval a b F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq]
  | monomial n p => simp [eval₂_monomial]

theorem constant_coeff_shifted_eval (x₀ : ℚ) (s : PowerSeries ℚ) (F : ℚ[X][X]) :
    PowerSeries.constantCoeff (aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F) =
      F.evalEval x₀ (PowerSeries.constantCoeff s) := by
  have h := map_103 (PowerSeries.constantCoeff (R := ℚ)).toRatAlgHom (PowerSeries.C x₀ + PowerSeries.X) s F
  simp only [RingHom.toRatAlgHom_apply] at h
  rw [h, coe_aevalAeval_eq_evalEval]
  simp

theorem exists_power_series_solution {P : ℚ[X][X]} (hP : P.Monic) {x₀ y₀ : ℚ} (h0 : P.evalEval x₀ y₀ = 0)
    (h1 : (derivative P).evalEval x₀ y₀ ≠ 0) : ∃ s : PowerSeries ℚ, PowerSeries.constantCoeff s = y₀ ∧
      aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s P = 0 := by
  set g : ℚ[X] →+* PowerSeries ℚ := (aeval (PowerSeries.C x₀ + PowerSeries.X) : ℚ[X] →ₐ[ℚ] _).toRingHom
  have he : ∀ (F : ℚ[X][X]) (s : PowerSeries ℚ), (F.map g).eval s = aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F :=
    fun F s => by rw [eval_map, eval_two_eq_iterated_aeval]
  obtain ⟨a, ha, hmem⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) (P.map g) (hP.map g)
    (PowerSeries.C y₀) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, he, constant_coeff_shifted_eval]
      simpa using h0) (by
      refine IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.mpr ?_)
      rw [derivative_map, he, constant_coeff_shifted_eval]
      exact isUnit_iff_ne_zero.mpr (by simpa using h1))
  refine ⟨a, ?_, by rw [← he]; exact ha⟩
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub] at hmem
  simpa [sub_eq_zero] using hmem

theorem exists_local_analytic_coefficient (x₀ y₀ : ℚ) (F : ℚ[X][X]) : ∃ A B : ℚ[X][X],
    F = C (C (F.evalEval x₀ y₀)) + C (X - C x₀) * A + (X - C (C y₀)) * B := by
  obtain ⟨B, hB⟩ := X_sub_C_dvd_sub_C_eval (a := C y₀) (p := F)
  obtain ⟨A, hA⟩ := X_sub_C_dvd_sub_C_eval (a := x₀) (p := F.eval (C y₀))
  refine ⟨C A, B, ?_⟩
  have hA' := congrArg C hA
  rw [map_sub, map_mul] at hA'
  change F = C (C (eval x₀ (eval (C y₀) F))) + _ + _
  linear_combination hB + hA'

theorem exists_local_linear_decomposition {P : ℚ[X][X]} {x₀ y₀ : ℚ} (h0 : P.evalEval x₀ y₀ = 0)
    (h1 : (derivative P).evalEval x₀ y₀ ≠ 0) :
    ∃ A B : ℚ[X][X], P = C (X - C x₀) * A + (X - C (C y₀)) * B ∧ B.evalEval x₀ y₀ ≠ 0 := by
  obtain ⟨A, B, h⟩ := exists_local_analytic_coefficient x₀ y₀ P
  rw [h0, map_zero, map_zero, zero_add] at h
  refine ⟨A, B, h, ?_⟩
  have hd : (derivative P).evalEval x₀ y₀ = B.evalEval x₀ y₀ := by
    rw [h]
    rw [← coe_aevalAeval_eq_evalEval]
    simp [derivative_mul]
  rwa [← hd]

theorem series_order_zero_of_eval_ne_zero {x₀ y₀ : ℚ} {s : PowerSeries ℚ} (hs : PowerSeries.constantCoeff s = y₀) {F : ℚ[X][X]}
    (hF : F.evalEval x₀ y₀ ≠ 0) : (aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F).order = 0 := by
  refine PowerSeries.order_zero_of_isUnit (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_))
  rwa [constant_coeff_shifted_eval, hs]

section subfield_valuation_condition_1
variable {K : Type} [Field K] [Algebra ℚ K] {P EventuallyRingHom subgroup_coefficient_ring : ℚ[X][X]} {x₀ y₀ : ℚ} {s : PowerSeries ℚ} {x y : K}

theorem exists_upper_triangular_factor (hs : PowerSeries.constantCoeff s = y₀)
    (hsP : aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s P = 0) (hP : aevalAeval x y P = 0)
    (hAB : P = C (X - C x₀) * EventuallyRingHom + (X - C (C y₀)) * subgroup_coefficient_ring) (hB : subgroup_coefficient_ring.evalEval x₀ y₀ ≠ 0) :
    ∀ (N : ℕ) (F : ℚ[X][X]), (aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F).order = N →
      ∃ (k : ℕ) (G H : ℚ[X][X]), G.evalEval x₀ y₀ ≠ 0 ∧ H.evalEval x₀ y₀ ≠ 0 ∧
        aevalAeval x y F * aevalAeval x y H = (x - algebraMap ℚ K x₀) ^ k * aevalAeval x y G := by
  intro N
  induction N with
  | zero =>
    intro F hF
    refine ⟨0, F, 1, ?_, by simp, by simp⟩
    have h := (PowerSeries.order_eq_nat.mp hF).1
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, constant_coeff_shifted_eval, hs] at h
  | succ N ih =>
    intro F hF
    by_cases hF0 : F.evalEval x₀ y₀ ≠ 0
    · exact ⟨0, F, 1, hF0, by simp, by simp⟩
    push Not at hF0
    obtain ⟨A, B, hAB'⟩ := exists_local_analytic_coefficient x₀ y₀ F
    rw [hF0, map_zero, map_zero, zero_add] at hAB'
    obtain ⟨F', hF'⟩ : ∃ F', F' = A * subgroup_coefficient_ring - EventuallyRingHom * B := ⟨_, rfl⟩
    have key : F * subgroup_coefficient_ring = C (X - C x₀) * F' + P * B := by
      rw [hF']
      linear_combination subgroup_coefficient_ring * hAB' - B * hAB
    have hσ := congrArg (aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s) key
    have hX : PowerSeries.C x₀ + PowerSeries.X - algebraMap ℚ (PowerSeries ℚ) x₀ = PowerSeries.X := by
      simp [PowerSeries.algebraMap_eq]
    simp only [map_add, map_mul, hsP, zero_mul, add_zero, aevalAeval_C, map_sub, aeval_X, aeval_C, hX] at hσ
    have ho := congrArg PowerSeries.order hσ
    rw [PowerSeries.order_mul, PowerSeries.order_mul, hF, series_order_zero_of_eval_ne_zero hs hB, PowerSeries.order_X] at ho
    obtain ⟨k, G, H, hG, hH, hk⟩ := ih F' (by
      cases h : (aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F').order with
      | top => rw [h] at ho; simp at ho
      | coe n =>
        rw [h] at ho
        norm_cast at ho ⊢
        omega)
    have exi_115 := congrArg (aevalAeval x y) key
    simp only [map_add, map_mul, hP, zero_mul, add_zero, aevalAeval_C, map_sub, aeval_X, aeval_C] at exi_115
    refine ⟨k + 1, G, subgroup_coefficient_ring * H, hG, ?_, ?_⟩
    · rw [evalEval_mul]
      exact mul_ne_zero hB hH
    · rw [map_mul]
      linear_combination aevalAeval x y H * exi_115 + (x - algebraMap ℚ K x₀) * hk
end subfield_valuation_condition_1

section Expansion
variable {K : Type} [Field K] [Algebra ℚ K]

theorem transcendental_shifted_series (x₀ : ℚ) :
    Transcendental ℚ (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C x₀ + PowerSeries.X)) := by
  rintro ⟨p, hp, h⟩
  have hc : aeval (PowerSeries.C x₀ + PowerSeries.X : PowerSeries ℚ) p =
      ((p.comp (C x₀ + X) : ℚ[X]) : PowerSeries ℚ) := by
    have e := aeval_algHom_apply (Polynomial.coeToPowerSeries.ringHom (R := ℚ)).toRatAlgHom (C x₀ + X) p
    simp only [RingHom.toRatAlgHom_apply, coeToPowerSeries.ringHom_apply, coe_add, coe_C, coe_X] at e
    rw [e, comp_eq_aeval]
  rw [← RingHom.toRatAlgHom_apply, aeval_algHom_apply, RingHom.toRatAlgHom_apply,
    map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, hc, Polynomial.coe_eq_zero_iff, comp_eq_zero_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact hp h
  · have := congrArg natDegree h
    rw [natDegree_C, natDegree_add_eq_right_of_natDegree_lt (by simp), natDegree_X] at this
    exact one_ne_zero this

theorem exists_subset_shift_of_norm_le (x : K) (hx : Transcendental ℚ x) (x₀ : ℚ) : ∃ φ : ℚ⟮x⟯ →+* LaurentSeries ℚ, ∀ g : ℚ[X],
    φ (FieldAdjunction_1.eval_adjoin_simple x g) = aeval (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C x₀ + PowerSeries.X)) g := by
  let ι : ℚ[X] →+* ℚ⟮x⟯ := FieldAdjunction_1.eval_adjoin_simple x
  let _ : Algebra ℚ[X] ℚ⟮x⟯ := ι.toAlgebra
  have hι : ∀ p : ℚ[X], ((ι p : ℚ⟮x⟯) : K) = aeval x p := fun p =>
    FieldAdjunction_1.coe_adjoin_polynomial x p
  have hinj : Function.Injective ι := by
    intro p p' h
    exact (transcendental_iff_injective.1 hx) (by simpa [hι] using congrArg Subtype.val h)
  have : FaithfulSMul ℚ[X] ℚ⟮x⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsFractionRing ℚ[X] ℚ⟮x⟯ := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℚ) (α := x) z.1).1 z.2
    exact ⟨r, s, Subtype.ext (by simp [RingHom.algebraMap_toAlgebra, hι, hrs])⟩
  have hg : Function.Injective (aeval (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C x₀ + PowerSeries.X)) :
      ℚ[X] →ₐ[ℚ] LaurentSeries ℚ).toRingHom :=
    transcendental_iff_injective.1 (transcendental_shifted_series x₀)
  exact ⟨IsFractionRing.lift hg, fun g => IsFractionRing.lift_algebraMap hg g⟩

theorem analytic_bidisc_bound {P : ℚ[X][X]} {x y : K} (h : IntegralProjectiveFamily P x y) {x₀ : ℚ} {s : PowerSeries ℚ}
    (hsP : aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s P = 0) : ∃ ι : K →ₐ[ℚ] LaurentSeries ℚ,
      ∀ F : ℚ[X][X], ι (aevalAeval x y F) =
        HahnSeries.ofPowerSeries ℤ ℚ (aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F) := by
  obtain ⟨φ, hφ⟩ := exists_subset_shift_of_norm_le x h.transcendental x₀
  let o := (HahnSeries.ofPowerSeries ℤ ℚ).toRatAlgHom
  have hcomp : φ.comp (FieldAdjunction_1.eval_adjoin_simple x) =
      (aeval (o (PowerSeries.C x₀ + PowerSeries.X)) : ℚ[X] →ₐ[ℚ] _).toRingHom :=
    RingHom.ext fun g => hφ g
  have hz : (P.map (FieldAdjunction_1.eval_adjoin_simple x)).eval₂ φ (o s) = 0 := by
    rw [eval₂_map, hcomp, eval_two_eq_iterated_aeval, ← map_103, hsP, map_zero]
  have hm := FieldAdjunction_1.minpoly_eval_eq_zero h _ _ hz
  refine ⟨(FieldAdjunction_1.exists_countable_compatible_extension h _ _ hm).toRatAlgHom, fun F => ?_⟩
  have hx : (FieldAdjunction_1.exists_countable_compatible_extension h _ _ hm).toRatAlgHom x = o (PowerSeries.C x₀ + PowerSeries.X) := by
    have e := FieldAdjunction_1.extension_algebra_map h φ (o s) hm (AdjoinSimple.gen ℚ x)
    rw [AdjoinSimple.algebraMap_gen] at e
    have e' := hφ X
    rw [show FieldAdjunction_1.eval_adjoin_simple x X = AdjoinSimple.gen ℚ x by simp [FieldAdjunction_1.eval_adjoin_simple], aeval_X] at e'
    rw [RingHom.toRatAlgHom_apply, e, e']
    rfl
  have hy : (FieldAdjunction_1.exists_countable_compatible_extension h _ _ hm).toRatAlgHom y = o s := by
    rw [RingHom.toRatAlgHom_apply, FieldAdjunction_1.extension_apply_generator]
  rw [map_103, hx, hy, ← map_103]
  rfl
end Expansion

section Laurent

theorem hahn_coeff_zero_of_power_series (f : PowerSeries ℚ) :
    (HahnSeries.ofPowerSeries ℤ ℚ f).coeff 0 = PowerSeries.constantCoeff f := by
  simpa using HahnSeries.ofPowerSeries_apply_coeff f 0

theorem power_series_order_nonneg (f : PowerSeries ℚ) : 0 ≤ (HahnSeries.ofPowerSeries ℤ ℚ f).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, rfl⟩
  exact absurd hj (by simp)

theorem power_series_order_zero_of_constant_ne_zero {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ ℚ f).orderTop = 0 := by
  refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero ?_) (power_series_order_nonneg f)
  rwa [hahn_coeff_zero_of_power_series]

theorem positive_order_of_constant_coeff_zero {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f = 0) :
    0 < (HahnSeries.ofPowerSeries ℤ ℚ f).orderTop :=
  lt_of_le_of_ne (power_series_order_nonneg f) (HahnSeries.orderTop_ne_of_coeff_eq_zero (by rwa [hahn_coeff_zero_of_power_series])).symm

theorem integral_series_zero_of_constant_zero {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f = 0)
    (ha : IsIntegral ℚ (HahnSeries.ofPowerSeries ℤ ℚ f)) : HahnSeries.ofPowerSeries ℤ ℚ f = 0 := by
  by_contra eva_108
  set p := minpoly ℚ (HahnSeries.ofPowerSeries ℤ ℚ f)
  have h0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero ha eva_108
  have hr : aeval (HahnSeries.ofPowerSeries ℤ ℚ f) p = 0 := minpoly.aeval ℚ _
  rw [← RingHom.toRatAlgHom_apply, aeval_algHom_apply, RingHom.toRatAlgHom_apply,
    map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] at hr
  have hc := congrArg (PowerSeries.constantCoeff (R := ℚ)).toRatAlgHom hr
  rw [← aeval_algHom_apply, RingHom.toRatAlgHom_apply, hf, map_zero, ← coeff_zero_eq_aeval_zero] at hc
  exact h0 hc

theorem integral_laurent_series_constant {s : LaurentSeries ℚ} (hs : IsIntegral ℚ s) :
    ∃ c : ℚ, s = algebraMap ℚ (LaurentSeries ℚ) c := by
  have hC : ∀ c : ℚ, HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C c) = algebraMap ℚ (LaurentSeries ℚ) c := fun c => by
    rw [← RingHom.toRatAlgHom_apply, ← AlgHom.commutes (HahnSeries.ofPowerSeries ℤ ℚ).toRatAlgHom c,
      PowerSeries.algebraMap_eq]
  by_cases hs0 : s = 0
  · exact ⟨0, by simp [hs0]⟩
  have hpp : PowerSeries.constantCoeff s.powerSeriesPart ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using (HahnSeries.coeff_order_eq_zero.not).mpr hs0
  rcases le_or_gt 0 s.order with hm | hm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm
    have e := LaurentSeries.X_order_mul_powerSeriesPart (n := n) hn.symm
    set f := PowerSeries.X ^ n * s.powerSeriesPart
    refine ⟨PowerSeries.constantCoeff f, ?_⟩
    have hz := integral_series_zero_of_constant_zero (f := f - PowerSeries.C (PowerSeries.constantCoeff f)) (by simp) (by
      rw [map_sub, e, hC]
      exact hs.sub isIntegral_algebraMap)
    rw [map_sub, e, hC, sub_eq_zero] at hz
    exact hz
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm.le)
    have hn1 : n ≠ 0 := by omega
    have h1 : s * HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X ^ n * s.powerSeriesPart⁻¹) = 1 := by
      nth_rw 1 [← LaurentSeries.single_order_mul_powerSeriesPart s]
      rw [map_mul, HahnSeries.ofPowerSeries_X_pow, mul_mul_mul_comm, HahnSeries.single_mul_single, ← map_mul,
        PowerSeries.mul_inv_cancel _ hpp, map_one, mul_one, ← hn, add_neg_cancel, one_mul]
      rfl
    have hz := integral_series_zero_of_constant_zero (f := PowerSeries.X ^ n * s.powerSeriesPart⁻¹) (by simp [hn1]) (by
      rw [← inv_eq_of_mul_eq_one_right h1]
      exact hs.inv)
    rw [hz, mul_zero] at h1
    exact absurd h1 zero_ne_one
end Laurent

section Place_1
variable {K : Type} [Field K] [Algebra ℚ K]

theorem exists_ratio_of_linear_combinations {x y : K} (h : ℚ⟮x, y⟯ = ⊤) (u : K) :
    ∃ F G : ℚ[X][X], aevalAeval x y G ≠ 0 ∧ u = aevalAeval x y F / aevalAeval x y G := by
  have hu : u ∈ ℚ⟮x, y⟯ := h ▸ IntermediateField.mem_top
  obtain ⟨r, hr, t, ht, rfl⟩ := mem_adjoin_iff_div.mp hu
  have hle : Algebra.adjoin ℚ {x, y} ≤ (aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K).range := by
    rw [Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact ⟨C X, aevalAeval_X _ _⟩
    · exact ⟨X, aevalAeval_Y _ _⟩
  obtain ⟨F, rfl⟩ := hle hr
  obtain ⟨G, rfl⟩ := hle ht
  by_cases hG : aevalAeval x y G = 0
  · exact ⟨0, 1, by simp, by simp [hG]⟩
  · exact ⟨F, G, hG, rfl⟩

theorem binary_eval_mem_valuation_ring (O : ValuationSubring K) (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {x y : K} (hx : x ∈ O)
    (hy : y ∈ O) (F : ℚ[X][X]) : aevalAeval x y F ∈ O := by
  let S : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := hO }
  have e := map_103 S.val ⟨x, hx⟩ ⟨y, hy⟩ F
  simp only [Subalgebra.coe_val] at e
  rw [← e]
  exact (aevalAeval (⟨x, hx⟩ : S) ⟨y, hy⟩ F).2

theorem valuation_eq_one_of_off_boundary (O : ValuationSubring K) (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {x y : K} {x₀ y₀ : ℚ}
    (hx : O.valuation (x - algebraMap ℚ K x₀) < 1) (hy : O.valuation (y - algebraMap ℚ K y₀) < 1) {F : ℚ[X][X]}
    (hF : F.evalEval x₀ y₀ ≠ 0) : O.valuation (aevalAeval x y F) = 1 := by
  have h_loc_13692 : x ∈ O := by
    have := add_mem ((O.valuation_le_one_iff _).mp hx.le) (hO x₀)
    rwa [sub_add_cancel] at this
  have h_mem_1530 : y ∈ O := by
    have := add_mem ((O.valuation_le_one_iff _).mp hy.le) (hO y₀)
    rwa [sub_add_cancel] at this
  obtain ⟨A, B, hAB⟩ := exists_local_analytic_coefficient x₀ y₀ F
  have e := congrArg (aevalAeval x y) hAB
  simp only [map_add, map_mul, aevalAeval_C, aeval_C, map_sub, aeval_X, aevalAeval_Y] at e
  have hA := (O.valuation_le_one_iff _).mpr (binary_eval_mem_valuation_ring O hO h_loc_13692 h_mem_1530 A)
  have hB := (O.valuation_le_one_iff _).mpr (binary_eval_mem_valuation_ring O hO h_loc_13692 h_mem_1530 B)
  have hc : O.valuation (algebraMap ℚ K (F.evalEval x₀ y₀)) = 1 := by
    have hu : IsUnit (⟨_, hO (F.evalEval x₀ y₀)⟩ : O) := IsUnit.of_mul_eq_one (b := ⟨_, hO (F.evalEval x₀ y₀)⁻¹⟩)
      (Subtype.ext (by rw [MulMemClass.coe_mul, ← map_mul, mul_inv_cancel₀ hF, map_one]; rfl))
    exact (O.valuation_eq_one_iff _).mp hu
  have hw : O.valuation ((x - algebraMap ℚ K x₀) * aevalAeval x y A + (y - algebraMap ℚ K y₀) * aevalAeval x y B) <
      O.valuation (algebraMap ℚ K (F.evalEval x₀ y₀)) := by
    rw [hc]
    refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hA) hx
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hB) hy
  rw [e, add_assoc, O.valuation.map_add_eq_of_lt_left hw, hc]
end Place_1

section Branch
variable {K : Type} [Field K] [Algebra ℚ K] {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} {s : PowerSeries ℚ}
  {ι : K →ₐ[ℚ] LaurentSeries ℚ}

theorem embedding_sub_constant_eq_uniformizer
    (hι : ∀ F : ℚ[X][X], ι (aevalAeval x y F) =
      HahnSeries.ofPowerSeries ℤ ℚ (aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F)) :
    ι (x - algebraMap ℚ K x₀) = HahnSeries.single 1 1 := by
  have e := hι (C (X - C x₀))
  simp only [aevalAeval_C, map_sub, aeval_X, aeval_C] at e
  rw [map_sub, e, ← HahnSeries.ofPowerSeries_X (Γ := ℤ) (R := ℚ)]
  simp [PowerSeries.algebraMap_eq]

theorem map_sub_constant_eq_series
    (hι : ∀ F : ℚ[X][X], ι (aevalAeval x y F) =
      HahnSeries.ofPowerSeries ℤ ℚ (aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F)) :
    ι (y - algebraMap ℚ K y₀) = HahnSeries.ofPowerSeries ℤ ℚ (s - PowerSeries.C y₀) := by
  have e := hι (X - C (C y₀))
  simp only [aevalAeval_C, map_sub, aevalAeval_Y, aeval_C] at e
  rw [map_sub, e]
  simp [PowerSeries.algebraMap_eq]

theorem valuation_base_change_of_order_one {EventuallyRingHom subgroup_coefficient_ring : ℚ[X][X]} (hxy : ℚ⟮x, y⟯ = ⊤) (hx : Transcendental ℚ x)
    (hs : PowerSeries.constantCoeff s = y₀)
    (hsP : aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s P = 0) (hP : aevalAeval x y P = 0)
    (hAB : P = C (X - C x₀) * EventuallyRingHom + (X - C (C y₀)) * subgroup_coefficient_ring) (hB : subgroup_coefficient_ring.evalEval x₀ y₀ ≠ 0)
    (hι : ∀ F : ℚ[X][X], ι (aevalAeval x y F) =
      HahnSeries.ofPowerSeries ℤ ℚ (aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F))
    (O : ValuationSubring K) (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O)
    (h_loc_13692 : O.valuation (x - algebraMap ℚ K x₀) < 1) (h_mem_1530 : O.valuation (y - algebraMap ℚ K y₀) < 1) (u : K) :
    u ∈ O ↔ 0 ≤ (ι u).order := by
  by_cases hu : u = 0
  · simp [hu]
  have fac : ∀ F : ℚ[X][X], aevalAeval x y F ≠ 0 → ∃ (k : ℕ) (G H : ℚ[X][X]),
      G.evalEval x₀ y₀ ≠ 0 ∧ H.evalEval x₀ y₀ ≠ 0 ∧
      aevalAeval x y F * aevalAeval x y H = (x - algebraMap ℚ K x₀) ^ k * aevalAeval x y G := by
    intro F hF
    have eva_108 : aevalAeval (PowerSeries.C x₀ + PowerSeries.X) s F ≠ 0 := by
      intro h0
      have e := hι F
      rw [h0, map_zero] at e
      exact hF ((map_eq_zero_iff ι (RingHom.injective ι.toRingHom)).mp e)
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp (PowerSeries.order_eq_top.not.mpr eva_108)
    exact exists_upper_triangular_factor hs hsP hP hAB hB N F hN.symm
  obtain ⟨F₁, F₂, hF₂, rfl⟩ := exists_ratio_of_linear_combinations hxy u
  have hF₁ : aevalAeval x y F₁ ≠ 0 := fun h0 => hu (by rw [h0, zero_div])
  obtain ⟨k₁, G₁, H₁, hG₁, hH₁, e₁⟩ := fac F₁ hF₁
  obtain ⟨k₂, G₂, H₂, hG₂, hH₂, e₂⟩ := fac F₂ hF₂
  generalize wed_100 : aevalAeval x y F₁ / aevalAeval x y F₂ = v at hu ⊢
  have hv' : v * aevalAeval x y F₂ = aevalAeval x y F₁ := by rw [← wed_100, div_mul_cancel₀ _ hF₂]
  have key : v * ((x - algebraMap ℚ K x₀) ^ k₂ * aevalAeval x y (G₂ * H₁)) =
      (x - algebraMap ℚ K x₀) ^ k₁ * aevalAeval x y (G₁ * H₂) := by
    rw [map_mul, map_mul]
    linear_combination (-v * aevalAeval x y H₁) * e₂ + aevalAeval x y H₂ * e₁ +
      aevalAeval x y H₁ * aevalAeval x y H₂ * hv'
  have h_loc_9427 : (G₁ * H₂).evalEval x₀ y₀ ≠ 0 := by rw [evalEval_mul]; exact mul_ne_zero hG₁ hH₂
  have h_loc_11752 : (G₂ * H₁).evalEval x₀ y₀ ≠ 0 := by rw [evalEval_mul]; exact mul_ne_zero hG₂ hH₁
  have ht : x - algebraMap ℚ K x₀ ≠ 0 := fun h0 => hx (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap x₀)
  have exc_101 : 0 < O.valuation (x - algebraMap ℚ K x₀) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ht)
  have com_102 := congrArg O.valuation key
  rw [map_mul O.valuation, map_mul O.valuation, map_mul O.valuation, map_pow O.valuation, map_pow O.valuation,
    valuation_eq_one_of_off_boundary O hO h_loc_13692 h_mem_1530 h_loc_9427,
    valuation_eq_one_of_off_boundary O hO h_loc_13692 h_mem_1530 h_loc_11752, mul_one, mul_one] at com_102
  have hmem : v ∈ O ↔ k₂ ≤ k₁ := by
    rw [← O.valuation_le_one_iff, ← pow_le_pow_iff_right_of_lt_one₀ exc_101 h_loc_13692, ← com_102]
    exact (mul_le_iff_le_one_left (pow_pos exc_101 _)).symm
  have h_loc_18046 := congrArg ι key
  rw [map_mul ι, map_mul ι, map_mul ι, map_pow ι, map_pow ι, embedding_sub_constant_eq_uniformizer hι, hι, hι] at h_loc_18046
  have ho := congrArg HahnSeries.orderTop h_loc_18046
  simp only [HahnSeries.orderTop_mul, HahnSeries.single_pow, one_pow] at ho
  rw [HahnSeries.orderTop_single one_ne_zero, HahnSeries.orderTop_single one_ne_zero,
    power_series_order_zero_of_constant_ne_zero (by rwa [constant_coeff_shifted_eval, hs]), power_series_order_zero_of_constant_ne_zero (by rwa [constant_coeff_shifted_eval, hs]),
    ← HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero_iff ι (RingHom.injective ι.toRingHom)).mpr hu)] at ho
  simp only [add_zero, nsmul_eq_mul, mul_one] at ho
  norm_cast at ho
  rw [hmem]
  omega
end Branch
end has_ideal_factorization_1

open has_ideal_factorization_1 in
theorem ideal_factorization : has_ideal_factorization_1 := by
  intro K _ _ P x y x₀ y₀ hP h h0 h1
  obtain ⟨s, hs, hsP⟩ := exists_power_series_solution hP h0 h1
  obtain ⟨ι, hι⟩ := analytic_bidisc_bound h hsP
  obtain ⟨EventuallyRingHom, subgroup_coefficient_ring, hAB, hB⟩ := exists_local_linear_decomposition h0 h1
  have h_loc_23410 : aevalAeval x y P = 0 := by rw [← eval_two_eq_iterated_aeval]; exact h.root
  refine ⟨⟨⟨x, h.transcendental, FieldAdjunction_1.finite_dimensional_of_algebraic_subextension h⟩, fun u hu => ?_⟩, ι, embedding_sub_constant_eq_uniformizer hι,
    ?_, fun O hO h_loc_13692 h_mem_1530 => valuation_base_change_of_order_one h.adjoin_eq h.transcendental hs hsP h_loc_23410 hAB hB hι O hO h_loc_13692 h_mem_1530⟩
  · obtain ⟨c, hc⟩ := integral_laurent_series_constant (hu.algHom ι).isIntegral
    exact ⟨c, RingHom.injective ι.toRingHom (by simp [hc])⟩
  · rw [map_sub_constant_eq_series hι]
    exact positive_order_of_constant_coeff_zero (by simp [hs])

end Corollaries_1.PolynomialAdjoin
