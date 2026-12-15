import P.Bounded_M84505
import P.ContDiffClmApplyOfContDiff_M90892

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V IsLocalRing WithZero
open scoped Classical LaurentSeries
open SmoothCurve_1.valued_field_polynomial_property

namespace RationalValuation
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : PadicComplexValuation K L} {u : L}

theorem le_of_common_irreducible {z : L} (h : x.1 z < 1) : x.1 z ≤ exp (-1) := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  · have := (x.valuation_factor_pos_of_finite z0).2 h
    rw [x.valuation_eq_exp_neg_valuation_exponent z0, exp_le_exp]
    omega

theorem local_factor_congruence (h : x.valuation_pow_degree_le_of_total_degree_le u = 1) : u ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at h

theorem zpow_mem_and_val (h : x.valuation_pow_degree_le_of_total_degree_le u = 1) (n : ℤ) : x.1 (u ^ n) = exp (-n) := by
  rw [x.valuation_eq_exp_neg_valuation_exponent (zpow_ne_zero n (local_factor_congruence h)), x.valuation_exponent_zpow_1, h, mul_one]

theorem val_aeval_div (h : x.valuation_pow_degree_le_of_total_degree_le u = 1) {z : L} (z0 : z ≠ 0) : x.1 (z / u ^ x.valuation_pow_degree_le_of_total_degree_le z) = 1 := by
  rw [map_div₀, zpow_mem_and_val h, x.valuation_eq_exp_neg_valuation_exponent z0, div_self exp_ne_zero]

theorem map_zpow_eq_single {J : L →ₐ[K] K⸨X⸩} (h : J u = HahnSeries.single 1 1) (n : ℤ) :
    J (u ^ n) = HahnSeries.single n 1 := by
  rw [map_zpow₀, h, ← RatFunc.single_zpow]

theorem expansion_of_uniformizer (h : x.valuation_pow_degree_le_of_total_degree_le u = 1) {J : L →ₐ[K] K⸨X⸩} (e : J u = HahnSeries.single 1 1)
    (r : ∀ z, x.1 z ≤ 1 → 0 ≤ (J z).order) : weighted_moment_condition x u J := ⟨e, fun z => by
  rcases eq_or_ne z 0 with rfl | z0
  · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
  have p0 := zpow_ne_zero (x.valuation_pow_degree_le_of_total_degree_le z) (local_factor_congruence h)
  have wei_121 : J (z / u ^ x.valuation_pow_degree_le_of_total_degree_le z) ≠ 0 := (map_ne_zero J).2 (div_ne_zero z0 p0)
  have h1 := r _ (val_aeval_div h z0).le
  have h2 := r (z / u ^ x.valuation_pow_degree_le_of_total_degree_le z)⁻¹ (by rw [map_inv₀, val_aeval_div h z0, inv_one])
  have h3 := order_add_order_inv _ wei_121
  have h4 := HahnSeries.order_mul wei_121 ((map_ne_zero J).2 p0)
  rw [← map_mul, div_mul_cancel₀ _ p0, map_zpow_eq_single e, HahnSeries.order_single one_ne_zero] at h4
  rw [map_inv₀] at h2
  omega⟩

theorem exists_weighted_moment_of_order_one [IsAlgClosed K] [Mie_100 K L] (h : x.valuation_pow_degree_le_of_total_degree_le u = 1) : ∃ J, weighted_moment_condition x u J := by
  have u0 := local_factor_congruence h
  have hu : x.1 u = exp (-1) := by rw [x.valuation_eq_exp_neg_valuation_exponent u0, h]
  have hu1 : x.1 u < 1 := (x.valuation_factor_pos_of_finite u0).1 (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ValuationSubring L, ∀ z, z ∈ P ↔ x.1 z ≤ 1 := ⟨x.1.valuationSubring, fun _ => Iff.rfl⟩
  let ι : K →+* P := (algebraMap K L).codRestrict P fun a => (hP _).2 (valuation_algebra_map_le_one_3 x a)
  let ϖ : P := ⟨u, (hP _).2 hu1.le⟩
  have h_ne_zero_1094 : ϖ ≠ 0 := fun e => u0 (congrArg Subtype.val e)
  have hϖ : ¬IsUnit ϖ := fun e => by
    have := (hP _).1 (inv_mem_of_is_unit e)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at this
    exact hu1.not_ge this
  have hd : ∀ z : P, ∃ c : K, ϖ ∣ z - ι c := fun z => by
    refine ⟨x.ev z, ⟨(z - algebraMap K L (x.ev z)) / u, (hP _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_div₀, hu]
      exact div_le_one_of_le₀ (le_of_common_irreducible (x.from_spec_eval_of_is_affine_open ((hP _).1 z.2))) zero_le
    · exact (mul_div_cancel₀ _ u0).symm
  let CommutingMultiplicative := J ι ϖ hd hϖ h_ne_zero_1094
  have h_loc_6516 : CommutingMultiplicative ϖ = PowerSeries.X := eval_uniformizer_eq_variable ι ϖ hd hϖ h_ne_zero_1094
  have h_mem_999 : ∀ c, CommutingMultiplicative (ι c) = PowerSeries.C c := expansion_constant ι ϖ hd hϖ h_ne_zero_1094
  have hinj : Function.Injective CommutingMultiplicative := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra eva_108
    have z0 : (z : L) ≠ 0 := fun e => eva_108 (Subtype.ext e)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((x.valuation_exponent_nonneg z).2 ((hP _).1 z.2))
    have hw := val_aeval_div h z0
    rw [hn, zpow_natCast] at hw
    have e : ϖ ^ n = z * ⟨(z / u ^ n)⁻¹, (hP _).2 (by rw [map_inv₀, hw, inv_one])⟩ := Subtype.ext (by
      change u ^ n = z * (z / u ^ n)⁻¹
      rw [inv_div, mul_div_cancel₀ _ z0])
    have := congrArg CommutingMultiplicative e
    rw [map_mul, hz, zero_mul, map_pow, h_loc_6516] at this
    exact pow_ne_zero n PowerSeries.X_ne_zero this
  let g : P →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp CommutingMultiplicative
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let ad_intertwine_mul_vec : L →+* K⸨X⸩ := IsFractionRing.lift hg
  have h_loc_17545 : ∀ z : P, ad_intertwine_mul_vec (z : L) = g z := fun z => IsFractionRing.lift_algebraMap hg z
  refine ⟨{ ad_intertwine_mul_vec with commutes' := fun c => ?_ }, expansion_of_uniformizer h ?_ fun z hz => ?_⟩
  · change ad_intertwine_mul_vec ((ι c : P) : L) = _
    rw [h_loc_17545, RingHom.comp_apply, h_mem_999, HahnSeries.ofPowerSeries_C, algebra_map_laurent_series]
  · change ad_intertwine_mul_vec (ϖ : L) = _
    rw [h_loc_17545, RingHom.comp_apply, h_loc_6516, HahnSeries.ofPowerSeries_X]
  · change 0 ≤ (ad_intertwine_mul_vec ((⟨z, (hP _).2 hz⟩ : P) : L)).order
    rw [h_loc_17545, RingHom.comp_apply]
    exact order_nonneg_of_mem_adjoin _

variable {J : L →ₐ[K] K⸨X⸩}

theorem valuation_exponent_eq_of_agree (h : weighted_moment_condition x u J) : x.valuation_pow_degree_le_of_total_degree_le u = 1 := by rw [← h.2, h.1, HahnSeries.order_single one_ne_zero]

theorem valuation_aeval_le (h : weighted_moment_condition x u J) (z : L) (n : ℤ) : x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0 := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  rw [← HahnSeries.le_order_iff_forall ((map_ne_zero J).2 z0), h.2, x.valuation_eq_exp_neg_valuation_exponent z0, exp_le_exp, neg_le]

theorem shift (h : weighted_moment_condition x u J) (z : L) (n l : ℤ) : (J (z * u ^ n)).coeff (l + n) = (J z).coeff l := by
  rw [map_mul, map_zpow_eq_single h.1, HahnSeries.coeff_mul_single_add, mul_one]

theorem lead [IsAlgClosed K] [Mie_100 K L] (h : weighted_moment_condition x u J) (z : L) (n : ℤ) (hz : x.1 z ≤ exp n) :
    (J z).coeff (-n) = x.ev (z * u ^ n) := by
  have h1 : x.1 (z * u ^ n) ≤ 1 := by
    rw [map_mul, zpow_mem_and_val (valuation_exponent_eq_of_agree h), exp_neg]
    exact mul_inv_le_one_of_le₀ hz zero_le
  have h2 := (valuation_aeval_le h _ _).1 (le_of_common_irreducible (x.from_spec_eval_of_is_affine_open h1)) 0 (by omega)
  rw [map_sub, J.commutes, algebra_map_laurent_series, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at h2
  rw [← h2, ← shift h z n, neg_add_cancel]

end RationalValuation

open RationalValuation in
theorem finite_span_bound_of_prerequisites (_h : ArithmeticSpanPrerequisites) : FiniteSpanBounds.absolute_value_growth_condition := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨exists_weighted_moment_of_order_one, fun ⟨_, h⟩ => valuation_exponent_eq_of_agree h⟩, fun _ h z => ⟨valuation_aeval_le h z, lead h z, shift h z⟩⟩

end w_arith.UniformTestBounds.FiniteSpanBounds
