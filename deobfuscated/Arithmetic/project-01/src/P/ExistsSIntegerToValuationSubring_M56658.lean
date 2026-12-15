import Mathlib
import P.PolynomialAtlasHypotheses_M98368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology

namespace EllipticFunctionArithmetic.P.ComplexAnalyticAtlas

open EllipticFunctionArithmetic.P

theorem specialization_comp_eq_mul (e e' : ℕ+) (f : Pol_101) : exists_integral_tuple_nonvanishing e (exists_integral_tuple_nonvanishing e' f) = exists_integral_tuple_nonvanishing (e * e') f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ (e' : ℕ)) ∘ fun t : ℂ => t ^ (e : ℕ) : ℂ → ℂ) : period_function_space) =
    ((g ∘ fun t : ℂ => t ^ ((e * e' : ℕ+) : ℕ) : ℂ → ℂ) : period_function_space)
  congr 1
  funext t
  simp only [Function.comp, PNat.mul_coe, ← pow_mul]

theorem eventually_nonzero_of_analytic {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 :=
  hh.continuousAt.eventually_ne h0

noncomputable def mk (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) : Pol_101 := ⟨(h : period_function_space), h, hh, rfl⟩

theorem is_unit_of_analytic_nonzero_at_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) : IsUnit (mk h hh) := by
  refine isUnit_iff_exists_inv.mpr ⟨mk h⁻¹ (hh.inv h0), ?_⟩
  apply Subtype.ext
  show ((h * h⁻¹ : ℂ → ℂ) : period_function_space) = ((fun _ => (1 : ℂ) : ℂ → ℂ) : period_function_space)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [eventually_nonzero_of_analytic hh h0] with z hz
  simp [hz]

theorem exists_s_integer_to_valuation_subring (f : Pol_101) (hf : f ≠ 0) : ∃ (k : ℕ) (u : Pol_101), IsUnit u ∧ f = polynomial_atlas_data ^ k * u := by
  obtain ⟨_, g, hg, rfl⟩ := f
  cases h_loc_11950 : analyticOrderAt g 0 with
  | top =>
    exact absurd (Subtype.ext (Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp h_loc_11950))) hf
  | coe n =>
    obtain ⟨h, hh, h0, hfac⟩ := hg.analyticOrderAt_eq_natCast.mp h_loc_11950
    refine ⟨n, mk h hh, is_unit_of_analytic_nonzero_at_zero hh h0, ?_⟩
    apply Subtype.ext
    show ((g : ℂ → ℂ) : period_function_space) = ((fun t : ℂ => t : ℂ → ℂ) : period_function_space) ^ n * (h : period_function_space)
    rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hfac] with z hz
    simp [hz]

theorem exists_exponential_germ_representation (u : Pol_101) (hu : IsUnit u) : ∃ g : Pol_101, (u : period_function_space) = Germ.map Complex.exp (g : period_function_space) := by
  obtain ⟨_, h, hh, rfl⟩ := u
  have h0 : h 0 ≠ 0 := (hu.map ev).ne_zero
  set c := Complex.log (h 0)
  have ha : AnalyticAt ℂ (fun t => c + Complex.log (h t / h 0)) 0 := by
    refine analyticAt_const.add ?_
    refine (analyticAt_clog ?_).comp (hh.div_const)
    simp [h0, Complex.one_mem_slitPlane]
  refine ⟨mk _ ha, ?_⟩
  show ((h : ℂ → ℂ) : period_function_space) = ((Complex.exp ∘ fun t => c + Complex.log (h t / h 0) : ℂ → ℂ) : period_function_space)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [eventually_nonzero_of_analytic hh h0] with z hz
  simp only [Function.comp, Complex.exp_add, c, Complex.exp_log h0,
    Complex.exp_log (div_ne_zero hz h0)]
  field_simp

instance nontrivial_polynomial_atlas : Nontrivial Pol_101 := ⟨⟨polynomial_atlas_data, 0, polynomial_atlas_data_ne_zero⟩⟩

instance no_zero_divisors_polynomial_atlas : NoZeroDivisors Pol_101 := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, k, hk, rfl⟩ := b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h1))
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h2))
  exfalso
  have h3 : ((g * k : ℂ → ℂ) : period_function_space) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : period_function_space) := congrArg Subtype.val hab
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z * k z = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h3)
  obtain ⟨z, coordinate_height_bound_one, hz2, hz3⟩ := (h1.and (h2.and h4)).exists
  exact mul_ne_zero coordinate_height_bound_one hz2 hz3

end EllipticFunctionArithmetic.P.ComplexAnalyticAtlas

namespace EllipticFunctionArithmetic.P

theorem local_matrix_subgroup_property : local_matrix_subgroup :=
  ⟨ComplexAnalyticAtlas.specialization_comp_eq_mul, ComplexAnalyticAtlas.exists_s_integer_to_valuation_subring, ComplexAnalyticAtlas.exists_exponential_germ_representation,
    NoZeroDivisors.to_isDomain Pol_101⟩

end EllipticFunctionArithmetic.P
