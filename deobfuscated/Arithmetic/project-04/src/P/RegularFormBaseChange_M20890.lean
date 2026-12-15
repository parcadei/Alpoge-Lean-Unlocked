module
public import P.ToProperIntegralVariety_M25134
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section

namespace w_arith.MonotoneChainCompleteness.geometric_point_condition
open AlgebraicGeometry w_arith.V.SchemeSetting_1

variable {k : Type} [Field k] {V : ProperIntegralSchemeData k}

private theorem regular_form_base_change {x : V.X} {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (h : V.top_form_regular_at x ω) : ProperIntegralVariety.top_form_regular_at (V := to_proper_integral_variety V) x ω := by
  obtain ⟨T, c, z, rfl⟩ := h
  exact ⟨T, fun τ => algebraMap _ V.K (c τ), fun τ i => algebraMap _ V.K (z τ i),
    fun τ => ⟨c τ, rfl⟩, fun τ i => ⟨z τ i, rfl⟩, rfl⟩

private theorem mul_pow_div_cancel {F : Type} [Field F] {g t f κ d e : F} (n : ℕ) (hg : g ≠ 0)
    (ht : t ≠ 0) : f * (κ * d * e ^ n) = g * t ^ n * f * κ * (g / d)⁻¹ * ((t / e)⁻¹) ^ n := by
  rw [inv_div, inv_div, div_pow]
  field_simp

end w_arith.MonotoneChainCompleteness.geometric_point_condition

namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry w_arith.V.SchemeSetting_1 geometric_point_condition

theorem geometric_point_criterion : geometric_point_condition := by
  intro k _ V D K D' A ω a f hK hD hA hω x
  obtain ⟨b, hxb, U, hxU, h, h_le_3004, hreg⟩ := hω x
  have hu := hD U h x hxU h_le_3004
  have wed_100 := hA b x hxb
  set g := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU h)
  set t := V.coord 0 / V.coord b
  have h_loc_13108 : formal_series_relation x (g * t ^ a * f * K.eqn x) := by
    refine (hK.2 x _).1 ?_
    have := regular_form_base_change hreg
    rwa [smul_smul] at this
  have hg0 : g ≠ 0 := fun h0 => hu.1 (by rw [h0, zero_div])
  have exc_101 : t ≠ 0 := fun h0 => wed_100.1 (by rw [h0, zero_div])
  rw [mul_pow_div_cancel a hg0 exc_101]
  exact (localRing_1 x).mul_mem ((localRing_1 x).mul_mem h_loc_13108 hu.2.2) ((localRing_1 x).pow_mem wed_100.2.2 a)

end w_arith.MonotoneChainCompleteness
