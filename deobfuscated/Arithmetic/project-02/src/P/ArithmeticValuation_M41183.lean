import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

section arithmetic_valuation
open AlgebraicGeometry

theorem valuation_eq_one_of_inv_mem_3 {K : Type} [Field K] (W : ValuationSubring K) {s : K}
    (hs : s ≠ 0) (h1 : s ∈ W) (h2 : s⁻¹ ∈ W) : W.valuation s = 1 := by
  have hu : IsUnit (⟨s, h1⟩ : W) :=
    ⟨⟨⟨s, h1⟩, ⟨s⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hs),
      Subtype.ext (inv_mul_cancel₀ hs)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

theorem generic_point_mem_of_subalgebra {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' exists_polynomial_of_independent_ratios U) : genericPoint X ∈ U := by
  have h1 : (1 : K) ∈ (B : Set K) := B.one_mem
  rw [hB] at h1
  obtain ⟨f, ⟨h, _, _⟩, _⟩ := h1
  exact h

theorem valuation_center_of_affine_chart {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' exists_polynomial_of_independent_ratios U) (W : ValuationSubring K) (h_mem_1894 : (B : Set K) ⊆ W) :
    exists_polynomial_of_independent_ratios U ⊆ (W.comap e.toRingHom : Set X.functionField) := by
  intro f hf
  rw [SetLike.mem_coe, ValuationSubring.mem_comap]
  exact h_mem_1894 (hB ▸ ⟨f, hf, rfl⟩)

end arithmetic_valuation

theorem arithmetic_valuation : arithmetic_valuation_condition_1 := by
  intro hC hS hE R K _ _ _ X _ t _ _ e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧
    (c.1 : Set K) = e '' exists_polynomial_of_independent_ratios U ∧ AnalyticGroupCoordinatesAtOne c.1 c.2}, ⟨?_, ?_, ?_⟩⟩
  · rintro c ⟨U, -, -, h⟩
    exact h
  · intro W hW
    have hO : ∀ a, constants_1 t a ∈ W.comap e.toRingHom := fun a => by
      rw [ValuationSubring.mem_comap]
      show e (constants_1 t a) ∈ W
      rw [he]
      exact hW a
    obtain ⟨x, hx, -⟩ := hC R X t _ hO
    obtain ⟨U, B, z, hxU, hU, hB, hc⟩ := hE R K X t e he x
    refine ⟨(B, z), ⟨U, hU, hB, hc⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' exists_polynomial_of_independent_ratios U := hB ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hgen := generic_point_mem_of_subalgebra e hB
    have hfx : f ∈ localRing_1 x := ((hS R X t U hgen).2.1 f).1 hf x hxU
    exact ValuationSubring.mem_comap.1 (hx.1 hfx)
  · rintro W c ⟨U, hU, hB, -⟩ c' ⟨U', hU', hB', -⟩ h_loc_17032 h_mem_556 b hb
    have g := generic_point_mem_of_subalgebra e hB
    have g' := generic_point_mem_of_subalgebra e hB'
    have hsU := valuation_center_of_affine_chart e hB W h_loc_17032
    have h_loc_21893 := valuation_center_of_affine_chart e hB' W h_mem_556
    have hO : ∀ a, constants_1 t a ∈ W.comap e.toRingHom := fun a =>
      hsU ((hS R X t U g).1 a)
    obtain ⟨x, hxU, hx⟩ := ((hS R X t U g).2.2 hU).2 _ hsU
    obtain ⟨x', h_loc_4638, hx'⟩ := ((hS R X t U' g').2.2 hU').2 _ h_loc_21893
    have hxx : x' = x := (hC R X t _ hO).unique hx' hx
    subst hxx
    have hb' : b ∈ e '' exists_polynomial_of_independent_ratios U' := hB' ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hfx : f ∈ localRing_1 x' := ((hS R X t U' g').2.1 f).1 hf x' h_loc_4638
    obtain ⟨s, hs, hs0, hsi, finite_place_sum_of_projective_image⟩ := ((hS R X t U g).2.2 hU).1 x' hxU f hfx
    have uniform_points_of_dehomogenization : e s ∈ (c.1 : Set K) := hB ▸ ⟨s, hs, rfl⟩
    have h_mem_269 : e (s * f) ∈ (c.1 : Set K) := hB ▸ ⟨s * f, finite_place_sum_of_projective_image, rfl⟩
    refine ⟨e s, uniform_points_of_dehomogenization, ?_, by rw [← map_mul]; exact h_mem_269⟩
    refine valuation_eq_one_of_inv_mem_3 W (by simpa using hs0) (h_loc_17032 uniform_points_of_dehomogenization) ?_
    rw [← map_inv₀]
    exact ValuationSubring.mem_comap.1 (hx'.1 hsi)

end w_arith.SmoothCurve_1
