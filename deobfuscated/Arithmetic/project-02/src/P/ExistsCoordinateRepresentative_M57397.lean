import P.IntegralOfDerivationValuationBounds_M60403
import P.ExistsPolynomialForSeparableFibers_M27519

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : GaloisEquivariantPlaneData k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

private theorem exists_computable_degree_bound (H : AnalyticGroupCoordinatesAtOne φ f b u x) {T : ℂ} (hT : (u.F T).Separable) :
    ∃ z : Fin k → ℂ × ℂ, BijOn z univ (u.has_100 {T}) := by
  obtain ⟨w, hw, hr⟩ := exists_injective_homogeneous_enumeration H.pos (H.homogeneous_system_ncard hT)
  have hb := H.smooth_local_coordinate_fiber_condition hT
  choose z hz hxz using fun i => hb.surjOn (hr ▸ mem_range_self i : w i ∈ homogeneous_system_of_integral_extension φ T)
  refine ⟨z, fun i _ => hz i, fun i _ j _ hij => hw (by rw [← hxz, hij, hxz]), fun v wed_100 => ?_⟩
  obtain ⟨i, hi⟩ : x v ∈ range w := hr ▸ hb.mapsTo wed_100
  exact ⟨i, mem_univ i, hb.injOn (hz i) wed_100 (by rw [hxz, hi])⟩

theorem AnalyticGroupCoordinatesAtOne.exists_adjoin_denominator (H : AnalyticGroupCoordinatesAtOne φ f b u x) (hM : meromorphic_differential_condition) (hS : (exists_bounded_integer_arrays u Δ).radial_contraction_condition)
    (hL : plane_polynomial_condition u Δ) : ∃ G : ℂ[X], (∀ T, (u.F T).Separable → G.eval T ≠ 0) ∧
      ∀ h, plane_parametrization_condition u Δ h → ∃ y, ∀ z ∈ u.has_100 univ, G.eval z.1 * h z = x z y := by
  have hn : ∀ T, (u.F T).Separable → (u.has_100 {T}).ncard = k := fun T hT => by
    have hb := H.smooth_local_coordinate_fiber_condition hT
    rw [← hb.injOn.ncard_image, hb.image_eq, H.homogeneous_system_ncard hT]
  have tr : ∀ h, plane_parametrization_condition u Δ h → ∃ p : Fin k → ℂ[X], ∀ T, (u.F T).Separable → ∀ z : Fin k → ℂ × ℂ,
      BijOn z univ (u.has_100 {T}) → ∀ a, (p a).eval T = ∑ i, x (z i) (b a) * h (z i) := fun h hh => by
    choose p hp using fun a => ((H.plane_parametrization_of_vanishing Δ (b a)).mul hM hS hh).exists_polynomial_for_separable_fibers hM hS hL H.pos hn
    refine ⟨p, fun T hT z hz a => ?_⟩
    rw [← hp a T hT, ← finsum_mem_eq_of_bijOn z hz fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]
    rfl
  choose t ht using fun a' => tr _ (H.plane_parametrization_of_vanishing Δ (b a'))
  set M : Matrix (Fin k) (Fin k) ℂ[X] := Matrix.of fun a a' => t a' a with h_arg_5284
  have hV : ∀ T, (u.F T).Separable → ∀ z : Fin k → ℂ × ℂ, BijOn z univ (u.has_100 {T}) →
      (Matrix.of fun i a => x (z i) (b a)).det ≠ 0 := fun T hT z hz =>
    have hb := (H.smooth_local_coordinate_fiber_condition hT).comp hz
    H.basis.derivation_complement_of_bracket (w := x ∘ z) (injOn_univ.1 hb.injOn) fun i => hb.mapsTo (mem_univ i)
  refine ⟨M.det, fun T hT => ?_, fun h hh => ?_⟩
  · obtain ⟨z, hz⟩ := exists_computable_degree_bound H hT
    have e : (evalRingHom T).mapMatrix M =
        (Matrix.of fun i a => x (z i) (b a)).transpose * Matrix.of fun i a => x (z i) (b a) := by
      ext a a'
      exact ht a' T hT z hz a
    rw [← coe_evalRingHom, RingHom.map_det, e, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (hV T hT z hz) (hV T hT z hz)
  · obtain ⟨p, hp⟩ := tr h hh
    refine ⟨∑ a, aeval φ (M.cramer p a) * b a, fun v wed_100 => ?_⟩
    obtain ⟨z, hz⟩ := exists_computable_degree_bound H wed_100.2.1
    obtain ⟨j, -, rfl⟩ := hz.surjOn (⟨rfl, wed_100.2⟩ : v ∈ u.has_100 {v.1})
    set T := (z j).1
    have key : (Matrix.of fun i a => x (z i) (b a)).transpose.mulVec
        (fun i => M.det.eval T * h (z i) - ∑ a, (M.cramer p a).eval T * x (z i) (b a)) = 0 := by
      funext a
      have e := congrArg (eval T) (congrFun (M.mulVec_cramer p) a)
      simp only [Matrix.mulVec, dotProduct, eval_finsetSum, eval_mul, Pi.smul_apply, smul_eq_mul, h_arg_5284,
        Matrix.of_apply, ht _ T wed_100.2.1 z hz, hp T wed_100.2.1 z hz, Finset.sum_mul] at e
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib,
        Pi.zero_apply, Finset.mul_sum, h_arg_5284]
      rw [Finset.sum_comm, Finset.mul_sum] at e
      rw [sub_eq_zero]
      refine (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _).trans (e.symm.trans ?_)
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a' _ => by ring
    rw [map_sum_aeval_mul (T := T) (H.point _ wed_100).1, ← sub_eq_zero]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (by rw [Matrix.det_transpose]; exact hV T wed_100.2.1 z hz) key) j

private theorem dvd_of_pow_dvd_mul_pow {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {g y : R} (hg : g ≠ 0) (h : ∀ n, g ^ n ∣ g * y ^ n) : g ∣ y := by
  have hg' : algebraMap R (FractionRing R) g ≠ 0 := by rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  have hi : IsAlmostIntegral R (algebraMap R (FractionRing R) y / algebraMap R (FractionRing R) g) := by
    refine ⟨g, mem_nonZeroDivisors_of_ne_zero hg, fun n => ?_⟩
    obtain ⟨c, hc⟩ := h n
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero n hg'), ← map_pow, ← map_pow, ← map_mul,
      ← map_mul, hc, mul_comm]
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi.isIntegral
  rw [eq_div_iff hg', ← map_mul] at hs
  exact ⟨s, by rw [← FaithfulSMul.algebraMap_injective _ _ hs, mul_comm]⟩

theorem AnalyticGroupCoordinatesAtOne.exists_coordinate_representative (H : AnalyticGroupCoordinatesAtOne φ f b u x) (hM : meromorphic_differential_condition) (hS : (exists_bounded_integer_arrays u Δ).radial_contraction_condition)
    (hL : plane_polynomial_condition u Δ) (hB : IsIntegrallyClosed B) {h : ℂ × ℂ → ℂ} (hh : plane_parametrization_condition u Δ h) :
    ∃ y, ∀ z ∈ u.has_100 univ, h z = x z y := by
  obtain ⟨G, hG, hy⟩ := H.exists_adjoin_denominator hM hS hL
  choose y hy using fun n => hy _ (hh.pow hM hS n)
  have com_102 : ∀ z ∈ u.has_100 univ, x z (aeval φ G) = G.eval z.1 := fun z hz => by
    rw [← aeval_algHom_apply, coe_aeval_eq_eval, (H.point z hz).1]
  have hg : aeval φ G ≠ 0 := fun e => by
    obtain ⟨T, hT⟩ := H.cofinite.exists
    obtain ⟨z, hz⟩ := exists_computable_degree_bound H hT
    have hz₀ := hz.mapsTo (mem_univ ⟨0, H.pos⟩)
    exact hG _ hz₀.2.1 (by rw [← com_102 _ ⟨mem_univ _, hz₀.2⟩, e, map_zero])
  have hrel : ∀ n, aeval φ G * y 1 ^ n = aeval φ G ^ n * y n := fun n => sub_eq_zero.1 <| H.integral_frame_root_estimate fun z hz => by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, com_102 z hz, ← hy 1 z hz, ← hy n z hz, Pi.pow_apply, Pi.pow_apply]
    ring
  have := H.basis.noetherian_of_dual_tangent_family
  obtain ⟨s, hs⟩ := dvd_of_pow_dvd_mul_pow hg fun n => ⟨y n, hrel n⟩
  refine ⟨s, fun z hz => mul_left_cancel₀ (hG _ hz.2.1) ?_⟩
  have e := hy 1 z hz
  rwa [pow_one, hs, map_mul, com_102 z hz] at e

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
