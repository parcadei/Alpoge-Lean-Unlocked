import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.IsTermBinaryApply_M02447
import P.ChartDerivativeEq_M29894
import P.LiftCompatibilityOfIntertwining_M13778

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.B

open Filter Topology MvPolynomial
open AnalyticFieldExtensions_1.Z (analytic_on_complex_ball analytic_parameter_space)

noncomputable section

theorem derivation_aeval_eq_sum_7 {k F κ : Type} [Field k] [Field F] [Algebra k ℂ] [Algebra ℂ F] [Algebra k F]
    [IsScalarTower k ℂ F] [Fintype κ] (D : Derivation ℂ F F) (y : κ → F) (G : MvPolynomial κ k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k ℂ F]
  | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, D.leibniz, hp, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

def bind_constants_eq_eval (s : analytic_parameter_space) : analytic_on_complex_ball →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : analytic_parameter_space => ℂ) s).comp analytic_on_complex_ball.val

theorem analytic_eval_apply (s : analytic_parameter_space) (f : analytic_on_complex_ball) : bind_constants_eq_eval s f = (f : analytic_parameter_space → ℂ) s := rfl

theorem eq_of_common_integral_witnesses {f g : analytic_on_complex_ball} (h : ∀ s, bind_constants_eq_eval s f = bind_constants_eq_eval s g) : f = g := Subtype.ext (funext h)

theorem fraction_map_ne_zero [IsDomain analytic_on_complex_ball] {f : analytic_on_complex_ball} (s : analytic_parameter_space) (hs : bind_constants_eq_eval s f ≠ 0) : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f ≠ 0 :=
  fun h => hs (by rw [(map_eq_zero_iff _ (IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball))).1 h, map_zero])

def transform_of_pointwise_pos_im_1 (z : analytic_on_complex_ball) (hz : ∀ s, 0 < ((z : analytic_parameter_space → ℂ) s).im) : analytic_on_complex_ball := ⟨_, (AnalyticFieldExtensions_1.Z.coordinate_valuation_property _ z.2 hz).1⟩
def positive_imaginary_lift (z : analytic_on_complex_ball) (hz : ∀ s, 0 < ((z : analytic_parameter_space → ℂ) s).im) : analytic_on_complex_ball := ⟨_, (AnalyticFieldExtensions_1.Z.coordinate_valuation_property _ z.2 hz).2.1⟩
def transform_of_pointwise_pos_im (z : analytic_on_complex_ball) (hz : ∀ s, 0 < ((z : analytic_parameter_space → ℂ) s).im) : analytic_on_complex_ball := ⟨_, (AnalyticFieldExtensions_1.Z.coordinate_valuation_property _ z.2 hz).2.2.1⟩
def positive_imaginary_transform (z : analytic_on_complex_ball) (hz : ∀ s, 0 < ((z : analytic_parameter_space → ℂ) s).im) : analytic_on_complex_ball := ⟨_, (AnalyticFieldExtensions_1.Z.coordinate_valuation_property _ z.2 hz).2.2.2.1⟩
def analytic_ball_element : analytic_on_complex_ball := ⟨fun s => ((s : ℝ) : ℂ), ⟨Complex.ofRealCLM, fun t _ => Complex.ofRealCLM.analyticAt t,
  fun t => (Complex.ofRealCLM_apply _).symm⟩⟩

theorem polynomial_evaluation_eq_binary_application (z : analytic_on_complex_ball) (hz : ∀ s, 0 < ((z : analytic_parameter_space → ℂ) s).im) (s : analytic_parameter_space) :
    bind_constants_eq_eval s (transform_of_pointwise_pos_im_1 z hz) = is_term_binary_apply z s := rfl

theorem fraction_field_derivation_formula [IsDomain analytic_on_complex_ball] (padic_field_derivation : Derivation ℂ (FractionRing analytic_on_complex_ball) (FractionRing analytic_on_complex_ball))
    (hD0 : ∀ f : analytic_on_complex_ball, ∃ g : analytic_on_complex_ball, (g : analytic_parameter_space → ℂ) = AnalyticFieldExtensions_1.Z.det_eq_vandermonde_sum f ∧
      padic_field_derivation (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f) = algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) g)
    (z : analytic_on_complex_ball) (hz : ∀ s, 0 < ((z : analytic_parameter_space → ℂ) s).im) :
    padic_field_derivation (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (positive_imaginary_lift z hz)) = padic_field_derivation (algebraMap analytic_on_complex_ball _ (transform_of_pointwise_pos_im_1 z hz)) *
             (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (positive_imaginary_lift z hz) ^ 2 - algebraMap analytic_on_complex_ball _ (transform_of_pointwise_pos_im z hz)) ∧
      padic_field_derivation (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (transform_of_pointwise_pos_im z hz)) = padic_field_derivation (algebraMap analytic_on_complex_ball _ (transform_of_pointwise_pos_im_1 z hz)) *
        (4 * (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (positive_imaginary_lift z hz) * algebraMap analytic_on_complex_ball _ (transform_of_pointwise_pos_im z hz) -
          algebraMap analytic_on_complex_ball _ (positive_imaginary_transform z hz))) ∧
      padic_field_derivation (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (positive_imaginary_transform z hz)) = padic_field_derivation (algebraMap analytic_on_complex_ball _ (transform_of_pointwise_pos_im_1 z hz)) *
        (6 * (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (positive_imaginary_lift z hz) * algebraMap analytic_on_complex_ball _ (positive_imaginary_transform z hz) -
          algebraMap analytic_on_complex_ball _ (transform_of_pointwise_pos_im z hz) ^ 2)) := by
  have h5 := (AnalyticFieldExtensions_1.Z.coordinate_valuation_property _ z.2 hz).2.2.2.2.1
  obtain ⟨gt, hgt, ht⟩ := hD0 (transform_of_pointwise_pos_im_1 z hz)
  obtain ⟨gp, hgp, hp⟩ := hD0 (positive_imaginary_lift z hz)
  obtain ⟨inv_height_bound_iff_mul_mem, hgq, hq⟩ := hD0 (transform_of_pointwise_pos_im z hz)
  obtain ⟨transfer_invariant_valuation_predicate, hgr, hr⟩ := hD0 (positive_imaginary_transform z hz)
  rw [ht, hp, hq, hr]
  refine ⟨?_, ?_, ?_⟩
  · have e : gp = gt * (positive_imaginary_lift z hz ^ 2 - transform_of_pointwise_pos_im z hz) := eq_of_common_integral_witnesses fun s => by
      simp only [map_mul, map_sub, map_pow, analytic_eval_apply]
      rw [congrFun hgp s, congrFun hgt s]
      exact (h5 s).1
    rw [e]; simp only [map_mul, map_sub, map_pow]
  · have e : inv_height_bound_iff_mul_mem = gt * (4 * (positive_imaginary_lift z hz * transform_of_pointwise_pos_im z hz - positive_imaginary_transform z hz)) := eq_of_common_integral_witnesses fun s => by
      simp only [map_mul, map_sub, map_ofNat, analytic_eval_apply]
      rw [congrFun hgq s, congrFun hgt s]
      exact (h5 s).2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat]
  · have e : transfer_invariant_valuation_predicate = gt * (6 * (positive_imaginary_lift z hz * positive_imaginary_transform z hz - transform_of_pointwise_pos_im z hz ^ 2)) := eq_of_common_integral_witnesses fun s => by
      simp only [map_mul, map_sub, map_ofNat, map_pow, analytic_eval_apply]
      rw [congrFun hgr s, congrFun hgt s]
      exact (h5 s).2.2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat, map_pow]

theorem cube_sub_square_ne_zero [IsDomain analytic_on_complex_ball] (z : analytic_on_complex_ball) (hz : ∀ s, 0 < ((z : analytic_parameter_space → ℂ) s).im) (s0 : analytic_parameter_space) :
    algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (transform_of_pointwise_pos_im z hz) ^ 3 - algebraMap analytic_on_complex_ball _ (positive_imaginary_transform z hz) ^ 2 ≠ 0 := by
  rw [← map_pow, ← map_pow, ← map_sub]
  refine fraction_map_ne_zero s0 ?_
  simp only [map_sub, map_pow]
  exact sub_ne_zero.2 ((AnalyticFieldExtensions_1.Z.coordinate_valuation_property _ z.2 hz).2.2.2.2.1 s0).2.2.2.1

theorem modular_invariant_identity [IsDomain analytic_on_complex_ball] (z : analytic_on_complex_ball) (hz : ∀ s, 0 < ((z : analytic_parameter_space → ℂ) s).im) (s0 : analytic_parameter_space) (automorphy_factor_norm_bounds : analytic_on_complex_ball)
    (h_loc_6635 : ∀ s, (automorphy_factor_norm_bounds : analytic_parameter_space → ℂ) s = AnalyticFieldExtensions_1.complex_differential_factor ((z : analytic_parameter_space → ℂ) s)) :
    1728 * algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (transform_of_pointwise_pos_im z hz) ^ 3 /
      (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (transform_of_pointwise_pos_im z hz) ^ 3 - algebraMap analytic_on_complex_ball _ (positive_imaginary_transform z hz) ^ 2) =
        algebraMap analytic_on_complex_ball _ automorphy_factor_norm_bounds := by
  have hxj : 1728 * transform_of_pointwise_pos_im z hz ^ 3 = automorphy_factor_norm_bounds * (transform_of_pointwise_pos_im z hz ^ 3 - positive_imaginary_transform z hz ^ 2) := eq_of_common_integral_witnesses fun s => by
    simp only [map_mul, map_sub, map_pow, map_ofNat, analytic_eval_apply, h_loc_6635]
    have h4 := ((AnalyticFieldExtensions_1.Z.coordinate_valuation_property _ z.2 hz).2.2.2.2.1 s).2.2.2.1
    have h5 := ((AnalyticFieldExtensions_1.Z.coordinate_valuation_property _ z.2 hz).2.2.2.2.1 s).2.2.2.2
    simp only [AnalyticFieldExtensions_1.coordinate_combination] at h5
    exact (div_eq_iff (sub_ne_zero.2 h4)).1 h5
  rw [div_eq_iff (cube_sub_square_ne_zero z hz s0)]
  have := congrArg (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball)) hxj
  simpa only [map_mul, map_sub, map_pow, map_ofNat] using this

end

end AnalyticFieldExtensions_2.B
