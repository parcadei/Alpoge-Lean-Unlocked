import Mathlib
import P.PolynomialAtlasHypotheses_M98368
import P.ExistsSIntegerToValuationSubring_M56658

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology Polynomial
open scoped ContDiff

namespace EllipticFunctionArithmetic.P.ComplexAnalyticAtlas

open EllipticFunctionArithmetic.P

theorem is_invertible_smul_right_of_ne_zero {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹) ?_ ?_ <;>
  · apply ContinuousLinearMap.ext_ring
    simp [hc]

theorem exists_root_lifting_residue_2 (F : Polynomial Pol_101) (frame_residual : ℂ) (hF : (F.map ev).rootMultiplicity frame_residual = 1) :
    ∃ y : Pol_101, ev y = frame_residual ∧ F.IsRoot y := by
  set p := F.map ev with h_loc_5588
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hF
    exact absurd hF (by norm_num)
  have scaled_root_bound : p.IsRoot frame_residual := (rootMultiplicity_pos hp0).mp (by omega)
  have has_deriv_at_radial_eval : (derivative p).eval frame_residual ≠ 0 := fun h => by
    have := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨scaled_root_bound, h⟩
    omega
  choose g hg constantH_1 using fun j => (F.coeff j).2
  set d := F.natDegree
  set G : ℂ × ℂ → ℂ := fun v => ∑ j ∈ Finset.range (d + 1), g j v.1 * v.2 ^ j with h_loc_7129
  have h_le_2568 : AnalyticAt ℂ G (0, frame_residual) := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := ((0 : ℂ), frame_residual))
      (f := fun j (v : ℂ × ℂ) => g j v.1 * v.2 ^ j) (Finset.range (d + 1))
      (fun j _ => by
        have hfst : AnalyticAt ℂ (fun v : ℂ × ℂ => v.1) ((0 : ℂ), frame_residual) := analyticAt_fst
        exact ((hg j).comp_of_eq hfst rfl).mul (analyticAt_snd.pow j))
    convert h using 1
    funext v
    simp [G, Finset.sum_apply]
  have h_loc_6259 : ∀ j, g j 0 = ev (F.coeff j) := fun j => by
    have wed_100 : ev (F.coeff j) = Germ.valueRingHom ((F.coeff j : Pol_101) : period_function_space) := rfl
    rw [wed_100, ← constantH_1 j]
    rfl
  have hne_106 : ∀ y, G (0, y) = p.eval y := by
    intro y
    rw [eval_eq_sum_range' (n := d + 1)
      (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, h_loc_6259 j]
  have h_loc_19712 : HasFDerivAt G (fderiv ℂ G (0, frame_residual)) (0, frame_residual) := h_le_2568.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => G (0, y))
      (fderiv ℂ G (0, frame_residual) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) frame_residual :=
    h_loc_19712.comp frame_residual (hasFDerivAt_prodMk_right (0 : ℂ) frame_residual)
  have hpd : HasFDerivAt (fun y => G (0, y))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((derivative p).eval frame_residual)) frame_residual := by
    have h_loc_24996 : (fun y => G (0, y)) = fun y => p.eval y := funext hne_106
    rw [h_loc_24996]
    exact (p.hasDerivAt frame_residual).hasFDerivAt
  have hinv : (fderiv ℂ G (0, frame_residual) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hcomp.unique hpd]
    exact is_invertible_smul_right_of_ne_zero has_deriv_at_radial_eval
  have hc : ContDiffAt ℂ ω G (0, frame_residual) := h_le_2568.contDiffAt
  have exists_factorial_unit_bound : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction exists_factorial_unit_bound hinv
  have h_loc_7442 : AnalyticAt ℂ ψ 0 := (hc.contDiffAt_implicitFunction exists_factorial_unit_bound hinv).analyticAt
  have h_ne_zero_999 : ψ 0 = frame_residual := hc.implicitFunction_apply_self exists_factorial_unit_bound hinv
  have h_loc_8435 : ∀ᶠ x in 𝓝 (0 : ℂ), G (x, ψ x) = G (0, frame_residual) :=
    hc.eventually_apply_implicitFunction exists_factorial_unit_bound hinv
  have h_loc_3456 : G (0, frame_residual) = 0 := by rw [hne_106]; exact scaled_root_bound
  refine ⟨mk ψ h_loc_7442, h_ne_zero_999, ?_⟩
  have key : ((fun x => G (x, ψ x) : ℂ → ℂ) : period_function_space) = 0 := by
    refine Germ.coe_eq.mpr ?_
    filter_upwards [h_loc_8435] with x hx
    rw [hx, h_loc_3456]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((fun x => G (x, ψ x) : ℂ → ℂ) : period_function_space) =
      ∑ j ∈ Finset.range (d + 1), ((g j : ℂ → ℂ) : period_function_space) * ((ψ : ℂ → ℂ) : period_function_space) ^ j := by
    have h := map_sum (Germ.coeRingHom (𝓝 (0 : ℂ))) (fun j => g j * ψ ^ j) (Finset.range (d + 1))
    simp only [map_mul, map_pow] at h
    refine Eq.trans ?_ h
    show ((fun x => G (x, ψ x) : ℂ → ℂ) : period_function_space) = (((∑ j ∈ Finset.range (d + 1), g j * ψ ^ j) : ℂ → ℂ) : period_function_space)
    congr 1
    funext x
    simp [G, Finset.sum_apply]
  show eval (mk ψ h_loc_7442) F = 0
  rw [eval_eq_sum_range]
  apply Subtype.ext
  show Pol_101.subtype (∑ j ∈ Finset.range (d + 1), F.coeff j * mk ψ h_loc_7442 ^ j) = Pol_101.subtype 0
  rw [map_sum, map_zero, ← key, parabolic_lie_automorphism_exp_of_nilpotent_ad]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, constantH_1 j]
  rfl

end EllipticFunctionArithmetic.P.ComplexAnalyticAtlas

namespace EllipticFunctionArithmetic.P

theorem scaled_corrections_mem_valuation_subring_holds : scaled_corrections_mem_valuation_subring := ComplexAnalyticAtlas.exists_root_lifting_residue_2

end EllipticFunctionArithmetic.P
