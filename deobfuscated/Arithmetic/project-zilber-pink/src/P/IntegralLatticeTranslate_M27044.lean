import Mathlib
import P.ConjugateDualListCriterion_M65216
import P.MixedEmbeddingPairingEqTrace_M81140

namespace Deduction_1.graded_family_bound_2.reindexed_weighted_element

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem integral_lattice_translate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (mixedSpace K)) (g : mixedSpace K → ℂ) (hg : Integrable g)
    (x₀ β : mixedSpace K) (k : ι → ℤ) (hβ : ∀ i, conjugate_dual_list_criterion K (e i) β = k i) :
    ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ((volume (ZSpan.fundamentalDomain e)).toReal : ℂ)⁻¹ *
        exp (((2 * Real.pi * conjugate_dual_list_criterion K x₀ β : ℝ) : ℂ) * I) * mixed_space_transform K g β := by
  let φ : (ι → ℝ) ≃L[ℝ] mixedSpace K := e.equivFun.symm.toContinuousLinearEquiv
  have h_loc_19979 : ∀ t, φ t = ∑ i, t i • e i := fun t => e.equivFun_symm_apply t
  have hvol : (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar := by
    rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
      addHaarMeasure_eq_volume_pi]
  have h_loc_20963 : (Pi.basisFun ℝ ι).map φ.toLinearEquiv = e := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change φ (Pi.single i 1) = e i
    rw [h_loc_19979]
    simp [Pi.single_apply]
  have is_unit_of_matrix_base_change : Measure.map φ volume = e.addHaar := by
    rw [hvol, Module.Basis.map_addHaar, h_loc_20963]
  set c := volume (ZSpan.fundamentalDomain e) with hc
  have hc0 : c ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero e
  have h_loc_1833 : c ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded e).measure_lt_top.ne
  have huniq : (volume : Measure (mixedSpace K)) = c • e.addHaar := by
    rw [hc, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e volume),
      Module.Basis.addHaar_def, ← Module.Basis.coe_parallelepiped]
    exact Measure.addHaarMeasure_unique volume e.parallelepiped
  have h3 : Measure.map φ volume = c⁻¹ • (volume : Measure (mixedSpace K)) := by
    rw [is_unit_of_matrix_base_change, huniq, smul_smul, ENNReal.inv_mul_cancel hc0 h_loc_1833, one_smul]
  let G : mixedSpace K → ℂ := fun w =>
    g w * exp (-((2 * Real.pi * (conjugate_dual_list_criterion K w β - conjugate_dual_list_criterion K x₀ β) : ℝ) : ℂ) * I)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t : ι → ℝ,
      conjugate_dual_list_criterion K (x₀ + ∑ i, t i • e i) β - conjugate_dual_list_criterion K x₀ β = ∑ i, (k i : ℝ) * t i := by
    intro t
    rw [conjugate_pairing_affine_sum, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => by rw [hβ i, mul_comm]
  have h1 : ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ∫ t : ι → ℝ, G (x₀ + φ t) := by
    congr 1
    funext t
    simp only [G, h_loc_19979]
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings t]
  have h2 : ∫ t : ι → ℝ, G (x₀ + φ t) = ∫ z, G (x₀ + z) ∂(Measure.map φ volume) :=
    (integral_map_equiv φ.toHomeomorph.toMeasurableEquiv (fun z => G (x₀ + z))).symm
  have hG : ∫ w, G w = exp (((2 * Real.pi * conjugate_dual_list_criterion K x₀ β : ℝ) : ℂ) * I) * mixed_space_transform K g β := by
    rw [mixed_space_transform, ← integral_const_mul]
    congr 1
    funext w
    simp only [G]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, h2, h3, integral_smul_measure, integral_add_left_eq_self (fun z => G z) x₀, hG,
    ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]

end Deduction_1.graded_family_bound_2.reindexed_weighted_element
