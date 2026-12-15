module
public import P.TorusFourierSum_M54818

public section

namespace w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2

open UnitAddTorus MeasureTheory w_arith.PolynomialMeasure_10
open scoped ComplexConjugate

namespace torus_fourier_condition

private noncomputable def torus_measure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

private theorem torus_volume_eq_product (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))) = torus_measure d := by
  rw [volume_pi, torus_measure]
  congr 1
  funext _
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private theorem integral_fourier_character (d : ℕ) (m : Fin d → ℤ) :
    ∫ t, mFourier m t ∂torus_measure d = if m = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) 0 m
  simp only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  have e : (if m = 0 then (1 : ℂ) else 0) = if 0 = m then 1 else 0 := by simp [eq_comm]
  rw [e, ← h]
  rfl

private theorem fourier_sum_norm_pow_four {d : ℕ} (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ((‖∑ x ∈ s, a x * mFourier x t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x₁ ∈ s, ∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s,
        a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * mFourier (x₁ + x₂ + -x₃ + -x₄) t := by
  set f := ∑ x ∈ s, a x * mFourier x t
  have hc : conj f = ∑ x ∈ s, conj (a x) * mFourier (-x) t := by
    simp only [f, map_sum, map_mul, mFourier_neg]
  have h4 : ((‖f‖ ^ 4 : ℝ) : ℂ) = conj f * conj f * f * f := by
    have := Complex.mul_conj' f
    push_cast
    linear_combination (-(f * conj f + (‖f‖ : ℂ) ^ 2)) * this
  rw [h4, hc]
  simp only [f, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
    Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
  rw [mFourier_add, mFourier_add, mFourier_add]
  ring

private theorem integrable_const_mul_fourier (d : ℕ) (c : ℂ) (k : Fin d → ℤ) :
    Integrable (fun t => c * mFourier k t) (torus_measure d) := by
  have : IsProbabilityMeasure (torus_measure d) := by rw [torus_measure]; infer_instance
  exact ((mFourier k).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul c

private theorem integral_fourth_power_eq_relation_sum (d : ℕ) (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ((∫ t, ‖∑ x ∈ s, a x * mFourier x t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x₁ ∈ s, ∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s,
        a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * if x₁ + x₂ + -x₃ + -x₄ = 0 then 1 else 0 := by
  have hi := integrable_const_mul_fourier d
  refine integral_ofReal.symm.trans ?_
  rw [torus_volume_eq_product]
  refine (integral_congr_ae (g := fun t => ∑ x₁ ∈ s, ∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s,
      a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * mFourier (x₁ + x₂ + -x₃ + -x₄) t)
    (Filter.Eventually.of_forall fun t => fourier_sum_norm_pow_four s a t)).trans ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [integral_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₄ _ => ?_
  rw [integral_const_mul, integral_fourier_character]

private theorem norm_shifted_theta_term_le {d : ℕ} (a : (Fin d → ℤ) → ℂ) (x₁ x₂ x₃ x₄ : Fin d → ℤ)
    {_ : Decidable (x₁ + x₂ = x₃ + x₄)} :
    ‖a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * if x₁ + x₂ + -x₃ + -x₄ = 0 then (1 : ℂ) else 0‖ ≤
      if x₁ + x₂ = x₃ + x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0 := by
  have e : x₁ + x₂ + -x₃ + -x₄ = 0 ↔ x₁ + x₂ = x₃ + x₄ := by
    rw [show x₁ + x₂ + -x₃ + -x₄ = x₁ + x₂ - (x₃ + x₄) by abel, sub_eq_zero]
  by_cases h : x₁ + x₂ = x₃ + x₄
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (e.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt e.mp h)), ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero, norm_zero]

end torus_fourier_condition

open torus_fourier_condition in
theorem torus_fourier_identity : torus_fourier_condition := by
  intro d n a
  have h0 : 0 ≤ ∫ t, ‖torus_fourier_sum d n a t‖ ^ 4 := integral_nonneg fun _ => by positivity
  calc ∫ t, ‖torus_fourier_sum d n a t‖ ^ 4 = ‖((∫ t, ‖torus_fourier_sum d n a t‖ ^ 4 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg h0]
    _ ≤ lattice_weight_sum d n a := by
        simp only [torus_fourier_sum]
        rw [integral_fourth_power_eq_relation_sum, lattice_weight_sum, quartic_relation_sum]
        exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x₁ _ => (norm_sum_le _ _).trans <|
          Finset.sum_le_sum fun x₂ _ => (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x₃ _ =>
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x₄ _ => norm_shifted_theta_term_le a x₁ x₂ x₃ x₄

end w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
