module
public import P.MatrixFourierTransform_M19468
import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem coefficients_zero_of_zero_q_series {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam (p : ℝ) τ ^ n) 0) : a = 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : cuspFunction (p : ℝ) (0 : ℍ → ℂ) = 0 := by
    funext z
    simp only [cuspFunction, Function.Periodic.cuspFunction, Pi.zero_apply]
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Function.update_self]
      exact (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
    · rw [Function.update_of_ne hz]
      rfl
  have han : AnalyticAt ℂ (cuspFunction (p : ℝ) (0 : ℍ → ℂ)) 0 := by
    rw [h0]
    exact analyticAt_const
  have H := hasFPowerSeriesOnBall_cuspFunction (f := (0 : ℍ → ℂ)) (c := a) hp han
    (by simpa [smul_eq_mul] using h)
  rw [h0] at H
  have H0 := H.hasFPowerSeriesAt.eq_zero
  funext m
  have hm := congr_arg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff m) H0
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
  exact hm.trans (by simp [FormalMultilinearSeries.coeff])

private theorem has_matrix_fourier_expansion.matrix_fourier_expansion_add_bound {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : has_matrix_fourier_expansion F A c) (B : ℕ) :
    has_matrix_fourier_expansion F (A + B) c := by
  intro X
  obtain ⟨⟨hd, hs⟩, hei_109, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m hm => hei_109 m (by push_cast at hm; omega), hcong⟩
  set q := Function.Periodic.qParam (p : ℝ) τ
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hei_109 _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  have h2 : HasSum (fun n : ℕ => c (((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ (n + B))
      (q ^ (A + B) * F X τ - ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i) := by
    rw [hz, sub_zero]
    convert (hs τ).mul_left (q ^ B) using 1
    · funext n
      have e : ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A := by push_cast; ring
      rw [e, pow_add]
      ring
    · ring
  exact (hasSum_nat_add_iff' B).mp h2

theorem has_matrix_fourier_expansion.lift_differential_sum_eq {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A A' : ℕ} {c c' : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (h : has_matrix_fourier_expansion F A c) (h' : has_matrix_fourier_expansion F A' c') : c = c' := by
  have e1 := h.matrix_fourier_expansion_add_bound A'
  have e2 := h'.matrix_fourier_expansion_add_bound A
  rw [Nat.add_comm A' A] at e2
  funext m X
  obtain ⟨⟨-, hs⟩, hei_109, -⟩ := e1 X
  obtain ⟨⟨-, hs'⟩, h_loc_3292, -⟩ := e2 X
  have hd : (fun k : ℕ => c ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X - c' ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X) = 0 :=
    coefficients_zero_of_zero_q_series fun τ => by
      simpa [sub_mul] using (hs τ).sub (hs' τ)
  by_cases hm : m < -((A + A' : ℕ) : ℤ)
  · rw [hei_109 m hm, h_loc_3292 m hm]
  · have := congr_fun hd (m + ((A + A' : ℕ) : ℤ)).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this
    exact sub_eq_zero.mp this

private theorem matrix_transform_add (f g : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_transform (fun Y => f Y + g Y) X = matrix_transform f X + matrix_transform g X := by
  simp only [matrix_transform, mul_add, Finset.sum_add_distrib]

private theorem matrix_transform_const_mul (a : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_transform (fun Y => a * f Y) X = a * matrix_transform f X := by
  simp only [matrix_transform, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

private theorem matrix_fourier_expansion :
    has_matrix_fourier_expansion (p := p) (fun _ _ => 0) 0 (fun _ _ => 0) := fun _ =>
  ⟨⟨mdifferentiable_const, fun τ => by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem has_matrix_fourier_expansion.add {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : has_matrix_fourier_expansion F A c)
    (hG : has_matrix_fourier_expansion G A d) :
    has_matrix_fourier_expansion (fun X τ => F X τ + G X τ) A (fun m X => c m X + d m X) := by
  intro X
  obtain ⟨⟨dimension_eq, dimension_eq_1⟩, polynomial_data_16, submodule_norm_bounds⟩ := hF X
  obtain ⟨⟨continuous_matrix_eq, differential_eq⟩, lift_compatibility_1, integral_extension_eq⟩ := hG X
  refine ⟨⟨dimension_eq.add continuous_matrix_eq, fun τ => ?_⟩, fun m hm => by simp [polynomial_data_16 m hm, lift_compatibility_1 m hm],
    fun m hm => by simp [submodule_norm_bounds m hm, integral_extension_eq m hm]⟩
  simpa [add_mul, mul_add] using (dimension_eq_1 τ).add (differential_eq τ)

private theorem has_matrix_fourier_expansion.fourier_expansion_add {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A B : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : has_matrix_fourier_expansion F A c)
    (hG : has_matrix_fourier_expansion G B d) :
    has_matrix_fourier_expansion (fun X τ => F X τ + G X τ) (A + B) (fun m X => c m X + d m X) := by
  have hG' := hG.matrix_fourier_expansion_add_bound A
  rw [Nat.add_comm] at hG'
  exact (hF.matrix_fourier_expansion_add_bound B).add hG'

private theorem has_matrix_fourier_expansion.expansion_const_mul {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : has_matrix_fourier_expansion F A c) (a : ℂ) :
    has_matrix_fourier_expansion (fun X τ => a * F X τ) A (fun m X => a * c m X) := by
  intro X
  obtain ⟨⟨dimension_eq, dimension_eq_1⟩, polynomial_data_16, submodule_norm_bounds⟩ := hF X
  refine ⟨⟨mdifferentiable_const.mul dimension_eq, fun τ => ?_⟩, fun m hm => by simp [polynomial_data_16 m hm],
    fun m hm => by simp [submodule_norm_bounds m hm]⟩
  simpa [mul_assoc, mul_left_comm] using (dimension_eq_1 τ).mul_left a

private theorem exists_modular_family_zero :
    ∃ F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, modular_family_condition_3 F ∧ modular_relation F 0 :=
  ⟨fun _ _ => 0, ⟨⟨⟨0, _, matrix_fourier_expansion⟩, fun X τ => by simp [matrix_transform]⟩,
    0, 1, _, one_pos, matrix_fourier_expansion, fun _ _ => ⟨0, by simp⟩⟩,
    0, _, matrix_fourier_expansion, fun _ _ => by simp⟩

private theorem exists_modular_family_add {P P' : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, modular_family_condition_3 F ∧ modular_relation F P)
    (hP' : ∃ F, modular_family_condition_3 F ∧ modular_relation F P') :
    ∃ F, modular_family_condition_3 F ∧ modular_relation F (P + P') := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  obtain ⟨F', ⟨⟨⟨A', c', hc'⟩, hS'⟩, B', d', e', hd', lie_bracket_eq_zero_of_ne, h_lt_246⟩, C', f', hf', h_loc_5825⟩ := hP'
  refine ⟨fun X τ => F X τ + F' X τ, ⟨⟨⟨_, _, hc.fourier_expansion_add hc'⟩, fun X τ => ?_⟩,
    B + B', d * d', _, Nat.mul_pos hd hd', he.fourier_expansion_add lie_bracket_eq_zero_of_ne, fun m X => ?_⟩,
    _, _, hf.fourier_expansion_add hf', fun m X => ?_⟩
  · show F X (ModularGroup.S • τ) + F' X (ModularGroup.S • τ) =
      matrix_transform (fun Y => F Y τ + F' Y τ) X
    rw [hS, hS', matrix_transform_add]
  · obtain ⟨z, hz⟩ := hed m X
    obtain ⟨z', hz'⟩ := h_lt_246 m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
    refine ⟨z * d' + z' * d, ?_⟩
    rw [hz, hz']
    push_cast
    field_simp
  · simp [hfP m X, h_loc_5825 m X]

private theorem exists_modular_family_smul (r : ℚ) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, modular_family_condition_3 F ∧ modular_relation F P) :
    ∃ F, modular_family_condition_3 F ∧ modular_relation F (r • P) := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  refine ⟨fun X τ => (r : ℂ) * F X τ, ⟨⟨⟨_, _, hc.expansion_const_mul (r : ℂ)⟩, fun X τ => ?_⟩,
    B, d * r.den, _, Nat.mul_pos hd r.den_pos, he.expansion_const_mul (r : ℂ), fun m X => ?_⟩,
    _, _, hf.expansion_const_mul (r : ℂ), fun m X => ?_⟩
  · show (r : ℂ) * F X (ModularGroup.S • τ) = matrix_transform (fun Y => (r : ℂ) * F Y τ) X
    rw [hS, matrix_transform_const_mul]
  · obtain ⟨z, hz⟩ := hed m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    refine ⟨r.num * z, ?_⟩
    rw [hz, Rat.cast_def]
    push_cast
    field_simp
  · simp [hfP m X]

theorem mem_matrix_relation_space_iff {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} :
    P ∈ matrix_relation_space p ↔ ∃ F, modular_family_condition_3 F ∧ modular_relation F P := by
  refine ⟨fun hP => ?_, fun hP => Submodule.subset_span hP⟩
  induction hP using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact exists_modular_family_zero
  | add x y _ _ hx hy => exact exists_modular_family_add hx hy
  | smul r x _ hx => exact exists_modular_family_smul r hx

end Corollaries_1
