import P.SubalgebraFiberEstimate_M82084
import P.QuadraticPlanePresentationCondition_M68832

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

theorem differential_subfield_criterion_1 : intermediate_differential_condition := by
  intro cl admissible_polynomial_family_estimate dl exists_integral_commutator_expansion option_equiv_left_rename_some fr g k d C a u B hk hg hd hF hB hinj ⟨β, n, _, h₂, h₃, h₄⟩
  obtain ⟨-, hC, hp⟩ := hF.choose_spec.2.2 0 (mem_ball_self hF.choose_spec.1)
  have hA := admissible_polynomial_family_estimate.1 g _ hC
  let φ : (C 0).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
  let f : (C 0).ring := ⟨(C 0).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
  have hu : QuadraticAlgebraPresentation φ f (u 0) := hp φ f rfl rfl
  obtain ⟨i, hn, -⟩ := hB.exists_bihomogeneous_coordinates admissible_polynomial_family_estimate hA
  obtain ⟨hB₀, hc⟩ := quadratic_presentation_local_estimate admissible_polynomial_family_estimate dl exists_integral_commutator_expansion hA hB hk hd hu h₂ h₃
  obtain ⟨b, h, hb, h_loc_13085⟩ := fr g k d C a u β φ f hk hg hF rfl rfl
  obtain ⟨c, hc₀, hs⟩ := h₄ b hb
  have eva_108 : φ - algebraMap ℂ _ β ≠ 0 := fun h₀ => by
    have h : φ.1 = algebraMap ℂ ℂ⸨X⸩ β := congrArg Subtype.val (sub_eq_zero.1 h₀)
    have h' := hu.1.1
    rw [h, laurent_algebra_map_eq_constant, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at h'
    exact zero_ne_one h'
  have hβ : ∀ x : B →ₐ[ℂ] ℂ, x.comp (Subalgebra.inclusion i) ∈ relative_characters _ B →
      x (Subalgebra.inclusion i φ) = β := fun x hx => by
    have h := hx _ hc
    rw [map_pow, map_sub, AlgHom.commutes] at h
    exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1
  exact subalgebra_fiber_estimate admissible_polynomial_family_estimate option_equiv_left_rename_some hA hB₀ i (pow_ne_zero g eva_108) hc fun x hx x' hx' =>
    quadratic_plane_presentation_condition dl exists_integral_commutator_expansion i hB₀ hn hk hu (fun z => b (0, z)) h h_loc_13085 hc₀ hs (hβ x hx)
      (hinj φ rfl hx hx' ((hβ x hx).trans (hβ x' hx').symm))

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
