module
public import P.TangentMinorCrossIdentity_M43764

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Polynomial IntermediateField

namespace is_defined_over_subfield

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem transcendental_cross_ratio (h_loc_11649 : IsCurveFunctionField k K) {s₁ s₂ : K}
    (hli : LinearIndependent k ![s₁, s₂]) : Transcendental k (s₂ / s₁) := by
  intro halg
  obtain ⟨c, hc⟩ := h_loc_11649.2 _ halg
  have hs₁ : s₁ ≠ 0 := hli.ne_zero 0
  have h := (LinearIndependent.pair_iff.mp hli) c (-1) (by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hs₁, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h.2)

theorem exists_separable_polynomial_relation (hsmooth : valuation_absolute_value_comparison_1) (hlo_136 : reduced_period_basis_and_differential_laws) (h_loc_11649 : IsCurveFunctionField k K)
    (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k K) : ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ plane_parametrization_condition k t s ∧ plane_parametrization_condition k t (t * s) := by
  obtain ⟨t₀, ht₀, -⟩ := h_loc_11649.1
  obtain ⟨𝓑, h_arg_2005, h_arg_9960⟩ := hsmooth k K h_loc_11649 t₀ ht₀
  obtain ⟨hli, -, -, hcard, h_bij_7⟩ := hlo_136 k K 𝓑
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by rw [← hcard h_arg_9960]; omega)
  have h_loc_7251 : LinearIndependent k ![𝓑.s a, 𝓑.s b] := by
    have := hli.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have hs₁ : 𝓑.s a ≠ 0 := h_loc_7251.ne_zero 0
  set t := 𝓑.s b / 𝓑.s a with ht
  have trace_bound_of_entry_bounds : Transcendental k t := transcendental_cross_ratio h_loc_11649 h_loc_7251
  obtain ⟨𝓒, h_arg_12199, h_arg_1004⟩ := hsmooth k K h_loc_11649 t trace_bound_of_entry_bounds
  obtain ⟨-, -, -, -, hbij⟩ := hlo_136 k K 𝓒
  obtain ⟨s, hs⟩ := hbij.2 (𝓑.s a • KaehlerDifferential.D k K t₀)
  simp only [h_arg_12199] at hs
  refine ⟨t, s, trace_bound_of_entry_bounds, ?_, ?_, ?_⟩
  · rintro rfl
    refine hs₁ (h_bij_7.1 ?_)
    simp only [h_arg_2005, ← hs, zero_smul]
  · unfold plane_parametrization_condition; rw [hs, ← h_arg_2005]; exact h_arg_9960 a
  · unfold plane_parametrization_condition
    rw [mul_smul, hs, smul_smul, ht, div_mul_cancel₀ _ hs₁, ← h_arg_2005]
    exact h_arg_9960 b

end is_defined_over_subfield

open is_defined_over_subfield in
theorem defined_over_subfield_1 : is_defined_over_subfield := by
  intro hsmooth hlo_136 n h_arg_10136 k K _ _ _ _ h_loc_11649 hg
  obtain ⟨t, s, trace_bound_of_entry_bounds, hs, hreg, h_loc_13664⟩ := exists_separable_polynomial_relation hsmooth hlo_136 h_loc_11649 hg
  obtain ⟨𝓑, h_arg_2005, h_arg_9960⟩ := hsmooth k K h_loc_11649 t trace_bound_of_entry_bounds
  obtain ⟨hli, -, -, hcard, -⟩ := hlo_136 k K 𝓑
  let e : Fin (prime_matrix_condition_of_siegel_geometry k K) ≃ 𝓑.sta_100 := (Fintype.equivFinOfCardEq (hcard h_arg_9960).symm).symm
  obtain ⟨_, G, -, h_loc_3054, exists_weighted_homogeneous_monic_relation, -⟩ := h_arg_10136 k K h_loc_11649 t s trace_bound_of_entry_bounds hs hreg h_loc_13664 (𝓑.s ∘ e)
    (hli.comp e e.injective) (fun a => h_arg_2005 ▸ h_arg_9960 (e a))
  exact ⟨G, t, _, h_loc_3054, exists_weighted_homogeneous_monic_relation⟩

end Corollaries_1.Curves_1
