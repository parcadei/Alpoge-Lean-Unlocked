import P.AdmissibleSubobjectAction_M14858
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem integral_growth_transfer_of_span : integral_growth_transfer := by
  intro hA L Ω V _ _ _ _ _ t hb ν W f ψ hν hf hψ hle
  have left_mul_linear_map := hA.mean L Ω t hb
  have hon : ∀ b : AbsoluteValueExtensionPoint L t, valued_family_condition b.1 (fun c : Ω => b.1 c) (fun _ : Fin 1 => (1 : Ω)) := fun b a => by simp
  have commuting_matrix_polynomial_relation : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Ω)) = ⊤ := by simp
  have eventually_det_norm_controls_sum : is_bounded_subspace (fun (b : AbsoluteValueExtensionPoint L t) (c : Ω) => b.1 c) ⊤ :=
    ⟨fun b => ⟨1, _, commuting_matrix_polynomial_relation, hon b⟩, IterateUpperBound.box_parametrization_bot, 1, _, commuting_matrix_polynomial_relation, fun γ b b' h a => by simpa using h (a 0),
      1, one_ne_zero, fun b _ => hon b⟩
  have hl : (fun b => eta_100 ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) = (-1 : ℝ) • ψ := by
    funext b
    change -Real.log (Real.exp (ψ b)) = -1 * ψ b
    rw [Real.log_exp, neg_one_mul]
  have h := (hA.degree L Ω t hb V Ω Ω).map_le ν (fun b c => b.1 c) f W
    (fun b => ⟨Real.exp (ψ b), (Real.exp_pos _).le⟩) hν (hf ▸ eventually_det_norm_controls_sum) (fun b => Real.exp_pos _)
    (hl ▸ left_mul_linear_map.map₂ (fun u _ => -1 * u) ψ ψ (by simp) hψ hψ) fun b v wed_100 => hle b v wed_100
  have h1 := ((hA.degree L Ω t hb Ω Ω Ω).line _ ⊤ 1 eventually_det_norm_controls_sum trivial one_ne_zero).2
  have h2 : bivariate_polynomial_size (fun (b : AbsoluteValueExtensionPoint L t) (c : Ω) => b.1 c) 1 = 0 := (left_mul_linear_map.product 1 one_ne_zero).2
  rw [show (Ω ∙ (1 : Ω)) = ⊤ by simp, h2] at h1
  rw [hf, h1, hl, left_mul_linear_map.valuation_extension_condition_77.smul _ _ hψ] at h
  simp only [finrank_top, finrank_self, Nat.cast_one] at h
  linarith

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
