import P.SliceIntersectionDimensionBound_M89375

noncomputable section

namespace w_arith.ProjectiveHeights_1

open MvPolynomial V.EffectiveForm_1 Hyperbolic_1 Brody_1 valued_polynomial_bound_lifting

theorem number_field_specialization_2 : valued_polynomial_bound_lifting := by
  intro h_loc_2020 hPG h_arg_12015 G h_loc_19122 g M E hMg hE F _ _ σ θ hθ y hy h_mem_2233
  rcases finite_form_embedding_condition h_loc_2020 h_loc_19122 hMg hE σ hθ hy with hle | ⟨k, _, η, b, hk, h_loc_9397, h_loc_16734, nonvanishing_on_closed_ball_of_frequently, hgen⟩
  · exact hle
  exfalso
  obtain ⟨-, h_loc_16734⟩ := h_loc_16734
  let h_loc_23885 : k := ⟨σ θ, hk⟩
  have h_mem_1736 : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin (M + 1)) k),
      f.IsHomogeneous a → aeval η f = 0 → aeval x f = 0) → x ∈ zerosAt_1 (σ θ) E := by
    intro x hx0 hx
    refine ⟨hx0, fun P hP => ?_⟩
    obtain ⟨a, ha⟩ := hE P hP
    have h1 := hx a (specialize_extra_variable h_loc_23885 P) (homogeneous_specialize_extra_variable h_loc_23885 ha.1) (by rw [aeval_specialize_extra_variable]; exact h_loc_16734 P hP)
    rw [aeval_specialize_extra_variable] at h1
    exact h1
  refine hgen ?_
  rcases h_mem_2233 with h_loc_24907 | ⟨s, a, h, complex_function_pairing, com_102, h_loc_13571⟩
  · exact h_arg_12015 k (M + 1) _ η b h_loc_24907 h_loc_9397 h_mem_1736
  · refine hPG k (M + 1) _ {x | value_1 (σ θ) x h = 0} η b a (specialize_extra_variable h_loc_23885 h) h_loc_13571 h_loc_9397 h_mem_1736
      (homogeneous_specialize_extra_variable h_loc_23885 complex_function_pairing.1) (fun x hx => by rw [aeval_specialize_extra_variable]; exact hx) fun h0 => com_102 ?_
    have h1 := nonvanishing_on_closed_ball_of_frequently a (specialize_extra_variable h_loc_23885 h) (homogeneous_specialize_extra_variable h_loc_23885 complex_function_pairing.1) h0
    rw [aeval_specialize_extra_variable] at h1
    refine (map_eq_zero σ).mp ((map_polynomial_substitution σ _ h).trans (Eq.trans ?_ h1))
    refine congrArg (fun f => aeval f h) (funext fun o => ?_)
    cases o <;> rfl

end w_arith.ProjectiveHeights_1
