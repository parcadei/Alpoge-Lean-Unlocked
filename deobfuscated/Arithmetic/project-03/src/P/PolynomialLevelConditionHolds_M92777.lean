module
public import P.PairedMonomialIndex_M74252

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Function

variable {g : ℕ}

private def clear_affine_denominators (D : ℕ) (TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) :
    (Fin g × Fin g) ⊕ Fin g → ℤ :=
  Sum.elim (fun p => ((D : ℚ) * TorsionActionCompatibility.1 p.1 p.2).num) fun j => ((D : ℚ) * TorsionActionCompatibility.2 j).num

private def complex_parameter_matrix (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun j k =>
    (((D : ℝ) * (t (Sum.inl (j, k)) + t (Sum.inl (k, j))) : ℝ) : ℂ) + if j = k then Complex.I else 0

private def complex_parameter_vector_1 (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) : Fin g → ℂ :=
  fun j => (((D : ℝ) * t (Sum.inr j) : ℝ) : ℂ)

private lemma constructed_matrix_siegel (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    Siegel_1 (complex_parameter_matrix D t) := by
  refine ⟨Matrix.IsSymm.ext fun j k => ?_, ?_⟩
  · by_cases h : j = k
    · subst h; rfl
    · simp [complex_parameter_matrix, h, Ne.symm h, add_comm]
  · have has_fderiv_at_im_of_has_deriv_at : (complex_parameter_matrix D t).map Complex.im = 1 := by
      ext j k
      by_cases h : j = k <;> simp [complex_parameter_matrix, Matrix.one_apply, h]
    rw [has_fderiv_at_im_of_has_deriv_at]
    exact Matrix.PosDef.one

private lemma torsion_action_integral_period {D : ℕ} {TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)}
    (hA : TorsionActionCompatibility.1.IsSymm) (hAD : ∀ j k, ((D : ℚ) * TorsionActionCompatibility.1 j k).den = 1)
    (h_loc_22464 : ∀ j, ((D : ℚ) * TorsionActionCompatibility.2 j).den = 1) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 (complex_parameter_matrix D t) (complex_parameter_vector_1 D t) =
      Complex.exp (-(Real.pi * ∑ j, (TorsionActionCompatibility.1 j j : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i, (clear_affine_denominators D TorsionActionCompatibility i : ℝ) * t i : ℝ) : ℂ)) := by
  have hA' : ∀ j k, (((D : ℚ) * TorsionActionCompatibility.1 j k).num : ℂ) = (D : ℂ) * (TorsionActionCompatibility.1 j k : ℂ) := fun j k => by
    have h := congrArg (fun q : ℚ => (q : ℂ)) (Rat.coe_int_num_of_den_eq_one (hAD j k))
    push_cast at h
    exact h
  have hv' : ∀ j, (((D : ℚ) * TorsionActionCompatibility.2 j).num : ℂ) = (D : ℂ) * (TorsionActionCompatibility.2 j : ℂ) := fun j => by
    have h := congrArg (fun q : ℚ => (q : ℂ)) (Rat.coe_int_num_of_den_eq_one (h_loc_22464 j))
    push_cast at h
    exact h
  have hsymm : ∑ j, ∑ k, (TorsionActionCompatibility.1 j k : ℂ) * (t (Sum.inl (k, j)) : ℂ) =
      ∑ j, ∑ k, (TorsionActionCompatibility.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hA.apply]
  have hτ : ∑ j, ∑ k, (TorsionActionCompatibility.1 j k : ℂ) * complex_parameter_matrix D t j k =
      2 * (D : ℂ) * ∑ j, ∑ k, (TorsionActionCompatibility.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) +
        Complex.I * ∑ j, (TorsionActionCompatibility.1 j j : ℂ) := by
    simp only [complex_parameter_matrix, Matrix.of_apply, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    have e1 : ∑ j, ∑ k, (TorsionActionCompatibility.1 j k : ℂ) * ((D : ℂ) * (t (Sum.inl (j, k)) : ℂ)) =
        (D : ℂ) * ∑ j, ∑ k, (TorsionActionCompatibility.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ j, ∑ k, (TorsionActionCompatibility.1 j k : ℂ) * ((D : ℂ) * (t (Sum.inl (k, j)) : ℂ)) =
        (D : ℂ) * ∑ j, ∑ k, (TorsionActionCompatibility.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
      rw [← hsymm]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have spe_100 : ∑ j, (TorsionActionCompatibility.1 j j : ℂ) * Complex.I = Complex.I * ∑ j, (TorsionActionCompatibility.1 j j : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e1, e2, spe_100]
    ring
  rw [period_quadratic_phase, ← Complex.exp_add, hτ]
  congr 1
  push_cast
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, clear_affine_denominators, Sum.elim_inl,
    Sum.elim_inr, hA', hv', complex_parameter_vector_1]
  push_cast
  have f1 : ∑ x, ∑ y, (D : ℂ) * (TorsionActionCompatibility.1 x y : ℂ) * (t (Sum.inl (x, y)) : ℂ) =
      (D : ℂ) * ∑ x, ∑ y, (TorsionActionCompatibility.1 x y : ℂ) * (t (Sum.inl (x, y)) : ℂ) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have f2 : ∑ x, (TorsionActionCompatibility.2 x : ℂ) * ((D : ℂ) * (t (Sum.inr x) : ℂ)) =
      ∑ x, (D : ℂ) * (TorsionActionCompatibility.2 x : ℂ) * (t (Sum.inr x) : ℂ) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [f1, f2]
  linear_combination ((Real.pi : ℂ) * ∑ j, (TorsionActionCompatibility.1 j j : ℂ)) * Complex.I_mul_I

theorem polynomial_level_condition_holds : genus_polynomial_of_degree_condition := by
  intro h_loc_20120 g D c hD hsupp hsum
  classical
  let S := Function.support c
  let F : S → ((Fin g × Fin g) ⊕ Fin g → ℤ) := fun x => clear_affine_denominators D x.1
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hF : Injective F := by
    rintro ⟨⟨A, v⟩, hx⟩ ⟨⟨A', v'⟩, hy⟩ h
    obtain ⟨-, hA, wed_100⟩ := hsupp _ hx
    obtain ⟨-, hA', hv'⟩ := hsupp _ hy
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · ext j k
      have h1 := congrArg (fun n : ℤ => (n : ℚ)) (congrFun h (Sum.inl (j, k)))
      simp only [F, clear_affine_denominators, Sum.elim_inl] at h1
      rw [Rat.coe_int_num_of_den_eq_one (hA j k), Rat.coe_int_num_of_den_eq_one (hA' j k)] at h1
      exact mul_left_cancel₀ hD' h1
    · funext j
      have h1 := congrArg (fun n : ℤ => (n : ℚ)) (congrFun h (Sum.inr j))
      simp only [F, clear_affine_denominators, Sum.elim_inr] at h1
      rw [Rat.coe_int_num_of_den_eq_one (wed_100 j), Rat.coe_int_num_of_den_eq_one (hv' j)] at h1
      exact mul_left_cancel₀ hD' h1
  let w : S → ℂ := fun x => c x * Complex.exp (-(Real.pi * ∑ j, (x.1.1 j j : ℂ)))
  let c' : ((Fin g × Fin g) ⊕ Fin g → ℤ) → ℂ := extend F w 0
  have key : ∀ t : (Fin g × Fin g) ⊕ Fin g → ℝ,
      (fun n => c' n * Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) =
      extend F (fun x : S => c x * period_quadratic_phase x.1.1 x.1.2 (complex_parameter_matrix D t)
        (complex_parameter_vector_1 D t)) 0 := by
    intro t
    funext n
    by_cases hn : ∃ x, F x = n
    · obtain ⟨x, rfl⟩ := hn
      obtain ⟨hs, hA, wed_100⟩ := hsupp _ x.2
      simp only [c', hF.extend_apply, w]
      rw [torsion_action_integral_period hs hA wed_100]
      ring
    · simp [c', extend_apply' _ _ _ hn]
  have hsum' : ∀ t : (Fin g × Fin g) ⊕ Fin g → ℝ,
      HasSum (fun n => c' n * Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0 := by
    intro t
    rw [key t, hasSum_extend_zero hF]
    refine (hasSum_subtype_iff_of_support_subset (s := S) fun x hx => ?_).2
      (hsum _ _ (constructed_matrix_siegel D t)).2
    exact left_ne_zero_of_mul hx
  have hnorm : Summable fun n => ‖c' n‖ := by
    have h0 := (hsum _ (complex_parameter_vector_1 D 0) (constructed_matrix_siegel D 0)).1
    have hc0 : c' = extend F (fun x : S => c x * period_quadratic_phase x.1.1 x.1.2
        (complex_parameter_matrix D 0) (complex_parameter_vector_1 D 0)) 0 := by
      rw [← key 0]
      funext n
      simp
    have hn : (fun n => ‖c' n‖) = extend F (fun x : S => ‖c x * period_quadratic_phase x.1.1 x.1.2
        (complex_parameter_matrix D 0) (complex_parameter_vector_1 D 0)‖) 0 := by
      funext n
      rw [hc0, apply_extend norm]
      congr 1
      funext m
      simp
    rw [hn, summable_extend_zero hF]
    exact h0.subtype S
  have hc' := h_loc_20120 _ c' hnorm hsum'
  funext TorsionActionCompatibility
  by_contra h
  have h1 := congrFun hc' (F ⟨TorsionActionCompatibility, h⟩)
  simp only [c', hF.extend_apply, w, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero,
    or_false] at h1
  exact h h1

end w_arith.AbelianHeights_1
