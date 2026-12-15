import P.HomogeneousEliminationData_M21129
set_option autoImplicit false

noncomputable section
open Filter Topology Complex Matrix
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace AnalyticMatrixFamily
variable {n N : ℕ} {y v : E n}

theorem has_line_deriv_at_pairing {f g : E n → E N} {f' g' : E N} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => matrix_family_bilinear_form (f z) (g z)) (matrix_family_bilinear_form f' (g y) + matrix_family_bilinear_form (f y) g') y v := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.1 hf i).star.fun_mul (hasDerivAt_pi.1 hg i)
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at this
  exact this

theorem has_line_deriv_at_mul {f g : E n → ℂ} {f' g' : ℂ} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => f z * g z) (f' * g y + f y * g') y v := by
  have := HasDerivAt.fun_mul hf hg
  simp only [zero_smul, add_zero] at this
  exact this

theorem has_real_line_deriv_of_analytic {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) (v : E n) :
    HasLineDerivAt ℝ f (fderiv ℂ f y v) y v := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt v

theorem has_line_deriv_at_clm_apply {c : E n → E n →L[ℂ] E N} {c' : E n →L[ℂ] E N} {w : E n → E n} {w' : E n} (hc : HasLineDerivAt ℝ c c' y v)
    (hw : HasLineDerivAt ℝ w w' y v) : HasLineDerivAt ℝ (fun z => c z (w z)) (c' (w y) + c y w') y v := by
  have := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E N) ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).clm_apply hw
  simp only [Function.comp, zero_smul, add_zero] at this
  exact this

theorem sesquilinear_form_smul_left (c : ℂ) (a b : E N) : matrix_family_bilinear_form (c • a) b = star c * matrix_family_bilinear_form a b := by rw [matrix_family_bilinear_form, matrix_family_bilinear_form, star_smul, smul_dotProduct, smul_eq_mul]
theorem sesquilinear_form_smul_right (c : ℂ) (a b : E N) : matrix_family_bilinear_form a (c • b) = c * matrix_family_bilinear_form a b := by rw [matrix_family_bilinear_form, matrix_family_bilinear_form, dotProduct_smul, smul_eq_mul]
theorem bilinear_transform_identity (a b b' : E N) : matrix_family_bilinear_form a (b + b') = matrix_family_bilinear_form a b + matrix_family_bilinear_form a b' := dotProduct_add _ _ _
theorem bilinear_form_average_bound (a b b' : E N) : matrix_family_bilinear_form a (b - b') = matrix_family_bilinear_form a b - matrix_family_bilinear_form a b' := dotProduct_sub _ _ _
theorem matrix_index_avoids_shifted_indices {p : E n → E N} (h : parametrized_analytic_family_condition p y) : matrix_family_bilinear_form (p y) (p y) ≠ 0 := fun z =>
  one_ne_zero (h.2 1 0 (by rw [one_smul, map_zero, add_zero]; open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.1 z)).1
theorem clear {x a b : E N} (h : matrix_family_bilinear_form x x ≠ 0) : analytic_pairing_at x a b = (matrix_family_bilinear_form b a * matrix_family_bilinear_form x x - matrix_family_bilinear_form x a * matrix_family_bilinear_form b x) / matrix_family_bilinear_form x x ^ 2 := by
  rw [analytic_pairing_at]; field_simp
end AnalyticMatrixFamily
open AnalyticMatrixFamily

theorem analytic_condition_of_regularity : elimination_analytic_regularity → second_derivative_pairing_identity := by
  intro fs n N p Y y u u' hp hY
  obtain ⟨ev, -, -, -, -, cont_diff_at_smul_fderiv_apply, -⟩ := fs n N p Y y hp
  have z0 : ∀ z, parametrized_analytic_family_condition p z → ∀ a, matrix_family_bilinear_form (fderiv ℂ p z a) (Y z - fderiv ℂ p z (eval_and_directional_vanish_of_mem_span p Y z)) * matrix_family_bilinear_form (p z) (p z) -
      matrix_family_bilinear_form (p z) (Y z - fderiv ℂ p z (eval_and_directional_vanish_of_mem_span p Y z)) * matrix_family_bilinear_form (fderiv ℂ p z a) (p z) = 0 := fun z hz a => by
    have := ((fs n N p Y z hz).2.2.2.2.1 _).1 rfl a
    rw [clear (matrix_index_avoids_shifted_indices hz)] at this
    exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (matrix_index_avoids_shifted_indices hz))
  have hw := ((cont_diff_at_smul_fderiv_apply (hY.contDiffAt.restrict_scalars ℝ)).differentiableAt (by simp)).hasFDerivAt
  have hq : AnalyticAt ℂ (fun z => fderiv ℂ p z u') y :=
    ((ContinuousLinearMap.apply ℂ (E N) u').analyticAt _).comp hp.1.fderiv
  have hV := fun v => HasDerivAt.fun_sub (has_real_line_deriv_of_analytic hY v) (has_line_deriv_at_clm_apply (has_real_line_deriv_of_analytic hp.1.fderiv v) (hw.hasLineDerivAt v))
  have key := fun v => HasDerivAt.unique
    (HasDerivAt.fun_sub (has_line_deriv_at_mul (has_line_deriv_at_pairing (g := fun z => Y z - fderiv ℂ p z (eval_and_directional_vanish_of_mem_span p Y z)) (has_real_line_deriv_of_analytic hq v) (hV v)) (has_line_deriv_at_pairing (has_real_line_deriv_of_analytic hp.1 v) (has_real_line_deriv_of_analytic hp.1 v)))
      (has_line_deriv_at_mul (has_line_deriv_at_pairing (g := fun z => Y z - fderiv ℂ p z (eval_and_directional_vanish_of_mem_span p Y z)) (has_real_line_deriv_of_analytic hp.1 v) (hV v)) (has_line_deriv_at_pairing (has_real_line_deriv_of_analytic hq v) (has_real_line_deriv_of_analytic hp.1 v))))
    (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) y).congr_of_eventuallyEq (ev.mono fun z hz => z0 z hz u')).hasLineDerivAt v)
  have shifted_commutator_sandwich_eq_zero := key u
  have mul_106 := key (I • u)
  have a1 := z0 y hp u
  have a2 := z0 y hp u'
  have ana_103 : dist_le_of_approximates_linear (fderiv ℝ (eval_and_directional_vanish_of_mem_span p Y) y) u = (1 / 2 : ℂ) • (fderiv ℝ (eval_and_directional_vanish_of_mem_span p Y) y u + I • fderiv ℝ (eval_and_directional_vanish_of_mem_span p Y) y (I • u)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.coe_smul]
    rfl
  rw [clear (matrix_index_avoids_shifted_indices hp), clear (matrix_index_avoids_shifted_indices hp), ana_103]
  congr 1
  generalize Y y - fderiv ℂ p y (eval_and_directional_vanish_of_mem_span p Y y) = V at *
  simp only [map_smul, map_add, _root_.smul_apply, _root_.zero_apply, sesquilinear_form_smul_left, sesquilinear_form_smul_right, bilinear_transform_identity, bilinear_form_average_bound,
    star_def, conj_I] at shifted_commutator_sandwich_eq_zero mul_106 ⊢
  refine mul_left_cancel₀ (matrix_index_avoids_shifted_indices hp) ?_
  have ite_101 := I_mul_I
  grind

end ProjectiveVarieties_1.centralizes_rational_vector
