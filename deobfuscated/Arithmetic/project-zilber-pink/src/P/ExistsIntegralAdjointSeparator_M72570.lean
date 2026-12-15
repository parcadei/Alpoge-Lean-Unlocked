import P.HomogeneousGluingBaseChange_M09945

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H.PolynomialDifferentiation_1
open MvPolynomial W W.IntegralPolynomials_2 A K

def exists_integral_adjoint_separator {e : ℕ} (s : Fin (e + 1) → ℂ) (a G : ℂ) (m : ℕ) (o : Option (Option (Fin e))) : ℂ :=
  o.elim (G / s 0 ^ m) (·.elim (a / s 0) fun j => s j.succ / s 0)

theorem dehomogenized_polynomial_vanishing {α : Type} {Y : Set α} {e : ℕ} {s : α → Fin (e + 1) → ℂ} (h : compatible_level_coordinates Y s) (F : MvPolynomial (Fin e) ℂ)
    (k : ∀ x ∈ Y, s x 0 ≠ 0 → eval (fun j => s x j.succ / s x 0) F = 0) : F = 0 := by
  obtain ⟨N, R, a, b⟩ : ∃ N, ∃ R : MvPolynomial (Fin (e + 1)) ℂ, R.IsHomogeneous N ∧ ∀ x : Fin (e + 1) → ℂ, x 0 ≠ 0 →
      eval x R = x 0 ^ N * eval (fun j => x j.succ / x 0) F := by
    clear k
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ a, by simp⟩
    | add _ _ p q =>
      obtain ⟨N, R, a, b⟩ := p
      obtain ⟨N', R', a', b'⟩ := q
      exact ⟨N + N', _, (a.mul (isHomogeneous_X_pow 0 N')).add ((isHomogeneous_X_pow 0 N).mul a'), fun x u => by
        simp only [map_add, map_mul, map_pow, eval_X, b x u, b' x u]; ring⟩
    | mul_X _ j p =>
      obtain ⟨N, R, a, b⟩ := p
      exact ⟨N + 1, _, a.mul (isHomogeneous_X ℂ j.succ), fun x u => by simp only [map_mul, eval_X, b x u]; field_simp; ring⟩
  have := h _ _ (a.mul (isHomogeneous_X ℂ 0)) fun x m => by
    rw [map_mul, eval_X]
    exact mul_eq_zero.2 ((ne_or_eq _ 0).imp_left fun u => by rw [b _ u, k x m u, mul_zero])
  obtain rfl := (mul_eq_zero.1 this).resolve_right (X_ne_zero _)
  exact MvPolynomial.funext fun p => by simpa using (b (Fin.cons 1 p) one_ne_zero).symm

theorem exists_homogeneous_tripotent_polynomial {α : Type} {Y : Set α} {e r n : ℕ} {u : α → Option (Fin r) → ℂ} {A : Fin (e + 1) → Fin r → ℂ} {s : α → Fin (e + 1) → ℂ}
    (hs : ∀ x j, ∑ k, A j k * u x (some k) = s x j) (fa : ∀ T, SubspaceDivisorData T → (∀ j, bilinear_indexed_matrix Y (exists_nonarchimedean_approximation n) u (homogeneous_gluing_base_change some (A j)) ∈ T) → ∀ x, x ∈ T)
    (is_term_eval_section : ∀ t ∈ hypersurface_coefficient_family Y (exists_nonarchimedean_approximation n) u, t none ≠ 0 → t ∈ PeriodGrowthBounds Y (exists_nonarchimedean_approximation n) u) {d₁ d₂ : ℂ} {i : Fin r} {v : Option (Option (Fin e)) → ℂ}
    (ld : ∀ P, (∀ x ∈ Y, s x 0 ≠ 0 → eval (exists_integral_adjoint_separator (s x) (d₁ * u x (some i)) (d₂ * u x none) n) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ Y, s x 0 ≠ 0 ∧ v = exists_integral_adjoint_separator (s x) (d₁ * u x (some i)) (d₂ * u x none) n := by
  have lc : ∀ (l : ℂ) x j, eval (fun o => l ^ exists_nonarchimedean_approximation n o * u x o) (homogeneous_gluing_base_change some (A j)) = l * s x j := fun l x j => by
    rw [eval_linear_combination, ← hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [exists_nonarchimedean_approximation, Option.elim_some]; ring
  let g : Option (Option (Option (Fin e))) → MvPolynomial (Option (Fin r)) ℂ := fun o =>
    o.elim (homogeneous_gluing_base_change some (A 0)) (·.elim (C d₂ * X none) (·.elim (C d₁ * X (some i)) fun j => homogeneous_gluing_base_change some (A j.succ)))
  have ge : ∀ x o, eval (fun o => (s x 0)⁻¹ ^ exists_nonarchimedean_approximation n o * u x o) (g (some o)) = exists_integral_adjoint_separator (s x) (d₁ * u x (some i)) (d₂ * u x none) n o := by
    rintro x (_ | _ | j)
    · simp only [g, exists_integral_adjoint_separator, exists_nonarchimedean_approximation, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · simp only [g, exists_integral_adjoint_separator, exists_nonarchimedean_approximation, Option.elim_none, Option.elim_some, map_mul, eval_C, eval_X]; ring
    · exact (lc _ x _).trans (inv_mul_eq_div _ _)
  obtain ⟨t, a, b⟩ := up g (fun T k s => fa T k (Fin.cases (s none) fun j => s (some (some (some j))))) (·.elim 1 v) fun F k => by
    have e : ∀ v : Option (Option (Fin e)) → ℂ, eval v (aeval (fun o : Option _ => o.elim 1 X) F) = eval (·.elim 1 v) F :=
      fun v => (ev_aeval _ _ _).trans (congrArg (eval · F) (_root_.funext fun o => by cases o <;> simp))
    rw [← e]
    refine ld _ fun x a s0 => ?_
    rw [e, ← cayley_transform_eq_iff.1 k _ ⟨x, a, (s x 0)⁻¹, rfl⟩, ev_aeval]
    exact congrArg (eval · F) (_root_.funext fun o => o.casesOn ((lc _ x 0).trans (inv_mul_cancel₀ s0)).symm fun o => (ge x o).symm)
  obtain ⟨x, a', l, rfl⟩ := is_term_eval_section t a fun q => v0 ((b (some none)).symm.trans (by simp [g, q]))
  have k : l * s x 0 = 1 := (lc l x 0).symm.trans (b none)
  obtain rfl := eq_inv_of_mul_eq_one_left k
  exact ⟨x, a', right_ne_zero_of_mul_eq_one k, _root_.funext fun o => (b (some o)).symm.trans (ge x o)⟩

theorem exists_exponential_counting_parameters {a s W δ F K C u t : ℝ} {n w e : ℕ} (a0 : 0 ≤ a) (s0 : 0 < s) (eventually_zero_of_wronskian_eq_zero : 0 < W) (fixed_subfield : 0 ≤ F) (u0 : 0 ≤ u) (t0 : 0 < t)
    (C0 : 0 ≤ C) (l : F ≤ C * δ) (h : a ^ (n * e) * (s ^ e * δ) ^ (w * (n + 1) * e + 1) ≤ K * W ^ (w * (n + 1) * e)) :
    (u * a / s / (t * W ^ w / s ^ (w * e + 1)) * F ^ w) ^ (n * e) * F ^ (w * e + 1) ≤
      (u / t) ^ (n * e) * C ^ (w * (n + 1) * e + 1) * K / t ^ e * (t * W ^ w / s ^ (w * e + 1)) ^ e :=
  calc _ = (u / t) ^ (n * e) * (a ^ (n * e) * (s ^ e * F) ^ (w * (n + 1) * e + 1)) / (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by
        simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring
    _ ≤ (u / t) ^ (n * e) * (a ^ (n * e) * (s ^ e * (C * δ)) ^ (w * (n + 1) * e + 1)) / (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by
        gcongr
    _ = (u / t) ^ (n * e) * (C ^ (w * (n + 1) * e + 1) * (a ^ (n * e) * (s ^ e * δ) ^ (w * (n + 1) * e + 1))) /
          (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by rw [mul_left_comm (s ^ e), mul_pow C, mul_left_comm (a ^ _)]
    _ ≤ (u / t) ^ (n * e) * (C ^ (w * (n + 1) * e + 1) * (K * W ^ (w * (n + 1) * e))) /
          (W ^ (w * n * e) * s ^ ((w * e + 1) * e)) := by gcongr
    _ = _ := by simp only [mul_pow, div_pow, ← pow_mul]; field_simp; ring

variable {D : IsHypersurfacePresentation} {M w r Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {y : complex_coordinate_condition D.n ℝ} {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ}
  {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ} {A : Fin (differential_anticommutes_with_action D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
variable (w z β A lam d₁ d₂ i) in
abbrev smul_aeval_mem_of_integral (x : complex_coordinate_condition D.n ℝ) : Option (Option (Fin (differential_anticommutes_with_action D))) → ℂ :=
  exists_integral_adjoint_separator (coordinate_row_pairing z A x) (d₁ * z x i) (d₂ * (lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) x ^ w)) (w * (differential_anticommutes_with_action D + 1) + 1)

theorem polynomial_vanishing_of_nonzero_pairing (bs : absolute_value_hypothesis) (exi_145 : field_range_continuous_differential_condition) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (c : ConvexCoordinateChart D β cd) (E : TaggedMatrixPreservation D M w z Δ) (group_action_of_lie_data : coordinate_expansion_condition z A) {v}
    (ld : ∀ P, (∀ x ∈ D.X, coordinate_row_pairing z A x 0 ≠ 0 → eval (smul_aeval_mem_of_integral w z β A lam d₁ d₂ i x) P = 0) → eval v P = 0) (v0 : v none ≠ 0) :
    ∃ x ∈ D.X, coordinate_row_pairing z A x 0 ≠ 0 ∧ v = smul_aeval_mem_of_integral w z β A lam d₁ d₂ i x :=
  have S : OrthogonalMatrixSplitting M w z (exists_nonarchimedean_approximation (w * (differential_anticommutes_with_action D + 1) + 1)) (fun x o => o.elim (lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) x ^ w) (z x)) some :=
    ⟨fun o => o.casesOn (tripotent_decomposition_const_mul_1 lam (orthogonal_decomposition_pow (auxiliary_polynomial_derivative_bound pr E c.bs A) w)) fun k => (mul_one w).symm ▸ E.exists_valuation_comparison_family k, fun _ => rfl, fun _ _ => rfl⟩
  exists_homogeneous_tripotent_polynomial (s := coordinate_row_pairing z A) (fun _ _ => rfl) (forall_mem_of_matrix_generators E E.pos.2.1 S group_action_of_lie_data) (fun t a b => c.etale_solution_iff bs exi_145 E S (isWeightedHomogeneous_X ℂ _ none)
    (by simp only [eval_X]; exact c.tagged_matrix_power_bound E A lam) a (by rwa [eval_X])) ld v0

end finite_scale_index.polynomial_differential_condition_15.H.PolynomialDifferentiation_1
