module
public import P.NumberFieldPolynomialCondition_M67458

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open Complex

private lemma is_compact_positivity_locus (n : ℕ) : IsCompact {x : Fin n → ℂ | all_coordinates_norm_one x} := by
  have h : {x : Fin n → ℂ | all_coordinates_norm_one x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [all_coordinates_norm_one, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere _ _

private lemma continuous_on_coordinate_zpow {n : ℕ} (k : Fin n) (p : ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => x k ^ p) {x | all_coordinates_norm_one x} :=
  (continuous_apply k).continuousOn.zpow₀ p fun x hx => Or.inl fun h => by
    have h1 : ‖x k‖ = 1 := hx k
    rw [h, norm_zero] at h1
    exact zero_ne_one h1

private lemma continuous_on_laurent_monomial {n : ℕ} (b : Fin n → ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => laurent_monomial x b) {x | all_coordinates_norm_one x} := by
  unfold laurent_monomial
  exact continuousOn_finsetProd _ fun k _ => continuous_on_coordinate_zpow k (b k)

private lemma continuous_on_perturbed_laurent {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (D : ℕ)
    (t : ℝ) :
    ContinuousOn (fun x => (laurent_polynomial_eval c e x).re + t * complex_vector_weight D x) {x | all_coordinates_norm_one x} := by
  unfold laurent_polynomial_eval complex_vector_weight
  refine ContinuousOn.add (continuous_re.comp_continuousOn ?_) (continuousOn_const.mul ?_)
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (continuous_on_laurent_monomial _)
  · exact continuousOn_finsetSum _ fun k _ => continuous_re.comp_continuousOn
      ((continuous_on_coordinate_zpow k _).add (continuous_on_coordinate_zpow k _))

private def weighted_phase_action {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) : Fin n → ℂ :=
  fun k => x k * cexp (θ * ((δ k : ℂ) * I))

private lemma positivity_condition_phase_twist {n : ℕ} {x : Fin n → ℂ} (hx : all_coordinates_norm_one x) (δ : Fin n → ℤ)
    (θ : ℝ) : all_coordinates_norm_one (weighted_phase_action x δ θ) := by
  intro k
  have h : (θ : ℂ) * ((δ k : ℂ) * I) = ((θ * δ k : ℝ) : ℂ) * I := by push_cast; ring
  change ‖x k * cexp (θ * ((δ k : ℂ) * I))‖ = 1
  rw [norm_mul, hx k, h, norm_exp_ofReal_mul_I, one_mul]

private lemma torus_path_zero {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) : weighted_phase_action x δ 0 = x := by
  funext k
  simp [weighted_phase_action]

private lemma phase_twist_zpow {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) (k : Fin n)
    (p : ℤ) : weighted_phase_action x δ θ k ^ p = x k ^ p * cexp (θ * (((p * δ k : ℤ) : ℂ) * I)) := by
  change (x k * cexp (θ * ((δ k : ℂ) * I))) ^ p = _
  rw [mul_zpow, ← exp_int_mul]
  congr 2
  push_cast
  ring

private lemma laurent_monomial_torus_path {n : ℕ} (x : Fin n → ℂ) (δ b : Fin n → ℤ) (θ : ℝ) :
    laurent_monomial (weighted_phase_action x δ θ) b =
      laurent_monomial x b * cexp (θ * (((∑ k, b k * δ k : ℤ) : ℂ) * I)) := by
  simp only [laurent_monomial, phase_twist_zpow, Finset.prod_mul_distrib, ← exp_sum]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

private lemma has_deriv_at_sum_exp_zero {ι : Type*} (S : Finset ι) (a r : ι → ℂ) :
    HasDerivAt (fun θ : ℝ => ∑ i ∈ S, a i * cexp (θ * (r i * I)))
      (∑ i ∈ S, a i * (r i * I)) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * (r i * I)) (1 * (r i * I)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const _
  simpa using h1.cexp.const_mul (a i)

private lemma laurent_polynomial_torus_path {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    laurent_polynomial_eval c e (weighted_phase_action x δ θ) = ∑ i, c i * laurent_monomial x (e i) *
      cexp (θ * (((∑ k, e i k * δ k : ℤ) : ℂ) * I)) := by
  simp only [laurent_polynomial_eval, laurent_monomial_torus_path, mul_assoc]

private lemma symmetric_powers_torus_path {s : ℕ} (D : ℕ) (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    complex_vector_weight D (weighted_phase_action x δ θ) =
      (∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
        ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I))).re := by
  simp only [complex_vector_weight, phase_twist_zpow, ← Finset.sum_add_distrib, re_sum]

private lemma neg_zpow_eq_conj_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) (D : ℕ) :
    z ^ (-(D : ℤ)) = (starRingEnd ℂ) (z ^ (D : ℤ)) := by
  have h : normSq (z ^ (D : ℤ)) = 1 := by
    rw [normSq_eq_norm_sq, norm_zpow, hz, one_zpow, one_pow]
  rw [zpow_neg, inv_def, h, inv_one, ofReal_one, mul_one]

private lemma sub_conj_eq_of_stationary (S w : ℂ) (D : ℕ) {t : ℝ} (ht : 0 < t) (hD : D ≠ 0)
    (h1 : (I * S).im = 0) (h2 : (I * S + t * (I * D * (w - (starRingEnd ℂ) w))).re = 0) :
    w - (starRingEnd ℂ) w = -(1 / (t * D)) * S := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  simp at h1 h2
  apply Complex.ext
  · simp [h1]
  · simp [h1]
    field_simp
    linarith

theorem laurent_minimum_critical_point_condition_holds : laurent_minimum_critical_point_condition := by
  intro s m c e h_loc_17422 D t ht
  have eva_108 : ({x | all_coordinates_norm_one x} : Set (Fin s → ℂ)).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  obtain ⟨x, h_loc_6446, stable_subspace_of_commuting_span⟩ :=
    (is_compact_positivity_locus s).exists_isMinOn eva_108 (continuous_on_perturbed_laurent c e D t)
  refine ⟨x, h_loc_6446, fun y hy => stable_subspace_of_commuting_span hy, fun j => ?_⟩
  set S := ∑ i, (e i j : ℂ) * c i * laurent_monomial x (e i) with hS
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp
  set δ : Fin s → ℤ := Pi.single j 1 with hδ
  have hsum : ∀ b : Fin s → ℤ, ∑ k, b k * δ k = b j := by
    intro b
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
  set F : ℝ → ℂ := fun θ => laurent_polynomial_eval c e (weighted_phase_action x δ θ) with hF
  have h_diff_80 : HasDerivAt F (I * S) 0 := by
    have h := has_deriv_at_sum_exp_zero Finset.univ (fun i => c i * laurent_monomial x (e i))
      (fun i => ((∑ k, e i k * δ k : ℤ) : ℂ))
    simp only [hsum] at h
    convert h using 1
    · funext θ
      simp only [hF, laurent_polynomial_torus_path, hsum]
    · rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  set P : ℝ → ℂ := fun θ =>
    ∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
      ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I)) with hP
  have h_loc_13041 : HasDerivAt P (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ)))) 0 := by
    have h := (has_deriv_at_sum_exp_zero Finset.univ (fun k => x k ^ (D : ℤ))
      (fun k => (((D : ℤ) * δ k : ℤ) : ℂ))).add
      (has_deriv_at_sum_exp_zero Finset.univ (fun k => x k ^ (-(D : ℤ)))
      (fun k => ((-(D : ℤ) * δ k : ℤ) : ℂ)))
    convert h using 1
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk],
      Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
    ring
  have hG : HasDerivAt (fun θ => (F θ + t * P θ).re)
      ((I * S + t * (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ))))).re) 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h_diff_80.add (h_loc_13041.const_mul (t : ℂ)))
  have hloc : IsLocalMin (fun θ => (F θ + t * P θ).re) 0 := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have key : ∀ θ' : ℝ, (F θ' + t * P θ').re =
        (laurent_polynomial_eval c e (weighted_phase_action x δ θ')).re + t * complex_vector_weight D (weighted_phase_action x δ θ') := by
      intro θ'
      simp only [hF, hP, symmetric_powers_torus_path, add_re, re_ofReal_mul]
    change (F 0 + t * P 0).re ≤ (F θ + t * P θ).re
    rw [key, key, torus_path_zero]
    exact stable_subspace_of_commuting_span (positivity_condition_phase_twist h_loc_6446 δ θ)
  have h2 := hloc.hasDerivAt_eq_zero hG
  have h1 : (I * S).im = 0 := by
    have hc : HasDerivAt (fun θ => (F θ).im) (I * S).im 0 :=
      imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h_diff_80
    have hz : (fun θ => (F θ).im) = fun _ => (0 : ℝ) := by
      funext θ
      exact h_loc_17422 _ (positivity_condition_phase_twist h_loc_6446 δ θ)
    rw [hz] at hc
    exact hc.unique (hasDerivAt_const _ _)
  rw [neg_zpow_eq_conj_of_norm_one (h_loc_6446 j)] at h2 ⊢
  exact sub_conj_eq_of_stationary S _ D ht hD.ne' h1 h2

end w_arith.Roth_1.Subspace_1
