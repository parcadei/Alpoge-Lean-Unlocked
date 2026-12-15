import P.AnalyticLocalSection_M94713
import P.ExistsBoundedLocalIdealExpansion_M58657

set_option autoImplicit false
namespace ProjectiveVarieties_1
open MvPolynomial SmoothHypersurfaces_1 IntegralMatrixPolynomials_1

theorem IntegralMatrixPolynomials_1.polynomial_coordinate_bound (cr : linear_system_solution_quot_size_bound) {N n a c : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (e : ℕ) (γ : map_111 N n a A) (G : Fin c → is_polynomial_map N A)
    (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) :
    map ψ (rel e γ G κ μ l l' S S') = rel e (fun l S => map ψ (γ l S)) (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) κ μ l l' S S' := by
  have h : ∀ s : Fin (n + 1) → Fin N, map ψ (Matrix.of fun i j => idempotent_lift_bound G κ (μ i) (X (s j))).det =
      (Matrix.of fun i j => idempotent_lift_bound (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) κ (μ i) (X (s j))).det := fun s => by
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact ((cr N c A G κ (μ i)).2.2.2.2 B ψ (X (s j))).symm.trans (congrArg _ (map_X ψ (s j)))
  unfold rel
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_X, map_X, map_prod, map_prod]
  simp only [h]

theorem field_condition_of_polynomial_bounds : analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → linear_system_solution_quot_size_bound → analytic_estimate_condition_2 → finite_witness_for_polynomial_family_bounds := by
  intro uniform_bound_self_adjoint_integral_matrix gb cr ci N n d a b E J _ _ G₀ ⟨hom, analytic_reduction_of_algebraic_bounds, e, γ₀, can⟩
  have on : ∀ (A J : Type) [CommRing A] [Fintype J] (G : J → is_polynomial_map N A) (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
      power_series_evaluation_condition (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := fun A J _ _ G k _ φ x => ((gb N A J G).1 k φ x).1
  have number_field_evaluation_estimate : ∀ (J : Type) [Fintype J] (F : J → is_polynomial_map N E) f, polynomial_family_relation_1 F f → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ Ideal.span (Set.range F) :=
    fun J _ F f h => (uniform_bound_self_adjoint_integral_matrix N E (gen F)).2.2.2.2.1 f fun k _ φ x o => h k φ x ((on E J F k φ x).1 o)
  suffices h : IntegralMatrixHypotheses E fun A _ ι => ∀ G : J → is_polynomial_map N A, eval_eq_zero_of_aeval_eq_zero_of_indep ι G = G₀ → polynomial_map_family_bound (N - (n + 1)) G ∧ ∃ e γ, ExponentialIntegrabilityBounds n a b e (gen G) γ by
    obtain ⟨T, f, h⟩ := h
    exact ⟨T, f, fun A _ ι G i s q => ⟨fun j => IsHomogeneous.of_map i ((congrFun q j).symm ▸ hom j : (eval_eq_zero_of_aeval_eq_zero_of_indep ι G j).IsHomogeneous d), h A ι i s G q⟩⟩
  by_cases le : n + 1 ≤ N
  swap
  · refine (exists_computable_phase_bound number_field_evaluation_estimate (F₀ := G₀) (f₀ := 1) fun k _ φ x o => absurd ?_ le).mono fun A _ ι _ h G q => ?_
    · have o' := (on E J G₀ k φ x).2 o
      obtain ⟨w, c, tez_100, twm_100, -⟩ := can.2 k φ x o'.1 o'.2
      exact ((((gb N E J G₀).1 k φ x).2 o').2 n w ⟨tez_100, twm_100⟩).1
    · have z : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ¬ power_series_evaluation_condition (gen G) φ x := fun k _ φ x o =>
        one_ne_zero ((eval₂_one φ x).symm.trans (h G 1 (congrFun q) (map_one _) k φ x ((on A J G k φ x).1 o)))
      exact ⟨fun k _ φ x o => absurd o (z k φ x), 0, fun _ _ => 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 o => absurd ⟨x0, o⟩ (z k φ x)⟩
  have c := (ci N n a b e E J G₀ γ₀ analytic_reduction_of_algebraic_bounds le can.1).1 can
  obtain ⟨m, t, ht⟩ := IntegralMatrixPolynomials_1.fin (F := G₀) (H := fun s : {s : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) × is_polynomial_map N E //
      ∀ j, s.2.2 * G₀ j ∈ gen (G₀ ∘ s.1)} => s.1.2.2 * row_100 G₀ s.1.1 s.1.2.1) fun k _ φ x o => by
    obtain ⟨ι, κ, h, p, q⟩ := analytic_reduction_of_algebraic_bounds k φ x ((on E J G₀ k φ x).2 o)
    exact ⟨⟨(ι, κ, h), p⟩, q⟩
  have a1 := IntegralMatrixPolynomials_1.lift fun i => (t i).1.2.2
  have a2 := IntegralMatrixPolynomials_1.lift (Function.uncurry γ₀)
  have a3 := nz number_field_evaluation_estimate ht
  have le_one_sub_inv_mul := IntegralMatrixHypotheses.all fun i => IntegralMatrixHypotheses.all fun j => eventually_transfer_to_alg_closed_fields ((t i).2 j)
  have iterate_two_pow_le_ack := nz number_field_evaluation_estimate (F₀ := G₀) (H₀ := Function.uncurry γ₀) fun k _ φ x o => by
    obtain ⟨l, S, q⟩ := (c k φ x ((on E J G₀ k φ x).2 o)).1
    exact ⟨(l, S), q⟩
  have iterate_ack_le_higher_ack := IntegralMatrixHypotheses.all fun ι : Fin (N - (n + 1)) → J => IntegralMatrixHypotheses.all fun κ => IntegralMatrixHypotheses.all fun μ => IntegralMatrixHypotheses.all fun l => IntegralMatrixHypotheses.all fun l' => IntegralMatrixHypotheses.all fun S => IntegralMatrixHypotheses.all fun S' =>
    exists_computable_phase_bound number_field_evaluation_estimate (F₀ := G₀) (f₀ := rel e γ₀ (G₀ ∘ ι) κ μ l l' S S') fun k _ φ x o => (c k φ x ((on E J G₀ k φ x).2 o)).2 ι κ μ l l' S S'
  refine (a1.eve_100 (a2.eve_100 (a3.eve_100 (le_one_sub_inv_mul.eve_100 (iterate_two_pow_le_ack.eve_100 iterate_ack_le_higher_ack))))).mono ?_
  rintro A _ ι inj ⟨⟨h, evr_100⟩, ⟨γ, blm_100⟩, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ G rfl
  obtain rfl : (fun l S => map ι (γ (l, S))) = γ₀ := funext fun l => funext fun S => blm_100 (l, S)
  have s : polynomial_map_family_bound (N - (n + 1)) G := fun k _ φ x o => by
    obtain ⟨i, q⟩ := def_100 G (fun i => h i * row_100 G (t i).1.1 (t i).1.2.1) (fun _ => rfl)
      (fun i => (map_mul _ _ _).trans (congrArg₂ (· * ·) (evr_100 i) (((gb N A J G).2.2.2 E ι).2.1 _ _ _).symm)) k φ x ((on A J G k φ x).1 o)
    exact ⟨_, _, h i, fun j => par_102 i j (G ∘ (t i).1.1) _ (fun _ => rfl) ((map_mul _ _ _).trans (congrArg (· * map ι (G j)) (evr_100 i))), q⟩
  refine ⟨s, e, fun l S => γ (l, S), (ci N n a b e A J G _ s le fun l S => IsHomogeneous.of_map inj (can.1 l S)).2 fun k _ φ x o => ⟨?_,
    fun ι' κ μ l l' S S' => polynomial_matrix_data_1 ι' κ μ l l' S S' G _ (fun _ => rfl) (IntegralMatrixPolynomials_1.polynomial_coordinate_bound cr ι e _ _ κ μ l l' S S') k φ x ((on A J G k φ x).1 o)⟩⟩
  obtain ⟨i, q⟩ := auxiliary_height_bound G γ (fun _ => rfl) blm_100 k φ x ((on A J G k φ x).1 o)
  exact ⟨i.1, i.2, q⟩

end ProjectiveVarieties_1
