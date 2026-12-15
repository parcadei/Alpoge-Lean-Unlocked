import P.InseparableResidueComparison_M45289
import P.DiscriminantOfDedekind_M27228

set_option autoImplicit false

open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1

theorem ProjectiveVarieties_1.E.polynomial_descent_property.matrix_action_on_polynomial_map {s N : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A)
    (F : ProjectiveVarieties_1.matrix_coordinate_polynomial s N A) : ProjectiveVarieties_1.matrix_action_on_polynomial (g.map ψ) (map ψ F) = map ψ (ProjectiveVarieties_1.matrix_action_on_polynomial g F) := by
  unfold ProjectiveVarieties_1.matrix_action_on_polynomial
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    simp only [map_mul, map_X, aeval_X, map_sum, map_C, Matrix.map_apply]

theorem ProjectiveVarieties_1.E.finite_data_of_height_transfer : ProjectiveVarieties_1.ReductionAndAtlasHypotheses → ProjectiveVarieties_1.E.EffectiveHeightTransferHypotheses → ProjectiveVarieties_1.E.matrix_polynomial_height_from_uniform_data := by
  intro _ e
  obtain ⟨integer_ring_criterion_of_saturation, h4, valuation_absolute_value_bound_2⟩ := e.number_field_condition_9
  have arithmetic_analytic_parametrization_base_change := e.primitive_recursive
  have block_diagonal_adjoint := e.log_exp_condition
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((arithmetic_analytic_parametrization_base_change _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((arithmetic_analytic_parametrization_base_change _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have submodule_size_bound : Computable fun σ => (σ + 1) ^ (σ * σ) := ((arithmetic_analytic_parametrization_base_change _ _).2 (ad i0 (cs 1)) (mu i0 i0)).2.2.1
  have mono : ∀ {L : Type} [Field L] {x : L} {H H' : ℝ}, H ≤ H' → Pol_100 H x → Pol_100 H' x := fun l h =>
    ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩
  refine ⟨fun σ => integer_ring_criterion_of_saturation σ * ((σ + 1) ^ (σ * σ) + 1) + 0 + 1 + (σ + 1) ^ (σ * σ),
    ad (ad (ad (mu h4 (ad submodule_size_bound (cs 1))) (cs 0)) (cs 1)) submodule_size_bound, ?_⟩
  intro σ s N n d a b K _ _ F hσ _ _ k T p φ y τ H h_loc_22116 h_loc_8457 H0 ⟨g, g', gg, integral_projection_criterion, ac⟩ sz
  beta_reduce
  obtain ⟨L, _, _, ψ, u, fd, dl, rfl, rfl⟩ := exists_common_algebraic_extension φ gg fun i j => by
    obtain ⟨a, a0, v, z⟩ := integral_projection_criterion i j
    choose P _ hP using v
    have q : ∀ k, φ (aeval y (P k)) = a k := fun k => (comp_aeval_apply y φ.toIntAlgHom (P k)).trans (hP k)
    exact ⟨fun k => aeval y (P k), fun o => a0 (_root_.funext fun k =>
      (q k).symm.trans ((congrArg φ (congrFun o k)).trans (map_zero φ))), by simpa only [q] using z⟩
  have := NumberField.of_module_finite K L
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have h_le_6308 : N ≤ σ := by omega
  have real_linear_combination : finrank ℚ L ≤ (σ + 1) ^ (σ * σ) * finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ (dl.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ h_loc_22116) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul h_le_6308 h_le_6308))))
  generalize (σ + 1) ^ (σ * σ) = m at real_linear_combination ⊢
  have analytic_at_of_local_condition := (block_diagonal_adjoint 0 0 _ 0 0 H H r1 H0).1
  have s2 : ∀ i, Pol_100 (norm_sq_mul_pow_le_sum_of_squares 0 (finrank ℚ K) H) ((algebraMap K L ∘ τ) i) := fun i => mono analytic_at_of_local_condition
    ⟨(sz i).1.imp fun c q => ⟨q.1, q.2.1, by
      have := q.2.2.algebraMap (B := L)
      rwa [map_mul, map_natCast] at this⟩, fun j => (sz i).2 (j.comp (algebraMap K L))⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, u, real_linear_combination.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun α => ?_⟩
  refine mono (((block_diagonal_adjoint (integer_ring_criterion_of_saturation σ) _ _ _ m H H r1 H0).2.2.2.2.2.2.1 real_linear_combination).1.trans
      ((block_diagonal_adjoint _ _ _ _ 0 H H r1 H0).2.2.1 (Nat.le_add_right _ _) le_rfl le_rfl))
    (valuation_absolute_value_bound_2 σ k h_loc_22116 p h_loc_8457 L _ _ _ (H0.trans analytic_at_of_local_condition) s2 (((e.transfer _ L ℂ ψ 0 k 0 (algebraMap K L ∘ τ)).1 _).1 ?_))
  have q := ac α
  rw [← map_map, ProjectiveVarieties_1.E.polynomial_descent_property.matrix_action_on_polynomial_map, coeff_map] at q
  exact q
