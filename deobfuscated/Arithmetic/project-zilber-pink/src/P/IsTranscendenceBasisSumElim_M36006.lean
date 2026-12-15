import P.FgAdjoinAndIsTranscendenceBasis_M15935

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le con_101 valuation_comparison_of_relations le_expansion exp_bound_mono exp_iterate_add)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem is_transcendence_basis_sum_elim (G : ValuationGrowthHypotheses) {𝒯} (local_congruence_of_intertwining : F.ProjectiveImageCriterion Y θ 𝒯) {V : Set A} (hV : F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) V) {e : ℕ}
    (hd : theta_family_bound θ (F.dim Y (F.exists_valuation_comparison_family θ) V) e V) : F.dim Y (F.exists_valuation_comparison_family θ) V ≤ Fintype.card κ ∧
    ∃ (c₀ : κ) (I : Fin (F.dim Y (F.exists_valuation_comparison_family θ) V) → κ), (∀ D f, matrix_function_bound D f → (∃ y, f y ≠ 0) →
      ∃ T ∈ V, θ T c₀ ≠ 0 ∧ f (fun i => F.exists_intermediate_field_with_indep_generators θ c₀ T (I i)) ≠ 0) ∧ ∀ c, ∃ f, matrix_function_bound e f ∧ (∃ y, f y ≠ 0) ∧
      ∀ T ∈ V, θ T c₀ ≠ 0 → f (fun o : Option _ => o.elim (F.exists_intermediate_field_with_indep_generators θ c₀ T c) fun i => F.exists_intermediate_field_with_indep_generators θ c₀ T (I i)) = 0 := by
  obtain ⟨T₀, h₀⟩ := hV.2.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (local_congruence_of_intertwining.ne T₀ (is_admissible_matrix.subfield_descent.combine_coordinate_families hV.1 h₀))
  have norm_sq_mul_pow_le_sum_of_squares : ∀ n ∈ {n | ∃ j : Fin n → κ, F.ideal_coordinate_condition_1 (F.vanishing_of_homogeneous_saturation θ c₀ V) j}, n ≤ Fintype.card κ := fun n ⟨j, hj⟩ => by
    simpa using Fintype.card_le_of_injective j fun a b e => X_injective (R := ℂ) (sub_eq_zero.1 (hj _ (by simp [e])))
  have m := Nat.sSup_mem (s := {n | ∃ j : Fin n → κ, F.ideal_coordinate_condition_1 (F.vanishing_of_homogeneous_saturation θ c₀ V) j}) ⟨0, Fin.elim0, fun P h => MvPolynomial.funext fun y => by
    have : eval _ (rename Fin.elim0 P) = 0 := h _ ⟨T₀, ⟨h₀, hc⟩, rfl⟩
    rw [eval_rename] at this
    rw [map_zero, ← this, Subsingleton.elim y]⟩ ⟨_, norm_sq_mul_pow_le_sum_of_squares⟩
  rw [show sSup {n | ∃ j : Fin n → κ, F.ideal_coordinate_condition_1 (F.vanishing_of_homogeneous_saturation θ c₀ V) j} = F.dim Y (F.exists_valuation_comparison_family θ) V from
    ((G.f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).2 V c₀ hV ⟨T₀, h₀, hc⟩).symm] at m
  refine ⟨norm_sq_mul_pow_le_sum_of_squares _ m, ?_⟩
  obtain ⟨I, hI⟩ := m
  refine ⟨c₀, I, fun D f ⟨P, _, p⟩ ⟨y, hy⟩ => by_contra fun hn => hy ?_, fun c => ?_⟩
  · rw [p, hI P ?_, map_zero]
    rintro _ ⟨T, t, rfl⟩
    exact (eval_rename I _ P).trans ((p _).symm.trans (by_contra fun z => hn ⟨T, t.1, t.2, z⟩))
  obtain ⟨P, p0, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩, p1⟩ := hd (Fin.cons c₀ (Fin.cons c I))
  have sc : ∀ x : Fin _ → ℂ, x 0 ≠ 0 → ∀ y : Option _ → ℂ, y none = x 1 / x 0 → (∀ i, y (some i) = x i.succ.succ / x 0) →
      aeval (fun k => Sum.elim id y (Fin.cons (α := fun _ => ℂ ⊕ Option _) (.inl 1)
        (Fin.cons (α := fun _ => ℂ ⊕ Option _) (.inr none) fun i => .inr (some i)) k)) P = (x 0)⁻¹ ^ k * eval x P :=
    fun x z y mixed_anticommutator_eq_scaled_delta y2 => by
      rw [← homogeneous_ideal_vanishes_smul mul_106]
      refine congrArg (eval · P) (funext fun i => ?_)
      refine Fin.cases (by simp [z]) (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp [mixed_anticommutator_eq_scaled_delta, div_eq_inv_mul]
      · simp [y2, div_eq_inv_mul]
  refine ⟨_, matrix_function_bound_of_aeval (mul_106.totalDegree_le.trans shifted_commutator_sandwich_eq_zero) _, ?_, fun T t z =>
    (sc (θ T ∘ Fin.cons c₀ (Fin.cons c I)) z _ rfl fun _ => rfl).trans (by rw [p1 T t, mul_zero])⟩
  obtain ⟨x, hx⟩ : ∃ x, eval x (X 0 * P) ≠ 0 := by_contra fun hn => mul_ne_zero (X_ne_zero 0) p0
    (MvPolynomial.funext fun x => not_not.1 fun z => hn ⟨x, z⟩)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hx
  exact ⟨fun o => o.elim (x 1 / x 0) fun i => x i.succ.succ / x 0,
    (sc x hx.1 _ rfl fun _ => rfl).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx.1)) hx.2)⟩
end is_admissible_matrix.period_block_projection
