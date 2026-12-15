import P.ValuationExtensionOfLocal_M75002
import P.FinrankAdjoinLeCardOfGaloisLabels_M56490
import P.FgAdjoinAndIsTranscendenceBasis_M67993
import P.HypersurfaceAnalyticMatrixCondition_M88707

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.C.PolynomialMatrixEvaluation_2
open Matrix MvPolynomial finite_scale_index finite_scale_index.fib_100.BoundedMatrixComparison ArithmeticMatrix ArithmeticMatrix.N ArithmeticMatrix.PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift power_series_order_ideal)

section
variable {σ m : Type} {a b : ℕ}
def InseparableResidueComparison (k : ℕ) (f : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ k ∧ ∀ w, eval w P = f w
def lie_coordinate_transform (k : ℕ) (M : (σ → ℂ) → Matrix m m ℂ) : Prop := ∀ i j, InseparableResidueComparison k (M · i j)
variable {f f' : (σ → ℂ) → ℂ} {M N : (σ → ℂ) → Matrix m m ℂ}
theorem InseparableResidueComparison.c (c : ℂ) : InseparableResidueComparison a fun _ : σ → ℂ => c := ⟨C c, (totalDegree_C c).trans_le a.zero_le, fun _ => eval_C _⟩
theorem InseparableResidueComparison.x (j : σ) : InseparableResidueComparison 1 fun w => w j := ⟨MvPolynomial.X j, (totalDegree_X j).le, fun _ => eval_X _⟩
theorem InseparableResidueComparison.up (h : InseparableResidueComparison a f) (l : a ≤ b) : InseparableResidueComparison b f := h.imp fun _ u => ⟨u.1.trans l, u.2⟩
theorem InseparableResidueComparison.add (h : InseparableResidueComparison a f) (k : InseparableResidueComparison a f') : InseparableResidueComparison a fun w => f w + f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), fun w => by rw [map_add, e, e']⟩
theorem InseparableResidueComparison.mul (h : InseparableResidueComparison a f) (k : InseparableResidueComparison b f') : InseparableResidueComparison (a + b) fun w => f w * f' w :=
  let ⟨P, p, e⟩ := h; let ⟨Q, q, e'⟩ := k; ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p q), fun w => by rw [map_mul, e, e']⟩
theorem InseparableResidueComparison.pol_100 {ι : Type} [Fintype ι] {g : ι → (σ → ℂ) → ℂ} (h : ∀ i, InseparableResidueComparison a (g i)) : InseparableResidueComparison a fun w => ∑ i, g i w := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun w => by simp only [map_sum, e]⟩
theorem InseparableResidueComparison.polynomial_expression_bound_map_of_monomials [Fintype σ] (φ : (σ → ℂ) →ₗ[ℂ] ℂ) : InseparableResidueComparison 1 φ := by
  classical
  exact (InseparableResidueComparison.pol_100 fun j => (InseparableResidueComparison.x j).mul (InseparableResidueComparison.c (a := 0) (φ fun k => if j = k then 1 else 0))).imp fun _ u =>
    ⟨u.1, fun w => (u.2 w).trans (φ.pi_apply_eq_sum_univ w).symm⟩
theorem lie_coordinate_transform.c (A : Matrix m m ℂ) : lie_coordinate_transform 0 fun _ : σ → ℂ => A := fun _ _ => InseparableResidueComparison.c _
theorem lie_coordinate_transform.t (h : lie_coordinate_transform a M) : lie_coordinate_transform a fun w => (M w)ᵀ := fun i j => h j i
theorem lie_coordinate_transform.mul [Fintype m] (h : lie_coordinate_transform a M) (k : lie_coordinate_transform b N) : lie_coordinate_transform (a + b) fun w => M w * N w := fun i j => InseparableResidueComparison.pol_100 fun l => (h i l).mul (k l j)
variable {D : IsHypersurfacePresentation}
theorem lie_coordinate_transform_difference [Fintype σ] (Z : (σ → ℂ) →ₗ[ℂ] complex_coordinate_condition D.n ℂ) (z : complex_coordinate_condition D.n ℂ) : lie_coordinate_transform 2 fun w => D.e2 (Z w - z) := by
  have h : lie_coordinate_transform 1 fun w => finite_scale_index.ad D.L ℂ (Z w - z) := fun i j => ((InseparableResidueComparison.polynomial_expression_bound_map_of_monomials (entryLinearMap ℂ ℂ i j ∘ₗ finite_family_element.matrix_to_derivation_polynomial D.L ℂ ∘ₗ Z)).add
    (InseparableResidueComparison.c (finite_scale_index.ad D.L ℂ (-z) i j))).imp fun _ u => ⟨u.1, fun w => (u.2 w).trans (by beta_reduce; rw [sub_eq_add_neg, finite_family_element.ad_add_3]; rfl)⟩
  simp only [IsHypersurfacePresentation.e2, sq]
  exact fun i j => ((InseparableResidueComparison.c _).add ((h i j).up one_le_two)).add ((InseparableResidueComparison.c (a := 0) 2⁻¹).mul (h.mul h i j))
theorem valuation_specialization_of_integral_generator {M : (σ → ℂ) → transform_compatible D.n ℂ} (z : complex_coordinate_condition D.n ℝ) (h : lie_coordinate_transform a M) : ∃ (ι : Type) (Q : ι → MvPolynomial σ ℂ), (∀ l, (Q l).totalDegree ≤ a) ∧
    ∀ w, (∀ l, eval w (Q l) = 0) ↔ D.weighted_witt_matrix_condition (M w) z := by
  choose P p e using ((lie_coordinate_transform.c (D.pm z)).mul h).mul (lie_coordinate_transform.c (1 - D.pm z))
  choose P' p' e' using ((lie_coordinate_transform.c (1 - D.exi_101 z)).mul h).mul (lie_coordinate_transform.c (D.exi_101 z))
  refine ⟨Fin D.n × Fin D.n ⊕ Fin D.n × Fin D.n, Sum.elim (fun q => P q.1 q.2) fun q => P' q.1 q.2,
    Sum.rec (fun q => (p _ _).trans (by omega)) fun q => (p' _ _).trans (by omega), fun w => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, e, e']
  exact and_congr Matrix.ext_iff Matrix.ext_iff
end

theorem rel : siegel_family_number_field_valuation_condition := fun g r B μ => by
  have weighted_projectors_mul_inverse := finite_scale_index.L.zilber_pink_height_bound_holds_2
  obtain ⟨ι, R, d, hR⟩ := is_admissible_matrix.MultivariatePolynomialRelations.exists_bounded_defining_equations (g + r) μ.1 μ.2 (power_series_order_ideal (g + r) × power_series_order_ideal (g + r))
  obtain ⟨n, ν⟩ := exists_fixed_tripotent_of_idempotent B.real_bound_of_theta_relations
  obtain ⟨τ₀, t₀, -⟩ := B.real_bound_of_theta_relations.2.2.2.2.1.2.2 (finite_scale_index.N.AnalyticPolynomialMaps.frame_residual (D := B.LieDirectSumDecomposition))
  have frame_residual := finite_scale_index.N.AnalyticPolynomialMaps.frame_residual (D := B.D)
  let T : (FiniteRelationWitnesses B r ⊕ is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ) →ₗ[ℂ] WittCoordinateLift (g + r) :=
    ⟨⟨fun w => of fun i j => w (.inr (.inl (i, j))), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Z := append_linear_map ℂ B.e ∘ₗ (n ∘ₗ restrict_witt_coordinates ∘ₗ T).prod (LinearMap.funLeft ℂ ℂ fun i => Sum.inr (Sum.inr i))
  have p := lie_coordinate_transform_difference Z (bound_succ_of_transfer B.e (n τ₀) 0)
  have p' : lie_coordinate_transform 1 fun w : FiniteRelationWitnesses B r ⊕ is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n → ℂ => homogeneous_eval_ne_zero_and_place fun e => w (.inl e) := fun i j => InseparableResidueComparison.x (Sum.inl (Sum.inr (i, j)))
  obtain ⟨ι', Q, q, hQ⟩ := valuation_specialization_of_integral_generator (bound_succ_of_transfer B.e (B.π τ₀) B.D.y₀) (((((lie_coordinate_transform.c (scaled_mul_mem_filtration B.E.L ℂ)⁻¹).mul p.t).mul (lie_coordinate_transform.c (scaled_mul_mem_filtration B.E.L ℂ))).mul p').mul p)
  refine ⟨ι ⊕ ι', Sum.elim (fun l => rename (Sum.map Sum.inl Sum.inl) (R l)) Q, Sum.rec (fun l => (totalDegree_rename_le _ _).trans
    ((d l).trans (by omega))) fun l => (q l).trans (by omega), fun v x m => Sum.forall.trans (and_congr
      (Iff.trans (forall_congr' fun l => ?_) (hR (fun e => v (.inl e)) x.1).1) ((hQ _).trans ?_))⟩
  · rw [Sum.elim_inl, eval_rename]
    exact Eq.congr_left (congrArg (eval · (R l)) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  have c := ((finite_scale_index.L.hypersurface_analytic_matrix_condition B.D).1 _ frame_residual).2 _ m.2
  have e : B.E.e2 (Z (Sum.elim v (smooth_transition_chain_rule x)) - bound_succ_of_transfer B.e (n τ₀) 0) =
      bilinear_operation_bound ℂ B.e (B.LieDirectSumDecomposition.e2 (n (is_admissible_matrix.local_component_lifting x.1 - τ₀)), B.D.e2 (B.D.co B.D.y₀ x.2)) := by
    rw [← paired_embedding_apply B.prod_map_permuted_ratio, map_sub, ← sub_zero (B.D.co _ _), ← transfer_sub]
    rfl
  have a := product_field_automorphism_pair B.prod_map_permuted_ratio ((weighted_projectors_mul_inverse _).1 _ (ν.nil (is_admissible_matrix.local_component_lifting x.1 - τ₀))) ((weighted_projectors_mul_inverse _).1 _ (((weighted_projectors_mul_inverse _).2.2 _ frame_residual).2.1 _ c.1))
  have t := (((weighted_projectors_mul_inverse _).2.2 _ ((mem_product_domain_iff B.prod_map_permuted_ratio _ _).2 ⟨ν.mem _ t₀, frame_residual⟩)).2.2.2 _ _ a (block_diagonal_pairing B.prod_map_permuted_ratio (ν.tr _ t₀ _ m.1.2) c.2.1)).2.2 (homogeneous_eval_ne_zero_and_place v)
  rw [inv_eq_right_inv (finite_scale_index.N.AnalyticDerivative_5.specialize_at_vanishing_parameter a), ← e] at t
  exact t.symm

end ArithmeticAlgebra.C.PolynomialMatrixEvaluation_2
