import P.DegreeExpressionLeCutoff_M67783

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data_1 p α β κ)

private abbrev exists_finite_bihomogeneous_relations : Option α → WittVector p D.Field := fun o => o.elim D.witt_lift D.mapped_polynomial_witt_lift

private theorem filtration_eq_span (b : ℝ) : D.is_unit_of_specialized_block_matrix b = witt_evaluation_submodule p (padic_matrix_set_transform p) D.n (exists_finite_bihomogeneous_relations D) b := rfl

theorem matrix_subspace_mono {a b : ℝ} (h : a ≤ b) : D.is_unit_of_specialized_block_matrix a ≤ D.is_unit_of_specialized_block_matrix b :=
  (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)).1 h

theorem polynomial_relation_mem_ideal : (1 : D.Field) ∈ D.is_unit_of_specialized_block_matrix 0 :=
  (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)).2.1

theorem span_nat_cast_mul_le (a b : ℝ) : D.is_unit_of_specialized_block_matrix a * D.is_unit_of_specialized_block_matrix b ≤ D.is_unit_of_specialized_block_matrix (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)).2.2.1 a b y z hy hz

section bounded_adjoin_representation
open w_arith.V.SeparatingFormFamily (bounded_adjoin_representation)
variable {η S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] {x : η → WittVector p S}

private theorem bounded_adjoin_representation_mono_1 {c c' : ℝ} {a : WittVector p S} (h : bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x c a) (hc : c ≤ c') :
    bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x c' a := fun j hj =>
  (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n η S x).1 (by gcongr) (h j hj)

private theorem witt_scalar_mem_zero_weight (w : WittVector p (padic_matrix_set_transform p)) :
    bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x 0 (WittVector.map (algebraMap (padic_matrix_set_transform p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n η S x).2.1

private theorem bounded_adjoin_prod {σ : Type} (y : σ → WittVector p S) (hy : ∀ a, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem bounded_witt_evaluation {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (witt_vector_ring p)) (hP : P.totalDegree ≤ M) :
    bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x M (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) y P) := by
  have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n η S x
  rw [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x M) (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (bounded_adjoin_representation_mono_1 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast witt_scalar_mem_zero_weight D (P.coeff d)) (bounded_adjoin_prod D y hy d Finset.univ)
  exact bounded_adjoin_representation_mono_1 D this (by exact_mod_cast (zero_add _).le.trans exists_weighted_homogeneous_monic_relation)

end bounded_adjoin_representation

open w_arith.V.SeparatingFormFamily (bounded_adjoin_representation) in
theorem padic_coordinates_mem_filtered_piece {b : ℕ} {A : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)} (hA : A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b) :
    D.eval_padic_coordinates A ∈ D.is_unit_of_specialized_block_matrix ((D.N + 1) * b : ℕ) := by
  have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)
  have hme_109 : ∀ a, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n (exists_finite_bihomogeneous_relations D) 1 (D.mapped_polynomial_witt_lift a) := fun a => L.2.2.2.1 (some a)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ l, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n (exists_finite_bihomogeneous_relations D) (D.N + 1 : ℕ) (D.exi_109 l) := by
    rintro (a | l)
    · exact bounded_adjoin_representation_mono_1 D (hme_109 a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (bounded_witt_evaluation D D.mapped_polynomial_witt_lift hme_109 (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.exi_109 (D.N + 1) b exists_ad_nilpotent_eigenvector_of_row_pairings (Submodule.mem_map_of_mem hA)
  rw [filtration_eq_span, Nat.cast_mul]
  exact h

open w_arith.V.SeparatingFormFamily (bounded_adjoin_representation) in
theorem witt_constraints_le_block : D.witt_constraint_polynomials ≤ D.is_unit_of_specialized_block_matrix (D.N * D.k : ℕ) := by
  have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)
  have hr : ∀ i, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n (exists_finite_bihomogeneous_relations D) D.N (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.ρ i)) := fun i =>
    bounded_witt_evaluation D D.mapped_polynomial_witt_lift (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.total_degree_le i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [filtration_eq_span]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem map_coordinate_eval {ι S S' : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CommRing S'] [Algebra (padic_matrix_set_transform p) S']
    (f : S →ₐ[padic_matrix_set_transform p] S') (z : WittCoordinateLift p ι S) (Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n ι) :
    f (ev (padic_matrix_set_transform p) _ z Q) = ev (padic_matrix_set_transform p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem map_witt_polynomial_eval_1 {σ S S' : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CommRing S'] [Algebra (padic_matrix_set_transform p) S']
    (f : S →ₐ[padic_matrix_set_transform p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (witt_vector_ring p)) :
    WittVector.map f.toRingHom (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) z P) =
      witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold witt_vector_mv_polynomial_eval
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open w_arith.V.SeparatingFormFamily (bounded_adjoin_representation) in
theorem exists_integral_polynomial_relation {y : D.Field} (hy : y ∈ D.witt_constraint_polynomials) (hk : D.k ≤ D.k') :
    ∃ Z : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α, Z ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.relation_term_substitution Z ∈ D.analytic_coordinate_submodule := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : WittCoordinateLift p κ (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) := fun i => witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) (D.ρ i) with hr
  refine ⟨ev (padic_matrix_set_transform p) _ r G, ?_, ?_, ?_⟩
  · have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n α (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p))
    have combine_arithmetic_bounds : ∀ i, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) D.N (r i) := fun i =>
      bounded_witt_evaluation D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.total_degree_le i)
    obtain ⟨Z, int_109, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k combine_arithmetic_bounds (Submodule.mem_map_of_mem hG.2)
    have lie_bracket_eq_zero_of_ne : ev (padic_matrix_set_transform p) _ r G = Z := by simpa [eval_elimination_coordinate] using he.symm
    rw [lie_bracket_eq_zero_of_ne, Nat.cast_mul]
    exact int_109
  · have h := map_coordinate_eval D (IsScalarTower.toAlgHom (padic_matrix_set_transform p) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (padic_matrix_set_transform p) _ _ G = ev (padic_matrix_set_transform p) _ (fun i => witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.ρ i)) G
    congr 2
    funext i
    exact map_witt_polynomial_eval_1 _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) := fun a b h => by
      simpa using h
    have h_inj_67 : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) := fun a b h => by
      simpa using h
    have h_loc_5482 : ∀ i, w_arith.exists_symplectic_action_with_shift.Core.MonicPlaneModel D.n (WittVector.map (pull p (padic_matrix_set_transform p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.cubic_splitting_height_estimate (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, cubic_splitting_height_estimate, graph_equations, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_rename, MvPolynomial.algebraMap_eq]
      exact w_arith.V.is_adapted_family.WittBaseChange.witt_eval_substitution D.n _ id (D.ρ i)
    have h := (D.cartier_image_condition_1 _ hinj).2.2.2.2 _ r D.cubic_splitting_height_estimate D.k h_inj_67 h_loc_5482
    exact w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.witt_associated_submodule_mono hk _ (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system
