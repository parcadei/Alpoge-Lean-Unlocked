import P.BlockMatrixCommutatorEq_M17472
import P.ExistsAdjoinCoeffsOfValuationCover_M63792

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.PolynomialMatrixSubspaces
open finite_scale_index Matrix finite_scale_index.LT finite_scale_index.LT.A finite_scale_index.L Complex Submodule finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension finite_scale_index.ValuationLinearAlgebra.MinimalPolynomialReduction
variable {F G : Sc} {R : ℕ} {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 U : RootCorootAxioms D.n}
open MvPolynomial (C X eval eval_X eval_C)

theorem matrix_ext_mul_vec_basis {n : ℕ} {ι : Type} (e : Module.Basis ι ℂ (complex_coordinate_condition n ℂ)) {M N : transform_compatible n ℂ} (h : ∀ i, M *ᵥ e i = N *ᵥ e i) : M = N :=
  toLin'.injective (e.ext fun i => by rw [toLin'_apply, toLin'_apply, h i])

def row {n : ℕ} (p : Fin n) (y : complex_coordinate_condition n ℂ) (w : Fin n × Fin n) : ℂ := if w.1 = p then y w.2 else 0
def exists_invertible_matrix_of_embeddings {n : ℕ} (x : Fin n × Fin n → ℂ) : transform_compatible n ℂ := of fun u v => x (u, v)
theorem coefficient_linear_combination {n : ℕ} (p : Fin n) (y : complex_coordinate_condition n ℂ) (x : Fin n × Fin n → ℂ) : row p y ⬝ᵥ x = (exists_invertible_matrix_of_embeddings x *ᵥ y) p := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p (fun u _ d => by simp [row, d]) (by simp)]
  simp [row, exists_invertible_matrix_of_embeddings, mulVec, dotProduct, mul_comm]

theorem exists_integral_adjoint_separator (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (n : D.n ≤ R) (ρ : IntegralValuations.ArithmeticProjectorData D 𝔱) (s : ∀ i, valuation_tuple_equivalent R (ρ.e i)) : ∃ (ω : transform_compatible D.n ℤ) (a : Fin ρ.r → ℂ),
    WeightedIrreducibilityBounds (F^[3] R) ω ∧ Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ ρ.e i = a i.1 • ρ.e i := by
  classical
  choose q hq using fun σ => Function.ne_iff.1 (ρ.e.ne_zero (σ, 1))
  replace hq : ∀ σ, ρ.e (σ, 1) (q σ) ≠ 0 := hq
  have weighted_product_pos_and_bound : ρ.r ≤ R := by
    have := Module.finrank_eq_card_basis ρ.e
    rw [Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    omega
  have sq : ∀ {m}, m ≤ R → m * m ≤ F (F R) := fun h => (sq _).symm.trans_le
    ((AckermannBounds_1.pow_le_span_bounded_monomials (h.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)).trans ((graded_fraction_bound_2 (k := 1) g b).trans (diagonal_exponent_le_add_one g _)))
  let l : (Fin ρ.r × Fin 3) × Fin D.n → Fin D.n × Fin D.n → ℂ := fun i =>
    row i.2 (ρ.e (i.1.1, 1) (q i.1.1) • ρ.e i.1) - row (q i.1.1) (ρ.e i.1 i.2 • ρ.e (i.1.1, 1))
  let a : (Fin D.n × Fin D.n → ℂ) → Fin ρ.r → ℂ := fun x σ => (exists_invertible_matrix_of_embeddings x *ᵥ ρ.e (σ, 1)) (q σ) / ρ.e (σ, 1) (q σ)
  have hl : ∀ x, (∀ k ∈ Set.range l, k ⬝ᵥ x = 0) ↔ ∀ i, exists_invertible_matrix_of_embeddings x *ᵥ ρ.e i = a x i.1 • ρ.e i := fun x => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun i => Iff.trans (forall_congr' fun p => ?_) funext_iff.symm
    simp only [l, a, sub_dotProduct, coefficient_linear_combination, mulVec_smul, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    rw [div_mul_eq_mul_div, eq_div_iff (hq _), mul_comm, mul_comm (ρ.e i p)]
  let P : Fin ρ.r → MvPolynomial (Fin D.n × Fin D.n) ℂ := fun σ => ∑ v, C (ρ.e (σ, 1) v / ρ.e (σ, 1) (q σ)) * X (q σ, v)
  have p1 : ∀ σ, (P σ).totalDegree ≤ 1 := fun σ => (MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ =>
    (MvPolynomial.isHomogeneous_X _ _).C_mul _).totalDegree_le
  have p2 : ∀ x, eval x (∏ t ∈ Finset.univ.offDiag, (P t.1 - P t.2)) ≠ 0 ↔ Function.Injective (a x) := fun x => by
    have : ∀ σ, eval x (P σ) = a x σ := fun σ => by
      simp only [P, a, map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct, Finset.sum_div, exists_invertible_matrix_of_embeddings, of_apply]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [map_prod, map_sub, this, Finset.prod_ne_zero_iff, Finset.mem_offDiag, Finset.mem_univ, true_and, sub_ne_zero]
    exact ⟨fun h σ τ e => of_not_not fun d => h (σ, τ) d e, fun h t d e => d (h e)⟩
  have signed_coordinate_entry_1 : ∀ (p : Fin D.n) (t : ℂ) (y : complex_coordinate_condition D.n ℂ), is_dependent_over_set R t → valuation_tuple_equivalent R y → valuation_tuple_equivalent (F R) (row p (t • y)) := fun p t y u v w => by
    unfold row
    split_ifs
    exacts [is_dependent_over_set_mul g b u (v _), AckermannBounds_1.zero_is_dependent (blm_100 (definable_vector_combination g b))]
  have e0 : exists_invertible_matrix_of_embeddings (fun w => (((ρ.ω w.1 w.2 : ℤ) : ℚ) : ℂ)) = ρ.ω.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
  have a0 : a (fun w => (((ρ.ω w.1 w.2 : ℤ) : ℚ) : ℂ)) = ρ.a := funext fun σ => by
    simp only [a]
    rw [e0, ρ.exists_common_valuation_denominator.2.2, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hq σ)]
  obtain ⟨x, ⟨x1, deformed_anticommutator⟩, cubic_parameter_bound⟩ := (K.box_parametrization_principle.number_field_valuation_property_holds (Fin D.n × Fin D.n) (F (F R)) (Set.range l) (contains_special_linear_iterate g b 2)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact sq n)
    (by rintro _ ⟨i, rfl⟩; exact valuation_parameter_iff.2 fun w => dependence_sub g (definable_vector_combination g b) (signed_coordinate_entry_1 _ _ _ (s _ _) (s _) w) (signed_coordinate_entry_1 _ _ _ (s _ _) (s _) w))).2
    (∏ t ∈ Finset.univ.offDiag, (P t.1 - P t.2)) ((MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun t _ => (MvPolynomial.totalDegree_sub _ _).trans (max_le (p1 _) (p1 _))).trans (by
        rw [smul_eq_mul, mul_one]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_prod, Fintype.card_fin]; exact sq weighted_product_pos_and_bound))))
    ⟨fun w => (ρ.ω w.1 w.2 : ℤ), (hl _).2 (by rw [e0, a0]; exact ρ.exists_common_valuation_denominator.2.2), (p2 _).2 (by rw [a0]; exact ρ.exists_common_valuation_denominator.1)⟩
  replace x1 := (hl _).1 x1
  have e1 : (of fun u v => (x (u, v)).num).map (Int.castRingHom ℂ) = exists_invertible_matrix_of_embeddings fun w => (x w : ℂ) := Matrix.ext fun u v =>
    (Rat.cast_intCast _).symm.trans (congrArg _ (Rat.coe_int_num_of_den_eq_one (deformed_anticommutator _).1))
  refine ⟨of fun u v => (x (u, v)).num, _, fun u v => ?_, (p2 _).1 cubic_parameter_bound, fun z => ?_, fun i => (congrArg (· *ᵥ _) e1).trans (x1 i)⟩
  · have := (deformed_anticommutator (u, v)).2
    rw [← Rat.coe_int_num_of_den_eq_one (deformed_anticommutator _).1] at this
    exact AckermannBounds_1.is_dependent_over_set_mono_1 (AckermannBounds_1.exists_int_eq_coordinate (K := ℤ) (by exact_mod_cast this) (blm_100 ((contains_special_linear_iterate g b 2).trans (K.P.le_expanded_bound_of_level_le 1 _)))) (graded_fraction_bound_1 g _)
  · refine Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective ?_
    have t := congrArg (·.map (Int.castRingHom ℂ)) (ρ.exists_common_valuation_denominator.2.1 z)
    simp only [Matrix.map_mul] at t ⊢
    rw [e1]
    generalize (ad D.L ℤ z).map (Int.castRingHom ℂ) = T at t
    refine matrix_ext_mul_vec_basis ρ.e fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, x1, mulVec_smul]
    refine Module.End.mem_eigenspace_iff.1 (normalized_relation_descent ρ.e (W := Module.End.eigenspace (exists_invertible_matrix_of_embeddings fun w => (x w : ℂ)).mulVecLin _) fun j d =>
      Module.End.mem_eigenspace_iff.2 ?_)
    rw [← ρ.exists_common_valuation_denominator.1 (coefficient_eq_mul_exp ρ.e (f := (ρ.ω.map (Int.castRingHom ℂ)).mulVecLin) ρ.exists_common_valuation_denominator.2.2 (l := ρ.a i.1) (by
      rw [mulVecLin_apply, mulVec_mulVec, t, ← mulVec_mulVec, ← mulVec_smul]; exact congrArg _ (ρ.exists_common_valuation_denominator.2.2 i)) d)]
    exact x1 j
end PolynomialMethods.prime_finset_condition_6.PolynomialMatrixSubspaces
