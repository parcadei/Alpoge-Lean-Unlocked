import P.PolynomialExpressionBoundMapOfMonomial_M84143

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.Z.canonical_transform
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : BoundedProjectionData s → Fin s → BoundedProjectionData s} {p : BoundedProjectionData s} {f g : BoundedProjectionData s → ℂ}

def det_scaled_evaluations_eq_smul (ν : Fin s →₀ ℕ) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν a) a
@[to_additive] theorem prod_wd {M : Type} [CommMonoid M] (g : Fin s → M) (ν : Fin s →₀ ℕ) :
    ((det_scaled_evaluations_eq_smul ν).map g).prod = ∏ a, g a ^ ν a := by
  rw [Fin.prod_univ_def, det_scaled_evaluations_eq_smul]
  induction List.finRange s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate, List.prod_replicate,
      List.map_cons, List.prod_cons]
theorem length_indices_eq_degree (ν : Fin s →₀ ℕ) : (det_scaled_evaluations_eq_smul ν).length = ν.degree := by
  rw [det_scaled_evaluations_eq_smul, List.length_flatMap, ← Fin.sum_univ_def, Finsupp.degree_eq_sum]; simp
theorem count_linear_coeff_vector (ν : Fin s →₀ ℕ) (b : Fin s) : (det_scaled_evaluations_eq_smul ν).count b = ν b := by
  rw [det_scaled_evaluations_eq_smul, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def exists_local_analytic_test (ν : LabelledRowArray s i) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => ν.1 a
theorem determinant_index_map_injective : Function.Injective (exists_local_analytic_test : LabelledRowArray s i → _) := fun _ _ e => Subtype.ext (funext fun a => Fin.ext (DFunLike.congr_fun e a))
theorem local_test_degree_le (ν : LabelledRowArray s i) : (exists_local_analytic_test ν).degree ≤ i := (Finsupp.degree_eq_sum _).trans_le ν.2
theorem exists_multiindex_of_degree {α : Fin s →₀ ℕ} (h : α.degree ≤ i) : ∃ ν : LabelledRowArray s i, exists_local_analytic_test ν = α := ⟨⟨fun a => ⟨α a, Nat.lt_succ_of_le
  ((Finsupp.le_degree a α).trans h)⟩, (Finsupp.degree_eq_sum α).ge.trans h⟩, Finsupp.ext fun _ => rfl⟩
abbrev is_polynomial_map (s : ℕ) := MvPolynomial (Fin s) ℂ
def S (f : BoundedProjectionData s → ℂ) (p : BoundedProjectionData s) : is_polynomial_map s →ₗ[ℂ] ℂ := (basisMonomials _ _).constr ℂ fun ν => iterated_directional_deriv (exists_uniformization_lattice s) (det_scaled_evaluations_eq_smul ν) f p
theorem iterated_directional_derivative_eq (ν : Fin s →₀ ℕ) : S f p (monomial ν 1) = iterated_directional_deriv (exists_uniformization_lattice s) (det_scaled_evaluations_eq_smul ν) f p := (basisMonomials _ _).constr_basis ℂ _ ν
theorem directional_derivative_eq_mul_variable (hf : AnalyticAt ℂ f p) (b : Fin s) (P : is_polynomial_map s) : S (iterated_directional_deriv (exists_uniformization_lattice s) [b] f) p P = S f p (P * X b) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h k => rw [add_mul, map_add, map_add, h, k]
  | monomial ν c =>
    rw [← mul_one c, ← smul_eq_mul c, ← smul_monomial, smul_mul_assoc, map_smul, map_smul, ← pow_one (X b),
      ← monomial_add_single, iterated_directional_derivative_eq, iterated_directional_derivative_eq, ← cont_diff_at_complex_linear_apply]
    exact congrArg _ (exists_perm_iff_constant_on_classes hf (List.perm_iff_count.2 fun a => by
      simp [count_linear_coeff_vector, List.count_singleton, Finsupp.single_apply])).self_of_nhds
def wit_100 (k : ℕ) (R : is_polynomial_map s) : Prop := ∀ α : Fin s →₀ ℕ, k ≤ α.degree → R.coeff α = 0
theorem exists_dual_tangent_expansion {P : is_polynomial_map s} (h : wit_100 (i + 1) P) (T : is_polynomial_map s →ₗ[ℂ] ℂ) :
    T P = ∑ μ : LabelledRowArray s i, P.coeff (exists_local_analytic_test μ) * T (monomial (exists_local_analytic_test μ) 1) := by
  simp only [← smul_eq_mul, ← map_smul T, ← map_sum T]
  refine congrArg T (MvPolynomial.ext _ _ fun α => ?_)
  simp only [coeff_sum, coeff_smul, coeff_monomial]
  rcases le_or_gt α.degree i with l | l
  · obtain ⟨ν, rfl⟩ := exists_multiindex_of_degree l
    simp [determinant_index_map_injective.eq_iff]
  · exact (h α l).trans (Finset.sum_eq_zero fun μ _ => by rw [if_neg fun e : exists_local_analytic_test μ = α => (local_test_degree_le μ).not_gt (e ▸ l), smul_zero]).symm
theorem homogeneous_prod_linear_forms (M : Matrix (Fin s) (Fin s) ℂ) (l : List (Fin s)) : (l.map M.toMvPolynomial).prod.IsHomogeneous l.length := by
  induction l with
  | nil => exact isHomogeneous_one _ _
  | cons a l ih => rw [List.length_cons, add_comm]; exact (M.toMvPolynomial_isHomogeneous a).mul ih
theorem sym (hA : AnalyticAt ℂ A p) (l : List (Fin s)) : ∀ h, AnalyticAt ℂ h p → ∃ R, wit_100 l.length R ∧ ∀ f, AnalyticAt ℂ f p →
    iterated_directional_deriv A l (fun w => h w * f w) p = S f p (C (h p) * (l.map (of (A p)).toMvPolynomial).prod + R) := by
  induction l using List.reverseRecOn with
  | nil => exact fun h _ => ⟨0, fun _ _ => rfl, fun f _ => by
      rw [add_zero, C_mul', map_smul, List.map_nil, List.prod_nil, ← C_1, C_apply, iterated_directional_derivative_eq,
        List.eq_nil_of_length_eq_zero (length_indices_eq_degree 0)]; rfl⟩
  | append_singleton l a ih =>
    intro h hh
    have exi_122 := fun b => hh.fun_mul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA a) b)
    have pair_eq_code_of_equality := fun f (hf : AnalyticAt ℂ f p) b => ana_103 (A := exists_uniformization_lattice s) analyticAt_const hf [b]
    obtain ⟨R, r1, r2⟩ := ih _ (ana_103 hA hh [a])
    choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun b => ih _ (exi_122 b)
    refine ⟨C (iterated_directional_deriv A [a] h p) * (l.map (of (A p)).toMvPolynomial).prod + R + ∑ b, Q b * X b, fun α e => ?_, fun f hf => ?_⟩
    · rw [List.length_append, List.length_singleton] at e
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, ((homogeneous_prod_linear_forms _ l).C_mul _).coeff_eq_zero (by omega), r1 α (by omega), coeff_sum, zero_add, zero_add]
      refine Finset.sum_eq_zero fun b _ => notMem_support_iff.1 fun m => ?_
      rw [support_mul_X, Finset.mem_map] at m
      obtain ⟨β, m, rfl⟩ := m
      exact mem_support_iff.1 m (bracket_quadratic_form_le b β (by simpa using e))
    · rw [cont_diff_at_complex_linear_apply, (symplectic_phase_eq (definable_matrix_mul_eq_one hh hf a) l).self_of_nhds, add hA ((ana_103 hA hh _).fun_mul hf) (hh.fun_mul (ana_103 hA hf _)), r2 f hf,
        show (fun w => h w * iterated_directional_deriv A [a] f w) = fun w => ∑ b, 1 * (h w * A w a b * iterated_directional_deriv (exists_uniformization_lattice s) [b] f w) from funext fun w =>
          (congrArg _ (parabolic_induction_step _ _)).trans ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => by
            rw [one_mul, mul_right_comm, ← mul_assoc]; rfl)),
        (polynomial_expression_bound_map_of_monomials _ _ hA (fun b _ => (exi_122 b).fun_mul (pair_eq_code_of_equality f hf b)) l).self_of_nhds]
      simp only [one_mul, definable_formula_exists_arrays _ _ (pair_eq_code_of_equality f hf _), directional_derivative_eq_mul_variable hf, ← map_sum, ← map_add]
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, toMvPolynomial, add_left_comm,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact congrArg (fun x => S f p (_ + x)) (Finset.sum_congr rfl fun b _ => by
        rw [← C_mul_X_eq_monomial, map_mul, of_apply]; ring)
def annihilate_creation_prod_of_vanish (i : ℕ) (M : Matrix (Fin s) (Fin s) ℂ) : Matrix (LabelledRowArray s i) (LabelledRowArray s i) ℂ :=
  of fun μ ν => (bind₁ M.toMvPolynomial (monomial (exists_local_analytic_test ν) 1)).coeff (exists_local_analytic_test μ)
theorem bind_monomial_eq_prod (g : Fin s → is_polynomial_map s) (ν : Fin s →₀ ℕ) : bind₁ g (monomial ν 1) = ((det_scaled_evaluations_eq_smul ν).map g).prod := by
  rw [prod_wd]
  exact (aeval_monomial g ν 1).trans (by rw [map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _])
theorem det_transform_mul (M M' : Matrix (Fin s) (Fin s) ℂ) : (annihilate_creation_prod_of_vanish i (M * M')).det = (annihilate_creation_prod_of_vanish i M).det * (annihilate_creation_prod_of_vanish i M').det := by
  rw [mul_comm, ← det_mul]
  refine congrArg det (Matrix.ext fun μ ν => ?_)
  rw [annihilate_creation_prod_of_vanish, of_apply, funext (toMvPolynomial_mul M M'), ← bind₁_bind₁]
  exact (exists_dual_tangent_expansion (i := i) (fun α e => by
    rw [bind_monomial_eq_prod]; exact (homogeneous_prod_linear_forms M _).coeff_eq_zero (((length_indices_eq_degree _).trans_le (local_test_degree_le ν)).trans_lt e).ne')
    (lcoeff ℂ (exists_local_analytic_test μ) ∘ₗ (bind₁ M'.toMvPolynomial).toLinearMap)).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
theorem exists_bounded_eliminant_of_invariant_family (s i : ℕ) : ∃ m, ∀ M : Matrix (Fin s) (Fin s) ℂ, (annihilate_creation_prod_of_vanish i M).det = M.det ^ m := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ a, ∑ ν : LabelledRowArray s i, exists_local_analytic_test ν a = m := by
    rcases isEmpty_or_nonempty (Fin s) with _ | ⟨⟨b⟩⟩
    · exact ⟨0, isEmptyElim⟩
    refine ⟨∑ ν : LabelledRowArray s i, exists_local_analytic_test ν b, fun a => Fintype.sum_bijective (fun ν : LabelledRowArray s i => (⟨fun c => ν.1 (Equiv.swap a b c),
      (Equiv.sum_comp (Equiv.swap a b) fun c => (ν.1 c : ℕ)).trans_le ν.2⟩ : LabelledRowArray s i)) (Function.Involutive.bijective fun ν =>
        Subtype.ext (funext fun c => congrArg ν.1 (Equiv.swap_apply_self a b c))) _ _ fun ν => ?_⟩
    simp [exists_local_analytic_test]
  have d : ∀ D : Fin s → ℂ, (annihilate_creation_prod_of_vanish i (diagonal D)).det = (diagonal D).det ^ m := fun D => by
    have : annihilate_creation_prod_of_vanish i (diagonal D) = diagonal fun ν => ∏ a, D a ^ exists_local_analytic_test ν a := Matrix.ext fun μ ν => by
      have e : ∀ a, (diagonal D).toMvPolynomial a = C (D a) * X a := fun a => (Finset.sum_eq_single a
        (fun b _ n => by rw [diagonal_apply_ne' _ n, map_zero]) (by simp)).trans (by rw [diagonal_apply_eq, C_mul_X_eq_monomial])
      rw [annihilate_creation_prod_of_vanish, of_apply, bind_monomial_eq_prod, prod_wd]
      simp only [e, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [← prod_wd X, ← bind_monomial_eq_prod, bind₁_X_left, AlgHom.id_apply, coeff_C_mul, coeff_monomial]
      rcases eq_or_ne ν μ with rfl | n
      exacts [by simp, by rw [if_neg (determinant_index_map_injective.ne n), mul_zero, diagonal_apply_ne' _ n]]
    rw [this, det_diagonal, det_diagonal, Finset.prod_comm, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a _ => by rw [Finset.prod_pow_eq_pow_sum, hm]
  refine ⟨m, fun M => diagonal_transvection_induction (fun M => (annihilate_creation_prod_of_vanish i M).det = M.det ^ m) M (fun D _ => d D)
    (fun ⟨a, b, n, c⟩ => ?_) fun M M' h h' => by rw [det_transform_mul, h, h', det_mul, mul_pow]⟩
  have e1 := det_transform_mul (i := i) (transvection a b c) (transvection a b (-c))
  have e2 := det_transform_mul (i := i) (transvection a b c * transvection a b c) (diagonal (Pi.mulSingle a 2))
  rw [transvection_mul_transvection_same _ _ n, add_neg_cancel, transvection_zero, ← diagonal_one, d, diagonal_one, det_one,
    one_pow] at e1
  rw [show transvection a b c * transvection a b c * diagonal (Pi.mulSingle a 2) = diagonal (Pi.mulSingle a 2) * transvection a b c by
    rw [transvection_mul_transvection_same _ _ n]
    ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases h : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h
      simp [transvection, n, n.symm, two_mul]
    rw [transvection, transvection, Matrix.add_apply, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ h, single_apply_of_ne _ _ _ _ _ h]
    rcases eq_or_ne x y with rfl | h <;> simp [h], det_transform_mul, det_transform_mul, mul_comm, d,
    mul_left_inj' (pow_ne_zero _ (by rw [det_diagonal, Finset.prod_pi_mulSingle']; simp)), left_eq_mul₀ (left_ne_zero_of_mul_eq_one e1.symm)] at e2
  rw [TransvectionStruct.det, one_pow]
  exact e2

theorem intermediate_field_analytic_condition_holds : intermediate_field_analytic_condition_1 := fun s i => (exists_bounded_eliminant_of_invariant_family s i).imp fun m hm A h f p hA hh hf => by
  choose R r1 r2 using fun ν : LabelledRowArray s i => sym hA (det_scaled_evaluations_eq_smul (exists_local_analytic_test ν)) h hh
  simp only [length_indices_eq_degree, ← bind_monomial_eq_prod] at r1 r2
  have z : ∀ (ν : LabelledRowArray s i) α, (exists_local_analytic_test ν).degree < α.degree → (bind₁ (of (A p)).toMvPolynomial (monomial (exists_local_analytic_test ν) 1)).coeff α = 0 :=
    fun ν α e => by rw [bind_monomial_eq_prod]; exact (homogeneous_prod_linear_forms _ _).coeff_eq_zero ((length_indices_eq_degree _).trans_lt e).ne'
  have t : (h p • annihilate_creation_prod_of_vanish i (of (A p))).BlockTriangular fun ν => (exists_local_analytic_test ν).degree := fun μ ν e => mul_eq_zero_of_right _ (z ν _ e)
  have t' := t.add (N := of fun μ ν => (R ν).coeff (exists_local_analytic_test μ)) fun μ ν e => r1 ν _ e.le
  have e := t.det.trans (.trans (Finset.prod_congr rfl fun k _ => congrArg det (Matrix.ext fun μ ν =>
    (add_eq_left.2 (r1 ν _ (ν.2.trans μ.2.symm).le)).symm)) t'.det.symm)
  rw [← hm, mul_comm _ (_ ^ _), ← det_smul, e, ← det_transpose, exists_auxiliary_polynomial_degree_bound, exists_auxiliary_polynomial_degree_bound, ← det_mul]
  refine congrArg det (Matrix.ext fun ν μ => (r2 ν _ (hf μ)).trans ((exists_dual_tangent_expansion (i := i) (fun α e => ?_) _).trans
    (Finset.sum_congr rfl fun l _ => by rw [iterated_directional_derivative_eq, MvPolynomial.coeff_add, coeff_C_mul]; rfl)))
  rw [MvPolynomial.coeff_add, coeff_C_mul, z ν α ((local_test_degree_le ν).trans_lt e), r1 ν α ((local_test_degree_le ν).trans (Nat.le_of_succ_le e)), mul_zero, add_zero]

end finite_scale_index.Z.canonical_transform
