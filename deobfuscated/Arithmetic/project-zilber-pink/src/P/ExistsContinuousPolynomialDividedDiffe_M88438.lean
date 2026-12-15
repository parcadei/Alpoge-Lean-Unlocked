import P.LieFactorIsomorphism_M84930
import P.BoundedPolynomialProjection_M93931
import P.PeriodGrowthBounds_M20114
import P.LocalCongruenceOfIntertwining_M77392
import P.TendstoOfFlatValuationTransfer_M13585

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialPresentation.bounded_span_condition
open finite_scale_index MvPolynomial IntegralExtensionTheory PolynomialMethods.PadicComplexRealization PolynomialMethods.K NumberFieldPolynomials_5
variable {σ τ : Type} [Fintype σ] [Fintype τ] {N : ℕ}

theorem exists_prime_vanishing_ideal_1 (b : ContainsSpecialLinear_1 N) (c : Fintype.card τ ≤ N) (c' : Fintype.card σ ≤ N) {P : σ → MvPolynomial τ ℂ} (p : ∀ i, ZeroFreePolydisc N (P i))
    {H : MvPolynomial σ ℂ} (h : ZeroFreePolydisc N H) : ∃ Q, ZeroFreePolydisc (A 1 N) Q ∧ ∀ x, eval x Q = eval (exists_ball_eventually_regular P x) H := by
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (box_parametrization_principle.cont_diff_and_polynomial_of_linear_generators ℂ _ _ N b ((Q.H.dimension_complex_pi _).trans_le c) ((Q.H.dimension_complex_pi _).trans_le c')).2.2.2.2.1 _ _ _ (ArithmeticPolynomials_9.PolynomialIndex.degree_bound_of_zero_free p)
    (ArithmeticPolynomials_9.PolynomialIndex.degree_bound_of_zero_free (a := fun _ : Unit => H) fun _ => h) ((), ())
  exact ⟨rename (Prod.fst : τ × Unit → τ) Q, AckermannBounds_1.zero_free_polydisc_rename (fun _ _ e => Prod.ext e rfl) bracket_quadratic_form_le, fun x =>
    (eval_rename (Prod.fst : τ × Unit → τ) x Q).trans (definable_formula_exists_arrays x).symm⟩
theorem exists_continuous_polynomial_divided_difference (p v : σ → ℂ) (g : MvPolynomial σ ℂ) : HasDerivAt (fun t : ℂ => eval (p + t • v) g) (∑ i, eval p (pderiv i g) * v i) 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add f g a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X f j a =>
    convert a.fun_mul (((hasDerivAt_id' (0 : ℂ)).mul_const (v j)).const_add (p j)) using 1
    · simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, zero_smul, add_zero, zero_mul,
      one_mul, Finset.sum_mul]
    rw [add_comm, Finset.sum_eq_single j (f := fun i => eval p f * eval p (pderiv i (X j)) * v i) (fun i _ n => by simp [pderiv_X_of_ne n.symm])
      (by simp), pderiv_X_self, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem homogeneous_bound_of_uniqueness : number_field_absolute_value_comparison := by
  rintro B ι κ _ _ Y Z Θ b definable_vector_combination c d exists_uniform_adjoint_residual_bound _ ⟨y₀, u₀, s₀, s0, rfl⟩
  classical
  have c' : Fintype.card (κ ⊕ ι) ≤ b := Fintype.card_sum.trans_le (by omega)
  have I := by
    have : ScaleDominates (det_102 definable_vector_combination) (Fintype.card κ) 0 := ⟨le_add_self.trans c⟩
    have : ScaleDominates (det_102 definable_vector_combination) (Fintype.card ι) 0 := ⟨le_self_add.trans c⟩
    have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 definable_vector_combination) d).comp
    exact ((box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing Unit (κ ⊕ ι) (A 1 b) (fun p => ∃ z : ι → ℂ, joint_value_condition Y Θ Z (fun k => p.2 (.inl k), z) ∧ ∑ i, p.2 (.inr i) * z i = 0) () (exi_138 definable_vector_combination)
      (Nat.zero_le _) (polynomial_sum_range_bound c') (bounded_relation_estimate definable_vector_combination)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  rw [iterate_bound_add] at I
  generalize hT : {x : κ ⊕ ι → ℂ | _} = T at I
  have affine_combination_mem_target : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → ∀ w : ι → ℂ, ∑ i, w i * Z y i = 0 → Sum.elim (s • Θ y) w ∈ T := fun y u s z w e =>
    hT.le ⟨Z y, ⟨y, u, s, 1, z, one_ne_zero, Prod.ext rfl (one_smul _ _).symm⟩, e⟩
  obtain ⟨-, t, e, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_uniform_adjoint_residual_bound y₀ u₀
  have m₀ := affine_combination_mem_target y₀ u₀ s₀ s0 0 (by simp)
  obtain ⟨g, ⟨g1, g2⟩, lift_compatibility_of_intertwining⟩ : ∃ g ∈ {f ∈ vanishingIdeal ℂ T | ZeroFreePolydisc (A (9 + 1) b) f}, eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) g) ≠ 0 := by
    by_contra! k
    have f : rename .inl (P t) * ∑ i, rename .inl (P i) * X (.inr i) ∈ vanishingIdeal ℂ T := by
      rw [← hT]
      rintro x ⟨_, ⟨y, u, s, s', -, s1, q⟩, w⟩
      obtain ⟨bracket_quadratic_form_le, rfl⟩ := Prod.mk.inj q
      have r : ∀ i, eval x (rename .inl (P i)) = s ^ e * eval (Θ y) (P i) := fun i =>
        (eval_rename _ _ _).trans ((congrArg (eval · _) bracket_quadratic_form_le).trans (is_admissible_matrix.homogeneous_ideal_vanishes_smul (p1 i) s _))
      change eval x _ = 0
      simp only [map_mul, map_sum, r, eval_X]
      by_cases z : eval (Θ y) (P t) = 0
      · rw [z, mul_zero, zero_mul]
      refine mul_eq_zero_of_right _ (mul_left_cancel₀ (mul_ne_zero s1 ((projection_eq_of_bracket_eq_zero y u).2 z)) ?_)
      rw [mul_zero, Finset.mul_sum, ← mul_zero (s ^ e * eval (Θ y) (P t)), ← w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.smul_apply, smul_eq_mul]; linear_combination -(s' * s ^ e * x (.inr i)) * (projection_eq_of_bracket_eq_zero y u).1 i
    rw [I] at f
    have := (Submodule.span_induction (p := fun f _ => eval (Sum.elim (s₀ • Θ y₀) 0) f = 0 ∧
      eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) f) = 0) (fun f m => ⟨m.1 _ m₀, k f m⟩) (by simp)
      (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) f).2
    have r : eval (Sum.elim (s₀ • Θ y₀) (0 : ι → ℂ)) (rename .inl (P t)) ≠ 0 :=
      ((eval_rename Sum.inl (Sum.elim (s₀ • Θ y₀) 0) _).trans (is_admissible_matrix.homogeneous_ideal_vanishes_smul (p1 t) s₀ _)).trans_ne (mul_ne_zero (pow_ne_zero _ s0) p2)
    simp [Pi.single_apply, apply_ite, r] at this
  have evr_100 := exi_138 (j := 11) definable_vector_combination
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun i => exists_prime_vanishing_ideal_1 evr_100 (polynomial_sum_range_bound (le_add_self.trans c)) (polynomial_sum_range_bound c') (P := Sum.elim X 0) (H := pderiv (.inr i) g)
    (Sum.rec (AckermannBounds_1.zero_free_polydisc_variable (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))) fun _ => ⟨Nat.zero_le _, fun _ => AckermannBounds_1.zero_is_dependent (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))⟩)
    (zero_free_polydisc_mono (estimate_le_of_index_le.period_mul_vec_eq_zero g2 (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) _) ((AckermannBounds_1.special_linear_small_rank (exi_138 definable_vector_combination)).trans iterate_bound_add.le))
  have eva_104 : ∀ x i, exists_ball_eventually_regular Q x i = eval (Sum.elim x 0) (pderiv (.inr i) g) := fun x i =>
    (definable_formula_exists_arrays i x).trans (congrArg (eval · _) (funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
  refine ⟨Q, fun i => zero_free_polydisc_mono (bracket_quadratic_form_le i) (iterate_bound_add.le.trans (level_bound_mono (by decide))), fun z => lift_compatibility_of_intertwining ((eva_104 _ t).symm.trans (congrFun z t)), fun y u s z => ?_⟩
  obtain ⟨-, t', _, _, -, o, o'⟩ := exists_uniform_adjoint_residual_bound y u
  have n := (o' y u).2 o
  refine ⟨exists_ball_eventually_regular Q (s • Θ y) t' / Z y t', funext fun i => ?_⟩
  have := (exists_continuous_polynomial_divided_difference (Sum.elim (s • Θ y) 0) (Sum.elim 0 (Pi.single i (Z y t') - Pi.single t' (Z y i))) g).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun a => Eq.trans
      (congrArg (eval · g) (funext (Sum.rec (fun _ => by simp) fun _ => by simp)))
      (g1 _ (affine_combination_mem_target y u s z (a • (Pi.single i (Z y t') - Pi.single t' (Z y i))) (by simp [mul_sub, sub_mul, Pi.single_apply]; ring)))))
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, eva_104, eva_104]
  simpa [mul_sub, Pi.single_apply, sub_eq_zero] using this
end PolynomialMethods.PolynomialPresentation.bounded_span_condition
