import P.StageBoundMono_M44305
import P.IsDependentOverSetMono_M79974
import P.LieWeightGenerator_M65558
import P.EventuallyAndOfFieldExtensions_M32523

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.AlgebraicNumberExtensions
open ArithmeticMatrix MvPolynomial
open PolynomialMethods (ContainsSpecialLinear_1 A is_dependent_over_set ZeroFreePolydisc bounded_automorphy_condition WeightedAutomorphyFactor)
open PolynomialMethods.AckermannBounds_1 (is_dependent_over_set_mono_1 zero_is_dependent support_card_and_exponents_le)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
open PolynomialMatrix_4 (Le valuation_comparison_of_relations)
variable {σ τ : Type} {R d : ℕ}

theorem zero_free_polydisc_rename_2 {P : MvPolynomial σ ℂ} (h : ZeroFreePolydisc R P) (l : R ≤ d) (p : 1 ≤ d) {e : σ → τ} (i : Function.Injective e) : ZeroFreePolydisc d (rename e P) :=
  ⟨((totalDegree_rename_le _ _).trans h.1).trans l, fun m => by
    by_cases z : (rename e P).coeff m = 0
    · rw [z]; exact zero_is_dependent p
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
    rw [coeff_rename_mapDomain _ i]
    exact is_dependent_over_set_mono_1 (h.2 u) l⟩
theorem sum_coordinates_analytic_condition [Fintype σ] [Fintype τ] {S : (σ → ℂ) × (τ → ℂ) → Prop} (h : bounded_automorphy_condition R S) (l : R ≤ d) (p : 1 ≤ d) :
    bounded_automorphy_condition d fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl, w.2 ∘ .inr) := fun _ w _ w' u => h () _ () _ fun P Q a b => by
  let e : σ × Unit ⊕ τ × Unit → Empty ⊕ (σ ⊕ τ) × Unit := fun x => .inr (x.map Prod.fst Prod.fst, ())
  have i : Function.Injective e := by rintro (⟨x, _⟩ | ⟨x, _⟩) (⟨y, _⟩ | ⟨y, _⟩) c <;> simp_all [e]
  have v : ∀ (w : Unit × (σ ⊕ τ → ℂ)) P, PolynomialMethods.ev (K := ℂ) w (rename e P) = PolynomialMethods.ev (K := ℂ) (w.2 ∘ Sum.inl, w.2 ∘ Sum.inr) P := fun w P =>
    (eval_rename e _ P).trans (congrArg (eval · P) (funext (by rintro (x | x) <;> rfl)))
  rw [← v, ← v, ← v, ← v]
  exact u _ _ (zero_free_polydisc_rename_2 a l p i) (zero_free_polydisc_rename_2 b l p i)
theorem lift [Fintype σ] (ζ : ℂ) {N : ℕ} {f : MvPolynomial σ ℂ} (h : f.totalDegree ≤ d) (n : (σ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Unit ⊕ σ) ℤ, ClosedProjectiveEmbedding F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (X (.inl ()) ^ i * ∏ k ∈ m.support, X (.inr k) ^ m k),
    fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl ()) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
theorem exists_intermediate_field_with_indep_generators (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) {q : ℚ} (h : is_dependent_over_set d q) : ∃ n : ℤ, |n| ≤ (d.factorial * d : ℕ) ∧ (n : ℂ) = d.factorial * q := by
  obtain ⟨P, a, b, c, e⟩ := h
  obtain ⟨u, v⟩ := (arithmetic_valuation_condition_holds d q ⟨P, a, b, c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos u
  refine ⟨k * q.num, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (hk ▸ Nat.le_mul_of_pos_left _ q.den_pos)) v (abs_nonneg _) (Nat.cast_nonneg _)
  · have : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    rw [hk, Rat.cast_def]
    push_cast
    field_simp
theorem prime_degree_bounds_map_cast_int_matrix (S : IndexedLocus) {p : S.A} (m : p ∈ S.X) {u x : S.κ → ℂ} (a : HomogeneousEliminationData (S.θ p) u) (n : ∀ i, u i ≠ 0 → x i ≠ 0)
    (h : ∀ P : MvPolynomial S.κ ℂ, (∀ q ∈ S.X, ∀ y, HomogeneousEliminationData (S.θ q) y → eval y P = 0) → eval x P = 0) : ∃ T ∈ S.X, HomogeneousEliminationData (S.θ T) x := by
  obtain ⟨s, s0, rfl⟩ := a
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne p m)
  obtain ⟨T, t1, t2⟩ := S.model.exists_bounded_eliminant_of_invariant_family p m
  refine S.model.image x (fun z => n i (mul_ne_zero s0 hi) (congrFun z i)) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun i v =>
    n i (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i v))⟩ fun k P b c => h P ?_
  rintro q v _ ⟨t, -, rfl⟩
  rw [is_admissible_matrix.homogeneous_ideal_vanishes_smul b, c q v, mul_zero]
theorem iterate_bound_add (m n R : ℕ) : A m (A n R) = A (m + n) R := (Function.iterate_add_apply _ _ _ _).symm
theorem le_expanded_bound_of_level_le {a : ℕ} (b : ContainsSpecialLinear_1 R) (h : Le 99 R a) : a ≤ A 1 R :=
  have : 65536 ≤ R := b
  (valuation_comparison_of_relations b h).trans (exponential_bound_le_ackermann (by omega) (by omega))
theorem le_recursive_bound (k R : ℕ) : R ≤ A k R := stage_bound_mono_1 (Nat.zero_le k) R
attribute [local irreducible] PolynomialMethods.A

theorem polynomial_bound_of_valuation (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) : polynomial_elimination_condition_49 := fun eval_eq_zero_of_mapped_theta_vanishing exists_bounded_conjugate_fields b B => by
  have vector_submodule_of_matrix : ∀ k, ContainsSpecialLinear_1 (A k b) := fun k => le_trans B (le_recursive_bound k b)
  obtain ⟨-, -, ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ := exists_bounded_conjugate_fields (A 10 b) {z | is_dependent_over_set (A 10 b) z} (vector_submodule_of_matrix 10) fun _ h => h
  rw [iterate_bound_add] at map_zeta_ratio_inv_action four_tuple_coordinates h_loc_6351
  have l1 : A (1 + 10) b ≤ A 20 b := stage_bound_mono_1 (by norm_num) b
  have exists_square_decomposition_of_quartic : A 10 b ≤ A (1 + 10) b := stage_bound_mono_1 (by norm_num) b
  have exi_119 : A 1 (A (1 + 10) b) ≤ A 20 b := (iterate_bound_add _ _ _).trans_le (stage_bound_mono_1 (by norm_num) b)
  have has_normalized_inverse_data := vector_submodule_of_matrix (1 + 10)
  generalize A (1 + 10) b = d at *
  refine ⟨ζ, ?_, fun s e x h => ?_, fun S S' CanonicalAnticommutationRelations c c' bounded_polynomial_projection p p' u u' x x' r a a' hf n n' => ?_⟩
  · rw [← unit_equation_ratio_height_le] at h_loc_6351
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional determinant_product_equations_of_fintype.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, h_loc_6351.1.trans l1, fun _ => rfl, ?_⟩
    have h := finite_scale_index.indexed_polynomial_row.EventuallyRingHom.pointed_extension_bound (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨determinant_product_equations_of_fintype, fun s => (arithmetic_valuation_condition_holds _ _ ((arithmetic_valuation_condition_holds _ _ map_zeta_ratio_inv_action).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [is_admissible_matrix.galois_equivariant_correspondence_growth.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  · obtain ⟨q, -, -, rfl⟩ := four_tuple_coordinates x (is_dependent_over_set_mono_1 h (le_recursive_bound 10 b))
    exact (Polynomial.aeval_algHom_apply (s : ℂ →+* ℂ).toRatAlgHom ζ q).symm.trans (congrArg (Polynomial.aeval · q) e)
  have c2 : Fintype.card (S.κ ⊕ S'.κ) ≤ A 1 b := le_expanded_bound_of_level_le B (by rw [Fintype.card_sum]; exact Le.add (Le.measure_singleton_eq_zero c) (Le.measure_singleton_eq_zero c'))
  have id := ((eval_eq_zero_of_mapped_theta_vanishing Unit _ (A 1 b) _ () (vector_submodule_of_matrix 1) (Nat.zero_le _) c2 (sum_coordinates_analytic_condition bounded_polynomial_projection (le_recursive_bound 1 b) (le_trans (by norm_num) (vector_submodule_of_matrix 1)))).2 _
    (Or.inl rfl)).2 (·.elim)
  rw [iterate_bound_add] at id
  have key : ∀ f : MvPolynomial (S.κ ⊕ S'.κ) ℂ, (∀ q q' y y', CanonicalAnticommutationRelations.R q q' → HomogeneousEliminationData (S.θ q) y → HomogeneousEliminationData (S'.θ q') y' →
      eval (Sum.elim y y') f = 0) → eval (Sum.elim x x') f = 0 := fun f h => by
    refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Sum.elim x x'))) fun w ⟨q, q', r, a, a'⟩ =>
      (congrArg (eval · f) (Sum.elim_comp_inl_inr w).symm).trans (h q q' _ _ r a a')
    rintro g ⟨g1, g2, lift_compatibility_of_intertwining⟩
    choose q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun m => four_tuple_coordinates _ (lift_compatibility_of_intertwining m)
    choose k shifted_commutator_sandwich_eq_zero mul_106 using fun m i => exists_intermediate_field_with_indep_generators arithmetic_valuation_condition_holds (definable_formula_exists_arrays m i)
    obtain ⟨F, f1, f2⟩ := lift ζ (g2.trans exists_square_decomposition_of_quartic) k d.factorial shifted_commutator_sandwich_eq_zero fun m => by
      rw [← eva_104, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (bracket_quadratic_form_le m)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_106, Rat.smul_def, mul_assoc]
    have symmetric_shear_conjugation : eval (Sum.elim u u') g = 0 := g1 _ ⟨p, p', r, a, a'⟩
    have D : ∀ {j}, Le j d d := Le.measure_singleton_eq_zero le_rfl
    have := hf F (fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
      exact_mod_cast ((le_expanded_bound_of_level_le has_normalized_inverse_data (Le.mul (Le.hei_100 (support_card_and_exponents_le (c2.trans ((stage_bound_mono_1 (by norm_num) b).trans exists_square_decomposition_of_quartic)) (g2.trans exists_square_decomposition_of_quartic))
        (Le.pow (Le.add D Le.exists_exponential_counting_parameters) (Le.add D Le.exists_exponential_counting_parameters))) (Le.mul (Le.add D Le.exists_exponential_counting_parameters) (Le.mul (Le.norm_group_error_le D) D)))).trans exi_119).trans
        Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 ((le_expanded_bound_of_level_le has_normalized_inverse_data (Le.add D D)).trans exi_119)) (by positivity) (by positivity)))
      (by rw [f2, symmetric_shear_conjugation, mul_zero])
    rw [f2] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 d.factorial_ne_zero)
  obtain ⟨T, t1, t2⟩ := prime_degree_bounds_map_cast_int_matrix S (CanonicalAnticommutationRelations.mem _ _ r).1 a n fun P h => (eval_rename Sum.inl (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r a _ => (eval_rename _ _ _).trans (h q (CanonicalAnticommutationRelations.mem _ _ r).1 y a))
  obtain ⟨T', matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := prime_degree_bounds_map_cast_int_matrix S' (CanonicalAnticommutationRelations.mem _ _ r).2.1 a' n' fun P h => (eval_rename Sum.inr (Sum.elim x x') P).symm.trans
    (key _ fun q q' y y' r _ a => (eval_rename _ _ _).trans (h q' (CanonicalAnticommutationRelations.mem _ _ r).2.1 y' a))
  obtain ⟨𝓡, -, cl⟩ := CanonicalAnticommutationRelations.cl
  refine ⟨T, T', ?_, t2, integral_base_of_positive_level⟩
  obtain ⟨s, s0, rfl⟩ := t2
  obtain ⟨s', s1, rfl⟩ := integral_base_of_positive_level
  refine (cl T t1 T' matrix_submodule_bound_combined s s' s0 s1).1 fun f m => key f ?_
  rintro q q' _ _ r ⟨t, t0, rfl⟩ ⟨t', t1, rfl⟩
  exact (cl q (CanonicalAnticommutationRelations.mem _ _ r).1 q' (CanonicalAnticommutationRelations.mem _ _ r).2.1 t t' t0 t1).2 r f m
end ArithmeticAlgebra.AlgebraicNumberExtensions
