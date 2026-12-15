import P.ExistsFiniteFiberOffExceptionalSet_M70600
import P.ExplicitInequalities_M50284
import P.NumberFieldSubextensionConditionHolds_M75079
import P.DetScaledEvaluationsEqSmul_M19144
set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomial_4.ValuedFieldExtension
def norm_sq_mul_pow_le_sum_of_squares {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def norm_bound_high_imaginary {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
open finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.PadicLieComparison finite_scale_index.PadicLieComparison.IntegralFieldPolynomials finite_scale_index.PadicLieComparison.MatrixReindexing_1 finite_scale_index.indexed_polynomial_row.EventuallyRingHom AckermannBounds_1 Finset Matrix
open Module (finrank)

open NumberField Height IntermediateField in
theorem indexed_polynomial_row_bound_1 (r : ℕ) : norm_sq_mul_pow_le_sum_of_squares (fun h : indexed_polynomial_row.common_denominator_and_conjugate_bounds => h r) (r + 2) := fun k x B f constantZero_1 h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact pointed_extension_bound (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have padic_field_derivation : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg padic_field_derivation constantZero_1]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (norm_embedding_le_house_4 (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))

theorem intermediate_field_complexity_bound (n : ℕ) : norm_sq_mul_pow_le_sum_of_squares (fun h : number_field_extension_condition_19 => h n) (n * n + n + 4 + (2 * (n + 2) + 3)) := fun k X b fd hX hb => by
  obtain ⟨s, s0, s1, s2⟩ := indexed_polynomial_row_bound_1 n k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, exists_extension_matrix_data, tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ := satisfies_local_ideal_condition.height_bound_of_embedding_conjugacy (fun L _ _ => exists_complex_automorphism_between_embeddings) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, exists_extension_matrix_data, tendsto_inv_pow_at_top_zero, r1, r2, fun p v => add_le_mul_add_div p v.ν v.σ v.nonarchimedean_sum_le_one_mul v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩

theorem analytic_differential_complexity_bound (d J : ℕ) : norm_sq_mul_pow_le_sum_of_squares (fun h : tripotent_decomposition_of_adjoint_approximation => h d J) ((2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1)) := fun X τ φ P a b e g i j => by
  let m : MonomialOrder (Fin d) := .degLex
  have dg : ∀ {μ ν}, m.toSyn μ < m.toSyn ν → μ.degree ≤ ν.degree := fun k => Finsupp.DegLex.monotone_degree (MonomialOrder.degLex_lt_iff.1 k).le
  have f : ∀ ν, {μ | m.toSyn μ < m.toSyn ν}.Finite := fun ν => (Finsupp.finite_of_degree_le ν.degree).subset fun μ => dg
  have c : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → (f ν).toFinset.card ≤ (J + 1) ^ d := fun ν l => (card_le_card_of_injOn
    (t := Fintype.piFinset fun _ => range (J + 1)) (fun μ i => μ i) (fun μ k => mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2
      ((Finsupp.le_degree i μ).trans ((dg ((f ν).mem_toFinset.1 k)).trans l)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  have u : ∀ {x : ℂ} {k l : ℕ}, k ≤ l → pairing_eq_zero_of_dot_eq_zero (X ^ k).exp x → pairing_eq_zero_of_dot_eq_zero (X ^ l).exp x := fun l h =>
    h.mono (Real.exp_le_exp.2 (pow_le_pow_right₀ (by linarith) l))
  have lt : ∀ μ ν, m.toSyn μ < m.toSyn ν → (f μ).toFinset.card + 1 ≤ (f ν).toFinset.card := fun μ ν k => card_lt_card
    (Set.Finite.toFinset_ssubset_toFinset.2 ⟨fun _ z => lt_trans z k, fun z => lt_irrefl (m.toSyn μ) (z k)⟩)
  generalize (J + 1) ^ d = M at c ⊢
  have all : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → pairing_eq_zero_of_dot_eq_zero (X ^ ((2 * d + 2 * M + 6) * ((f ν).toFinset.card + 1))).exp (φ.coeff ν) := fun ν => by
    induction ν using (InvImage.wf m.toSyn wellFounded_lt).induction with
    | _ ν ih =>
      intro l
      obtain ⟨F, fixed_subfield, constraint_indicator_product, joint_observable_filtration⟩ := con_101 (B := (X ^ ((2 * d + 2 * M + 6) * (f ν).toFinset.card + 1)).exp) m ν _ (fun _ => (f ν).mem_toFinset) b g
        (fun l => u (k := 1) (Nat.le_add_left 1 _) (by rw [pow_one]; exact i l)) (fun μ k => have k := (f ν).mem_toFinset.1 k
          u (Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (lt μ ν k))) (ih μ k ((dg k).trans l))) j
      refine u ?_ ((IntegralFieldPolynomials.lead _ F _ fixed_subfield constraint_indicator_product joint_observable_filtration).mono (exists_exponential_counting_parameters a e (support_card_and_exponents_le le_rfl)))
      have := c ν l
      rw [Fintype.card_option, Fintype.card_fin, mul_add_one]
      omega
  exact fun ν l => u (Nat.mul_le_mul_left _ (Nat.succ_le_succ (c ν l))) (all ν l)

section
variable {σ : Type} [Fintype σ] {R n a : ℕ} {P Q : MvPolynomial σ ℚ} (b : ContainsSpecialLinear_1 R) (c : Fintype.card σ ≤ R)
include b
omit [Fintype σ] in
theorem zero_free_polydisc_add (h : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[a] R) P) (k : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[a] R) Q) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[4 + a] R) (P + Q) := by
  have := monomial_sum_bound (s := univ) (f := ![P, Q]) ((K.P.exists_rescaled_parameter_bounds b (k := 2)).trans (le_iterate_bounded_step a R)) fun i _ => by fin_cases i; exacts [h, k]
  rwa [Fin.sum_univ_two, ← Function.iterate_add_apply] at this
include c
theorem zero_free_polydisc_mul (h : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[a] R) P) (k : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[a] R) Q) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[8 + a] R) (P * Q) := by
  rw [Function.iterate_add_apply]; exact zero_free_polydisc_mul_1 (c.trans (le_iterate_bounded_step a R)) h k ((K.P.exists_rescaled_parameter_bounds b).trans (le_iterate_bounded_step a R))
theorem zero_free_polydisc_sum_mul {ι : Type} [Fintype ι] (l : Fintype.card ι ≤ R) {f g : ι → MvPolynomial σ ℚ} (h : ∀ i, ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[a] R) (f i))
    (k : ∀ i, ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[a] R) (g i)) : ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[4 + (8 + a)] R) (∑ i, f i * g i) := by
  rw [Function.iterate_add_apply]; exact monomial_sum_bound (l.trans (le_iterate_bounded_step _ R)) fun i _ => zero_free_polydisc_mul b c (h i) (k i)
theorem linear_coeff_vector_bound {l r : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l) (s : projective_point_field_condition H.L R) (z : Fin r → σ) (w : List (Fin n × Fin r)) (i j : Fin n) :
    ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[12 * w.length + 28] R) (det_scaled_evaluations_eq_smul H w (fun r => MvPolynomial.X (R := ℚ) (z r)) i j) := by
  have o := K.P.exists_rescaled_parameter_bounds b (k := 1)
  have n1 := (Fintype.card_fin n).trans_le s.1
  have u : ∀ {P : MvPolynomial σ ℚ} (k) {l}, ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[k] R) P → k ≤ l → ZeroFreePolydisc (exists_uniform_valuation_bound_of_is_algebraic^[l] R) P := fun _ _ h l => closed_projective_embedding_mono h (iterate_le_iterate_of_le l R)
  have e : ∀ i j, ZeroFreePolydisc R ((1 : transform_compatible n (MvPolynomial σ ℚ)) i j) := fun i j => by
    rw [one_apply]
    split_ifs
    exacts [zero_free_polydisc_const (exists_int_eq_coordinate (c := 1) (by simpa using o) o), by simpa using zero_free_polydisc_const (σ := σ) (zero_is_dependent (K := ℚ) o)]
  induction w generalizing i j with
  | nil => exact u 0 (e i j) (by omega)
  | cons p w ih =>
    have E : ∀ i j, ZeroFreePolydisc R (ad H.L (MvPolynomial σ ℚ) (Pi.single p.1 1) i j) := fun i j => by
      simpa [BoundedLieFiltration.ad_entry, Pi.single_apply] using zero_free_polydisc_const (σ := σ) (exists_int_eq_coordinate (K := ℚ) (s.2 p.1 i j) o)
    have t : Ring.inverse (2 : MvPolynomial σ ℚ) = MvPolynomial.C (((2 : ℤ) : ℚ)⁻¹) := Ring.inverse_unit
      (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero))
    refine u _ (zero_free_polydisc_sum_mul (a := 12 * w.length + 28) b c n1 (fun j => u 28 ?_ (by omega)) fun i => ih i j) (by rw [List.length_cons]; omega)
    have x := zero_free_polydisc_variable (K := ℚ) o (z p.2)
    show ZeroFreePolydisc _ (finite_scale_index.growth_subalgebra.x H p.1 (MvPolynomial.X (z p.2)) i j)
    rw [finite_scale_index.growth_subalgebra.x, t, sq, sq]
    exact zero_free_polydisc_add (a := 24) b (u _ (zero_free_polydisc_add (a := 8) b (u 0 (e i j) (by omega)) (zero_free_polydisc_mul (a := 0) b c x (E i j))) (by omega)) (zero_free_polydisc_mul (a := 16) b c
      (zero_free_polydisc_mul (a := 8) b c (u 0 (zero_free_polydisc_const (dependent_inv (exists_int_eq_coordinate (by simpa using K.P.exists_rescaled_parameter_bounds b (k := 2)) o))) (by omega)) (zero_free_polydisc_mul (a := 0) b c x x))
      (u _ (zero_free_polydisc_sum_mul (a := 0) b c n1 (E i) fun i => E i j) (by omega)))
end

open MvPolynomial in
theorem number_field_matrix_bound_of_finite (sl : bounded_degree_field_witness) (ι n : Type) [Fintype ι] [Fintype n] {R : ℕ} (b : ContainsSpecialLinear_1 R) (c : Fintype.card ((ι × n × n) ⊕ n) ≤ R)
    (k : IntermediateField ℚ ℂ) (E : ℝ) (L : ι → Matrix n n ℂ) [FiniteDimensional ℚ k] (e : 2 ≤ E) (h : ∀ l i j, pairing_eq_zero_of_dot_eq_zero E.exp (L l i j))
    (g : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) :
    ∃ M : Matrix n n ℂ, (∀ i j, M i j ∈ k ∧ pairing_eq_zero_of_dot_eq_zero (E ^ A 3 (A 1 R)).exp (M i j)) ∧ (∀ l, L l * M = 0) ∧ ∀ z, (∀ l, L l *ᵥ z = 0) → M *ᵥ z = z := by
  classical
  have o := K.P.exists_rescaled_parameter_bounds b (k := 1)
  have c' := (Fintype.card_sum).ge.trans c
  have l := le_expanded_bound_of_level_le 1 R
  have hc := fun (I : Set n) (j : n) => sl (ι × n × n) n (A 1 R)
    (Set.range (fun q : ι × n => ∑ r, X (.inl (q.1, q.2, r)) * X (.inr r)) ∪ (fun i => X (.inr i) - if i = j then 1 else 0) '' I) (contains_special_linear_extension b 1)
    (by omega) (by omega) (by
      rintro _ (⟨q, rfl⟩ | ⟨i, -, rfl⟩)
      · exact closed_projective_embedding_mono (zero_free_polydisc_sum_mul (a := 0) b c (by omega) (fun _ => zero_free_polydisc_variable o _) fun _ => zero_free_polydisc_variable o _) (special_linear_small_rank (k := 4 + (8 + 0)) b)
      beta_reduce
      split_ifs
      · rw [sub_eq_add_neg, show (-1 : MvPolynomial ((ι × n × n) ⊕ n) ℚ) = C ((-1 : ℤ) : ℚ) by simp]
        exact closed_projective_embedding_mono (zero_free_polydisc_add (a := 0) b (zero_free_polydisc_variable o _) (zero_free_polydisc_const (exists_int_eq_coordinate (by simpa using o) o))) (special_linear_small_rank (k := 4 + 0) b)
      · rw [sub_zero]; exact zero_free_polydisc_variable (o.trans l) _)
  obtain ⟨I, sublattice_degree_inequalities, two_mul_I_ne_zero⟩ := exists_dual_coordinate_matrix (⨅ l, LinearMap.ker (L l).mulVecLin)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at sublattice_degree_inequalities two_mul_I_ne_zero
  have u : ∀ v v', (∀ l, L l *ᵥ v = 0) → (∀ l, L l *ᵥ v' = 0) → (∀ i ∈ I, v i = v' i) → v = v' := fun v v' a b d =>
    sub_eq_zero.1 (sublattice_degree_inequalities _ (fun l => by rw [mulVec_sub, a, b, sub_zero]) fun i m => sub_eq_zero.2 (d i m))
  have : ∀ j, ∃ v : n → ℂ, (∀ i, pairing_eq_zero_of_dot_eq_zero (E ^ A 3 (A 1 R)).exp (v i)) ∧ (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun j => by
    have q : ∀ v : n → ℂ, (∀ f ∈ Set.range (fun q : ι × n => ∑ r, X (R := ℚ) (.inl (q.1, q.2, r)) * X (.inr r)) ∪
        (fun i => X (.inr i) - if i = j then 1 else 0) '' I, aeval (Sum.elim (fun q : ι × n × n => L q.1 q.2.1 q.2.2) v) f = 0) ↔
          (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun v => by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image]
      simp [funext_iff, mulVec, dotProduct, sub_eq_zero, apply_ite (aeval _)]
    obtain ⟨z, _, -, -, -, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hc I j (fun q => L q.1 q.2.1 q.2.2) (.adjoin ℚ (Set.range _)) E
      (IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2.1 q.2.2).hypersurface_bound_of_jacobian)) e
      (fun q => ⟨IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩, h _ _ _⟩) ((two_mul_I_ne_zero _).imp fun v => (q v).2)
    exact ⟨z, fun i => (map_zeta_ratio_inv_action i).2, (q z).1 determinant_product_equations_of_fintype⟩
  choose v v1 v2 v3 using this
  have m : ∀ l, L l * of (fun i j => v j i) = 0 := fun l => Matrix.ext fun i j => congrFun (v2 j l) i
  refine ⟨of fun i j => v j i, fun i j => ⟨orthogonal_relation_expansion (fun L _ _ => exists_complex_automorphism_between_embeddings) k (v1 j i).hypersurface_bound_of_jacobian fun σ s => congrFun (u _ _ (g σ s _ (v2 j)) (v2 j) fun i m => ?_) i,
    v1 j i⟩, m, fun z a =>
      u _ _ (fun l => by rw [mulVec_mulVec, m, zero_mulVec]) a fun i m => by simp [mulVec, dotProduct, v3 _ i m]⟩
  simp [v3 j i m, apply_ite σ]

theorem exists_high_imaginary_norm_bound (sl : bounded_degree_field_witness) (s : HomogeneousMonomialCircuit) {R₀ : ℕ} (b₀ : ContainsSpecialLinear_1 R₀) (cont_diff_at_smul_fderiv_apply : projective_point_field_condition s.H.L R₀) : ∃ c ≤ A 15 R₀, ∃ r ≤ A 9 R₀, norm_bound_high_imaginary (fun h : polynomial_arithmetic_valuation_condition => h s) c r := by
  classical
  obtain ⟨c₀, c0, -, differential_subsystem_condition⟩ := (growth_subalgebra.uniform_bound_of_galois_measure ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩).nondegenerate_level_four_frame _ _ s.H s.hH.1 R₀ b₀ cont_diff_at_smul_fderiv_apply
  obtain ⟨c₁, -, partial_derivative_relations⟩ := finite_scale_index.growth_subalgebra.number_field_valuation_condition_holds_1 _ _ s.H s.hH.1
  have ok : ∀ c, finite_scale_index.growth_subalgebra.AffineRelationSystem c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (partial_derivative_relations ⊤ ℂ ⊤ (ok _)).2
  have assemble_block_matrix := contains_special_linear_extension b₀ 9
  have derivation_pairing := contains_special_linear_extension assemble_block_matrix 1
  have h_le_1824 := cont_diff_at_smul_fderiv_apply.1.trans (le_expanded_bound_of_level_le 9 R₀)
  have tb : A 9 R₀ * A 9 R₀ * (A 9 R₀ * A 9 R₀) ≤ A 1 (A 9 R₀) := (mat_101 (mat_101 le_rfl le_rfl) (mat_101 le_rfl le_rfl)).trans (special_linear_small_rank (k := 2) assemble_block_matrix)
  have exists_bounded_lie_data_of_finite_index : projective_point_field_condition s.H.L (A 1 (A 9 R₀)) := ⟨h_le_1824.trans (le_expanded_bound_of_level_le _ _), fun i j k => (cont_diff_at_smul_fderiv_apply.2 i j k).trans (Nat.cast_le.2 ((le_expanded_bound_of_level_le 9 _).trans (le_expanded_bound_of_level_le 1 _)))⟩
  have a1 : A 3 (A 1 (A 1 (A 9 R₀))) * A 3 (A 1 (A 1 (A 9 R₀))) ≤ A 15 R₀ :=
    ((mat_101 le_rfl le_rfl).trans (special_linear_small_rank (k := 1) (contains_special_linear_extension (contains_special_linear_extension derivation_pairing 1) 3))).trans_eq (by simp only [iterate_bound_add])
  refine ⟨_, a1, c₀, c0, fun k X L Λ q m fd hX hL g f e => ?_⟩
  clear a1
  change c₀ ≤ A 9 R₀ at c0
  generalize A 9 R₀ = S at *
  have t1 : 4 * (S * S) ≤ A 1 S ∧ 99 * S ≤ S * S ∧ s.s.N * s.s.N ≤ S * S ∧ 99 ≤ S := by
    unfold ContainsSpecialLinear_1 at assemble_block_matrix
    exact ⟨le_trans (Nat.mul_le_mul_right _ (by nlinarith)) tb, Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul h_le_1824 h_le_1824, by omega⟩
  clear tb
  generalize A 1 S = T' at *
  have h_le_7708 := le_expanded_bound_of_level_le 1 T'
  have a0 : 0 < A 3 (A 1 T') := K.P.exists_rescaled_parameter_bounds (contains_special_linear_extension (contains_special_linear_extension derivation_pairing 1) 3)
  have cd : Fintype.card ((Fin s.s.N × Fin s.s.N) ⊕ Fin c₀) ≤ T' := by simp; omega
  have hc := fun (w : List (Fin s.s.N × Fin c₀)) J (l : w.length ≤ c₀) => sl _ _ _ (CanonicalAnticommutationRelations s.H s.μ w J) (contains_special_linear_extension derivation_pairing 1) (by simp; omega) (by simp; omega) (by
    rintro _ ⟨i, j, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact closed_projective_embedding_mono (linear_coeff_vector_bound derivation_pairing cd s.H exists_bounded_lie_data_of_finite_index Sum.inr w i j) (iterate_le_growth_bound_1 (by omega))
    · exact closed_projective_embedding_mono (zero_free_polydisc_sum_mul derivation_pairing cd (by simp; omega) (linear_coeff_vector_bound derivation_pairing cd s.H exists_bounded_lie_data_of_finite_index Sum.inr w i) fun i => zero_free_polydisc_variable ((K.P.exists_rescaled_parameter_bounds derivation_pairing).trans (le_iterate_bounded_step _ _)) _) (iterate_le_growth_bound_1 (by omega)))
  obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := number_field_matrix_bound_of_finite sl (Fin 2) (Fin s.s.N) derivation_pairing (by simp; omega) k X L hX hL g
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, t, triple_sub_one_mul_eq_zero, u4⟩ := differential_subsystem_condition ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [finite_scale_index.growth_subalgebra.endomorphism_product_single, finite_scale_index.growth_subalgebra.endomorphism_product_single, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) triple_sub_one_mul_eq_zero
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (mem_subfield_of_algebraic_sequence p k).1
  obtain ⟨w, z, rfl⟩ := exists_common_coordinate_indexing u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have wei_121 : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have admissible_polynomial_family_estimate : ∀ a, a ∈ growth_coordinate_locus s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := hc w {i | s.H.wt i ∉ Λ} (v1.trans_le u1) (fun q => M q.1 q.2) k _ fd
    (hX.trans (le_self_pow₀ (by linarith) a0.ne')) (fun q => m1 _ _) ⟨z, (exists_annihilating_coefficient_matrix _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * det_scaled_evaluations_eq_smul s.H w z = q from u4.symm]
          exact (admissible_polynomial_family_estimate _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (dot_product_singleton_words l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [exists_annihilating_coefficient_matrix] at connected_invariant_open_comparison
  have bilinear_operation_bound : ∀ v, (∀ l, L l *ᵥ v = 0) → det_scaled_evaluations_eq_smul s.H w b *ᵥ v ∈ growth_coordinate_locus s Λ := fun v h => (admissible_polynomial_family_estimate _).2 fun i a => by
    rw [← ad_cube_apply_eq_ad_apply v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (connected_invariant_open_comparison.2 i a j) (v j))
  refine ⟨k', b, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans (Nat.mul_le_mul_right _ (Nat.le_mul_self _)),
    fun i => ⟨(scaled_product_le_scaled_sq i).1, pairing_eq_zero_of_dot_eq_zero.mono (scaled_product_le_scaled_sq i).2 (Real.exp_le_exp.2 (by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _))⟩,
    _, linear_coeff_mem_growth_subalgebra _ w wei_121 _ b fun i => Subring.subset_closure ⟨i, rfl⟩, connected_invariant_open_comparison.1, fun v => ⟨fun h => (e v).1 ((admissible_polynomial_family_estimate _).2 (mul_vec_mem_of_reverse_inclusion (R.1 q m).1.1
      (R.1 _ (linear_coeff_mem_growth_subalgebra _ w wei_121 ⊤ b fun _ => trivial)).1.1 _ (fun v a => (admissible_polynomial_family_estimate _).1 (bilinear_operation_bound v ((e v).1 ((admissible_polynomial_family_estimate _).2 a)))) v ((admissible_polynomial_family_estimate _).1 h))), bilinear_operation_bound v⟩⟩
end PolynomialMethods.ArithmeticPolynomial_4.ValuedFieldExtension
