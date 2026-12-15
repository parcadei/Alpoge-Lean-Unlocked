import P.DetEqVandermondeSum_M56622
import P.FieldRangeLeOfRatiosGenerate_M73263
import P.IsIntegralOfPrimeLocalTests_M33616

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.T
open AlgebraicCoordinates_1.K
open E291425 (base_field CommonFormallyEtaleHypersurfaceChart)
open MvPolynomial hiding funext
open Matrix hiding map
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition intermediate_field_polynomial_condition_5 analytic_derivative_condition_10)
variable {K L : Type} [Field K] [Field L] {N e M : ℕ} {H : ℝ}

theorem SmallRangeSequence.det_eq_vandermonde_sum {v : AbsoluteValue L ℝ} {w : ℝ} (h : SmallRangeSequence v w) (x y : finite_coordinate_space L 1) :
    v (det_eq_vandermonde_sum x y) ≤ w * ((⨆ s, v (x s)) * ⨆ s, v (y s)) := by
  have a : ∀ i j, v (x i * y j) ≤ (⨆ s, v (x s)) * ⨆ s, v (y s) := fun i j => (map_mul v _ _).trans_le (mul_le_mul
    (Finite.le_ciSup (fun s => v (x s)) i) (Finite.le_ciSup (fun s => v (y s)) j) (v.nonneg _)
    (Real.iSup_nonneg fun _ => v.nonneg _))
  rw [AlgebraicCoordinates_1.T.det_eq_vandermonde_sum, sub_eq_add_neg]
  exact h.add (a 0 1) ((v.map_neg _).trans_le (a 1 0))
theorem height_cross_ratio_product_le (y : Fin M × Fin 4 → finite_coordinate_space base_field 1) (frame_residual : ∀ p, y p ≠ 0) (h : ∀ p, norm_kernel_descent (y p) ≤ H) :
    norm_kernel_descent ![∏ j, det_eq_vandermonde_sum (y (j, 0)) (y (j, 2)) * det_eq_vandermonde_sum (y (j, 1)) (y (j, 3)),
      ∏ j, det_eq_vandermonde_sum (y (j, 0)) (y (j, 3)) * det_eq_vandermonde_sum (y (j, 1)) (y (j, 2))] ≤ M * (2 + 4 * H) := by
  obtain ⟨L, _, _, j, x, -, e, -⟩ := AlgebraicCoordinates_1.X.exists_common_number_field_lift (Function.uncurry y) (Function.uncurry y)
  obtain ⟨x, rfl⟩ : ∃ x : Fin M × Fin 4 → finite_coordinate_space L 1, y = fun p => j ∘ x p :=
    ⟨fun p i => x (p, i), funext fun p => funext fun i => congrFun e (p, i)⟩
  have a := height_bound_of_local_estimates ![∏ l, det_eq_vandermonde_sum (x (l, 0)) (x (l, 2)) * det_eq_vandermonde_sum (x (l, 1)) (x (l, 3)),
      ∏ l, det_eq_vandermonde_sum (x (l, 0)) (x (l, 3)) * det_eq_vandermonde_sum (x (l, 1)) (x (l, 2))] x
    (fun p z => frame_residual p (funext fun i => (congrArg j (congrFun z i)).trans (map_zero j))) (fun _ => 1) (2 * M) fun v w a => by
      have b : w ^ (2 * M) * ∏ p, (⨆ s, v (x p s)) ^ 1 = ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := by
        simp only [pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.prod_prod_type, pow_mul]
      rw [b]
      have k : ∀ a1 a2 a3 le_one_sub_inv_mul : Fin 4, (∀ u : Fin 4 → ℝ, ∏ k, u k = u a1 * u a2 * (u a3 * u le_one_sub_inv_mul)) →
          v (∏ l, det_eq_vandermonde_sum (x (l, a1)) (x (l, a2)) * det_eq_vandermonde_sum (x (l, a3)) (x (l, le_one_sub_inv_mul))) ≤
            ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := fun _ _ _ _ e => by
        rw [map_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l _ => ?_
        rw [map_mul, e]
        exact (mul_le_mul (a.det_eq_vandermonde_sum _ _) (a.det_eq_vandermonde_sum _ _) (v.nonneg _) ((v.nonneg _).trans (a.det_eq_vandermonde_sum _ _))).trans_eq (by ring)
      exact Fin.forall_fin_two.2 ⟨k 0 2 1 3 fun u => by rw [Fin.prod_univ_four]; ring,
        k 0 3 1 2 fun u => by rw [Fin.prod_univ_four]; ring⟩
  refine le_trans (le_of_eq (congrArg norm_kernel_descent (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))) (((AlgebraicCoordinates_1.X.height_comp_embedding_eq_normalized_log_height j _).trans_le a).trans
    ((add_le_add_right (Finset.sum_le_card_nsmul _ _ H fun p _ => ?_) _).trans_eq ?_))
  · simp [det_eq_vandermonde_sum]
  · simp [det_eq_vandermonde_sum]
  · rw [Nat.cast_one, one_mul]
    exact (AlgebraicCoordinates_1.X.height_comp_embedding_eq_normalized_log_height j _).symm.trans_le (h p)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
theorem height_bound_of_homogeneous_zeros {A B : EmbeddingParameters base_field 1} (a : A.IsHomogeneous M) (b : B.IsHomogeneous M)
    (h : ∀ r, eval r A * eval r B = 0 → norm_kernel_descent r ≤ H) {t t' : finite_coordinate_space base_field 1} (t0 : t ≠ 0) (t1 : t' ≠ 0) (ht : norm_kernel_descent t ≤ H)
    (ht' : norm_kernel_descent t' ≤ H) : norm_kernel_descent ![1, eval t A * eval t' B / (eval t B * eval t' A)] ≤ M * (2 + 4 * H) := by
  have H0 := (AlgebraicCoordinates_1.X.norm_kernel_descent_nonneg t).trans ht
  obtain z | z := eq_or_ne (eval t B * eval t' A) 0
  · rw [z, div_zero, show ![(1 : base_field), 0] = algebraMap ℚ base_field ∘ ![1, 0] from
      funext (Fin.forall_fin_two.2 ⟨(map_one _).symm, (map_zero _).symm⟩), AlgebraicCoordinates_1.X.height_comp_embedding_eq_normalized_log_height]
    refine (commutator_bound_of_eq_or_neg (x := (0 : Unit → ℚ) ^ 0) (Fin.forall_fin_two.2 ⟨.inr ⟨(), .inl (pow_zero _).symm⟩, .inl rfl⟩)).trans ?_
    rw [commutator_height_pow_le, Nat.cast_zero, zero_mul]
    positivity
  have s : ∀ {G : EmbeddingParameters base_field 1} {u}, G.IsHomogeneous M → eval u G ≠ 0 → ∃ (c : base_field) (r : Fin M → finite_coordinate_space base_field 1), c ≠ 0 ∧
      (∀ j, r j ≠ 0 ∧ eval (r j) G = 0) ∧ ∀ t, eval t G = c * ∏ j, det_eq_vandermonde_sum t (r j) := fun {G u} g n => by
    obtain ⟨c, α, β, e⟩ := split g
    replace e : ∀ t, eval t G = c * ∏ j, det_eq_vandermonde_sum t ![-β j, α j] := fun t =>
      (e t).trans (congrArg _ (Finset.prod_congr rfl fun j _ => by simp [det_eq_vandermonde_sum, mul_comm]))
    exact ⟨c, _, fun w => n (by rw [e, w, zero_mul]), fun j => ⟨fun w => n (by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [w]; simp [det_eq_vandermonde_sum]), mul_zero]), by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.2 (mul_comm _ _)), mul_zero]⟩, e⟩
  obtain ⟨c, r, c0, tendsto_inv_pow_at_top_zero, e⟩ := s a (right_ne_zero_of_mul z)
  obtain ⟨c', r', c1, r1, e'⟩ := s b (left_ne_zero_of_mul z)
  refine le_of_eq_of_le ?_ (height_cross_ratio_product_le (fun p => ![t, t', r' p.1, r p.1] p.2) (fun ⟨j, k⟩ => ?_) fun ⟨j, k⟩ => ?_)
  · rw [← AlgebraicCoordinates_1.X.norm_kernel_smul _ z, ← AlgebraicCoordinates_1.X.norm_kernel_smul ![∏ _, _, _] (mul_ne_zero c0 c1)]
    refine congrArg norm_kernel_descent (funext (Fin.forall_fin_two.2 ⟨(mul_one _).trans ?_, (mul_div_cancel₀ _ z).trans ?_⟩))
    · change _ = c * c' * ∏ j, det_eq_vandermonde_sum t (r' j) * det_eq_vandermonde_sum t' (r j)
      rw [e, e', Finset.prod_mul_distrib]; ring
    · change _ = c * c' * ∏ j, det_eq_vandermonde_sum t (r j) * det_eq_vandermonde_sum t' (r' j)
      rw [e, e', Finset.prod_mul_distrib]; ring
  · fin_cases k
    exacts [t0, t1, (r1 j).1, (tendsto_inv_pow_at_top_zero j).1]
  · fin_cases k
    exacts [ht, ht', h _ (mul_eq_zero_of_right _ (r1 j).2), h _ (mul_eq_zero_of_left (tendsto_inv_pow_at_top_zero j).2 _)]

theorem map_iterated_family (F : DifferentialLieComparison K N e) (s : K →+* L) (l : ℕ) : ∀ i, map s ((F.iterated_finite_family_bound l).F i) = ((F.map s).iterated_finite_family_bound l).F i := by
  induction l with
  | zero => exact fun i => (map_pow _ _ _).trans (congrArg (· ^ 1) (map_X _ _))
  | succ l ih => exact fun i => (map_bind₁ _ _ _).trans (congrArg (bind₁ · _) (funext ih))
theorem germ_rigidity_of_local_constancy (F : DifferentialLieComparison K N e) (h : 2 ≤ e) : MarkedFrame.DifferentialLieComparison e F.F := ⟨h, F.hom, fun _ a => by_contra fun n => F.arithmetic_action_ne_zero n (funext a)⟩
theorem prime_linear_substitution [Infinite K] (g : GL (Fin (N + 1)) K) {q : EmbeddingParameters K N} (h : Prime q) : Prime (bind₁ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g).F q) :=
  have a : ∀ u v : GL (Fin (N + 1)) K, u.1 * v.1 = 1 → (bind₁ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials v).F).comp (bind₁ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials u).F) = AlgHom.id K _ :=
    fun u v w => AlgHom.ext fun A => MvPolynomial.funext fun y => by
      rw [AlgHom.comp_apply, DifferentialLieComparison.eval_bind_eq_eval_action, DifferentialLieComparison.eval_bind_eq_eval_action, DifferentialLieComparison.linear_action_eq_mul_vec, DifferentialLieComparison.linear_action_eq_mul_vec, mulVec_mulVec, w, one_mulVec]; rfl
  (MulEquiv.prime_iff (AlgEquiv.ofAlgHom _ _ (a _ _ g.inv_mul) (a _ _ g.mul_inv))).2 h
def CutOutInWeight_1 (k₀ : Subfield L) (g : GL (Fin 3) L) (p : finite_coordinate_space L 2 → Prop) : Prop :=
  ∃ G : EmbeddingParameters k₀ 2, CommonFormallyEtaleHypersurfaceChart G ∧ ∀ y, eval (g.1 *ᵥ y) (map k₀.subtype G) = 0 ↔ p y
variable {k₀ : Subfield L} {g : GL (Fin 3) L}
theorem cut_out_false : CutOutInWeight_1 k₀ g fun _ => False :=
  ⟨1, (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (isHomogeneous_one _ _) one_ne_zero).1, fun _ => by simp⟩
theorem CutOutInWeight_1.lattice_spanning_witness_of_partition {p q : finite_coordinate_space L 2 → Prop} : CutOutInWeight_1 k₀ g p → CutOutInWeight_1 k₀ g q → CutOutInWeight_1 k₀ g fun y => p y ∨ q y := fun ⟨G, a, b⟩ ⟨G', c, d⟩ =>
  ⟨G * G', a.mul c, fun y => by rw [map_mul, map_mul, mul_eq_zero, b, d]⟩
theorem iterate_collision_bound (den : intermediate_field_polynomial_condition_5) (eve_101 : analytic_derivative_condition_10) [IsAlgClosed K] [IsAlgClosed L] [CharZero L] [Algebra K L] (c : filtered_span_condition k₀)
    (f : E291425.DifferentialLieComparison K 2) (d2 : 2 ≤ f.d)
    (h : ∀ (y : finite_coordinate_space L 2) a b, b < a → f.cont_diff_at_complex_linear_apply^[a] y = f.cont_diff_at_complex_linear_apply^[b] y → ∀ i j, (g.1 *ᵥ y) i / (g.1 *ᵥ y) j ∈ k₀)
    (A : EmbeddingParameters K 2) (exists_preimage_of_mem_degree_zero : A ≠ 0) (hA : ∀ E, Prime E → E ∣ A → ∃ q m, admissible_local_sections.EquivariantAnalyticProjection f q ∧ E ∣ (f.pow m).pull q) :
    ∃ p, CutOutInWeight_1 k₀ g p ∧ (∀ y, p y → p (f.cont_diff_at_complex_linear_apply y)) ∧ ∀ y, aeval y A = 0 → p y := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : DifferentialLieComparison L 2 f.d, Φ.arithmeticAction_1 = f.cont_diff_at_complex_linear_apply := ⟨DifferentialLieComparison.map ⟨f.F, f.hom, fun y a => by_contra fun n =>
    f.linear_apply_ne_zero n (funext a)⟩ (algebraMap K L), funext fun y => funext fun i => eval_map _ _ _⟩
  have h' : ∀ (y : finite_coordinate_space L 2) a b, b < a → Φ.arithmeticAction_1^[a] y = Φ.arithmeticAction_1^[b] y →
      ∃ (u : L) (x : finite_coordinate_space k₀ 2), u ≠ 0 ∧ g.1 *ᵥ y = u • k₀.subtype ∘ x := fun y a b w w' => by
    obtain z | z := eq_or_ne (g.1 *ᵥ y) 0
    · exact ⟨1, 0, one_ne_zero, z.trans (one_smul _ _).symm⟩
    obtain ⟨j, z⟩ := Function.ne_iff.1 z
    exact ⟨_, fun i => ⟨_, h y a b w (hΦ ▸ w') i j⟩, z, funext fun i => (mul_div_cancel₀ _ z).symm⟩
  obtain ⟨F, t, t0, hF⟩ := (Φ.conj g g).ten_variable_degree_induction k₀.subtype (general_position_iff.2 fun G m u _ w => by_contra fun n => by
    obtain ⟨y, a, b, norm_bound_operator_action, e, z⟩ := den L _ _ _ (germ_rigidity_of_local_constancy Φ d2) _ ((DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g).bind_ne_zero_of_ne_zero one_pos
      ((map_ne_zero_iff _ (map_injective k₀.subtype k₀.subtype.injective)).2 n))
    obtain ⟨r, x, tendsto_inv_pow_at_top_zero, hx⟩ := h' y a b norm_bound_operator_action e
    obtain ⟨r', x', -, hx'⟩ := h' (Φ.arithmeticAction_1 y) a b norm_bound_operator_action (by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact congrArg _ e)
    rw [← DifferentialLieComparison.arithmetic_action_conjugation Φ g g, hx, DifferentialLieComparison.matrix_action_smul] at hx'
    exact z (by rw [DifferentialLieComparison.eval_bind_eq_eval_action, DifferentialLieComparison.linear_action_eq_mul_vec, hx, eval_smul_of_homogeneous (u.map _), eval_map_algebra_map_eq_aeval, w x ⟨_, x',
      ((eq_inv_smul_iff₀ (pow_ne_zero _ tendsto_inv_pow_at_top_zero)).2 hx').trans (smul_smul _ _ _)⟩, map_zero, mul_zero])) fun _ a => a
  replace hF : ∀ y, (F.map k₀.subtype).arithmeticAction_1 (g.1 *ᵥ y) = t • g.1 *ᵥ f.cont_diff_at_complex_linear_apply y := fun y => funext fun i => by
    rw [← hΦ, ← DifferentialLieComparison.arithmetic_action_conjugation Φ g g]
    exact (congrArg _ (hF i)).trans ((map_mul _ _ _).trans (congrArg (· * _) (eval_C _)))
  have pre : ∀ p, CutOutInWeight_1 k₀ g p → ∀ n, CutOutInWeight_1 k₀ g fun y => ∃ i < n, p (f.cont_diff_at_complex_linear_apply^[i] y) := fun p a n => by
    induction n with
    | zero => simpa using cut_out_false
    | succ n ih =>
      obtain ⟨G, b, b'⟩ := ih
      simp only [Nat.exists_lt_succ_left]
      refine a.lattice_spanning_witness_of_partition ⟨bind₁ F.F G, (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (b.2.aeval _ F.hom) (F.bind_ne_zero_of_ne_zero f.d_pos b.1)).1, fun y => ?_⟩
      refine Iff.trans ?_ (b' (f.cont_diff_at_complex_linear_apply y))
      rw [show map k₀.subtype (bind₁ F.F G) = bind₁ (F.map k₀.subtype).F (map k₀.subtype G) from map_bind₁ _ _ _,
        DifferentialLieComparison.eval_bind_eq_eval_action, hF, eval_smul_of_homogeneous (b.2.map _), mul_eq_zero, or_iff_right (pow_ne_zero _ t0)]
  have it : ∀ l, ∃ u : L, ∀ y, (F.map k₀.subtype).arithmeticAction_1^[l] (g.1 *ᵥ y) = u • g.1 *ᵥ f.cont_diff_at_complex_linear_apply^[l] y := fun l => by
    induction l with
    | zero => exact ⟨1, fun y => (one_smul _ _).symm⟩
    | succ l ih => exact ih.elim fun u e => ⟨_, fun y => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, DifferentialLieComparison.matrix_action_smul, hF, smul_smul]⟩
  have ev : ∀ y (q : EmbeddingParameters K 2), eval (g.1 *ᵥ y) (bind₁ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g⁻¹).F (map (algebraMap K L) q)) = aeval y q := fun y q => by
    rw [DifferentialLieComparison.eval_bind_eq_eval_action, DifferentialLieComparison.linear_action_eq_mul_vec, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map, aeval_def]
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (exists_preimage_of_mem_degree_zero rfl).elim
  | h₂ A u => exact ⟨_, cut_out_false, fun _ => id, fun y => (u.map _).ne_zero⟩
  | h₃ A E a pE ih =>
    obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := ih a fun E' b b' => hA E' b (b'.mul_left _)
    obtain ⟨q, m, ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, l, analytic_at_of_local_condition, s, eva_104⟩, s', definable_exists_finite_coefficient_data⟩ := hA E pE (dvd_mul_right _ _)
    have exists_monic_division_degree_bound : ∀ n (x s : EmbeddingParameters K 2), (f.pow n).pull q = x * s → ∀ y : finite_coordinate_space L 2,
        aeval (f.cont_diff_at_complex_linear_apply^[n] y) q = aeval y x * aeval y s := fun n x s e y => by
      rw [← f.pow_apply_eq_iterate_1, ← E291425.DifferentialLieComparison.aeval_pull, e, map_mul]
    have u : (bind₁ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g⁻¹).F (map (algebraMap K L) q)).IsHomogeneous (1 * q.totalDegree) :=
      (definable_formula_exists_arrays.2.map (algebraMap K L)).aeval _ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g⁻¹).hom
    have v := prime_linear_substitution g⁻¹ (ValuedFieldExtensions_6.ValuationExtension_4.irreducible_map_of_is_alg_closed (L := L) bracket_quadratic_form_le.irreducible).prime
    obtain ⟨w, hw⟩ := it l
    obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := eve_101 L _ k₀ _ c v (.inr ⟨_, _, germ_rigidity_of_local_constancy ((F.map k₀.subtype).iterated_finite_family_bound l)
      (d2.trans (Nat.le_self_pow analytic_at_of_local_condition.ne' _)), fun i α => by rw [← map_iterated_family, coeff_map]; exact Subtype.prop _,
      C (w ^ (1 * q.totalDegree)) * bind₁ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g⁻¹).F (map (algebraMap K L) s), MvPolynomial.funext fun y => by
        obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit y
        rw [DifferentialLieComparison.eval_bind_eq_eval_action, DifferentialLieComparison.arithmetic_action_iterate, hw, eval_smul_of_homogeneous u, ev, exists_monic_division_degree_bound _ _ _ eva_104,
          map_mul, map_mul, ev, ev, eval_C, mul_left_comm]⟩)
    obtain ⟨G, hG⟩ : ∃ G, map k₀.subtype G = r • bind₁ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials g⁻¹).F (map (algebraMap K L) q) :=
      mem_range_map_iff_coeffs_subset.2 fun x b => (mem_coeffs_iff.1 b).elim fun α e => ⟨⟨_, hr α⟩, e.2.symm⟩
    refine ⟨_, (pre (fun y => aeval y q = 0) ⟨G, (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (IsHomogeneous.of_map k₀.subtype.injective
      (hG ▸ (homogeneousSubmodule _ L _).smul_mem r u)) fun z => smul_ne_zero tendsto_inv_pow_at_top_zero v.ne_zero (by rw [← hG, z, map_zero])).1,
      fun y => by rw [hG, smul_eval, ev, mul_eq_zero, or_iff_right tendsto_inv_pow_at_top_zero]⟩ (m + l)).lattice_spanning_witness_of_partition p1,
      fun y => Or.imp ?_ (p2 y), fun y z => ?_⟩
    · rintro ⟨_ | i, b, z⟩
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 analytic_at_of_local_condition
        exact ⟨l, by omega, (exists_monic_division_degree_bound _ _ _ eva_104 y).trans (mul_eq_zero_of_left z _)⟩
      · exact ⟨i, by omega, z⟩
    · exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans z)).imp
        (fun z => ⟨m, by omega, (exists_monic_division_degree_bound _ _ _ definable_exists_finite_coefficient_data y).trans (mul_eq_zero_of_left z _)⟩) (projection_eq_of_bracket_eq_zero y)

end AlgebraicCoordinates_1.T
