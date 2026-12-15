import P.SquareCornerBounds_M87876
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.DerivationFrameBaseChange_M15410
import P.ExistsColumnChoiceForDetProduct_M76586
set_option autoImplicit false

namespace root_coordinate_subspace.ValuedPolynomialExtension
open MvPolynomial IntermediateField Set ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedFieldExtensions_3.Val ValuedFieldExtensions_6 UniformBounds_1 UniformBounds_1.RestrictedValuations
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m A : ℕ} {g : K}

theorem exi_138 {ι : Type} [Fintype ι] (O : ValuationSubring K) {a : ι → K} (h : a ≠ 0) : ∃ l, a l ≠ 0 ∧ ∀ l', O.valuation (a l') ≤ O.valuation (a l) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : Nonempty ι := ⟨i⟩
  obtain ⟨l, hl⟩ := Finite.exists_max fun l => O.valuation (a l)
  exact ⟨l, (Valuation.pos_iff _).1 (((Valuation.pos_iff O.valuation).2 (show a i ≠ 0 from hi)).trans_le (hl i)), hl⟩

section
variable {z u w : Fin n → K} {D : Fin n → Derivation k K K}

theorem homogeneous_gluing_base_change (h : eval_coordinate_pair D u ≠ 0) (j : Fin n) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

theorem symmetric_lift_of_box (h : ∀ j, u j ≠ 0) : eval_complexity_bound D u = (∏ j, u j) * eval_coordinate_pair D u := by
  rw [log_deriv_det_eq_scaled_det]
  exact valued_extension_condition_5.symmetric_lift_of_box h

theorem valuation_coordinate_pair_eq_1 {O : ValuationSubring K} (h : ∀ j, O.valuation (u j) = 1) : O.valuation (eval_coordinate_pair D u) = O.valuation (eval_complexity_bound D u) := by
  rw [symmetric_lift_of_box fun j => (Valuation.pos_iff _).1 (one_pos.trans_eq (h j).symm), map_mul, map_prod, Finset.prod_eq_one fun j _ => h j, one_mul]

theorem exists_unit_coords_same_valuation {O : ValuationSubring K} (h : ∀ j, u j ∈ O) (h0 : eval_complexity_bound D u ≠ 0) :
    ∃ y : Fin n → K, eval_coordinate_pair D y ≠ 0 ∧ (∀ j, O.valuation (y j) = 1) ∧ O.valuation (eval_coordinate_pair D y) = O.valuation (eval_complexity_bound D u) := by
  have : ∀ j, ∃ y, O.valuation y = 1 ∧ ∀ a, D a y = D a (u j) := fun j => by
    rcases ((O.valuation_le_one_iff _).2 (h j)).lt_or_eq with l | l
    · exact ⟨1 + u j, O.valuation.map_one_add_of_lt l, fun a => by simp⟩
    · exact ⟨u j, l, fun _ => rfl⟩
  choose y mixed_anticommutator_eq_scaled_delta shifted_entry_eq_diagonal_entry using this
  have e : eval_complexity_bound D y = eval_complexity_bound D u := congrArg Matrix.det (Matrix.ext fun a b => shifted_entry_eq_diagonal_entry b a)
  have t : O.valuation (eval_coordinate_pair D y) = O.valuation (eval_complexity_bound D u) := (valuation_coordinate_pair_eq_1 mixed_anticommutator_eq_scaled_delta).trans (congrArg _ e)
  exact ⟨y, (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 h0).trans_eq t.symm), mixed_anticommutator_eq_scaled_delta, t⟩

theorem exists_integral_nonzero_evaluation (f : UniformBounds_1.OrthogonalTripotentDecomposition z D) (O : ValuationSubring K) : ∃ u : Fin n → K, (∀ j, u j ∈ O) ∧ eval_complexity_bound D u ≠ 0 := by
  have : ∀ j, ∃ y, y ∈ O ∧ ∃ c : K, c ≠ 0 ∧ ∀ a, D a y = c * D a (z j) := fun j => by
    rcases O.mem_or_inv_mem (z j) with h | h
    · exact ⟨z j, h, 1, one_ne_zero, fun a => (one_mul _).symm⟩
    · exact ⟨(z j)⁻¹, h, -(z j)⁻¹ ^ 2, neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (f.tb.1.ne_zero j))), fun a => by
        rw [Derivation.leibniz_inv, smul_eq_mul]⟩
  choose y self_adjoint_lie_projection_option c c0 e using this
  refine ⟨y, self_adjoint_lie_projection_option, ?_⟩
  have d : (Matrix.of fun a b => D a (y b)) = Matrix.diagonal c := Matrix.ext fun a b => by
    rw [Matrix.of_apply, e, f.dual, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [eval_complexity_bound, d, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun j _ => c0 j

theorem coordinate_pow_mem_of_homogeneous_system (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (f : UniformBounds_1.OrthogonalTripotentDecomposition z D) {V : ValuationSubring K} (bounded_complexity_of_uniform_implication : DualDerivationBasis k V) (w : Fin n → K) {y : K}
    (hy : 1 < V.valuation y) : EtaleSolution D V 1 (eval_coordinate_pair D w) (V.valuation y) := by
  obtain h | ⟨u, i, exists_monic_division_degree_bound, un⟩ := dvd_of_locally_bounded_ratio k K f.fg _ z D f V bounded_complexity_of_uniform_implication
  · exact (h _).mono hy.le
  by_cases wei_121 : eval_coordinate_pair D w = 0
  · exact ⟨0, fun _ => zero_mem V, by rw [wei_121, map_zero]; exact zero_le⟩
  obtain ⟨-, quotient_valuation_subring, -, -, j, -⟩ := dvd_of_frequently_pow_dvd k K f.fg _ V u i exists_monic_division_degree_bound
  obtain ⟨E, d⟩ := (exists_homogeneous_of_bounded_polynomial k K f.fg _ u exists_monic_division_degree_bound.1).1.exists
  have c : eval_complexity_bound D w = eval_complexity_bound D u * eval_complexity_bound E w := ((exists_homogeneous_of_bounded_polynomial k K f.fg _ u exists_monic_division_degree_bound.1).2 z D f).2 E d w
  have l : V.valuation (eval_complexity_bound E w * u i) ≤ ∏ j, V.valuation (w j) := (j E d w).1
  have frame_residual : 0 < V.valuation y := one_pos.trans hy
  have t : 1 ≤ V.valuation y * V.valuation (u i) := by
    have s := un.2.2 y⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hy)
    rw [map_inv₀] at s
    exact (mul_inv_cancel₀ frame_residual.ne').symm.trans_le (mul_le_mul' le_rfl s)
  rw [← map_prod, map_mul] at l
  refine ⟨u, quotient_valuation_subring, le_of_mul_le_mul_left ?_ ((Valuation.pos_iff V.valuation).2 (Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => homogeneous_gluing_base_change wei_121 j))⟩
  calc V.valuation (∏ j, w j) * V.valuation (eval_coordinate_pair D w) = V.valuation (eval_complexity_bound D u) * V.valuation (eval_complexity_bound E w) := by
        rw [← map_mul, ← symmetric_lift_of_box (homogeneous_gluing_base_change wei_121), c, map_mul]
    _ ≤ V.valuation (eval_complexity_bound D u) * V.valuation (eval_complexity_bound E w) * (V.valuation y * V.valuation (u i)) := le_mul_of_one_le_right' t
    _ = V.valuation (eval_complexity_bound E w) * V.valuation (u i) * (V.valuation y * V.valuation (eval_complexity_bound D u) ^ 1) := by
        rw [pow_one]
        ac_rfl
    _ ≤ _ := mul_le_mul' l le_rfl

variable {ι α : Type} [Fintype ι] [Fintype α] {J : Set ι} {x : ι → K} {a : α → K} {j : ι}

omit [Fintype ι] in
theorem exists_larger_valuation {V : ValuationSubring K} (hj : j ∈ J) (o : ¬ uniform_polynomial_criterion J V.valuation x) : ∃ i, V.valuation (x j) < V.valuation (x i) := by
  by_contra! H
  exact o ⟨j, hj, H⟩

theorem g_of_lefschetz_and_symmetric_operators (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (f : UniformBounds_1.OrthogonalTripotentDecomposition z D) (hL : Log_1 D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (l : α) :
    PairedRepresentationBounds D m (fun V => UniformBounds_1.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V ^ (m + 1)) (g / a l) := by
  intro V bounded_complexity_of_uniform_implication
  obtain ⟨l', w, mem_weight_of_fixed_of_mem_weight, h⟩ := hL V bounded_complexity_of_uniform_implication.1 bounded_complexity_of_uniform_implication.2
  replace h : V.valuation g ≤ V.valuation (a l' * eval_coordinate_pair D w ^ m) := h
  have key : EtaleSolution D V 1 (eval_coordinate_pair D w) (UniformBounds_1.ht (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V) := by
    by_cases o : uniform_polynomial_criterion J V.valuation x
    · refine ⟨w, fun i => (V.valuation_le_one_iff _).1 (mem_weight_of_fixed_of_mem_weight o i).le, ?_⟩
      rw [pow_one, valuation_coordinate_pair_eq_1 (mem_weight_of_fixed_of_mem_weight o)]
      exact le_mul_of_one_le_left' (one_le_height _ _)
    · obtain ⟨i, hi⟩ := exists_larger_valuation hj o
      refine (coordinate_pow_mem_of_homogeneous_system exists_homogeneous_of_bounded_polynomial dvd_of_frequently_pow_dvd dvd_of_locally_bounded_ratio f bounded_complexity_of_uniform_implication w (y := x i / x j) ?_).mono (log_height_le_of_comparison (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inl i))
      rwa [map_div₀, one_lt_div₀ ((Valuation.pos_iff _).2 xj)]
  obtain ⟨u, h_loc_9419, e⟩ := key
  refine ⟨u, h_loc_9419, ?_⟩
  rw [pow_one] at e
  calc V.valuation (g / a l) = V.valuation g * V.valuation (a l)⁻¹ := by rw [div_eq_mul_inv, map_mul]
    _ ≤ V.valuation (a l' * eval_coordinate_pair D w ^ m) * V.valuation (a l)⁻¹ := mul_le_mul' h le_rfl
    _ = V.valuation (a l' / a l) * V.valuation (eval_coordinate_pair D w) ^ m := by
        rw [div_eq_mul_inv, map_mul, map_mul, map_pow, mul_right_comm]
    _ ≤ _ * (_ * V.valuation (eval_complexity_bound D u)) ^ m :=
        mul_le_mul' (log_height_le_of_comparison (Sum.elim (fun i => x i / x j) fun l' => a l' / a l) V (Sum.inr l')) (pow_le_pow_left' e m)
    _ = _ := by rw [mul_pow, ← mul_assoc, ← pow_succ']

omit [Fintype ι] [Fintype α] in
theorem exists_quartic_duplication_matrix {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ} {M : Γ} {V : ValuationSubring K} (bounded_complexity_of_uniform_implication : DualDerivationBasis k V)
    (e : V.valuation.IsEquiv ν) (h : ∀ w : Fin n → K, ∃ t, ν (eval_complexity_bound D w) = M * t ∧ t ≤ ν (∏ j, w j) ∧ ((∀ j, w j ∈ V) → t < 1))
    (hL : Log_1 D J x m a g) (hj : j ∈ J) (xj : x j ≠ 0) (symmetric_shear_conjugation : g ≠ 0) (m0 : 0 < m) (exists_preimage_of_mem_degree_zero : 0 < A) :
    ∃ l i, ν (g ^ A * x j) < M ^ (m * A) * ν (a l ^ A * x i) := by
  obtain ⟨l, w, mem_weight_of_fixed_of_mem_weight, hw⟩ := hL V bounded_complexity_of_uniform_implication.1 bounded_complexity_of_uniform_implication.2
  replace hw : ν g ≤ ν (a l * eval_coordinate_pair D w ^ m) := (e _ _).1 hw
  have nz : a l * eval_coordinate_pair D w ^ m ≠ 0 := (Valuation.pos_iff ν).1 (((Valuation.pos_iff ν).2 symmetric_shear_conjugation).trans_le hw)
  have al : 0 < ν (a l) := (Valuation.pos_iff ν).2 (left_ne_zero_of_mul nz)
  have lw : eval_coordinate_pair D w ≠ 0 := ne_zero_pow m0.ne' (right_ne_zero_of_mul nz)
  have analytic_at_of_local_condition : 0 < ν (eval_coordinate_pair D w) := (Valuation.pos_iff ν).2 lw
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := h w
  rw [symmetric_lift_of_box (homogeneous_gluing_base_change lw), map_mul] at t1
  have P0 : 0 < ν (∏ j, w j) := (Valuation.pos_iff ν).2 (Finset.prod_ne_zero_iff.2 fun j _ => homogeneous_gluing_base_change lw j)
  have le : ν (eval_coordinate_pair D w) ≤ M := le_of_mul_le_mul_left (t1.trans_le ((mul_le_mul' le_rfl t2).trans_eq (mul_comm _ _))) P0
  obtain ⟨i, hi⟩ : ∃ i, ν (eval_coordinate_pair D w) ^ (m * A) * ν (x j) < M ^ (m * A) * ν (x i) := by
    by_cases o : uniform_polynomial_criterion J V.valuation x
    · have p1 : ν (∏ j, w j) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun j _ => e.eq_one_iff_eq_one.1 (mem_weight_of_fixed_of_mem_weight o j)
      rw [p1, one_mul] at t1
      have lt : ν (eval_coordinate_pair D w) < M := t1.trans_lt (mul_lt_of_lt_one_right (analytic_at_of_local_condition.trans_le le) (matrix_submodule_bound_combined fun j => (V.valuation_le_one_iff _).1 (mem_weight_of_fixed_of_mem_weight o j).le))
      exact ⟨j, mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt zero_le (mul_pos m0 exists_preimage_of_mem_degree_zero).ne') ((Valuation.pos_iff ν).2 xj)⟩
    · obtain ⟨i, hi⟩ := exists_larger_valuation hj o
      exact ⟨i, (mul_lt_mul_of_pos_left (e.lt_iff_lt.1 hi) (pow_pos analytic_at_of_local_condition _)).trans_le (mul_le_mul' (pow_le_pow_left' le _) le_rfl)⟩
  refine ⟨l, i, ?_⟩
  calc ν (g ^ A * x j) = ν g ^ A * ν (x j) := by rw [map_mul, map_pow]
    _ ≤ ν (a l * eval_coordinate_pair D w ^ m) ^ A * ν (x j) := mul_le_mul' (pow_le_pow_left' hw A) le_rfl
    _ = ν (a l) ^ A * (ν (eval_coordinate_pair D w) ^ (m * A) * ν (x j)) := by rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_assoc]
    _ < ν (a l) ^ A * (M ^ (m * A) * ν (x i)) := mul_lt_mul_of_pos_left hi (pow_pos al A)
    _ = _ := by rw [map_mul, map_pow, mul_left_comm]

end

theorem derivation_decomposition_of_valuation_extension (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : valuation_minimal_transcendence_basis_criterion) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : UniformBounds_1.OrthogonalTripotentDecomposition z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    ∃ V : ValuationSubring K, DualDerivationBasis k V ∧ (∀ a b, V.valuation a ≤ V.valuation b ↔ U.valuation (algebraMap K L a) ≤ U.valuation (algebraMap K L b)) ∧
      ∀ w : Fin (n + 1) → K, ∃ t, U.valuation (algebraMap K L (eval_complexity_bound D w)) = U.valuation (euler_derivation_extension D' u) * t ∧
        t ≤ U.valuation (algebraMap K L (∏ j, w j)) ∧ ((∀ j, w j ∈ V) → t < 1) := by
  obtain ⟨R, definable_relation_of_terms, mem_theta_addition_law_iff⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, mem_theta_addition_law_iff i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : extension_valuation_condition k R := fg_top_iff.2 (.comp k K R)
  have e := valued_extension_condition_5.valuation_comap_is_equiv (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := valued_extension_condition_5.algebraic_independent_of_adjoin_eq_top (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨bounded_complexity_of_uniform_implication, -, -, -, j, -⟩ := dvd_of_frequently_pow_dvd k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (exists_homogeneous_of_bounded_polynomial k R fg _ v tb).1.exists
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  refine ⟨(U.comap (algebraMap R L)).comap (algebraMap K R), ⟨GT.DedekindIdeals.valuation_of_independent_coordinates (K := K) _ bounded_complexity_of_uniform_implication.1, fun c =>
      show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ bounded_complexity_of_uniform_implication.2 c⟩,
    fun a b => (valued_extension_condition_5.valuation_comap_is_equiv (algebraMap K R) (U.comap (algebraMap R L)) a b).trans (e (algebraMap K R a) (algebraMap K R b)),
    fun w => ⟨U.valuation (IsScalarTower.toAlgHom k R L (eval_complexity_bound E (algebraMap K R ∘ w) * v 0)), ?_, ?_,
      fun h_mem_248 => e.lt_one_iff_lt_one.1 ((j E d _).2 h_mem_248)⟩⟩
  · rw [(eval_complexity_algebra_map c w).symm.trans (eval_embedding_factorization d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), valued_extension_condition_5.symmetric_lift_of_box (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  · have r : (∏ i, (U.comap (algebraMap R L)).valuation ((algebraMap K R ∘ w) i)) =
        (U.comap (algebraMap R L)).valuation (algebraMap K R (∏ i, w i)) := by
      rw [map_prod, map_prod]
      rfl
    exact (e (eval_complexity_bound E (algebraMap K R ∘ w) * v 0) (algebraMap K R (∏ i, w i))).1 ((j E d (algebraMap K R ∘ w)).1.trans_eq r)

end root_coordinate_subspace.ValuedPolynomialExtension
