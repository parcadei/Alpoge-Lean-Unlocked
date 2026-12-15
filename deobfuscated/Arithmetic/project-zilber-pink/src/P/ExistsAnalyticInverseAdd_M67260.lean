import P.ArithmeticVarietyCondition_M52712
import P.ExistsKernelVectorOrBoundedMultiplier_M92062
import P.ExistsIntermediateFieldWithIndepGenera_M94854
import P.CurvePointVanishingOfFiberHypotheses_M69088

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
variable {p n m N N' M : ℕ} {a b : transform_compatible n (EventuallyRingHom p)} {q : prime_matrix_type p} {r : ℝ}

theorem exists_rat_approx_aeval_of_unit_deriv (h : m ≠ 0) : ∀ x : EventuallyRingHom p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : prime_matrix_type p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : EventuallyRingHom p) (q : prime_matrix_type p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : prime_matrix_type p => K.padic_norm_nat_cast_pos q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, mixed_anticommutator_eq_scaled_delta⟩ : ∃ y : EventuallyRingHom p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : prime_matrix_type p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : prime_matrix_type p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, mixed_anticommutator_eq_scaled_delta q⟩ : ℤ_[q.1.1]) (K.padic_norm_nat_cast_pos q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (mixed_anticommutator_eq_scaled_delta q)).trans_eq (valuation_eq_uniformizer_pow_2 hl ⟨q.1, c⟩).symm]
theorem exists_matrix_congruent_at_level (h : m ≠ 0) (u : matrix_congruent_at_level 1 a 0) : ∃ A : transform_compatible n ℤ, matrix_congruent_at_level m (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le A)) a := by
  choose z hz using fun i j => exists_rat_approx_aeval_of_unit_deriv h (a i j) fun q => valuation_condition_iff_cartier.1 u q i j
  exact ⟨.of z, fun i j q => (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz i j q)⟩
theorem local_conjugacy_of_period_lattice (hp : p.Prime) {A B : transform_compatible n ℤ} (h : ConjugatePeriodLattice M A B) : matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le A)) (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le B)) := by
  choose Z int_109 using h
  refine matrix_congruent_of_equiv hp ⟨0, .of Z, Matrix.ext fun i j => ?_⟩
  simpa [pairing_condition_of_abs_det_le] using congrArg (Int.cast : ℤ → ℚ) (int_109 i j)
theorem smod_iff_pow_dvd_sub (h : 0 < N) : CartierOperator q (‖(N : ℚ_[q.1.1])‖ * r) ((N : EventuallyRingHom p) • a) ↔ CartierOperator q r a := forall₂_congr fun i j =>
  (iff_of_eq (congrArg (· ≤ _) (norm_mul (N : ℚ_[q.1.1]) (a i j q)))).trans (mul_le_mul_iff_right₀ (K.padic_norm_nat_cast_pos q h))
theorem cartier_operator_congr (e : a = b) (h : CartierOperator q r b) : CartierOperator q r a := e ▸ h
theorem derivation_bound_of_indicator_decomposition (h : matrix_level_condition N a) (h' : matrix_level_condition N' b) : matrix_level_condition (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  valuation_condition_iff_cartier.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (valuation_condition_iff_cartier.1 h.2.2.1 q).definable_matrix_mul_eq_one (valuation_condition_iff_cartier.1 h'.2.2.1 q),
  valuation_condition_iff_cartier.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (valuation_condition_iff_cartier.1 h'.2.2.2 q).definable_matrix_mul_eq_one (valuation_condition_iff_cartier.1 h.2.2.2 q)⟩
abbrev U (n p : ℕ) := (transform_compatible n (EventuallyRingHom p))ˣ
def IsTraceDualFrame (N : ℕ) (u : U n p) : Prop := matrix_level_condition N u.1
variable {g u x y : U n p}
theorem exists_bounded_germ_expression : IsTraceDualFrame N u ↔ 0 < N ∧ ∀ q, CartierOperator q 1 ((N : EventuallyRingHom p) • u.1) ∧ CartierOperator q 1 ((N : EventuallyRingHom p) • u⁻¹.1) := by
  simp only [IsTraceDualFrame, matrix_level_condition, valuation_condition_iff_cartier, u.isUnit, true_and, coe_units_inv, forall_and]
theorem trace_dual_one_iff : IsTraceDualFrame 1 u ↔ ∀ q, CartierOperator q 1 u.1 ∧ CartierOperator q 1 u⁻¹.1 := by simp only [exists_bounded_germ_expression, one_pos, true_and, Nat.cast_one, one_smul]
theorem IsTraceDualFrame.mul (h : IsTraceDualFrame N x) (h' : IsTraceDualFrame N' y) : IsTraceDualFrame (N * N') (x * y) := derivation_bound_of_indicator_decomposition h h'
theorem IsTraceDualFrame.exi_104 (h : IsTraceDualFrame N x) : IsTraceDualFrame N x⁻¹ := exists_bounded_germ_expression.2 ⟨h.1, fun q => ((exists_bounded_germ_expression.1 h).2 q).symm⟩
theorem IsTraceDualFrame.reindex_bounded_family (h : IsTraceDualFrame N x) (e : x = y) (e' : N = N' := by ring) : IsTraceDualFrame N' y := e ▸ e' ▸ h
variable (p) in
def le_pow_of_exponent_le : (transform_compatible n ℚ)ˣ →* U n p := Units.map (exists_ring_realization_of_stabilizer p).mapMatrix.toMonoidHom
theorem cartier_operator_of_scaled_matrix {α : transform_compatible n ℚ} (h : ∃ A, pairing_condition_of_abs_det_le A = (N : ℚ) • α) : CartierOperator q 1 ((N : EventuallyRingHom p) • skew_adjoint_of_hermitian_contraction p α) :=
  let ⟨A, e⟩ := h; rational_matrix_lift_nat_smul (p := p) N α ▸ e ▸ cartier_operator_of_integer_matrix A
theorem trace_pairing_nondegenerate {α : (transform_compatible n ℚ)ˣ} (h : polynomial_ideal_point_set_condition N α.1) : IsTraceDualFrame N (le_pow_of_exponent_le p α) := let ⟨a, _, A, B, c, d⟩ := h
  exists_bounded_germ_expression.2 ⟨a, fun _ => ⟨cartier_operator_of_scaled_matrix ⟨A, c⟩, cartier_operator_of_scaled_matrix (α := α⁻¹.1) ⟨B, coe_units_inv α ▸ d⟩⟩⟩
theorem polynomial_ideal_point_set_condition.exists_adjoin_coeffs_of_valuation_cover {α : transform_compatible n ℚ} (h : polynomial_ideal_point_set_condition N α) : IsUnit α := (isUnit_iff_isUnit_det _).2 h.2.1.isUnit
theorem cartier_operator_conjugation_transfer (h : IsTraceDualFrame N g) (c : CartierOperator q ‖((N ^ 2 : ℕ) : ℚ_[q.1.1])‖ (a - b)) (i : CartierOperator q 1 (g⁻¹.1 * b * g.1)) : CartierOperator q 1 (g⁻¹.1 * a * g.1) := by
  refine CartierOperator.cartier_of_sub ((smod_iff_pow_dvd_sub (pow_pos h.1 2)).1 ?_) le_rfl i
  have := (((exists_bounded_germ_expression.1 h).2 q).2.mul c one_pos.le (norm_nonneg _)).mul ((exists_bounded_germ_expression.1 h).2 q).1 (by positivity) one_pos.le
  rwa [one_mul, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, ← pow_two, mul_sub, sub_mul] at this
theorem cartier_operator_conjugate (h : IsTraceDualFrame N g) (c : matrix_congruent_at_level (N ^ 2) x.1 1) (q) : CartierOperator q 1 (g⁻¹ * x * g).1 :=
  cartier_operator_conjugation_transfer h (valuation_condition_iff_cartier_1.1 c q) (by rw [mul_one, g.inv_mul]; exact one_out_action_eq_self)
theorem valuation_eval_degree_bound (h : IsTraceDualFrame N x) (c : ∀ q : prime_matrix_type p, CartierOperator q ‖((N * (N * M) : ℕ) : ℚ_[q.1.1])‖ ((N : EventuallyRingHom p) • y.1 - (N : EventuallyRingHom p) • x.1)) :
    matrix_congruent_at_level M (x⁻¹ * y).1 1 := valuation_condition_iff_cartier_1.2 fun q => (smod_iff_pow_dvd_sub h.1).1 ((smod_iff_pow_dvd_sub h.1).1 (by
  have := ((exists_bounded_germ_expression.1 h).2 q).2.mul (c q) one_pos.le (norm_nonneg _)
  rwa [one_mul, ← smul_sub, smul_mul_assoc, mul_smul_comm, mul_sub, x.inv_mul, Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul] at this))
theorem exp (hp : p.Prime) (h : ∀ j, IsTraceDualFrame N (u ^ j)) (m0 : 0 < M) : ∃ m, matrix_congruent_at_level M (u ^ (m + 1)).1 1 ∧ matrix_congruent_at_level M (u ^ (m + 1))⁻¹.1 1 := by
  haveI : NeZero (N * (N * M)) := ⟨(mul_pos (h 0).1 (mul_pos (h 0).1 m0)).ne'⟩
  choose A hA using fun j => exists_matrix_congruent_at_level (NeZero.ne (N * (N * M))) (h j).2.2.1
  obtain ⟨i, j, ne, c⟩ := Finite.exists_ne_map_eq_of_infinite fun j => (A j).map (Int.cast : ℤ → ZMod (N * (N * M)))
  wlog l : i < j generalizing i j
  · exact this j i ne.symm c.symm (ne.lt_or_gt.resolve_left l)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
  have := fun q => ((valuation_condition_iff_cartier_1.1 (hA _) q).symm.trans (valuation_condition_iff_cartier_1.1 (local_conjugacy_of_period_lattice hp fun a b =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ c a b)) q)).trans (valuation_condition_iff_cartier_1.1 (hA i) q)
  exact ⟨m, (by group : (u ^ i)⁻¹ * u ^ (i + m + 1) = u ^ (m + 1)) ▸ valuation_eval_degree_bound (h i) this,
    (by group : (u ^ (i + m + 1))⁻¹ * u ^ i = (u ^ (m + 1))⁻¹) ▸ valuation_eval_degree_bound (h _) fun q => (this q).symm⟩
theorem IsTraceDualFrame.pow (h : IsTraceDualFrame 1 u) (j : ℕ) : IsTraceDualFrame 1 (u ^ j) := IsTraceDualFrame.reindex_bounded_family (N := 1 ^ j) (x := u ^ j) (matrix_level_condition.pow h j) rfl (one_pow j)
theorem cartier_operator_pow_sub_pow {G : Type} [Group G] (g u : G) (m : ℕ) : (g⁻¹ * u * g) ^ m = g⁻¹ * u ^ m * g := by
  simpa using conj_pow (i := m) (a := g⁻¹) (b := u)
theorem trace_dual_frame_of_cartier_conjugate (hp : p.Prime) (h : IsTraceDualFrame N g) (h' : IsTraceDualFrame 1 u) (c : ∀ q, CartierOperator q 1 (g⁻¹ * u * g).1) : IsTraceDualFrame 1 (g⁻¹ * u * g) := trace_dual_one_iff.2 fun q => ⟨c q, by
  obtain ⟨m, -, e⟩ := exp hp h'.pow (pow_pos h.1 2)
  rw [show (g⁻¹ * u * g)⁻¹ = (g⁻¹ * u * g) ^ m * (g⁻¹ * (u ^ (m + 1))⁻¹ * g) by rw [cartier_operator_pow_sub_pow]; group,
    Units.val_mul, Units.val_pow_eq_pow_val]
  exact ((c q).pow m).definable_matrix_mul_eq_one (cartier_operator_conjugate h e q)⟩

theorem eq_one_of_torsion_congruent_one (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (e : Loc p) (h2 : 2 < p) {z : transform_compatible n e.K} (i : e.I z) (s : e.S (z - 1)) (m0 : m ≠ 0) (k : z ^ m = 1) : z = 1 := by
  obtain ⟨Z, rfl⟩ : ∃ Z : transform_compatible n e.W, e.W.subtype.mapMatrix Z = z := ⟨.of fun a b => ⟨_, i a b⟩, rfl⟩
  obtain ⟨⟨-, h, hm⟩, pd, -⟩ := exists_bounded_degree_coefficients.2 p e
  rw [← map_one e.W.subtype.mapMatrix] at s k ⊢
  rw [← map_sub] at s
  refine congrArg _ (finite_scale_index.IntegralPolynomial_2.aeval_mem_span_of_quotient_span e.v.hp.1 h2 pd.1.ne_zero (hm.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))) m0 Z ?_
    (Matrix.map_injective Subtype.val_injective ((map_pow e.W.subtype.mapMatrix Z m).trans k)))
  rw [← map_one (IsLocalRing.residue e.W).mapMatrix, ← sub_eq_zero, ← map_sub]
  refine Matrix.ext fun a b => (IsLocalRing.residue_eq_zero_iff _).2 fun u => ?_
  obtain ⟨y, hy⟩ := u.exists_right_inv
  have := congrArg (fun x : e.W => e.v.ν x.1.1) hy
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (s a b) ((e.valuation_le_pow_of_mem_pow _).1 y.2)).ne this
theorem polynomial_relation_of_automorphic_norm (grp : even_theta_relations_condition_5) (red : valuation_reduction_principle) (rat : theta_valuation_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : eventually_subset_of_iterate_locus_closure := fun D C g complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, red⟩ := red D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, rat⟩ := rat D C g complexity_select_option
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J blo_104 using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have derivation_coordinate_eq_sum := fun η η' => (r1 _ _ (blo_104 η)).1 _ _ (blo_104 η')
  have deriv_eq_sub_base_value := fun η : S => (r1 _ _ (blo_104 η)).2 (h η η.2).2.2.1
  have tensor_valuation_bound : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (blo_104 _)).1 _ _ (derivation_coordinate_eq_sum η η').1).2.1 rfl
  let φ : S →* transform_compatible e.s.N e.K := ⟨⟨J, by
    have := (inv_mem_and_mul_inv e.hH.1 (deriv_eq_sub_base_value 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← tensor_valuation_bound, one_mul]⟩, tensor_valuation_bound⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, valuation_condition_iff_cartier.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (valuation_condition_iff_cartier_1.1 b q).cartier_of_sub (padic_inv_norm_le_of_dvd q 3) one_out_action_eq_self⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds (by omega)) (deriv_eq_sub_base_value η).1
  obtain ⟨f, hf⟩ := e.exists_multiple_of_eigenvalue_mem e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := eq_one_of_torsion_congruent_one exists_bounded_degree_coefficients e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (deriv_eq_sub_base_value _).2.1 (deriv_eq_sub_base_value _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((derivation_coordinate_eq_sum _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)

end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
