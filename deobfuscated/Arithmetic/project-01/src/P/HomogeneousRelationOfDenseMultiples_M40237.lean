import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.ExistsOrbitHeightGt_M71849

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K NumberFieldPolynomials_6 NumberFieldPolynomials_2 MvPolynomial NumberField Height Module

namespace quadratic_height_growth

structure DistinctProjectiveOrbit (g N D : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → FiniteRelationWitnesses (Fin g) N → L
  exi_130 : Adj_101 Ω
  torsion_subgroup_reduction : ∀ j, is_etale_polynomial_presentation i (y j) (exi_109 N Ω (j • a))
  period_condition_of_factorial_dvd : ComputableCoordinatePredicates N D Ω fun j : ℕ => j • a

variable {g N D d : ℕ} {L : Type} [Field L]

theorem DistinctProjectiveOrbit.hom_103 (o : DistinctProjectiveOrbit g N D L) (hN : Even N) (N₀ : N ≠ 0) {Q : MvPolynomial (FiniteRelationWitnesses (Fin g) N) ℂ}
    {n m : ℕ} (hQ : Q.IsHomogeneous n) (hn : n ≤ m) (hm : m ≤ D)
    (z : ∀ j < polynomial_order_bound g N m, eval (exi_109 N o.Ω (j • o.a)) Q = 0) (x) : eval (exi_109 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.period_condition_of_factorial_dvd Q n (hn.trans hm) hQ ((weighted_frame_of_homogeneous o.exi_130 hN id hQ).vanish_nsmul_of_initial_vanishing o.exi_130 hN N₀ n₀
      fun j hj => z j (hj.trans_le (le_add_right (by gcongr)))) x

theorem DistinctProjectiveOrbit.weight_zero_of_lifted_basis (o : DistinctProjectiveOrbit g N D L) : exi_109 N o.Ω ((0 : ℕ) • o.a) = theta_coefficient N o.Ω :=
  _root_.funext fun b => by simp [generic_point_eq_orbit_eval o.exi_130, trdeg_of_independent_coordinate_polynomials, sym_zero_1, AdjointGeneratingTriple.ex_zero_2, theta_coefficient]

theorem DistinctProjectiveOrbit.computable_orbit_coordinates (o : DistinctProjectiveOrbit g N D L) (hN : Even N) (N₀ : N ≠ 0) {m m' : ℕ} (hm : m ≤ m') (hD : m' ≤ D) :
    ComputableCoordinatePredicates N m o.Ω fun j : Fin (polynomial_order_bound g N m') => j.1 • o.a :=
  fun _ _ hn hQ z => o.hom_103 hN N₀ hQ (hn.trans hm) hD fun j hj => z ⟨j, hj⟩

theorem height_parameter_nonneg [NumberField L] {y : ℕ → FiniteRelationWitnesses (Fin g) N → L} {η : ℝ} (h : number_field_sequence_condition y η) :
    0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem DistinctProjectiveOrbit.num_100 [NumberField L] (o : DistinctProjectiveOrbit g N D L) {η : ℝ} (h : number_field_sequence_condition o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (j : ℕ) : logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := even_level_generic_point_comparison o.exi_130 N₀ hN (o.torsion_subgroup_reduction n) (mul_smul 2 n o.a ▸ o.torsion_subgroup_reduction (2 * n))
    (zero_smul ℕ o.a ▸ o.torsion_subgroup_reduction 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

theorem DistinctProjectiveOrbit.log_height_orbit_le [NumberField L] (o : DistinctProjectiveOrbit g N D L) {η : ℝ} (h : number_field_sequence_condition o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := height_parameter_nonneg h
  refine (o.num_100 h N₀ hN j).trans ?_
  gcongr
  exact j.2.le

theorem DistinctProjectiveOrbit.exists_orbit_height_gt [NumberField L] (o : DistinctProjectiveOrbit g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    (hd : finrank ℚ L ≤ d) (H : ℕ) (hD : 1 + tuple_height_weight (3 ^ (H + d)) ≤ D) :
    ∃ j < polynomial_order_bound g N (1 + tuple_height_weight (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB] at hD ⊢
  by_contra! low
  obtain ⟨f, free⟩ := exists_separated_basis o.exi_130 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.hom_103 hN N₀ hom.rename_isHomogeneous (m := 1 + tuple_height_weight B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) hD (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.torsion_subgroup_reduction j
  obtain ⟨l, hl, l₀, root⟩ := exists_bounded_integer_relation_1 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((mul_height_div_le (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_le_of_log_height_le_1 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem DistinctProjectiveOrbit.distinct_orbit_height_bound [NumberField L] {c : ℕ} (o : DistinctProjectiveOrbit g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    {η : ℝ} (hD : 1 + tuple_height_weight (3 ^ (1 + c * 2 + 4 ^ g * d + d)) ≤ D) (hd : finrank ℚ L ≤ d)
    (k : number_field_sequence_condition o.y η) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ period_degree_bound_1 g N d c * η := by
  obtain ⟨j, hj, high⟩ := o.exists_orbit_height_gt g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d) hD
  have low := o.log_height_orbit_le k N₀ hN hd ⟨j, hj⟩
  have h_loc_230 := height_parameter_nonneg k
  unfold period_degree_bound_1
  generalize polynomial_order_bound g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem DistinctProjectiveOrbit.projective_orbit_bound_1 [NumberField L] {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, degree_bound_condition_3 k (e k) (C k))
    (local_exponent_sum_sub_correction : tangent_log_height_inequality g N (cardinality_bound g N)) (N₀ : N ≠ 0) (hN : Even N) (o : DistinctProjectiveOrbit g N D L) {η : ℝ}
    (hD : ((List.range (d + 1)).map fun k => polynomial_complexity_bound_of_sequence (e k) g N (list_size_bound g N d)).sum ≤ D)
    (hd : finrank ℚ L ≤ d) (k : number_field_sequence_condition o.y η) : logHeight (o.y 0) ≤ list_computation_bound e C g N d * (η + 1) := by
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (separated_basis_degree_bound g N (list_size_bound g N d))) := (le_sum_range_of_le (C k) hn.le).trans
    (le_sum_range_of_le (fun k => ((List.range (bound (e k) (separated_basis_degree_bound g N (list_size_bound g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := le_sum_range_of_le (fun k => polynomial_complexity_bound_of_sequence (e k) g N (list_size_bound g N d)) hk
  have hr : list_size_bound g N d = d * (number_field_polynomial_degree_bound g N + list_complexity_bound_1 d) + 1 := rfl
  unfold list_computation_bound
  generalize (List.map (fun k => polynomial_complexity_bound_of_sequence (e k) g N _) _).sum = W at hW hD ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize list_size_bound g N d = r at hS hW hr ⊢
  generalize cardinality_bound g N = c at local_exponent_sum_sub_correction ⊢
  have h_loc_230 := height_parameter_nonneg k
  have H₀ := logHeight_nonneg (o.y 0)
  have low := o.log_height_orbit_le k N₀ hN hd (m := polynomial_order_bound g N W)
  obtain ⟨F, _, _, f, x, hF, scaled_ball_mean_le_integral, hx⟩ := exists_number_field_of_bounded_height_1 hd (by positivity) low
  generalize list_complexity_bound_1 d = A at scaled_ball_mean_le_integral hr
  have rep (j) : is_etale_polynomial_presentation (o.i.comp f) (x j) (exi_109 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, infinite_place_bounds_1, q⟩ := o.torsion_subgroup_reduction j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero infinite_place_bounds_1 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.computable_orbit_coordinates hN N₀ (hW hF) hD).adjoint_orbit_approximation_bound_1
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ hF n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add scaled_ball_mean_le_integral (Nat.cast_le.2 (hS hF hn))) local_exponent_sum_sub_correction o.exi_130 N₀ hN rep (by positivity)
    (fun j => (hx j).2.1.trans (low j)) (o.weight_zero_of_lifted_basis ▸ rep ⟨0, Nat.succ_pos _⟩)
  have up := mul_le_mul_of_nonneg_left (hx ⟨0, Nat.succ_pos _⟩).2.2 (Nat.cast_nonneg (α := ℝ) r)
  have d₁ : (finrank ℚ F : ℝ) ≤ d := Nat.cast_le.2 hF
  replace this := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) d)
  generalize logHeight (x _) = H at this up
  generalize (polynomial_order_bound g N W) = m at this ⊢
  generalize number_field_polynomial_degree_bound g N = K at this hr
  subst hr
  push_cast at this up ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ d * ((d * (K + A) + 1) * c + K) by positivity),
    show (0 : ℝ) ≤ (d * (K + A) + 1) * (m ^ 2 + ((d * c + 4 ^ g + 1) * d + 1) * η) + d * S * η + m ^ 2 * η +
      (4 ^ g + 1) * d + d * A * d + d * K + 1 by positivity]

end quadratic_height_growth

theorem log_height_multiples_le_quadratic : quadratic_height_growth := by
  intro e C g N d Ω a L _ _ i y η h g₀ hN four h_mem_2487 hd hy k T
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  let o : quadratic_height_growth.DistinctProjectiveOrbit g N (translated_frame_prime_degree_bound e C g N d) L := ⟨Ω, a, i, y, h_mem_2487, hy, T⟩
  have zero := o.projective_orbit_bound_1 (fun t _ => h t) (mat_108 hN four) N₀ even
    (by unfold translated_frame_prime_degree_bound; exact Nat.le_add_right _ _) hd k
  refine ⟨o.distinct_orbit_height_bound g₀ N₀ even (by unfold translated_frame_prime_degree_bound; exact Nat.le_add_left _ _) hd k zero, fun j => ?_⟩
  refine (o.num_100 k N₀ even j).trans ?_
  gcongr

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
