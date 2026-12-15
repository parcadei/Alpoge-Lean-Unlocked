import P.HomogeneousRelationOfDenseMultiples_M04686
import P.SeparatedBasisData_M64853
import P.NonnegOfInvariantApproximation_M73194
import P.ExistsBoundedSeparatingInteger_M04293
import P.ComputableFieldBoundOfComponents_M65116
import P.ExistsFinsetCoveringComplexRoots_M60084

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K NumberFieldPolynomials_6 NumberFieldPolynomials_2 MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem exists_uniform_height_escape (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) (d H : ℕ) : ∃ m : ℕ, ∀ (L : Type) [Field L]
    [NumberField L] (o : PeriodValueModel g N L), finrank ℚ L ≤ d → ∃ j < m, H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, -, mem⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  refine ⟨polynomial_order_bound g N (1 + ∑ _t ∈ Z, 1), fun L _ _ o hd => by_contra fun low => ?_⟩
  push Not at low
  obtain ⟨f, free⟩ := exists_separated_basis o.exi_130 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.hom_103 hN N₀ hom.rename_isHomogeneous le_rfl (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.torsion_subgroup_reduction j
  obtain ⟨l, hl, l₀, root⟩ := exists_bounded_integer_relation_1 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((mul_height_div_le (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_le_of_log_height_le_1 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem exists_integer_parameter_of_log_bound (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) {s D : ℕ} (h : five_parameter_condition g N d c s) {P : ℤ → Prop}
    (hP : ∀ z, P z → s * Real.log |(z : ℝ)| ≤ D) : ∃ c, integer_parameter_condition g N d c P := by
  obtain ⟨m, hm⟩ := exists_uniform_height_escape g₀ N₀ hN d (1 + c * (2 + D) + 4 ^ g * d)
  refine ⟨c + (1 + c * (1 + D)) * m ^ 2, fun L _ _ o η hd p k => ?_⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1 + D) := (h L o η hd k).trans (by gcongr; exact hP _ p)
  have h_loc_230 := k.nonneg_of_invariant_approximation
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    obtain ⟨j, hj, high⟩ := hm L o hd
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have : η * j ^ 2 ≤ η * m ^ 2 := by gcongr
    have : (4 : ℝ) ^ g * finrank ℚ L ≤ 4 ^ g * d := by gcongr
    push_cast at high
    linarith [k.num_100 N₀ hN j]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c * (1 + D) by positivity)]

section
variable {L : Type} [Field L] (o : PeriodValueModel g N L)

theorem PeriodValueModel.weight_zero_of_lifted_basis : exi_109 N o.Ω ((0 : ℕ) • o.a) = theta_coefficient N o.Ω := _root_.funext fun b => by
  simp [generic_point_eq_orbit_eval o.exi_130, trdeg_of_independent_coordinate_polynomials, sym_zero_1, AdjointGeneratingTriple.ex_zero_2, theta_coefficient]

theorem PeriodValueModel.period_condition_of_factorial_dvd (hN : Even N) (N₀ : N ≠ 0) {k k' : ℕ} (hk : k ≤ k') :
    ComputableCoordinatePredicates N k o.Ω fun j : Fin (polynomial_order_bound g N k') => j.1 • o.a :=
  fun _ _ hn hQ z => o.hom_103 hN N₀ hQ (hn.trans hk) fun j hj => z ⟨j, hj⟩

variable {o} in
theorem PeriodValueModel.period_value_model_condition.log_height_orbit_le [NumberField L] {η : ℝ} (h : o.period_value_model_condition η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := h.nonneg_of_invariant_approximation
  refine (h.num_100 N₀ hN j).trans ?_
  gcongr
  exact j.2.le

end

theorem exists_uniform_finite_bound (d : ℕ) (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ∃ S, ∀ k ≤ d, ∀ n < T k, C k n ≤ S :=
  ⟨_, fun k hk _ hn => (le_sum_range_of_le (C k) hn.le).trans
    (le_sum_range_of_le (fun k => ((List.range (T k + 1)).map (C k)).sum) hk)⟩

theorem exists_log_bound_one (h : ValuationIntegralityCriterion) (local_exponent_sum_sub_correction : tangent_log_height_inequality g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, five_parameter_condition g N d c 1 := by
  obtain ⟨e, C, h⟩ := h
  obtain ⟨S, hS⟩ := exists_uniform_finite_bound d (fun _ => bound e (separated_basis_degree_bound g N (number_field_polynomial_degree_bound g N + 1))) fun k n => C n k
  obtain ⟨m, hm⟩ : ∃ m, polynomial_order_bound g N (polynomial_complexity_bound_of_sequence e g N (number_field_polynomial_degree_bound g N + 1)) = m := ⟨_, rfl⟩
  refine ⟨number_field_polynomial_degree_bound g N * m ^ 2 + (number_field_polynomial_degree_bound g N + 1) * (c + 4 ^ g + 1) * d + S, fun L _ _ o η hd k => ?_⟩
  have D₀ : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have h_loc_230 := k.nonneg_of_invariant_approximation
  have H₀ := logHeight_nonneg (o.y 0)
  have := (o.period_condition_of_factorial_dvd hN N₀ le_rfl).adjoint_orbit_approximation_bound_1 (τ := S * (1 + Real.log |(discr L : ℝ)|))
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h n σ ν B β ρ a b L) (fun n hn => by gcongr; exact hS _ hd n hn) local_exponent_sum_sub_correction o.exi_130
    N₀ hN (fun j => o.torsion_subgroup_reduction j) (by positivity) (k.log_height_orbit_le N₀ hN hd) (o.weight_zero_of_lifted_basis ▸ o.torsion_subgroup_reduction 0)
  have d₁ : (finrank ℚ L : ℝ) ≤ d := Nat.cast_le.2 hd
  rw [hm] at this
  generalize number_field_polynomial_degree_bound g N = K at this ⊢
  generalize Real.log |(discr L : ℝ)| = D at this D₀ ⊢
  push_cast at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ (K + 1) * c + K by positivity),
    show (0 : ℝ) ≤ K * m ^ 2 * (1 + D) + (K + 1) * (c + 4 ^ g + 1) * d * (η + D) + S * η + (4 ^ g + 1) * d by
      positivity]

theorem exists_log_bound_zero (h : number_field_polynomial_relation_1) (local_exponent_sum_sub_correction : tangent_log_height_inequality g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, five_parameter_condition g N d c 0 := by
  choose e C h using h
  obtain ⟨A, hA⟩ := exists_number_field_of_bounded_height d
  obtain ⟨r, hr⟩ : ∃ r, r = d * (number_field_polynomial_degree_bound g N + A) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ := exists_uniform_finite_bound d (fun k => bound (e k) (separated_basis_degree_bound g N r)) C
  obtain ⟨W, hW⟩ := exists_uniform_finite_bound d (fun _ => 1) fun k _ => polynomial_complexity_bound_of_sequence (e k) g N r
  refine ⟨r * (polynomial_order_bound g N W ^ 2 + (d * c + 4 ^ g + 1) * d + 1) + d * S, fun L _ _ o η hd k => ?_⟩
  have h_loc_230 := k.nonneg_of_invariant_approximation
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.log_height_orbit_le N₀ hN hd (m := polynomial_order_bound g N W)
  obtain ⟨F, _, _, f, x, hF, scaled_ball_mean_le_integral, hx⟩ := hA L _ _ _ _ hd (by positivity) low
  have rep (j) : is_etale_polynomial_presentation (o.i.comp f) (x j) (exi_109 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, infinite_place_bounds_1, q⟩ := o.torsion_subgroup_reduction j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero infinite_place_bounds_1 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.period_condition_of_factorial_dvd hN N₀ (hW _ hF 0 one_pos)).adjoint_orbit_approximation_bound_1
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add scaled_ball_mean_le_integral (Nat.cast_le.2 (hS _ hF n hn))) local_exponent_sum_sub_correction o.exi_130 N₀ hN rep (by positivity)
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

theorem number_field_polynomial_condition_valid : number_field_polynomial_condition_87 := by
  intro g N d g₀ hN four
  obtain ⟨c, -, hc⟩ := local_exponent_sum_sub_correction
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  refine ⟨fun h => (exists_log_bound_zero h (hc g N hN four) N₀ even d).elim fun _ k =>
    exists_integer_parameter_of_log_bound g₀ N₀ even k (D := 0) (by simp), fun h => ?_⟩
  obtain ⟨c', k⟩ := exists_log_bound_one h (hc g N hN four) N₀ even d
  refine ⟨⟨c', k⟩, fun D => exists_integer_parameter_of_log_bound g₀ N₀ even k (D := D) fun z hz => ?_⟩
  rw [Nat.cast_one, one_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hz)

end NumberFieldEmbeddings_1
