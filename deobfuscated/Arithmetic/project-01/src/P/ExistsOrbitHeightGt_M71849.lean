import P.ExistsNumberFieldOfBoundedHeight_M11219
import P.ComputableTupleHeightWeight_M68729
import P.MatrixBoundOfAnalyticBound_M60920
import P.MatrixBoundOfFourDvd_M44555

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K NumberFieldPolynomials_6 NumberFieldPolynomials_2 MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem PeriodValueModel.exists_orbit_height_gt {L : Type} [Field L] [NumberField L] (o : PeriodValueModel g N L) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (H : ℕ) :
    ∃ j < polynomial_order_bound g N (1 + tuple_height_weight (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB]
  by_contra! low
  obtain ⟨f, free⟩ := exists_separated_basis o.exi_130 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.hom_103 hN N₀ hom.rename_isHomogeneous (k := 1 + tuple_height_weight B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.torsion_subgroup_reduction j
  obtain ⟨l, hl, l₀, root⟩ := exists_bounded_integer_relation_1 (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((mul_height_div_le (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_le_of_log_height_le_1 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem five_parameter_condition.distinct_orbit_height_bound (h : five_parameter_condition g N d c 0) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) :
    integer_parameter_condition g N d (period_degree_bound_1 g N d c) fun _ => True := fun L _ _ o η hd _ k => by
  obtain ⟨j, hj, high⟩ := o.exists_orbit_height_gt g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  have low := k.log_height_orbit_le N₀ hN hd ⟨j, hj⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1) := by simpa using h L o η hd k
  have h_loc_230 := k.nonneg_of_invariant_approximation
  unfold period_degree_bound_1
  generalize polynomial_order_bound g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem log_bound_of_even_level {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, degree_bound_condition_3 k (e k) (C k))
    (local_exponent_sum_sub_correction : tangent_log_height_inequality g N (cardinality_bound g N)) (N₀ : N ≠ 0) (hN : Even N) : five_parameter_condition g N d (list_computation_bound e C g N d) 0 := by
  intro L _ _ o η hd k
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (separated_basis_degree_bound g N (list_size_bound g N d))) := (le_sum_range_of_le (C k) hn.le).trans
    (le_sum_range_of_le (fun k => ((List.range (bound (e k) (separated_basis_degree_bound g N (list_size_bound g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := le_sum_range_of_le (fun k => polynomial_complexity_bound_of_sequence (e k) g N (list_size_bound g N d)) hk
  have hr : list_size_bound g N d = d * (number_field_polynomial_degree_bound g N + list_complexity_bound_1 d) + 1 := rfl
  unfold list_computation_bound
  generalize (List.map (fun k => polynomial_complexity_bound_of_sequence (e k) g N _) _).sum = W at hW ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize list_size_bound g N d = r at hS hW hr ⊢
  generalize cardinality_bound g N = c at local_exponent_sum_sub_correction ⊢
  have h_loc_230 := k.nonneg_of_invariant_approximation
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.log_height_orbit_le N₀ hN hd (m := polynomial_order_bound g N W)
  obtain ⟨F, _, _, f, x, hF, scaled_ball_mean_le_integral, hx⟩ := exists_number_field_of_bounded_height_1 hd (by positivity) low
  generalize list_complexity_bound_1 d = A at scaled_ball_mean_le_integral hr
  have rep (j) : is_etale_polynomial_presentation (o.i.comp f) (x j) (exi_109 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, infinite_place_bounds_1, q⟩ := o.torsion_subgroup_reduction j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero infinite_place_bounds_1 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.period_condition_of_factorial_dvd hN N₀ (hW hF)).adjoint_orbit_approximation_bound_1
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

theorem computable_number_field_bound_6 : computable_list_condition_1 := fun e C => by
  refine ⟨fun g N d g₀ hN => ?_, fun he hC => ?_⟩
  · have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hN).ne'
    have main (d) (four : 4 ∣ N) (h : ∀ k ≤ d, degree_bound_condition_3 k (e k) (C k)) :=
      have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
      (log_bound_of_even_level h (mat_108 hN four) N₀ even).distinct_orbit_height_bound g₀ N₀ even
    exact ⟨main d, fun h_loc_9582 h => (main _ (.trans (by decide) h_loc_9582) h).matrix_bound_of_analytic_bound N₀ h_loc_9582 rfl⟩
  · have hN : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp .snd
    have hd : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp .snd
    exact ⟨computable_list_bound_1 .fst hN he hC hd, bounded_list_computable .fst hN he hC hd⟩

end NumberFieldEmbeddings_1
