import P.PeriodValueModel_M73029
import P.ExistsCommonFieldEmbeddings_M44586
import P.FiniteOrderSymmetricPhase_M75857

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Height Module Matrix is_dependent_over_set

variable {g N : ℕ} {L : Type} [Field L] [NumberField L] {o : PeriodValueModel g N L} {η : ℝ}

theorem finite_order_expansion_bound {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] [Nonempty δ] (i : L →+* ℂ)
    {X : α → L} {Y : β → L} (hY : Y ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ a, ∃ (u : δ → ℂ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧ c * i (X a) = ∑ d, u d * i (Y (t d))) :
    logHeight X ≤ logHeight Y + Fintype.card δ * finrank ℚ L := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [logHeight_zero]
    positivity
  choose u t hu h using h
  obtain ⟨K, _, _, j, f, -, z, hf, -, hz⟩ := exi_120 i i (x := Function.uncurry u) fun ⟨a, d⟩ => by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hu a d)
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have k := log_height_sum_products_le (θ := fun b => f (Y b)) (n := 1)
    (fun e => hY (funext fun b => (map_eq_zero f).1 (congrFun e b))) (u := fun a d => z (a, d))
    (fun a d => (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 (hz _ ▸ hu a d :
      IsOfFinOrder (j (z (a, d))))) (s := fun a d _ => t a d) fun _ => rfl
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hX
  obtain ⟨c, rfl⟩ : ∃ b, j b = c := ⟨(∑ d, z (a, d) * f (Y (t a d))) / f (X a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h]
    simp [hz, hf]⟩
  rw [show (fun a => ∑ d, z (a, d) * ∏ _ : Fin 1, f (Y (t a d))) = c • fun a => f (X a) from
    funext fun a => j.injective (by simpa [hz, hf] using (h a).symm),
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀), Nat.cast_one, one_mul] at k
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right d₁, add_div, mul_div_cancel_right₀ _ d₁.ne', ← ind_102.HeightAxioms.normalized_log_height_map_1 f, ← ind_102.HeightAxioms.normalized_log_height_map_1 f,
    div_le_iff₀ d₀, add_mul, div_mul_cancel₀ _ d₀.ne']
  linarith

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem exists_theta_expansion_1 (h : Adj_101 Ω) : ∃ c : FiniteRelationWitnesses (Fin g) 2 → ℚ, ∀ x, 2 ^ g * EvenAutomorphicFunctionConditions Ω x ^ 4 =
    ∑ b, ex (c b) * (trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) (x + x) * EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : FiniteRelationWitnesses (Fin g) 2 → ℚ, ∀ a : Fin 4 → auxiliary_index_type (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j) : ℚ) * ∏ i, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a i + exists_coordinate_slice_degree_lt_three b)) := (automorphic_norm_of_orbit_approximation h two_ne_zero).exists_shift_norm_prod_ge
  have dense : DenseRange (chain_of_injective_reindexing : auxiliary_index_type (Fin g) → V (Fin g)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  refine ⟨c, fun x => dense.induction_on x (isClosed_eq ?_ (continuous_finsetSum _ fun b _ => ?_)) fun y => ?_⟩
  · exact (h.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound.pow 4).const_mul _
  · exact (((h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h _).continuous_of_power_perturbation_bound.comp (continuous_id.add continuous_id)).mul_const _).const_mul _
  have e := hc ![y + y, 0, 0, 0]
  have mat_110 : (2 : ℚ)⁻¹ • (y + y) = y := by rw [← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  have even : EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (-y)) = EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing y) := (automorphic_norm_of_orbit_approximation h two_ne_zero).even _
  have real (b : FiniteRelationWitnesses (Fin g) 2) : chain_of_injective_reindexing (exists_coordinate_slice_degree_lt_three b) = field_range_le_of_ratios_generate b := by ext <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]
  have sum (b : FiniteRelationWitnesses (Fin g) 2) : chain_of_injective_reindexing (y + y + exists_coordinate_slice_degree_lt_three b) = chain_of_injective_reindexing y + chain_of_injective_reindexing y + field_range_le_of_ratios_generate b := by ext <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]
  have form (b : FiniteRelationWitnesses (Fin g) 2) : ((auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (y + y) : ℚ) : ℂ) = sym (field_range_le_of_ratios_generate b) (chain_of_injective_reindexing y + chain_of_injective_reindexing y) := by
    simp [auxiliary_polynomial_substitution_1, sym, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate, dotProduct]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, mat_110, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, Fintype.card_fin, Rat.cast_add, form, determinant_product_equations_add, Nat.cast_ofNat] at e
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  simp only [trdeg_of_independent_coordinate_polynomials, Complex.ofReal_one, one_mul]
  ring

theorem normalized_point_scalar_identity (h : Adj_101 Ω) (N₀ : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (u : ℂ) (r : FiniteRelationWitnesses (Fin g) N), IsOfFinOrder u ∧ ∀ a, trdeg_of_independent_coordinate_polynomials 1 (torsion_card_le_degree_pow N l) (EvenAutomorphicFunctionConditions Ω) a = u * exi_109 N Ω a r := by
  have := NeZero.mk N₀
  obtain ⟨r, hr⟩ := dist_le_of_rare_residue_error (m := N) l
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : FiniteRelationWitnesses (Fin g) N) = 0 from rfl, zero_add, zero_add] at hq
  have e : torsion_card_le_degree_pow N l = field_range_le_of_ratios_generate r + exists_kernel_vector_or_bounded_multiplier q := by
    rw [torsion_card_le_degree_pow, hq, weierstrass_p_add, period_pair_smul_1, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← integral_generator_mod_prime]
  refine ⟨ex ((-1 : ℤ) * sym (exists_kernel_vector_or_bounded_multiplier q) (field_range_le_of_ratios_generate r)) * ex ((q.1 ⬝ᵥ q.2 : ℤ) : ℚ), r,
    (finite_order_exp_integer_sym (is_rat_lattice_embedding q) (exists_equivariant_coordinate_algebra_1 r) _).mul (finite_order_symmetric_phase _), fun a => ?_⟩
  have k := congrFun (period_uniformization_comp 1 (field_range_le_of_ratios_generate r) (exists_kernel_vector_or_bounded_multiplier q) (EvenAutomorphicFunctionConditions Ω)) a
  rw [h.lattice_action_eq_sign_smul, valuation_polynomial_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← quadratic_exp_invariant_int_shift] at k
  rw [generic_point_eq_orbit_eval h, e, Rat.cast_intCast, mul_assoc, k, ← mul_assoc, ← determinant_product_equations_add]
  simp [ex_zero_2]

theorem theta_fourth_power_identity_1 (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : Even N) (a : V (Fin g)) (r : FiniteRelationWitnesses (Fin g) N) :
    ∃ (u : FiniteRelationWitnesses (Fin g) 2 → ℂ) (t : _ → FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * exi_109 N Ω a r ^ 4 = ∑ d, u d * (exi_109 N Ω (2 • a) (t d).1 * exi_109 N Ω 0 (t d).2 ^ 3) := by
  obtain ⟨c, hc⟩ := exists_theta_expansion_1 h
  obtain ⟨j, hj⟩ := even_iff_two_dvd.1 hN
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ N₀))
  have mat_110 (b : FiniteRelationWitnesses (Fin g) 2) : torsion_card_le_degree_pow N ((j : ℤ) • up b) = field_range_le_of_ratios_generate b := by
    rw [torsion_card_le_degree_pow, integral_generator_mod_prime, period_pair_smul_1, smul_smul, hj]
    congr 1
    push_cast
    field_simp
  have sum (b : FiniteRelationWitnesses (Fin g) 2) : torsion_card_le_degree_pow N (up r + up r + (j : ℤ) • up b) = field_range_le_of_ratios_generate r + field_range_le_of_ratios_generate r + field_range_le_of_ratios_generate b := by
    rw [← mat_110, torsion_card_le_degree_pow, torsion_card_le_degree_pow, weierstrass_p_add, weierstrass_p_add, smul_add, smul_add, ← integral_generator_mod_prime]
  choose u s hu k using fun b : FiniteRelationWitnesses (Fin g) 2 => normalized_point_scalar_identity h N₀ (up r + up r + (j : ℤ) • up b)
  choose u' t hu' k' using fun b : FiniteRelationWitnesses (Fin g) 2 => normalized_point_scalar_identity h N₀ ((j : ℤ) • up b)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (field_range_le_of_ratios_generate d) (field_range_le_of_ratios_generate r)) * u d * u' d ^ 3, fun d => (s d, t d), fun d =>
    (((finite_order_symmetric_phase _).mul (finite_order_exp_integer_sym (exists_equivariant_coordinate_algebra_1 d) (exists_equivariant_coordinate_algebra_1 r) 2)).mul (hu d)).mul (hu' d).pow, ?_⟩
  rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, mul_pow, mul_left_comm, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e₁ := k d (2 • a)
  have e₂ := k' d 0
  simp only [sum, mat_110, trdeg_of_independent_coordinate_polynomials, sym_zero_1, zero_add, Complex.ofReal_zero, mul_zero, ex_zero_2, one_mul,
    Complex.ofReal_one] at e₁ e₂
  have phase : ex (sym (field_range_le_of_ratios_generate r) a) ^ 4 * ex (sym (field_range_le_of_ratios_generate d) (a + field_range_le_of_ratios_generate r + (a + field_range_le_of_ratios_generate r))) =
      ex ((2 : ℤ) * sym (field_range_le_of_ratios_generate d) (field_range_le_of_ratios_generate r)) * ex (sym (field_range_le_of_ratios_generate r + field_range_le_of_ratios_generate r + field_range_le_of_ratios_generate d) (2 • a)) := by
    rw [← zpow_natCast, ← ex_int_mul, ← determinant_product_equations_add, ← determinant_product_equations_add, two_smul]
    simp only [sym_add_left_2, sym_add_right_1]
    push_cast
    ring_nf
  rw [trdeg_of_independent_coordinate_polynomials, Complex.ofReal_one, one_mul, one_mul, e₂,
    show a + field_range_le_of_ratios_generate r + (a + field_range_le_of_ratios_generate r) + field_range_le_of_ratios_generate d = 2 • a + (field_range_le_of_ratios_generate r + field_range_le_of_ratios_generate r + field_range_le_of_ratios_generate d) by rw [two_smul]; abel]
  linear_combination ex (c d) * (u' d * exi_109 N Ω 0 (t d)) ^ 3 *
    (EvenAutomorphicFunctionConditions Ω (2 • a + (field_range_le_of_ratios_generate r + field_range_le_of_ratios_generate r + field_range_le_of_ratios_generate d)) * phase + ex ((2 : ℤ) * sym (field_range_le_of_ratios_generate d) (field_range_le_of_ratios_generate r)) * e₁)

end

theorem even_level_generic_point_comparison {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : Even N) {i : L →+* ℂ}
    {a : V (Fin g)} {x x' w : FiniteRelationWitnesses (Fin g) N → L} (hx : is_etale_polynomial_presentation i x (exi_109 N Ω a))
    (hx' : is_etale_polynomial_presentation i x' (exi_109 N Ω (2 • a))) (hw : is_etale_polynomial_presentation i w (exi_109 N Ω 0)) :
    4 * logHeight x ≤ logHeight x' + 3 * logHeight w + 4 ^ g * finrank ℚ L := by
  have ne : ∀ {y : FiniteRelationWitnesses (Fin g) N → L} {b}, is_etale_polynomial_presentation i y (exi_109 N Ω b) → ∃ r, y r ≠ 0 := fun ⟨κ, _, e⟩ =>
    Function.ne_iff.1 fun z => normalized_point_ne_zero h hN N₀ _ (e.trans (by ext; simp [z]))
  obtain ⟨r, hr⟩ := ne hx'
  obtain ⟨r', hr'⟩ := ne hw
  obtain ⟨κ, infinite_place_bounds_1, e⟩ := hx
  obtain ⟨μ, μ₀, e'⟩ := hx'
  obtain ⟨ν, finset_spec, e''⟩ := hw
  have k := finite_order_expansion_bound (δ := FiniteRelationWitnesses (Fin g) 2) i (X := x ^ 4) (Y := fun p : _ × _ => x' p.1 * (w ^ 3) p.2)
    (Function.ne_iff.2 ⟨(r, r'), mul_ne_zero hr (pow_ne_zero 3 hr')⟩) (c := 2 ^ g * κ ^ 4 / (μ * ν ^ 3))
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ infinite_place_bounds_1)) (mul_ne_zero μ₀ (pow_ne_zero _ finset_spec)))
    fun b => by
      obtain ⟨u, t, hu, k⟩ := theta_fourth_power_identity_1 h N₀ hN a b
      refine ⟨u, t, hu, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero μ₀ (pow_ne_zero _ finset_spec)), Finset.sum_mul]
      simp only [e, e', e'', Pi.smul_apply, Function.comp_apply, smul_eq_mul] at k
      simp only [Pi.pow_apply, map_mul, map_pow]
      exact (Eq.trans (by ring) k).trans (Finset.sum_congr rfl fun d _ => by ring)
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨r, hr⟩) (Function.ne_iff.2 ⟨r', pow_ne_zero 3 hr'⟩), logHeight_pow,
    logHeight_pow] at k
  simpa [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] using k

theorem PeriodValueModel.period_value_model_condition.nonneg_of_invariant_approximation (h : o.period_value_model_condition η) : 0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem PeriodValueModel.period_value_model_condition.num_100 (h : o.period_value_model_condition η) (N₀ : N ≠ 0) (hN : Even N) (j : ℕ) :
    logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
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

end NumberFieldEmbeddings_1
