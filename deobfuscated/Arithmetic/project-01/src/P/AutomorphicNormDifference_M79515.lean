import P.NonnegOfInvariantApproximation_M73194

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Height Module is_dependent_over_set

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem theta_product_translation (h : Adj_101 Ω) : ∃ c : FiniteRelationWitnesses (Fin g) 2 → ℚ, ∀ a : Fin 4 → V (Fin g),
    (2 : ℂ) ^ g * ∏ i, EvenAutomorphicFunctionConditions Ω (a i - (2 : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (field_range_le_of_ratios_generate b) (∑ j, a j)) * ∏ i, EvenAutomorphicFunctionConditions Ω (a i + field_range_le_of_ratios_generate b) := by
  obtain ⟨c, hc⟩ : ∃ c : FiniteRelationWitnesses (Fin g) 2 → ℚ, ∀ a : Fin 4 → auxiliary_index_type (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j) : ℚ) * ∏ i, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a i + exists_coordinate_slice_degree_lt_three b)) := (automorphic_norm_of_orbit_approximation h two_ne_zero).exists_shift_norm_prod_ge
  have one : DenseRange fun (x : Fin g → ℚ) i => (x i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have dense : DenseRange fun (a : Fin 4 → auxiliary_index_type (Fin g)) i => chain_of_injective_reindexing (a i) := DenseRange.piMap fun _ => one.prodMap one
  have hT := h.integral_of_derivation_valuation_bounds.continuous_of_power_perturbation_bound
  have hE := differentiable_ex_2.continuous
  refine ⟨c, fun a => dense.induction_on a (isClosed_eq (by fun_prop) ?_) fun a => ?_⟩
  · unfold sym
    fun_prop
  · have e₁ (i) : chain_of_injective_reindexing (a i - (2 : ℚ)⁻¹ • ∑ j, a j) = chain_of_injective_reindexing (a i) - (2 : ℝ)⁻¹ • ∑ j, chain_of_injective_reindexing (a j) := by
      ext <;> simp [chain_of_injective_reindexing, Fin.sum_univ_four]
    have e₂ (i) (b : FiniteRelationWitnesses (Fin g) 2) : chain_of_injective_reindexing (a i + exists_coordinate_slice_degree_lt_three b) = chain_of_injective_reindexing (a i) + field_range_le_of_ratios_generate b := by ext <;> simp [chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate]
    have e₃ (b : FiniteRelationWitnesses (Fin g) 2) : ((auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (∑ j, a j) : ℚ) : ℂ) = sym (field_range_le_of_ratios_generate b) (∑ j, chain_of_injective_reindexing (a j)) := by
      simp [auxiliary_polynomial_substitution_1, sym, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, field_range_le_of_ratios_generate, dotProduct, Fin.sum_univ_four]
    simpa only [e₁, e₂, e₃, Rat.cast_add, Nat.cast_ofNat, Fintype.card_fin] using hc a

private theorem automorphic_norm_difference (h : Adj_101 Ω) : ∃ c : FiniteRelationWitnesses (Fin g) 2 → ℚ, ∀ x y β₁ β₂ β₃ h_arg_11821 σ : V (Fin g),
    β₁ + β₂ + β₃ + h_arg_11821 = σ + σ →
      (2 : ℂ) ^ g * (trdeg_of_independent_coordinate_polynomials 1 β₁ (EvenAutomorphicFunctionConditions Ω) (x + y) * trdeg_of_independent_coordinate_polynomials 1 β₂ (EvenAutomorphicFunctionConditions Ω) (x - y) * (EvenAutomorphicFunctionConditions Ω β₃ * EvenAutomorphicFunctionConditions Ω h_arg_11821)) =
        ∑ b, ex (c b) * ex ((-2 : ℤ) * sym (field_range_le_of_ratios_generate b) σ) *
          (trdeg_of_independent_coordinate_polynomials 1 (β₁ - σ + field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) y * trdeg_of_independent_coordinate_polynomials 1 (-(β₂ - σ + field_range_le_of_ratios_generate b)) (EvenAutomorphicFunctionConditions Ω) y *
            (trdeg_of_independent_coordinate_polynomials 1 (-(β₃ - σ + field_range_le_of_ratios_generate b)) (EvenAutomorphicFunctionConditions Ω) x * trdeg_of_independent_coordinate_polynomials 1 (-(h_arg_11821 - σ + field_range_le_of_ratios_generate b)) (EvenAutomorphicFunctionConditions Ω) x)) := by
  obtain ⟨c, hc⟩ := theta_product_translation h
  refine ⟨c, fun x y β₁ β₂ β₃ h_arg_11821 σ hσ => ?_⟩
  obtain rfl : h_arg_11821 = σ + σ - β₁ - β₂ - β₃ := by rw [← hσ]; abel
  have e := hc ![y + β₁ - σ, -y + β₂ - σ, -x + β₃ - σ, -x + (σ + σ - β₁ - β₂ - β₃) - σ]
  have sum : y + β₁ - σ + (-y + β₂ - σ) + (-x + β₃ - σ) + (-x + (σ + σ - β₁ - β₂ - β₃) - σ) =
      (2 : ℝ) • (-x - σ) := by module
  have neg (u γ : V (Fin g)) (b : FiniteRelationWitnesses (Fin g) 2) : EvenAutomorphicFunctionConditions Ω (-u + γ - σ + field_range_le_of_ratios_generate b) = EvenAutomorphicFunctionConditions Ω (u + -(γ - σ + field_range_le_of_ratios_generate b)) := by
    rw [← automorphic_norm_neg]
    congr 1
    abel
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum, inv_smul_smul₀ (two_ne_zero (α := ℝ)),
    neg] at e
  rw [show y + β₁ - σ - (-x - σ) = x + y + β₁ by abel, show -y + β₂ - σ - (-x - σ) = x - y + β₂ by abel,
    show -x + β₃ - σ - (-x - σ) = β₃ by abel,
    show -x + (σ + σ - β₁ - β₂ - β₃) - σ - (-x - σ) = σ + σ - β₁ - β₂ - β₃ by abel] at e
  simp only [trdeg_of_independent_coordinate_polynomials, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * _) ?_ ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [sym_skew, sym_neg_left, ← sym_skew, sym_skew]
  have phase : ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * ex (c b + sym (field_range_le_of_ratios_generate b) ((2 : ℝ) • (-x - σ))) =
      ex (c b) * ex ((-2 : ℤ) * sym (field_range_le_of_ratios_generate b) σ) * (ex (sym (β₁ - σ + field_range_le_of_ratios_generate b) y) * ex (sym (-(β₂ - σ + field_range_le_of_ratios_generate b)) y) *
        (ex (sym (-(β₃ - σ + field_range_le_of_ratios_generate b)) x) * ex (sym (-(σ + σ - β₁ - β₂ - β₃ - σ + field_range_le_of_ratios_generate b)) x))) := by
    simp only [← determinant_product_equations_add]
    congr 1
    simp only [sub_eq_add_neg, sym_add_left_2, sym_add_right_1, sym_neg_left, sym_smul_right_2, minus]
    push_cast
    ring
  rw [← mul_assoc, phase, show y + β₁ - σ + field_range_le_of_ratios_generate b = y + (β₁ - σ + field_range_le_of_ratios_generate b) by abel]
  ring

private theorem exists_nonzero_shifted_norm (h : Adj_101 Ω) (β : V (Fin g)) : ∃ p : FiniteRelationWitnesses (Fin g) 2, EvenAutomorphicFunctionConditions Ω (β + field_range_le_of_ratios_generate p) ≠ 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (normalized_point_ne_zero h even_two two_ne_zero β)
  rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials] at hp
  exact ⟨p, right_ne_zero_of_mul hp⟩

private theorem exists_theta_translation_factors (h : Adj_101 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : FiniteRelationWitnesses (Fin g) N → FiniteRelationWitnesses (Fin g) N,
    (∀ b, exi_109 N Ω 0 (w b) ≠ 0) ∧ ∀ x y (b : FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N), ∃ (u : FiniteRelationWitnesses (Fin g) 2 → ℂ)
      (t : _ → (FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N) × FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * (exi_109 N Ω (x + y) b.1 * exi_109 N Ω 0 (w b.1) * (exi_109 N Ω (x - y) b.2 * exi_109 N Ω 0 (w b.2))) =
        ∑ d, u d * (exi_109 N Ω y (t d).1.1 * exi_109 N Ω y (t d).1.2 *
          (exi_109 N Ω x (t d).2.1 * exi_109 N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (torsion_card_le_degree_pow N) fun l l' => by rw [torsion_card_le_degree_pow, weierstrass_p_add, smul_add, torsion_card_le_degree_pow, torsion_card_le_degree_pow]).range
  have mem (b : FiniteRelationWitnesses (Fin g) N) : field_range_le_of_ratios_generate b ∈ S := ⟨up b, (integral_generator_mod_prime b).symm⟩
  have mat_110 (p : FiniteRelationWitnesses (Fin g) 2) : (2 : ℝ)⁻¹ • field_range_le_of_ratios_generate p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, torsion_card_le_degree_pow, period_pair_smul_1, integral_generator_mod_prime, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : FiniteRelationWitnesses (Fin g) 2) : field_range_le_of_ratios_generate p = (2 : ℝ)⁻¹ • field_range_le_of_ratios_generate p + (2 : ℝ)⁻¹ • field_range_le_of_ratios_generate p := by module
  have two (p : FiniteRelationWitnesses (Fin g) 2) : field_range_le_of_ratios_generate p ∈ S := double p ▸ add_mem (mat_110 p) (mat_110 p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : FiniteRelationWitnesses (Fin g) N), IsOfFinOrder u ∧
      ∀ a, trdeg_of_independent_coordinate_polynomials 1 β (EvenAutomorphicFunctionConditions Ω) a = u * exi_109 N Ω a r := hβ.elim fun l e => e ▸ normalized_point_scalar_identity h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : FiniteRelationWitnesses (Fin g) N => exists_nonzero_shifted_norm h (field_range_le_of_ratios_generate b)
  choose v w wed_100 e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b + field_range_le_of_ratios_generate (p b)) = v b * exi_109 N Ω 0 (w b) := by simpa [trdeg_of_independent_coordinate_polynomials, sym, ex_zero_2] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (wed_100 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := automorphic_norm_difference h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun x y ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, field_range_le_of_ratios_generate b₁ + field_range_le_of_ratios_generate b₂ + (field_range_le_of_ratios_generate b₁ + field_range_le_of_ratios_generate (p b₁)) + (field_range_le_of_ratios_generate b₂ + field_range_le_of_ratios_generate (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (mat_110 (p b₁)) (mat_110 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : FiniteRelationWitnesses (Fin g) 2) : β - σ + field_range_le_of_ratios_generate d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose finite_index_system_data r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← generic_point_eq_orbit_eval h] at key
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((finite_order_symmetric_phase (c d)).mul (finite_order_exp_integer_sym (exists_equivariant_coordinate_algebra_1 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

private theorem le_quadratic_of_second_diff_le {h : ℕ → ℝ} {C : ℝ} (C₀ : 0 ≤ C) (k : ∀ j, h (j + 2) + h j ≤ 2 * h (j + 1) + C) (j : ℕ) :
    h j ≤ h 0 + (h 1 - h 0) * j + C * j ^ 2 := by
  have step (j : ℕ) : h (j + 1) - h j ≤ h 1 - h 0 + C * j := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [k j]
  induction j with
  | zero => simp
  | succ j ih => push_cast; nlinarith [step j, mul_nonneg C₀ j.cast_nonneg]

theorem PeriodValueModel.exists_period_matrix_height {L : Type} [Field L] [NumberField L] (o : PeriodValueModel g N L)
    (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ η, o.period_value_model_condition η := by
  obtain ⟨w, hw, rel⟩ := exists_theta_translation_factors o.exi_130 N₀ hN
  choose κ infinite_place_bounds_1 hκ using o.torsion_subgroup_reduction
  have val (j b) : exi_109 N o.Ω (j • o.a) b = κ j * o.i (o.y j b) := congrFun (hκ j) b
  have ne (j) : o.y j ≠ 0 := fun e => normalized_point_ne_zero o.exi_130 (even_iff_two_dvd.2 (.trans (by decide) hN)) N₀ (j • o.a)
    (funext fun b => by rw [val, e, Pi.zero_apply, map_zero, mul_zero, Pi.zero_apply])
  have zero (b) : exi_109 N o.Ω 0 b = κ 0 * o.i (o.y 0 b) := by rw [← val, zero_smul]
  let z : FiniteRelationWitnesses (Fin g) N → L := fun b => o.y 0 (w b)
  have z₀ (b) : z b ≠ 0 := fun e => hw b (by rw [zero, show o.y 0 (w b) = 0 from e, map_zero, mul_zero])
  have cancel (j) : o.y j * z * z⁻¹ = o.y j := funext fun b => mul_inv_cancel_right₀ (z₀ b) _
  have ne' (j) : o.y j * z ≠ 0 := fun e => ne j (by rw [← cancel, e, zero_mul])
  have pair (j) : (fun t : FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N => o.y j t.1 * o.y j t.2) ≠ 0 :=
    (Function.ne_iff.1 (ne j)).elim fun b hb => Function.ne_iff.2 ⟨(b, b), mul_ne_zero hb hb⟩
  have step (j : ℕ) : logHeight (o.y (j + 2)) + logHeight (o.y j) ≤ 2 * logHeight (o.y (j + 1)) +
      (2 * logHeight (o.y 1) + 2 * logHeight z⁻¹ + Fintype.card (FiniteRelationWitnesses (Fin g) 2) * finrank ℚ L) := by
    have k := finite_order_expansion_bound (δ := FiniteRelationWitnesses (Fin g) 2) o.i
      (X := fun b : FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N => (o.y (j + 2) * z) b.1 * (o.y j * z) b.2)
      (Y := fun t : (FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N) × FiniteRelationWitnesses (Fin g) N × FiniteRelationWitnesses (Fin g) N =>
        o.y 1 t.1.1 * o.y 1 t.1.2 * (o.y (j + 1) t.2.1 * o.y (j + 1) t.2.2))
      ((Function.ne_iff.1 (pair 1)).elim fun s hs => (Function.ne_iff.1 (pair (j + 1))).elim fun t ht =>
        Function.ne_iff.2 ⟨(s, t), mul_ne_zero hs ht⟩)
      (c := 2 ^ g * (κ (j + 2) * κ 0 * (κ j * κ 0)) / (κ 1 * κ 1 * (κ (j + 1) * κ (j + 1))))
      (by simp [infinite_place_bounds_1]) fun b => by
        obtain ⟨u, t, hu, e⟩ := rel ((j + 1) • o.a) (1 • o.a) b
        rw [← add_smul, show (j + 1) • o.a - 1 • o.a = j • o.a by rw [add_smul, add_sub_cancel_right]] at e
        simp only [val, zero] at e
        refine ⟨u, t, hu, ?_⟩
        rw [div_mul_eq_mul_div, div_eq_iff (by simp [infinite_place_bounds_1]), Finset.sum_mul]
        simp only [Pi.mul_apply, map_mul, z]
        exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))
    rw [logHeight_fun_mul_eq (ne' _) (ne' _), logHeight_fun_mul_eq (pair 1) (pair (j + 1)),
      logHeight_fun_mul_eq (ne _) (ne _), logHeight_fun_mul_eq (ne _) (ne _)] at k
    have k₁ (j) : logHeight (o.y j) ≤ logHeight (o.y j * z) + logHeight z⁻¹ :=
      (congrArg _ (cancel j).symm).trans_le (logHeight_mul_le _ _)
    linarith [k₁ (j + 2), k₁ j]
  have C₀ := add_nonneg (add_nonneg (mul_nonneg zero_le_two (logHeight_nonneg (o.y 1)))
    (mul_nonneg zero_le_two (logHeight_nonneg z⁻¹)))
    (mul_nonneg (Fintype.card (FiniteRelationWitnesses (Fin g) 2)).cast_nonneg (finrank ℚ L).cast_nonneg)
  have bound := le_quadratic_of_second_diff_le (h := fun j => logHeight (o.y j)) C₀ step
  generalize 2 * logHeight (o.y 1) + _ + _ = C at bound
  refine ⟨logHeight (o.y 0) + logHeight (o.y 1) + C, fun ε hε => (Filter.eventually_ge_atTop 1).mono fun j hj => ?_⟩
  have j₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
  have h₀ := logHeight_nonneg (o.y 0)
  have h₁ := logHeight_nonneg (o.y 1)
  have j₂ : (j : ℝ) ≤ j ^ 2 := le_self_pow₀ j₁ two_ne_zero
  nlinarith [bound j, mul_le_mul_of_nonneg_left j₂ h₁, mul_le_mul_of_nonneg_left (j₁.trans j₂) h₀,
    mul_nonneg h₀ j.cast_nonneg, mul_nonneg hε.le (sq_nonneg (j : ℝ))]

end NumberFieldEmbeddings_1
