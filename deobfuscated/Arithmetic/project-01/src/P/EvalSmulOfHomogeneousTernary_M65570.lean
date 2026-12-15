import P.ArithmeticHeightConditionHolds_M90061
import P.ExistsBoundedLocalIdealExpansion_M64586
import P.WeierstrassUniformizationPoint_M60445
import P.PolynomialRelationCondition_M49949

noncomputable section

namespace w_arith.AbelianHeights_1.CoordinateMap

open Complex Matrix ComplexArithmetic.K NumberFieldEmbeddings_1 MvPolynomial

variable {g : ℕ}

def rank_condition_vector_1 (M : ℕ) (c : Der_100 g M) : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / M

def rank_condition_vector (M : ℕ) (c : Der_100 g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

theorem theta_value_expansion {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ)
    (c : Der_100 g M) :
    the_102 M τ w c = ex (rank_condition_vector_1 M c ⬝ᵥ τ *ᵥ rank_condition_vector_1 M c +
      2 * (rank_condition_vector_1 M c ⬝ᵥ (w + rank_condition_vector M c))) *
      exists_aeval_compatible_specialization τ (w + τ *ᵥ rank_condition_vector_1 M c + rank_condition_vector M c) := by
  unfold the_102 exists_aeval_compatible_specialization
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ex_add]
  unfold ex
  set a := rank_condition_vector_1 M c with ha
  set b := rank_condition_vector M c with hb
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (fun i => (n i : ℂ)) + a := rfl
  have hz : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + b := rfl
  simp only [hu, hz, two_nsmul, add_dotProduct, dotProduct_add, mulVec_add]
  rw [dot_mulvec_comm_of_symmetric hτ a (fun i => (n i : ℂ))]
  ring_nf

end w_arith.AbelianHeights_1.CoordinateMap


noncomputable section

namespace w_arith.AbelianHeights_1.CoordinateMap

open Complex Matrix ComplexArithmetic.K NumberFieldEmbeddings_1 MvPolynomial

variable {g : ℕ}

theorem valuation_estimate_of_derivation_rank {M : ℕ} (c : Der_100 g M) : complex_of_rooted_direction_system (field_range_le_of_ratios_generate (n := Fin g) c).1 = rank_condition_vector_1 M c := by
  funext j; simp [complex_of_rooted_direction_system, field_range_le_of_ratios_generate, rank_condition_vector_1]

theorem rank_vector_valuation_estimate {M : ℕ} (c : Der_100 g M) : complex_of_rooted_direction_system (field_range_le_of_ratios_generate (n := Fin g) c).2 = rank_condition_vector M c := by
  funext j; simp [complex_of_rooted_direction_system, field_range_le_of_ratios_generate, rank_condition_vector]

theorem rank_vector_decomposition {M : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M) :
    eve_101 Ω (field_range_le_of_ratios_generate c) = Ω *ᵥ rank_condition_vector_1 M c + rank_condition_vector M c := by
  rw [eve_101, valuation_estimate_of_derivation_rank, rank_vector_valuation_estimate]

theorem weierstrass_root_parameters_eq_ex_mul_theta_value {m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : Ω.IsSymm) (z : Fin g → ℂ)
    (c : Der_100 g m) :
    weierstrass_root_parameters m Ω z c = ex (-(rank_condition_vector_1 m c ⬝ᵥ rank_condition_vector m c)) *
      the_102 m Ω ((m : ℂ) • z) c := by
  rw [theta_value_expansion h_mem_2487, ← mul_assoc, ← ex_add, weierstrass_root_parameters, valuation_estimate_of_derivation_rank, rank_vector_decomposition]
  congr 2
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring_nf
  · abel

theorem factorial_threshold_of_tag {N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (a : V (Fin g)) (c : Der_100 g N) :
    exi_109 N Ω a c = ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a - rank_condition_vector_1 N c ⬝ᵥ rank_condition_vector N c) *
      the_102 N Ω (eve_101 Ω a) c := by
  rw [generic_point_eq_orbit_eval h, theta_value_expansion h.1, ← mul_assoc, ← ex_add, trdeg_of_independent_coordinate_polynomials, EvenAutomorphicFunctionConditions, ← mul_assoc, ← ex_add]
  have hper : eve_101 Ω (a + field_range_le_of_ratios_generate c) = eve_101 Ω a + Ω *ᵥ rank_condition_vector_1 N c + rank_condition_vector N c := by
    simp only [eve_101, Prod.fst_add, Prod.snd_add, valuation_estimate_add, mulVec_add, valuation_estimate_of_derivation_rank, rank_vector_valuation_estimate]; abel
  have hs : ((sym (field_range_le_of_ratios_generate c) a : ℝ) : ℂ) = complex_of_rooted_direction_system (field_range_le_of_ratios_generate (n := Fin g) c).1 ⬝ᵥ complex_of_rooted_direction_system a.2 - complex_of_rooted_direction_system (field_range_le_of_ratios_generate (n := Fin g) c).2 ⬝ᵥ complex_of_rooted_direction_system a.1 := by
    simp [sym, complex_of_rooted_direction_system, dotProduct]
  rw [hper]
  congr 1
  rw [Complex.ofReal_one, one_mul, hs, Prod.fst_add, valuation_estimate_add, valuation_estimate_of_derivation_rank, rank_vector_valuation_estimate]
  set x := rank_condition_vector_1 N c
  set y := rank_condition_vector N c
  simp only [eve_101, add_dotProduct, dotProduct_add]
  rw [dot_mulvec_comm_of_symmetric h.1 (complex_of_rooted_direction_system a.1) x, dotProduct_comm (complex_of_rooted_direction_system a.1) y]
  ring_nf

end w_arith.AbelianHeights_1.CoordinateMap


noncomputable section

namespace w_arith.AbelianHeights_1.CoordinateMap

open Complex Matrix ComplexArithmetic.K NumberFieldEmbeddings_1 MvPolynomial

variable {g : ℕ}

theorem scale_map_surjective {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (z : Fin g → ℂ) : ∃ a : V (Fin g), eve_101 Ω a = z := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  exact ⟨P.symm z, by rw [← hP]; simp⟩

theorem differentiability_holds : uniformization_differentiability_condition := by
  intro g N τ z hN hN2 hτ
  have h : Adj_101 τ := hτ
  obtain ⟨a, rfl⟩ := scale_map_surjective h z
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (normalized_point_ne_zero h (even_iff_two_dvd.2 hN2) hN.ne' a)
  intro e
  apply hc
  have e' := congrFun e c
  simp only [theta_coordinates, Pi.zero_apply] at e'
  rw [factorial_threshold_of_tag h, e', mul_zero, Pi.zero_apply]

theorem differential_matrix_identity : exists_nonzero_level_two_theta_value := by
  intro g τ hτ z
  exact Function.ne_iff.1 (differentiability_holds g 2 τ z two_pos dvd_rfl hτ)

def extend_derivation_rank_conditions {N : ℕ} (hN : 0 < N) (c : Der_100 g 2) : Der_100 g N :=
  (fun j => ⟨N / 2 * (c.1 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.1 j).isLt))
      (by omega)⟩,
    fun j => ⟨N / 2 * (c.2 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.2 j).isLt))
      (by omega)⟩)

theorem theta_value_level_two {N : ℕ} (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : Der_100 g 2) : the_102 N τ w (extend_derivation_rank_conditions hN c) = the_102 2 τ w c := by
  have key : ∀ x : ℕ, ((N / 2 * x : ℕ) : ℂ) / N = (x : ℂ) / 2 := by
    intro x
    obtain ⟨k, rfl⟩ := hN2
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [show 2 * k / 2 = k by omega]
    push_cast
    field_simp
  simp only [the_102, extend_derivation_rank_conditions, key]
  norm_num

end w_arith.AbelianHeights_1.CoordinateMap


noncomputable section

namespace w_arith.AbelianHeights_1.CoordinateMap

open Complex Matrix ComplexArithmetic.K NumberFieldEmbeddings_1 MvPolynomial

variable {g : ℕ}

theorem linear_independence_condition_holds : smooth_extension_condition := by
  intro g N τ z hN hN2 hτ
  have h : Adj_101 τ := hτ
  have exists_monic_division_degree_bound : Differentiable ℂ (weierstrass_root_parameters 2 τ) := differentiableOn_univ.1
    (differentiable_period_family (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => τ) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  have e2 : ∀ (c : Der_100 g 2) (w : Fin g → ℂ), the_102 2 τ w c =
      ex (rank_condition_vector_1 2 c ⬝ᵥ rank_condition_vector 2 c) * weierstrass_root_parameters 2 τ ((2 : ℂ)⁻¹ • w) c := by
    intro c w
    rw [weierstrass_root_parameters_eq_ex_mul_theta_value h.1, ← mul_assoc, ← ex_add, smul_smul]
    norm_num [ex]
  set D := fderiv ℂ (weierstrass_root_parameters 2 τ) ((2 : ℂ)⁻¹ • z) with h_arg_1973
  have hd : ∀ (c : Der_100 g 2) (v : Fin g → ℂ),
      fderiv ℂ (fun w => the_102 N τ w (extend_derivation_rank_conditions hN c)) z v =
        ex (rank_condition_vector_1 2 c ⬝ᵥ rank_condition_vector 2 c) * D ((2 : ℂ)⁻¹ • v) c := by
    intro c v
    have hf : (fun w => the_102 N τ w (extend_derivation_rank_conditions hN c)) = fun w =>
        ex (rank_condition_vector_1 2 c ⬝ᵥ rank_condition_vector 2 c) * weierstrass_root_parameters 2 τ ((2 : ℂ)⁻¹ • w) c := by
      funext w; rw [theta_value_level_two hN hN2, e2]
    have hi : HasFDerivAt (fun w : Fin g → ℂ => (2 : ℂ)⁻¹ • w) ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _) z :=
      ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ)).hasFDerivAt
    have hD : HasFDerivAt (fun w => weierstrass_root_parameters 2 τ ((2 : ℂ)⁻¹ • w)) (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)) z :=
      (exists_monic_division_degree_bound _).hasFDerivAt.comp z hi
    have hc : HasFDerivAt (fun w => ex (rank_condition_vector_1 2 c ⬝ᵥ rank_condition_vector 2 c) *
        weierstrass_root_parameters 2 τ ((2 : ℂ)⁻¹ • w) c) (ex (rank_condition_vector_1 2 c ⬝ᵥ rank_condition_vector 2 c) •
          ((ContinuousLinearMap.proj c).comp (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)))) z :=
      ((ContinuousLinearMap.proj c).hasFDerivAt.comp z hD).const_mul _
    rw [hf, hc.fderiv]
    simp
  rw [Fintype.linearIndependent_iff]
  intro l hl
  set t : Fin g → ℂ := (2 : ℂ)⁻¹ • fun j => l (some j) with ht
  have h_loc_9617 : ∀ c : Der_100 g 2, D t c = ∑ j, l (some j) * D ((2 : ℂ)⁻¹ • Pi.single j 1) c := by
    intro c
    have : t = ∑ j, l (some j) • ((2 : ℂ)⁻¹ • (Pi.single j 1 : Fin g → ℂ)) := by
      rw [ht]; funext i; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [this, map_sum]
    simp [Finset.sum_apply]
  have key : ∀ c : Der_100 g 2, l none * weierstrass_root_parameters 2 τ ((2 : ℂ)⁻¹ • z) c + D t c = 0 := by
    intro c
    have e := congrFun hl (extend_derivation_rank_conditions hN c)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      theta_coordinates, Pi.zero_apply] at e
    rw [theta_value_level_two hN hN2, e2] at e
    simp only [hd] at e
    rw [h_loc_9617]
    have eva_108 := ex_ne_zero_2 (rank_condition_vector_1 2 c ⬝ᵥ rank_condition_vector 2 c)
    apply mul_left_cancel₀ eva_108
    rw [mul_zero, ← e, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have h_loc_21463 : D t = (-l none) • weierstrass_root_parameters 2 τ ((2 : ℂ)⁻¹ • z) := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination key c
  have t0 : t = 0 := h.translation_eq_zero_of_root_scaling h_loc_21463
  have hs : ∀ j, l (some j) = 0 := by
    intro j
    have := congrFun t0 j
    simpa [ht] using this
  have hnone : l none = 0 := by
    have e := hl
    simp only [Fintype.sum_option, Option.elim, hs, zero_smul, Finset.sum_const_zero, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right (differentiability_holds g N τ z hN hN2 hτ)
  intro s
  cases s with
  | none => exact hnone
  | some j => exact hs j

end w_arith.AbelianHeights_1.CoordinateMap


noncomputable section

namespace w_arith.AbelianHeights_1.CoordinateMap

open Complex Matrix ComplexArithmetic.K NumberFieldEmbeddings_1 MvPolynomial

variable {g : ℕ}

theorem eval_smul_of_homogeneous_ternary {ι : Type} {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) (r : ℂ)
    (x : ι → ℂ) : eval (r • x) G = r ^ k * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem period_lift_eq_scaled_period_vector (Ω : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    eve_101 Ω (torsion_card_le_degree_pow M l) = scaled_period_vector Ω M l.1 l.2 := by
  funext i
  simp [eve_101, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, complex_of_rooted_direction_system, scaled_period_vector, weierstrass_uniformization_point, mulVec, dotProduct, Finset.mul_sum, mul_add]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem differential_polynomial_theorem_1 : differential_continuity_hypothesis_3 := by
  intro g N k hN hN2 hk
  refine ⟨N * k.factorial, Nat.mul_pos hN (Nat.factorial_pos k), fun τ G hτ hG h_mem_816 z => ?_⟩
  have h : Adj_101 τ := hτ
  by_contra hz
  set G' : MvPolynomial (Der_100 g N) ℂ :=
    bind₁ (fun c => C (ex (rank_condition_vector_1 N c ⬝ᵥ rank_condition_vector N c)) * X c) G with h_arg_6178
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (rank_condition_vector_1 N c ⬝ᵥ rank_condition_vector N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (exi_109 N τ a) G' =
      ex (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 τ a) ^ k * eval (theta_coordinates N τ (eve_101 τ a)) G := by
    intro a
    rw [← eval_smul_of_homogeneous_ternary hG, h_arg_6178]
    change eval₂Hom (RingHom.id ℂ) (exi_109 N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (exi_109 N τ a)
      (C (ex (rank_condition_vector_1 N c ⬝ᵥ rank_condition_vector N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, theta_coordinates, factorial_threshold_of_tag h,
      ← mul_assoc, ← ex_add]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := scale_map_surjective h z
  set H : MvPolynomial (Fin 1 × FiniteRelationWitnesses (Fin g) N) ℂ := rename (fun c : Der_100 g N => ((0 : Fin 1), c)) G'
    with h_arg_11003
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × FiniteRelationWitnesses (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := arithmetic_height_condition_holds g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' h_le_7456
      rw [Finset.mem_singleton] at h_le_7456
      subst h_le_7456
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [h_arg_11003, eval_rename]
      change eval (exi_109 N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (ex_ne_zero_2 _)) hz)
  have hlo_200 := hl H (Finset.mem_singleton_self _)
  rw [h_arg_11003, eval_rename] at hlo_200
  change eval (exi_109 N τ (torsion_card_le_degree_pow (N * k.factorial) (l 0))) G' ≠ 0 at hlo_200
  rw [ev, period_lift_eq_scaled_period_vector, h_mem_816, mul_zero] at hlo_200
  exact hlo_200 rfl

end w_arith.AbelianHeights_1.CoordinateMap

