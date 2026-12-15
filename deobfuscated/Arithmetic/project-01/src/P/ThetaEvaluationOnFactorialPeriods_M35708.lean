import P.EvalSmulOfHomogeneousTernary_M65570

noncomputable section

namespace w_arith.AbelianHeights_1.CoordinateMap

open Complex Matrix ComplexArithmetic.K NumberFieldEmbeddings_1 MvPolynomial

theorem theta_evaluation_on_factorial_periods (g N k : ℕ) (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (Der_100 g N) ℂ) (hτ : Siegel_1 τ) (hG : G.IsHomogeneous k)
    (h_mem_816 : ∀ p q, eval (theta_coordinates N τ (scaled_period_vector τ (N * k.factorial) p q)) G = 0) (z : Fin g → ℂ) :
    eval (theta_coordinates N τ z) G = 0 := by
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

