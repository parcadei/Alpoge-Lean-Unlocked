import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.HomogeneousRelationOfDenseMultiples_M04686
import P.HomogeneousRelationOfDenseMultiples_M55648
import P.ExistsEquivariantPeriodAction_M47078
import P.EvalSmulOfHomogeneousTernary_M82021

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set MvPolynomial

namespace number_ring_condition_2

variable {g k q : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {ι : Type} {ψ : ι → V (Fin g) → ℂ}

theorem weighted_frame_of_period_condition {F : V (Fin g) → ℂ} (h : period_function_condition_1 X.Ω X.lattice q F) :
    Wei_100 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : auxiliary_index_type (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ NondegenerateAdjointRepresentation (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l = chain_of_injective_reindexing (2 • k • m) := by
    ext <;> simp [chain_of_injective_reindexing, exists_kernel_vector_or_bounded_multiplier, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem period_function_homogeneous_eval (h : ∀ l, period_function_condition_1 X.Ω X.lattice q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : period_function_condition_1 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(Wei_100.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => weighted_frame_of_period_condition (h l))
    fun d hd => ?_).integral_of_derivation_valuation_bounds, fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (chain_of_injective_reindexing l) a) • (ψ · (a + chain_of_injective_reindexing l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_smul_of_homogeneous_ternary hQ, trdeg_of_independent_coordinate_polynomials, ← zpow_natCast, ← ex_int_mul]
    push_cast
    rw [mul_assoc]

theorem pow_mem_scaled_lattice {F : V (Fin g) → ℂ} (h : period_function_condition_1 X.Ω X.lattice q F) :
    ∀ n : ℕ, period_function_condition_1 X.Ω X.lattice ((n + 1) * q) (F ^ (n + 1))
  | 0 => by simpa using h
  | n + 1 => by
    have := (pow_mem_scaled_lattice h n).mul h
    rwa [← pow_succ, show (n + 1) * q + q = (n + 1 + 1) * q by ring] at this

theorem eq_zero_of_vanishes_on_multiples {r : ℕ} {a : V (Fin g)} (cartan_sum_bracket_generators : X.vector_rank_condition r a) (r₀ : r ≠ 0) {F : V (Fin g) → ℂ}
    (h : period_function_condition_1 X.Ω X.lattice q F) (hq : q ∣ r) (z : ∀ j : ℕ, F (j • a) = 0) : F = 0 := by
  obtain ⟨t, ht⟩ := hq.trans (dvd_pow_self r two_ne_zero)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul (ht ▸ pow_ne_zero 2 r₀) : t ≠ 0)
  have form := pow_mem_scaled_lattice h s
  rw [mul_comm, ← ht] at form
  funext x
  have := congrFun (cartan_sum_bracket_generators _ form fun j => by rw [Pi.pow_apply, z j, zero_pow (Nat.succ_ne_zero s)]) x
  simpa using this

theorem period_condition_of_factorial_dvd {r N n : ℕ} {a : V (Fin g)} (hX : ∀ l, period_function_condition_1 X.Ω X.lattice (N ^ 2) (theta_series_summand N X.Ω l))
    (N₀ : N ≠ 0) (r₀ : r ≠ 0) (hr : ((n + 2) * N ^ 2).factorial ∣ r) (cartan_sum_bracket_generators : X.vector_rank_condition r a) :
    ComputableCoordinatePredicates N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) := by
  intro Q m hm hQ zero x
  rcases eq_or_ne m 0 with rfl | m₀
  · have e (z : FiniteRelationWitnesses (Fin g) N → ℂ) : eval z Q = eval 0 Q := by
      simpa using (eval_smul_of_homogeneous_ternary hQ 0 z).symm
    rw [e, ← e (exi_109 N X.Ω ((0 : ℕ) • (N : ℝ) • a))]
    exact zero 0
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have minpoly_eq_of_monic_irreducible : m * N ^ 2 ∣ r := (Nat.dvd_factorial (by positivity) (by nlinarith)).trans hr
  have G := eq_zero_of_vanishes_on_multiples cartan_sum_bracket_generators r₀ (period_function_homogeneous_eval hX hQ) minpoly_eq_of_monic_irreducible fun j => by
    have e : (theta_series_summand N X.Ω · (j • a)) = exi_109 N X.Ω (j • (N : ℝ) • a) := by
      funext b
      simp only [theta_series_summand, smul_comm (N : ℝ) j a]
    simp only [e]
    exact zero j
  have e : (theta_series_summand N X.Ω · ((N : ℝ)⁻¹ • x)) = exi_109 N X.Ω x := by
    funext b
    simp only [theta_series_summand, smul_inv_smul₀ N₁]
  simpa [e] using congrFun G ((N : ℝ)⁻¹ • x)

theorem preserves_edge_data_nsmul (un : ideal_class_condition_4) (exists_uniform_power_eq : dedekind_integrality_condition_17) {a : V (Fin g)} (fa : X.preserves_edge_data a) (j : ℕ) :
    X.preserves_edge_data (j • a) := by
  rcases eq_or_ne j 0 with rfl | j₀
  · intro τ
    simpa [indexing_zero] using (un _ _ _ X τ).2.1 0 0 (by simp)
  · exact ((exists_uniform_power_eq _ _ _ X a 0 fa).2 j (j • a) j₀ (by simp)).1

theorem the_104 (un : ideal_class_condition_4) (exists_uniform_power_eq : dedekind_integrality_condition_17) {r N : ℕ} {a : V (Fin g)}
    (hX : ∀ l, period_function_condition_1 X.Ω X.lattice (N ^ 2) (theta_series_summand N X.Ω l)) (ne : ∀ x, ∃ b, theta_series_summand N X.Ω b x ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (r₀ : r ≠ 0) (hr : N ^ 2 + N ^ 2 ∣ r) (cartan_sum_bracket_generators : X.vector_rank_condition r a) (σ : Γ) (fa : X.preserves_edge_data a)
    (hσ : ∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ,
      σ.1 ∘ (theta_series_summand N X.Ω · (j • a)) = κ • (theta_series_summand N X.Ω · (j • a))) :
    X.weighted_witt_matrix_condition σ (theta_series_summand N X.Ω) := by
  have k₀ := X.ne_zero
  choose F' hF' c using fun b => ComplexTorusAction.exists_galois_period_transform σ N₀ hN (hX b)
  have first (b b') : ∀ j < (16 * (N * k) ^ 2) ^ g,
      (F' b * theta_series_summand N X.Ω b' - F' b' * theta_series_summand N X.Ω b) (j • a) = 0 := by
    intro j hj
    obtain ⟨κ', hκ'⟩ := hσ j hj
    obtain ⟨κ, infinite_place_bounds_1, hκ⟩ := preserves_edge_data_nsmul un exists_uniform_power_eq fa j σ N N₀ hN
    have e (b) : κ * F' b (j • a) = κ' * theta_series_summand N X.Ω b (j • a) := by
      rw [← hκ _ _ (hX b) (hF' b) (c b)]
      simpa using congrFun hκ' b
    refine mul_left_cancel₀ infinite_place_bounds_1 ?_
    simp only [Pi.sub_apply, Pi.mul_apply, mul_zero, mul_sub, ← mul_assoc, e]
    ring
  have cross (x) (b b') : F' b x * theta_series_summand N X.Ω b' x = F' b' x * theta_series_summand N X.Ω b x := by
    have form : period_function_condition_1 X.Ω X.lattice (N ^ 2 + N ^ 2) (F' b * theta_series_summand N X.Ω b' - F' b' * theta_series_summand N X.Ω b) :=
      (theta_function_space X.Ω X.lattice _).sub_mem ((hF' b).mul (hX b')) ((hF' b').mul (hX b))
    have all := (weighted_frame_of_period_condition form).vanish_nsmul_of_initial_vanishing X.exi_130 (even_two_mul k) (by positivity)
      (by positivity) fun j hj => first b b' j (by
        rwa [show (N ^ 2 + N ^ 2 + (N ^ 2 + N ^ 2)) * (2 * k) ^ 2 = 16 * (N * k) ^ 2 by ring] at hj)
    exact sub_eq_zero.1 (congrFun (eq_zero_of_vanishes_on_multiples cartan_sum_bracket_generators r₀ form hr all) x)
  obtain ⟨t, ht⟩ := Wei_100.projective_torus_dependence X.exi_130 (by positivity) (fun b => weighted_frame_of_period_condition (hX b))
    (fun b => weighted_frame_of_period_condition (hF' b)) ne fun x _ b b' => cross x b b'
  refine ⟨t, fun t₀ => ?_, fun l => by simpa [ht] using c l⟩
  obtain ⟨b, hb⟩ := ne a
  obtain ⟨κ, -, hκ⟩ := fa σ N N₀ hN
  have := hκ _ _ (hX b) (hF' b) (c b)
  rw [ht, t₀, zero_smul, Pi.zero_apply, Pi.zero_apply, mul_zero, map_eq_zero_iff _ σ.1.injective] at this
  exact hb this

end number_ring_condition_2

open number_ring_condition_2 in
theorem polynomial_of_number_field_matrix : ideal_class_condition_4 → polarized_period_relations → dedekind_integrality_condition_17 → number_ring_condition_2 := by
  intro un affine_lie_morphism_of_torsion_fixed exists_uniform_power_eq g k Γ X r N n a N₀ hN r₀ hr cartan_sum_bracket_generators
  have lv := affine_lie_morphism_of_torsion_fixed g k Γ X N N₀ hN
  have N₁ : 0 < N ^ 2 := by positivity
  refine ⟨period_condition_of_factorial_dvd lv.1.form N₀ r₀ hr cartan_sum_bracket_generators, fun σ fa hσ => the_104 un exists_uniform_power_eq lv.1.form lv.2.1 N₀ hN r₀ ?_ cartan_sum_bracket_generators σ fa hσ⟩
  exact (Nat.dvd_factorial (by omega) (by nlinarith)).trans hr

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
