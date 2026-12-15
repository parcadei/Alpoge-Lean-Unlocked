import P.RelationCoefficientEqPhasePow_M05825
import P.MapOptionalUnitMonomial_M12718
import P.ThetaValueTable_M75688

namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open ComplexArithmetic.K Eff_100

variable {g N M s k : ℕ}

theorem congruent_iff_exists_smul {q : ℕ} {x y : (Fin g → ℤ) × (Fin g → ℤ)} : SubmodulePreorder q x y ↔ ∃ t, x = y + q • t := by
  refine ⟨fun h => ?_, ?_⟩
  · choose t ht using fun i => (h i).1
    choose u hu using fun i => (h i).2
    exact ⟨(t, u), Prod.ext (funext fun i => by simp [← ht]) (funext fun i => by simp [← hu])⟩
  · rintro ⟨t, rfl⟩ i
    simp

theorem matrix_dimension_le_extension_degree (g : ℕ) (hk : 2 ≤ k) : matrix_dimension_bound_1 g ≤ extension_degree_bound g k := by
  have h₁ : g.factorial ≤ (g + 1) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left g.le_succ g)
  have h₂ : g + 2 ≤ 2 * 2 ^ g := by have := @Nat.lt_two_pow_self g; omega
  have h₃ : 2 ^ g * 2 ^ g ≤ ((16 * k) ^ 2) ^ g := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) g
  calc matrix_dimension_bound_1 g = 16 * (g + 1) * (g.factorial * (2 ^ g * (g + 2))) := by
        rw [matrix_dimension_bound_1, Nat.factorial_succ, Nat.factorial_succ]
        ring
    _ ≤ 16 * (g + 1) * ((g + 1) ^ g * (k * ((16 * k) ^ 2) ^ g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁
        ((Nat.mul_le_mul_left _ h₂).trans ((mul_left_comm _ _ _).trans_le (Nat.mul_le_mul hk h₃))))
    _ = _ := by
        rw [extension_degree_bound, polynomial_level_bound, mul_pow (g + 1)]
        ring

private theorem primitive_root_iff_exists_embedding [NeZero M] {ζ : Alg_100} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : Alg_100 →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

private theorem theta_coefficient_factor_relation (hM : M ≠ 0) (hN : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : FiniteRelationWitnesses (Fin g) N) :
    exi_109 N Ω (torsion_card_le_degree_pow M l) b = eval2_pderiv_sum_smul_map (ex (1 / M ^ 2)) (theta_coefficient M Ω) l ((M / N) • AdjointGeneratingTriple.up b) := by
  obtain ⟨j, rfl⟩ := hN
  have N₀ := left_ne_zero_of_mul hM
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  rw [theta_coordinate_factor _ _ hM h, generic_point_eq_orbit_eval h, AdjointGeneratingTriple.integral_generator_mod_prime, Nat.mul_div_cancel_left _ N₀.bot_lt, ← natCast_zsmul,
    torsion_card_le_degree_pow.eq_1 _ (_ • _), AdjointGeneratingTriple.period_pair_smul_1, smul_smul, Nat.cast_mul, Int.cast_natCast, mul_inv, inv_mul_cancel_right₀ j₀]

theorem finite_matrix_family_condition_2.finite_relations_of_dvd_level (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) {R : Type} [CommRing R] [DecidableEq R]
    {φ : R →+* Alg_100} (hφ : Function.Injective φ) {ζ : R} {y : FiniteRelationWitnesses (Fin g) M → R} (h : finite_matrix_family_condition_2 ζ y) :
    algebraic_coefficient_condition (N := N) (M := M) (s := s) fun l b => φ (eval2_pderiv_sum_smul_map ζ y (AdjointGeneratingTriple.up l) ((M / N) • AdjointGeneratingTriple.up b)) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have := NeZero.mk hM
  obtain ⟨e, he⟩ := primitive_root_iff_exists_embedding.1 ((h.is_primitive_root_of_matrix_condition hM).map_of_injective hφ)
  obtain ⟨Ω, h_mem_2487, κ, infinite_place_bounds_1, hκ⟩ := (finite_matrix_condition_iff_theta hL h₄ (e := e.comp φ) (e.injective.comp hφ) he).1 h
  refine ⟨e, Ω, κ, h_mem_2487, infinite_place_bounds_1, fun l b => ?_⟩
  rw [theta_coefficient_factor_relation hM hN h_mem_2487, hκ, coordinate_factor_smul, ← he]
  exact congrArg _ (map_optional_unit_monomial _ _ (e.comp φ) ζ y).symm

theorem finite_relation_specialization [DecidableEq Alg_100] (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) (hs : M ≤ s)
    {w : FiniteRelationWitnesses (Fin g) s → FiniteRelationWitnesses (Fin g) N → Alg_100} (h : algebraic_coefficient_condition (M := M) w) : ∃ (ζ : Alg_100) (y : FiniteRelationWitnesses (Fin g) M → Alg_100),
      ζ ^ (2 * M ^ 2) = 1 ∧ (∀ r, ∃ l b, y r = w l b) ∧ finite_matrix_family_condition_2 ζ y ∧
        ∀ l b, w l b = eval2_pderiv_sum_smul_map ζ y (AdjointGeneratingTriple.up l) ((M / N) • AdjointGeneratingTriple.up b) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  obtain ⟨e, Ω, κ, h_mem_2487, infinite_place_bounds_1, h⟩ := h
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = ex (1 / M ^ 2) := by
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Alg_100 (2 * M ^ 2)
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := primitive_root_iff_exists_embedding.1 hη
    obtain ⟨n, -, hn⟩ := (hη.map_of_injective e.injective).eq_pow_of_pow_eq_one
      (lie_bracket_eq_zero_of_ne ▸ (hη.map_of_injective e'.injective).pow_eq_one)
    exact ⟨η ^ n, (map_pow _ _ _).trans hn⟩
  let y (r : FiniteRelationWitnesses (Fin g) M) : Alg_100 := w (fun i => (r.1 i).castLE hs, fun i => (r.2 i).castLE hs) 0
  have hy : theta_coefficient M Ω = κ • (e ∘ y) := funext fun r => by
    refine Eq.trans ?_ (h _ 0)
    rw [generic_point_eq_orbit_eval h_mem_2487, show field_range_le_of_ratios_generate (0 : FiniteRelationWitnesses (Fin g) N) = 0 by ext <;> simp [field_range_le_of_ratios_generate], AdjointGeneratingTriple.period_action_zero, theta_coefficient, AdjointGeneratingTriple.integral_generator_mod_prime]
    rfl
  refine ⟨ζ, y, (primitive_root_iff_exists_embedding.2 ⟨e, hζ⟩).pow_eq_one, fun r => ⟨_, _, rfl⟩,
    (finite_matrix_condition_iff_theta hL h₄ e.injective hζ).2 ⟨Ω, h_mem_2487, κ, infinite_place_bounds_1, hy⟩, fun l b => e.injective (mul_left_cancel₀ infinite_place_bounds_1 ?_)⟩
  rw [← h, theta_coefficient_factor_relation hM hN h_mem_2487, hy, coordinate_factor_smul, map_optional_unit_monomial, hζ]

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
