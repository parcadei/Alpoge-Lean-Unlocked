import P.IsAlgebraicOfPolynomialRelation_M56348

set_option autoImplicit false
set_option pp.maxSteps 22
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField is_admissible_matrix.galois_equivariant_correspondence_growth
open MatrixSubmoduleGeometry (exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions dist_le_of_rare_residue_error)

theorem determinant_prime_free_part (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) : affine_lie_arithmetic_point_transfer := by
  intro ι _ _
  refine ⟨3 * (Fintype.card ι * Fintype.card ι + Fintype.card ι + 1), fun E J θ k _ w N T h hσ => ?_⟩
  classical
  haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  let G : (ι → ℤ) → (ι → ℤ) → ℂ := fun y b => MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N y) (exists_fraction_of_adjoin_eq N b) / 2) * PeriodUniformization E (exists_fraction_of_adjoin_eq N (b + y)) θ w
  let F : (ι → ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) → (ι → Fin N) → ℂ := fun p a =>
    G ((of fun i j => ((p.1 i j).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) fun i => (p.2 i).cast
  obtain ⟨k', h1, h2, h3, h4⟩ := f1 k _ (fun p : (ι → Fin N) × (ι → Fin N) => is_algebraic_of_mem_adjoin_1 E θ N w p.1 / is_algebraic_of_mem_adjoin_1 E θ N w p.2)
    (insert 0 (Finset.univ.image fun p q => F p q.1 / F p q.2)) fun σ hk => by
      obtain ⟨u, b, H, -⟩ := hσ σ hk
      obtain ⟨s, hs⟩ := H N
      rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.2 h.ne'), one_smul, one_smul] at hs
      have e : ∀ a, σ (is_algebraic_of_mem_adjoin_1 E θ N w a) = s / MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (mixed_monomial_coordinate b) w / 2) * F (fun i j => u i j, dist_le_of_rare_residue_error N (N • b)) a := fun a => by
        have e1 := congrFun (period_uniformization_comp (E := E) (exists_fraction_of_adjoin_eq N (N • b)) (exists_fraction_of_adjoin_eq N (u *ᵥ fun i => ((a i : ℕ) : ℤ))) θ) w
        have r1 : dist_le_of_rare_residue_error N (u *ᵥ fun i => ((a i : ℕ) : ℤ)) =
            dist_le_of_rare_residue_error N ((of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) := funext fun i => by
          simp only [dist_le_of_rare_residue_error, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ZMod.intCast_zmod_cast]
        have r2 : dist_le_of_rare_residue_error N (N • b) = dist_le_of_rare_residue_error N fun i => (dist_le_of_rare_residue_error N (N • b) i).cast := funext fun i => (ZMod.intCast_zmod_cast _).symm
        rw [← reduce_vector_add, separator_congr_of_residue_eq h r1 r2, period_uniformization_eq T h (a := N • b + u *ᵥ fun i => ((a i : ℕ) : ℤ)) (a' := (fun i => (dist_le_of_rare_residue_error N (N • b) i).cast) +
          (of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) (funext fun i =>
            (Int.cast_add _ _).trans ((congrArg₂ (· + ·) (congrFun r2 i) (congrFun r1 i)).trans (Int.cast_add _ _).symm)),
          normalize_nat_smul_eq_cast h] at e1
        rw [is_algebraic_of_mem_adjoin_1, hs, div_mul_eq_mul_div, mul_div_assoc]
        exact congrArg _ (eq_div_of_mul_eq (exists_exponent_sub_ne_zero _) ((mul_comm _ _).trans e1))
      simp only [map_div₀, e]
      by_cases h0 : s / MatrixSubmoduleGeometry.eval_product_coeff_relation (exists_integral_adjoint_separator E (mixed_monomial_coordinate b) w / 2) = 0
      · exact Finset.mem_insert.2 (.inl (funext fun q => by simp [h0]))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun q => (mul_div_mul_left _ _ h0).symm⟩)
  refine ⟨k', h1, h2, h3.trans (Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ Finset.card_image_le).trans ?_))), fun i j => h4 (i, j)⟩
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul, ← pow_add]
  rw [pow_mul, pow_succ ((N + 2) ^ 3)]
  have h5 : 2 * N ^ 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]
  have abv_100 := Nat.pow_le_pow_left h5 (Fintype.card ι * Fintype.card ι + Fintype.card ι)
  have h7 : 0 < ((N + 2) ^ 3) ^ (Fintype.card ι * Fintype.card ι + Fintype.card ι) := by positivity
  have h_loc_9582 : 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
  exact (Nat.add_le_add abv_100 h7).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ h_loc_9582))

end is_admissible_matrix.complex_span_of_rational_vectors
