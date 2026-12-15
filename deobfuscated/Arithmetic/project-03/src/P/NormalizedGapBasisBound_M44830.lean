import P.RelationCountingBound_M57774
import P.ExistsUniformTraceBound_M68518
import P.HomCongruenceOfTraceNondegenerate_M61532
import P.LatticePairComparisonLeIterate_M01878
import P.Jump_M35996

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open ArithmeticAnalysis Height Module NumberField w_arith.V.EffectiveForm_1 NumberFieldEmbeddings_1 ComplexArithmetic.K
open scoped Nat

namespace field_bound_lifting

theorem normalized_gap_basis_bound {g M : ℕ} (hM : M ≠ 0) (h₄ : 4 ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) :
    ∃ χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M, relation_map_condition χ ∧ ∀ c, theta_value_at_level M Ω (χ c) ≠ 0 := by
  obtain ⟨χ, a, b⟩ := holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero hM h₄ h
  exact ⟨χ, a, fun c => by
    rw [theta_value_factorization h.1]
    exact mul_ne_zero (Complex.exp_ne_zero _) (b c)⟩

theorem polynomial_complexity_le_iterate_2 {G : ℕ → ℕ} (hG : Num_100 G) {g M k A N : ℕ} (hM : 0 < M) (hk : 0 < k)
    (hN : 4 ^ g * (4 * k + 1) = N + 1) :
    cone_polynomial_complexity_bound (recursive_degree_estimate (G (g + M + A)) N) ≤ G^[99] (g + M + k + A) := by
  have h4 : k + 1 ≤ 4 ^ k := Nat.lt_pow_self (by norm_num)
  have hD : 2 * (4 ^ g * (4 * k + 1)) ≤ G (g + M + k + A) :=
    calc 2 * (4 ^ g * (4 * k + 1)) ≤ 2 * (4 ^ g * (8 * 4 ^ k)) := by gcongr; omega
      _ = 4 ^ (g + k + 2) := by ring
      _ ≤ (g + M + k + A + 2) ^ (g + k + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + M + k + A + 2) ^ (g + M + k + A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := hG.2 _
  rw [hN] at hD
  have hA : G (g + M + A) ≤ G (g + M + k + A) := hG.1 (by omega)
  have hB : recursive_degree_estimate (G (g + M + A)) N ≤ G^[1 + 1] (g + M + k + A) :=
    hG.pow_le_iterate_succ_of_prime_power_window (by rw [Function.iterate_one]; omega) (by rw [Function.iterate_one]; omega)
  exact w_arith.NatBounds.CommonModulusApproximation_1.iterated_bound_for_polynomial_complexity hG hB

end field_bound_lifting

open field_bound_lifting in
theorem lift_field_bound : field_bound_lifting := by
  intro G G' hG hF g M k n A δ _ Φ hM h4 hk hcov log_height_le_of_size_bound τ hτ L _ _ i y ⟨ρ, hy⟩
  obtain ⟨S, _, X, sized, decay, -, fib, -, s, hX⟩ := hF g M k n A δ Φ hM h4 hk hcov log_height_le_of_size_bound
  have M0 : 0 < M := lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hM
  obtain ⟨χ, hχ, ne⟩ := normalized_gap_basis_bound M0.ne' h4 hτ
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  have hρ : ρ ≠ 0 := fun o => ne (0, 0) (by simp [hy, o])
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 log_height_le_of_size_bound.pos.ne'
  let _ := i.toAlgebra
  have alg (j : δ) : IsIntegral L (Φ τ j / ρ ^ k) := by
    have h := (exi_114 X fib).is_algebraic_of_null_ratios (decay χ hχ) (by positivity) (by omega) s hξ hρ
      (fun a => by
        change IsAlgebraic ℚ (X.base s ξ a / ρ)
        rw [h₀, hy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hρ]
        exact (Algebra.IsAlgebraic.isAlgebraic (y a)).algHom i.toRatAlgHom)
      (fun c => by change X.base s ξ (χ c) ≠ 0; rw [h₀]; exact ne c) j
    change IsAlgebraic ℚ (X.form s ξ j / ρ ^ (4 * k)) at h
    simp only [h₁] at h
    rw [mul_comm 4 k, pow_mul, ← div_pow] at h
    have := (isAlgebraic_natCast (R := ℚ) n).inv.mul (h.of_pow four_pos)
    rw [mul_div_assoc, inv_mul_cancel_left₀ n0] at this
    exact (this.tower_top L).isIntegral
  let E := IntermediateField.adjoin L (Set.range fun j => Φ τ j / ρ ^ k)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun _ ⟨j, e⟩ => e ▸ alg j
  haveI : NumberField E := .of_module_finite L E
  let w : δ → E := fun j => ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hw : Φ τ = ρ ^ k • (algebraMap E ℂ ∘ w) :=
    funext fun j => (mul_div_cancel₀ _ (pow_ne_zero _ hρ)).symm
  refine ⟨E, inferInstance, inferInstance, inferInstance, algebraMap E ℂ, w, rfl, ⟨ρ ^ k, hw⟩, ?_⟩
  have card : Fintype.card (FiniteRelationWitnesses (Fin g) 2) = 4 ^ g := by simp [← mul_pow]
  obtain ⟨N, hN1⟩ : ∃ N, 4 ^ g * (4 * k + 1) = N + 1 := ⟨_, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))).symm⟩
  have hN : Fintype.card (FiniteRelationWitnesses (Fin g) 2) + 4 * k * 4 ^ g = N + 1 := by rw [card, ← hN1]; ring
  obtain ⟨Y, hd, hr, wed_100⟩ := exists_reduced_extension X sized (by omega) χ hN
  obtain ⟨-, cα, -, h_le_3921, -⟩ := sized.card
  obtain ⟨b₁, b₂, -⟩ := common_bound_inequalities (G (g + M + A)) N
  have hi : ∀ z, algebraMap E ℂ (algebraMap L E z) = i z := fun _ => rfl
  have ne_zero_of_nonzero_smul_embedding : ∀ c, y (χ c) ≠ 0 := fun c o => ne c (by simp [hy, o])
  let y' : Der_100 g M → E := algebraMap L E ∘ y
  have height_bound_prod : ∏ c, y' (χ c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero (algebraMap L E)).2 (ne_zero_of_nonzero_smul_embedding c)
  have key := finite_number_field_principle _ _ _ _ _ _ Y Sum.inr Sum.inl
    ((Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul cα cα).trans b₁)) (h_le_3921.trans (le_trans (by nlinarith) b₂))
    (extension_admissible_right X fib hr wed_100) (fun j => extension_preserves_domain_condition X fib (decay χ hχ) (by positivity) hd hr wed_100 j)
    E (algebraMap E ℂ) ((∏ c, y' (χ c)) • w ^ (4 * 4 ^ g)) (fun q => (y' ^ N) q.1 * y' q.2)
    (Y.value s ξ) ⟨s, ξ, hd ▸ hξ, 1, one_ne_zero, (one_smul _ _).symm⟩
    (ρ ^ Fintype.card (FiniteRelationWitnesses (Fin g) 2) * ((n : ℂ) ^ 4 * ρ ^ (4 * k)) ^ 4 ^ g) (ρ ^ (N + 1))
    (mul_ne_zero (pow_ne_zero _ hρ) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ hρ))))
    (funext fun j => by
      simp only [wed_100, extended_complex_coordinates, Function.comp_apply, Sum.elim_inl, h₀, h₁, hy, hw, Pi.smul_apply, Pi.pow_apply,
        smul_eq_mul, map_mul, map_prod, map_pow, y', hi, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ]
      ring)
    (funext fun q => by
      simp only [wed_100, extended_complex_coordinates, Function.comp_apply, Sum.elim_inr, h₀, hy, Pi.smul_apply, smul_eq_mul, map_mul,
        Pi.pow_apply, map_pow, y', hi]
      ring)
  rw [logHeight_smul_eq_logHeight _ height_bound_prod, logHeight_pow] at key
  have up := ArithmeticAnalysis.log_height_outer_product_le (y' ^ N) y'
  rw [logHeight_pow] at up
  have m : (0 : ℝ) < finrank L E := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ E : ℝ) = finrank ℚ L * finrank L E := by rw [← finrank_mul_finrank ℚ L E, Nat.cast_mul]
  have hy' : logHeight y' = finrank L E * logHeight y := by
    have := ind_102.HeightAxioms.normalized_log_height_map_1 (algebraMap L E) y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  have log_size_le : (N : ℝ) + 1 = 4 ^ g * (4 * k + 1) := by exact_mod_cast hN1.symm
  have residue_subgroup : (cone_polynomial_complexity_bound (recursive_degree_estimate (G (g + M + A)) N) : ℝ) ≤ G' (g + M + k + A) := by
    exact_mod_cast (polynomial_complexity_le_iterate_2 hG.1 M0 hk hN1).trans (hG.2 _)
  have e1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have P0 : 0 ≤ (finrank L E : ℝ) * logHeight y := mul_nonneg m.le (logHeight_nonneg y)
  have A1 : (N : ℝ) * (finrank L E * logHeight y) + finrank L E * logHeight y =
      4 ^ g * (4 * k + 1) * (finrank L E * logHeight y) := by rw [← log_size_le]; ring
  have A2 : (cone_polynomial_complexity_bound (recursive_degree_estimate (G (g + M + A)) N) : ℝ) * (finrank ℚ L * finrank L E) ≤
      G' (g + M + k + A) * (finrank ℚ L * finrank L E) := mul_le_mul_of_nonneg_right residue_subgroup (by positivity)
  have root_pairing_trichotomy_2 : (G' (g + M + k + A) : ℝ) * (finrank ℚ L * finrank L E) ≤
      4 * 4 ^ g * (G' (g + M + k + A) * (finrank ℚ L * finrank L E)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have derivative_independence : 0 ≤ 3 * 4 ^ g * ((finrank L E : ℝ) * logHeight y) := by positivity
  rw [hy'] at up
  rw [f] at key
  push_cast at key
  rw [relative_height, div_le_iff₀ m]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * 4 ^ g)
  linarith

end w_arith.AbelianHeights_1.GradedOperatorExpansion
