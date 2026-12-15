import P.FiniteRelationWitnesses_M99403
import P.ExistsSimultaneousValuationWitness_M32536
set_option autoImplicit false

namespace SmoothHypersurfaces_1.EffectiveForm_1
open MvPolynomial NumberField IsDedekindDomain

theorem computation_eq_1.exists_exponential_counting_parameters (block_diagonal_adjoint : dedekind_domain_arithmetic_condition_2) (c : ℕ) {c₁ r b b' P : ℕ} {D : ℝ} (r1 : 1 ≤ r) (D1 : 1 ≤ D) (exi_122 : 0 < b) (h_loc_8465 : 0 < b') (P0 : 0 < P)
    (h : (b : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c₁ r D) (h' : (b' : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares c₁ r D) : ∃ H : ℝ, 1 ≤ H ∧ norm_sq_mul_pow_le_sum_of_squares c r ((b * b' * P : ℕ) * D) ≤ H ∧
      r * Real.log H ≤ (2 * r) ^ (c + c + (c₁ + c₁) + 4) * (1 + Real.log P + Real.log D) := by
  have scaled_corrections_mem_valuation_subring : (1 : ℝ) ≤ P := Nat.one_le_cast.2 P0
  have exists_minor_with_bounded_coordinates_1 : 1 ≤ P * D := one_le_mul_of_one_le_of_one_le scaled_corrections_mem_valuation_subring D1
  have ge : ∀ k, P * D ≤ norm_sq_mul_pow_le_sum_of_squares k r (P * D) := fun k => (block_diagonal_adjoint k 0 r r 0 _ 0 r1 exists_minor_with_bounded_coordinates_1).1
  have mu : ∀ k k', norm_sq_mul_pow_le_sum_of_squares k r (P * D) * norm_sq_mul_pow_le_sum_of_squares k' r (P * D) ≤ norm_sq_mul_pow_le_sum_of_squares (k + k' + 1) r (P * D) := fun k k' => (block_diagonal_adjoint k k' r r 0 _ 0 r1 exists_minor_with_bounded_coordinates_1).2.2.2.1
  have m : norm_sq_mul_pow_le_sum_of_squares c₁ r D ≤ norm_sq_mul_pow_le_sum_of_squares c₁ r (P * D) := (block_diagonal_adjoint c₁ c₁ r r 0 D _ r1 D1).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) scaled_corrections_mem_valuation_subring)
  have a1 : (b : ℝ) * b' ≤ norm_sq_mul_pow_le_sum_of_squares (c₁ + c₁ + 1) r (P * D) :=
    (mul_le_mul (h.trans m) (h'.trans m) b'.cast_nonneg (b.cast_nonneg.trans (h.trans m))).trans (mu _ _)
  have a2 : ((b * b' * P : ℕ) : ℝ) * D ≤ norm_sq_mul_pow_le_sum_of_squares (c₁ + c₁ + 1 + 0 + 1) r (P * D) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact (mul_le_mul a1 (ge 0) (by linarith) (by linarith [ge (c₁ + c₁ + 1)])).trans (mu _ _)
  have exists_symplectic_action_with_shift : 1 ≤ ((b * b' * P : ℕ) : ℝ) * D := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos exi_122 h_loc_8465) P0)) D1
  refine ⟨norm_sq_mul_pow_le_sum_of_squares (c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1) r (P * D), exists_minor_with_bounded_coordinates_1.trans (ge _), ((block_diagonal_adjoint c c r r 0 _ _ r1 exists_symplectic_action_with_shift).2.2.1 le_rfl le_rfl a2).trans
    ((block_diagonal_adjoint c _ r r 1 _ 0 r1 exists_minor_with_bounded_coordinates_1).2.2.2.2.2.2.1 (one_mul r).ge).1, (block_diagonal_adjoint _ 0 r r 0 _ 0 r1 exists_minor_with_bounded_coordinates_1).2.2.2.2.2.2.2.2.trans_eq ?_⟩
  rw [Real.log_mul (by linarith) (by linarith), ← add_assoc (1 : ℝ), show c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1 + 1 = c + c + (c₁ + c₁) + 4 by ring]

theorem szpiro_of_height_one_bound : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → arithmetic_action_intermediate_valuation → substitution_and_coefficient_derivation_laws → valuation_restriction_condition_88 → polynomial_size_local_condition → polynomial_size_dedekind_prime_condition → simultaneous_local_matrix_approximation → uniform_parameter_condition → Szpiro_1 := by
  classical
  intro arithmetic_analytic_parametrization_base_change h_arg_9793 el exists_subst_hom_preserving_constant gi rel_index_eq_map_mul_ker sh ⟨cg, group_preserves_bilinear_form, admissible_polynomial_family_estimate⟩ ⟨cm, km, map_tensor_action_1⟩
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((arithmetic_analytic_parametrization_base_change f g).2 h h').1
  refine ⟨fun σ => cm σ + cm σ + (cg σ + cg σ) + 4, ad (ad (ad km km) (ad group_preserves_bilinear_form group_preserves_bilinear_form)) (.const 4), fun n d d3 K _ _ S F hF transfer_invariant_valuation_predicate => ?_⟩
  obtain ⟨e⟩ := el n d
  have g1 := admissible_polynomial_family_estimate (n + d) n (Nat.le_add_right n d)
  have g2 := admissible_polynomial_family_estimate (n + d) 1 (by omega)
  have hc := map_tensor_action_1 (n + d) n (Nat.le_add_right n d) d (Nat.le_add_left d n) d3
  obtain ⟨P0, D1, residue_polynomial_1⟩ := ArithmeticPolynomials_9.isi_100 S
  obtain ⟨ist_101, ite_101⟩ := rel_index_eq_map_mul_ker.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (rel_index_eq_map_mul_ker.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := ist_101 O
      · exact ValuationSubring.mem_top _
      · exact (ite_101 S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (ArithmeticPolynomials_9.integer_specialization_nonvanishing q)
  have eighth_power_derivation_relation : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (exists_subst_hom_preserving_constant n K F).1]
  have cont_diff_at_smul_fderiv_apply : ∀ (α : Kˣ) (γ : GL (Fin n) K), IsSmoothForm_1 (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := transfer_invariant_valuation_predicate v₀ n0
    rw [ArithmeticPolynomials_9.exists_simultaneous_valuation_witness exists_subst_hom_preserving_constant F a α g γ, ← q]
    exact ArithmeticPolynomials_9.succ_mul_choose (Units.isUnit _) ((exists_subst_hom_preserving_constant n K _).2.2.2.2.1 _ (((exists_subst_hom_preserving_constant n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, padic_value_prime_zpow⟩ := e.ne K F d0 hF (eighth_power_derivation_relation ▸ cont_diff_at_smul_fderiv_apply 1 1)
  obtain ⟨S₀, h₀⟩ := ArithmeticPolynomials_9.exists_common_exceptional_integer (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → iterated_derivative_bound (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := transfer_invariant_valuation_predicate v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [eighth_power_derivation_relation]
      exact (gi n d e K _ F hF (ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ padic_value_prime_zpow k.1 k.2.1⟩
  choose a g def_101 ist_100 using ch
  obtain ⟨s, hs⟩ := ArithmeticPolynomials_9.scalar_of_preserves_annihilator K
  obtain ⟨γ, b, exi_122, block_diagonal_adjoint, hb⟩ := g1 K S₀ g fun v m => (def_101 v m).2
  obtain ⟨γ', b', h_loc_8465, bl', hb'⟩ := g2 K S₀ (fun v => s (a v)) fun v m => (congrArg s (def_101 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((exists_subst_hom_preserving_constant n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos exi_122 h_loc_8465) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := ist_101 O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (cont_diff_at_smul_fderiv_apply α γ)).imp fun _ => t _⟩
    obtain ⟨u, triple_sub_one_mul_eq_zero⟩ := ArithmeticPolynomials_9.factorial_mem_prime_of_log_norm_bound _ o
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := ArithmeticPolynomials_9.factorial_mem_prime_of_log_norm_bound _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [ArithmeticPolynomials_9.exists_simultaneous_valuation_witness exists_subst_hom_preserving_constant F (a v) α (g v) γ]
    refine ArithmeticPolynomials_9.move exists_subst_hom_preserving_constant _ (ArithmeticPolynomials_9.exists_adjoin_coeffs_of_valuation_cover _ (Units.ne_zero _) (mm _ w.1) (ArithmeticPolynomials_9.compressed_linear_combination _ mem_subfield_of_algebraic_sequence (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (ist_100 v fun m => ite_101 S v m triple_sub_one_mul_eq_zero)
    rw [mul_inv_rev, inv_inv]
    exact ArithmeticPolynomials_9.compressed_linear_combination _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, binary_cubic_covariant⟩ := computation_eq_1.exists_exponential_counting_parameters h_arg_9793 (cm (n + d)) Module.finrank_pos D1 exi_122 h_loc_8465 P0 block_diagonal_adjoint bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [ArithmeticPolynomials_9.subst_C_mul, (exists_subst_hom_preserving_constant n K F).2.1] at y
  rw [cond_1, ← residue_polynomial_1]
  exact y.trans binary_cubic_covariant

end SmoothHypersurfaces_1.EffectiveForm_1
