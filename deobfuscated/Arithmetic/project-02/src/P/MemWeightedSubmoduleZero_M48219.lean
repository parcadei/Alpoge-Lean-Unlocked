import P.MeasureBoundOfPrimeDecomposition_M57609

open MvPolynomial

namespace w_arith.PrimeSumEstimates

open Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial)

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem relation_weight_lower_bound_1 {n : ℕ} (hn : ∀ l, dep l ≤ n) (v : RelationTerm dep) :
    1 / (p : ℝ) ^ n ≤ exists_monic_division_degree_bound p v := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := pow_pos (by linarith) _
  rw [exists_monic_division_degree_bound]
  calc 1 / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le

private theorem adjoint_weight_lower_bound {n : ℕ} (hn : ∀ l, dep l ≤ n) {a : Mat_100 dep} (ha : a ≠ 0) :
    1 / (p : ℝ) ^ n ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := by
  obtain ⟨v, wed_100⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum : finrank_adjoin_le_card_of_galois_labels p 1 a = ∑ u ∈ a.support, (a u : ℝ) * exists_monic_division_degree_bound p u := by
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero wed_100)
  rw [hsum]
  calc 1 / (p : ℝ) ^ n ≤ exists_monic_division_degree_bound p v := relation_weight_lower_bound_1 hn v
    _ ≤ (a v : ℝ) * exists_monic_division_degree_bound p v := le_mul_of_one_le_left (monic_division_degree_bound_pos v).le h1
    _ ≤ ∑ u ∈ a.support, (a u : ℝ) * exists_monic_division_degree_bound p u :=
        Finset.single_le_sum (f := fun u => (a u : ℝ) * exists_monic_division_degree_bound p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (monic_division_degree_bound_pos u).le) (Finsupp.mem_support_iff.2 wed_100)

variable {K : Type} [Field K]

private theorem translate_mem_weight_filtration [Finite ι] (y : WittCoordinateLift p ι K) {Q : Pol_101 K dep} {γ : ℝ}
    (h : Q ∈ weight_filtration_1 p dep K 1 γ) : trdeg_of_independent_coordinate_polynomials dep K y Q ∈ weight_filtration_1 p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine mem_iff_support_weight_le.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ : Q ∈ weight_filtration p dep K 1 (γ + ε) :=
    mem_weighted_submodule_iff_support.2 fun b hb => (mem_iff_support_weight_le.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact mem_weighted_submodule_iff_support.1 (weight_filtration_preserved (fun _ => zero_le_one) y hQ) a ha

private theorem translate_neg_cancel_1 (y : WittCoordinateLift p ι K) (Q : Pol_101 K dep) : trdeg_of_independent_coordinate_polynomials dep K y (trdeg_of_independent_coordinate_polynomials dep K (-y) Q) = Q := by
  rw [← period_uniformization_add, add_neg_cancel, period_action_zero, AlgHom.id_apply]

private theorem weighted_submodule_le_space {Q : Pol_101 K dep} {θ γ : ℝ} (hθ : θ < γ)
    (h : Q ∈ weighted_polynomial_submodule_1 p dep K 1 γ) : Q ∈ weighted_polynomial_space p dep K 1 θ :=
  mem_weight_submodule_iff.2 fun a ha => hθ.trans_le (mem_filtration_iff_support.1 h a ha)

private theorem mem_weighted_submodule_zero (Q : Pol_101 K dep) : Q ∈ weighted_polynomial_submodule_1 p dep K 1 0 :=
  mem_filtration_iff_support.2 fun a _ => degree_nonneg_of_effective (fun _ => zero_le_one) a

theorem prime_finset_estimate_8 : filtered_division_of_eval_ne_zero := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have bounded_field_representation_one : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 := funext fun l => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
  rw [bounded_field_representation_one]
  generalize integer_witt_lift p (preserves_product_and_polynomial p) z = y at hF ⊢
  obtain ⟨F', hF'⟩ : ∃ F', F' = trdeg_of_independent_coordinate_polynomials dep (preserves_product_and_polynomial p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = trdeg_of_independent_coordinate_polynomials dep (preserves_product_and_polynomial p) y G := ⟨_, rfl⟩
  have hcF : constantCoeff F' = ev (preserves_product_and_polynomial p) dep y F := by
    rw [hF', constantCoeff_eq, coeff_eq_eval_derivative, degree_zero_1, Module.End.one_apply]
  generalize ev (preserves_product_and_polynomial p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩ : ∃ u : Pol_101 (preserves_product_and_polynomial p) dep, u = 1 - C c⁻¹ * F' := ⟨_, rfl⟩
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, h_arg_13908⟩ : ∃ δ : ℝ, δ = 1 / (p : ℝ) ^ n := ⟨_, rfl⟩
  have hδ : 0 < δ := h_arg_13908 ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)
  have h_mem_2473 : u ∈ weighted_polynomial_submodule_1 p dep (preserves_product_and_polynomial p) 1 δ := mem_filtration_iff_support.2 fun a ha => h_arg_13908 ▸ adjoint_weight_lower_bound hn (by
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0]))
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  obtain ⟨tangent_size, h_le_2500⟩ : ∃ tangent_size : Pol_101 (preserves_product_and_polynomial p) dep, tangent_size = C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G' :=
    ⟨_, rfl⟩
  have hcc : C c * C c⁻¹ = (1 : Pol_101 (preserves_product_and_polynomial p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have h_mem_1520 : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key : F' * tangent_size = (1 - u ^ k) * G' := by
    linear_combination (C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G') * h_mem_1520 +
      ((1 - u) * (∑ i ∈ Finset.range k, u ^ i) * G') * hcc + G' * mul_neg_geom_sum u k +
      F' * h_le_2500
  obtain ⟨H', h_arg_2277⟩ : ∃ H' : Pol_101 (preserves_product_and_polynomial p) dep,
      H' = ∑ a ∈ tangent_size.support.filter (fun a => finrank_adjoin_le_card_of_galois_labels p 1 a ≤ x), monomial a (tangent_size.coeff a) := ⟨_, rfl⟩
  obtain ⟨com_108, h_arg_12819⟩ : ∃ com_108 : Pol_101 (preserves_product_and_polynomial p) dep,
      com_108 = ∑ a ∈ tangent_size.support.filter (fun a => ¬finrank_adjoin_le_card_of_galois_labels p 1 a ≤ x), monomial a (tangent_size.coeff a) :=
    ⟨_, rfl⟩
  have hsplit : tangent_size = H' + com_108 := by
    rw [h_arg_2277, h_arg_12819, Finset.sum_filter_add_sum_filter_not]
    exact tangent_size.as_sum
  have h_le_7456 : H' ∈ weight_filtration_1 p dep (preserves_product_and_polynomial p) 1 x := h_arg_2277 ▸ Submodule.sum_mem _ fun a ha =>
    mem_iff_support_weight_le.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have h_mem_588 : com_108 ∈ weighted_polynomial_space p dep (preserves_product_and_polynomial p) 1 x := h_arg_12819 ▸ Submodule.sum_mem _ fun a ha =>
    mem_weight_submodule_iff.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e : G' - F' * H' = u ^ k * G' + com_108 * F' := by
    linear_combination (-1 : Pol_101 (preserves_product_and_polynomial p) dep) * key + F' * hsplit
  refine ⟨trdeg_of_independent_coordinate_polynomials dep (preserves_product_and_polynomial p) (-y) H', translate_mem_weight_filtration (-y) h_le_7456, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, translate_neg_cancel_1, ← hF', ← hG', e]
  refine Submodule.add_mem _ (weighted_submodule_le_space (hxk.trans_eq (add_zero _).symm)
    (mul_mem_weighted_submodule (pow_mem_weighted_submodule h_mem_2473 k) (mem_weighted_submodule_zero G'))) ?_
  simpa using mul_mem_weighted_polynomial_space h_mem_588 (mem_weighted_submodule_zero F')

end w_arith.PrimeSumEstimates
