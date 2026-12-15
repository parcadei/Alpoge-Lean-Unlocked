import P.OrbitTermInr_M08914

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

theorem derivation_finset_family_compatibility.tendsto_of_flat_valuation_transfer : derivation_finset_family_compatibility 1 (1 : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem derivation_finset_family_compatibility.mul {c d : ℂ} {A B : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ} (hA : derivation_finset_family_compatibility c A)
    (hB : derivation_finset_family_compatibility d B) : derivation_finset_family_compatibility (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, int_109⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, int_109, hZ']

private theorem exponential_term_product_identity (h : Adj_101 Ω) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g))
    (B : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ) (t : genus_indexed_polynomial_family g) : (theta_summand_1 e Ω z b ᵥ* B) t =
      ∑' l, (quadratic_feature_vector e (exists_uniform_model_threshold b l) ᵥ* B) t * (ex (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [theta_summand_1, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ => (norm_theta_term_formula h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, quadratic_feature_vector e (exists_uniform_model_threshold b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem period_translation_formula_1 (h : Adj_101 Ω) (z : Fin g → ℂ) (a : V (Fin g)) : ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    derivation_finset_family_compatibility 1 B ∧ ∀ b, theta_summand_1 false Ω 0 b = theta_summand_1 false Ω 0 b ᵥ* B ∧
      theta_summand_1 true Ω (z + eve_101 Ω a) b = (d * ex (sym b a)) • theta_summand_1 true Ω z (a + b) ᵥ* B := by
  let α := complex_of_rooted_direction_system a.1
  let B : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, quadratic_feature_vector false x ᵥ* B = quadratic_feature_vector false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, quadratic_feature_vector, one_apply]
  have h₂ : ∀ x, quadratic_feature_vector true (α + x) ᵥ* B = quadratic_feature_vector true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, quadratic_feature_vector]
    · simp [B, vecMul, dotProduct, quadratic_feature_vector, one_apply]
    · simp [B, vecMul, dotProduct, quadratic_feature_vector, one_apply, mul_sub]
      ring
  refine ⟨ex (-(α ⬝ᵥ eve_101 Ω a) - 2 * (α ⬝ᵥ z)), B, ex_ne_zero_2 _, ⟨_, _, _, _, rfl, by simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [exponential_term_product_identity h, h₁, theta_summand_1]
  · rw [Pi.smul_apply, exponential_term_product_identity h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : exists_uniform_model_threshold (a + b) l = α + exists_uniform_model_threshold b l := funext fun i => by simp [exists_uniform_model_threshold, complex_of_rooted_direction_system, α]; ring
    have e₂ : ex (2 * (exists_uniform_model_threshold b l ⬝ᵥ (z + eve_101 Ω a))) = ex (-(α ⬝ᵥ eve_101 Ω a) - 2 * (α ⬝ᵥ z)) *
        ex (2 * ((α + exists_uniform_model_threshold b l) ⬝ᵥ z)) * (ex (α ⬝ᵥ eve_101 Ω a) * ex (2 * (exists_uniform_model_threshold b l ⬝ᵥ eve_101 Ω a))) := by
      simp only [← ex_add, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(quadratic_feature_vector true (exists_uniform_model_threshold b l) t * ex (-(α ⬝ᵥ eve_101 Ω a) - 2 * (α ⬝ᵥ z)) *
      ex (2 * ((α + exists_uniform_model_threshold b l) ⬝ᵥ z)))) * theta_term_translate_2 h.1 b a l

theorem IntegralSymplecticAffineMap.symplectic_period_relation.symplectic_theta_transform {W : Matrix (Fin g) (Fin g) ℂ} {T : IntegralSymplecticAffineMap (Fin g)} {κ : ℂ}
    (h : T.symplectic_period_relation Ω W κ) (h_mem_2487 : Adj_101 Ω) (hW : Adj_101 W) : ∃ B, derivation_finset_family_compatibility κ B ∧ ∀ e c, theta_summand_1 e Ω 0 c =
      (κ * ex (sym (torsion_card_le_degree_pow 2 T.mat_110) (T.map c))) • theta_summand_1 e W 0 (T.map c + torsion_card_le_degree_pow 2 T.mat_110) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, int_109, hq⟩ := exists_symmetric_square_matrix A
  choose δ hδ using h.theta_quadratic_moment_series h_mem_2487 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [int_109, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, Adj_101 U → ∀ b, ∑' l, term U b l = EvenAutomorphicFunctionConditions U b := fun hU b => by
    simp [← glued_value_none hU.1, residue_coordinate_eq]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, theta_summand_1, quadratic_feature_vector, ex_zero_3, null h_mem_2487, null hW, h.2.2 c, trdeg_of_independent_coordinate_polynomials, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, theta_summand_1, quadratic_feature_vector]
    · simpa [vecMul, dotProduct, theta_summand_1, quadratic_feature_vector, ex_zero_3, residue_coordinate_eq] using h.symplectic_theta_sum_formula h_mem_2487 hW hper c j
  · have s₁ := (summable_norm_weighted_term hW.2 (T.map c + torsion_card_le_degree_pow 2 T.mat_110) []).of_norm.mul_left (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : upper_triangular_indices g) _ =>
      (summable_norm_weighted_term hW.2 (T.map c + torsion_card_le_degree_pow 2 T.mat_110) [q.1.1, q.1.2]).of_norm.mul_left (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [exponential_term_product_identity hW]
    simp only [theta_summand_1, quadratic_feature_vector, dotProduct_zero, mul_zero, ex_zero_3, one_mul, e₁, ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, quadratic_feature_vector]

end NumberFieldEmbeddings_1
