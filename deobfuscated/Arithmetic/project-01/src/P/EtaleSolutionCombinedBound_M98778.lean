module
public import P.FieldTowerDerivationPropertyOfUniformi_M59609
public import P.ComputableConstNat_M19983

@[expose] public section

namespace w_arith
open translated_modular_norm

def directional_order (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) (d t : ℕ) : ℕ := pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t))
def combined_effective_bound (B blockSize_1 : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  theta_conjugation_inverse_matrix cF d t (B (blockSize_1 (directional_order s matrix_coordinate_polynomial_of_nondegenerate kf d t))) ((B (blockSize_1 (directional_order s matrix_coordinate_polynomial_of_nondegenerate kf d t)) + 1) * blockSize_1 (directional_order s matrix_coordinate_polynomial_of_nondegenerate kf d t))
def size_mul_double_bound_add_one (B constantSizeC_1 : ℕ → ℕ) (k : ℕ) : ℕ := (B (constantSizeC_1 k) + B (constantSizeC_1 k) + 1) * constantSizeC_1 k
def three_pow_at_one (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n

def parameter_bound_of_recursive_complexity (B : ℕ → ℕ) : Prop := ∀ T : FiniteVariableData, T.AdmissibleHeightParameters → T.PolynomialTraceRealization (B T.k) (B T.k)
def polynomial_bound_condition (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → DifferentialHypotheses ι κ φ n s k (B k) (B k)
def finite_family_growth_condition_1 (s : ℕ) (matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ) : Prop := ∀ l, polynomial_list_bound s l (matrix_coordinate_polynomial_of_nondegenerate l) (kf l)

theorem DifferentialHypotheses.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : DifferentialHypotheses ι κ φ n s k J₀ Q) (blo_104 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : DifferentialHypotheses ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 abv_100
  have negligible_height_of_weight_bound : ∀ {f : MvPolynomial ι ℤ}, has_negligible_height k Q₁ J f → has_negligible_height k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (arithmetic_product_nonneg _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 blo_104).trans h1) h2 (fun i => ⟨negligible_height_of_weight_bound (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨negligible_height_of_weight_bound ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 abv_100

theorem polynomial_bound_of_constant_size {B constantSizeC_1 : ℕ → ℕ} (mul_pair_indexed_matrix_apply : Monotone B) (hM : parameter_bound_of_recursive_complexity B) (hC : constant_size_condition constantSizeC_1) :
    polynomial_bound_condition (size_mul_double_bound_add_one B constantSizeC_1) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 abv_100
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 abv_100
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (mul_pair_indexed_matrix_apply (hT T hT').2) (mul_pair_indexed_matrix_apply (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))

theorem etale_solution_combined_bound {B blockSize_1 matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : polynomial_bound_condition B) (hO : block_size_condition blockSize_1)
    (hF : is_field_bound cF) (hA : number_field_polynomial_condition_17) (hc : finite_family_growth_condition_1 s matrix_coordinate_polynomial_of_nondegenerate kf) (d t : ℕ) :
    AbcStatement_1.EtaleSolution d (1 / (t + 1)) (combined_effective_bound B blockSize_1 cF s matrix_coordinate_polynomial_of_nondegenerate kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact vanishing_of_opposite_linear_forms _ _
  refine flat_bound_of_surjective_tests cF hF hA s _ _ d t _ _ hd (hc (height_one_prime_weight s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := successors_le_common_bound s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t)) hd (two_le_height_degree_bound d t)
  rw [directional_order]
  generalize pow_mul_unit_identity d (height_degree_bound_3 d t) s (height_one_prime_weight s d t) (matrix_coordinate_polynomial_of_nondegenerate (height_one_prime_weight s d t)) (kf (height_one_prime_weight s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have h_le_515 : k ≤ blockSize_1 k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans h_le_515) (h3.trans h_le_515))

theorem computable_of_constant_size {B constantSizeC_1 : ℕ → ℕ} (coordinate_transform : Computable B) (tot_100 : Computable constantSizeC_1) : Computable (size_mul_double_bound_add_one B constantSizeC_1) :=
  coeff_mul_sub_extremes_mem (add_residue_representatives (add_residue_representatives (coordinate_transform.comp tot_100) (coordinate_transform.comp tot_100)) (computable_const_nat 1)) tot_100

theorem computable_combined_bound_3 {B blockSize_1 matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (coordinate_transform : Computable B) (h_mem_1919 : Computable blockSize_1)
    (cc : Computable₂ cF) (cm : Computable matrix_coordinate_polynomial_of_nondegenerate) (arithmetic_analytic_parametrization_base_change : Computable kf) : Computable₂ (combined_effective_bound B blockSize_1 cF s matrix_coordinate_polynomial_of_nondegenerate kf) := by
  have cl := computable_finite_place_weight s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => directional_order s matrix_coordinate_polynomial_of_nondegenerate kf a.1 a.2 :=
    computable_pow_mul_unit s Computable.fst (computable_height_degree_bound Computable.fst Computable.snd) cl (cm.comp cl) (arithmetic_analytic_parametrization_base_change.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize_1 (directional_order s matrix_coordinate_polynomial_of_nondegenerate kf a.1 a.2) := h_mem_1919.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (blockSize_1 (directional_order s matrix_coordinate_polynomial_of_nondegenerate kf a.1 a.2)) := coordinate_transform.comp h1
  exact computable_theta_inverse_matrix cc Computable.fst Computable.snd h2 (coeff_mul_sub_extremes_mem (add_residue_representatives h2 (computable_const_nat 1)) h1)

theorem computable_polynomial_bound_1 {A : ℕ → ℕ → ℕ} (isa_101 : Computable₂ A) : Computable (three_pow_at_one A) :=
  cartier_operator_pow_sub_pow (computable_const_nat 3) (isa_101.comp (computable_const_nat 1) Computable.id)

end w_arith
