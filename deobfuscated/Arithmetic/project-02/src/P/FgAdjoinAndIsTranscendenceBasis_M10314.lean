import P.CardBoundedMultiindicesEqChooseTwo_M51030

noncomputable section

open MvPolynomial Matrix

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.number_ring_ideal_factorization_condition.MvPolynomialVariables

open PolynomialDegree_7

variable {R : Type*} [CommRing R]

private theorem selected_exponent_lt {α μ : Fin 3 →₀ ℕ} {j : Fin 3}
    (hμ : ∑ i, μ i = ∑ i, α i + 1) (h : selected_monomial_coordinate α μ = j) : α j < μ j := by
  unfold selected_monomial_coordinate at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hμ
  split_ifs at h with h0 h1 <;> subst h
  · exact h0
  · exact h1
  · simp only [not_lt] at h0 h1
    show α 2 < μ 2
    omega

private theorem homogeneous_exponent_quotient {n : ℕ} {α : Fin 3 →₀ ℕ} (hα : ∑ i, α i + 1 = n)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    (coordinate_polynomial_transform_1 n α F j).IsHomogeneous (n - (α j + 1)) := by
  unfold coordinate_polynomial_transform_1
  refine IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  split_ifs with h
  · rw [Finset.mem_finsuppAntidiag] at hμ
    have hlt := selected_exponent_lt (hμ.1.trans hα.symm) h
    refine isHomogeneous_monomial _ ?_
    have hsum := hμ.1
    rw [Fin.sum_univ_three] at hsum
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
    rw [Fin.sum_univ_three] at hα
    fin_cases j <;> simp at hlt ⊢ <;> omega
  · exact isHomogeneous_zero _ _ _

private theorem ternary_det_homogeneous {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R)}
    {d : Fin 3 → ℕ} (h : ∀ i j, (M i j).IsHomogeneous (d j)) :
    M.det.IsHomogeneous (d 0 + d 1 + d 2) := by
  have e : ∀ {p : MvPolynomial (Fin 3) R} {a b : ℕ}, p.IsHomogeneous a → a = b →
      p.IsHomogeneous b := fun h e => e ▸ h
  rw [det_fin_three]
  refine IsHomogeneous.sub (IsHomogeneous.add (IsHomogeneous.add
    (IsHomogeneous.sub (IsHomogeneous.sub ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact e (((h _ _).mul (h _ _)).mul (h _ _)) (by omega)

theorem homogeneous_determinant_summand {δ : ℕ} (hδ : 2 ≤ δ) {G : MvPolynomial (Fin 3) R}
    (hG : G.IsHomogeneous δ) (r : degree_index_type δ) :
    (jacobian_minor_family δ G r).IsHomogeneous (2 * δ - 4) := by
  rcases r with ⟨i, β, hβ⟩ | ⟨α, hα⟩
  · unfold bounded_multiindices_2 at hβ
    split_ifs at hβ with h3
    · rw [Finset.mem_finsuppAntidiag] at hβ
      have := (isHomogeneous_monomial (1 : R)
        (show β.degree = δ - 3 by rw [Finsupp.degree_eq_sum]; exact hβ.1)).mul (hG.pderiv (i := i))
      simp only [jacobian_minor_family]
      convert this using 1
      omega
    · simp at hβ
  · rw [Finset.mem_finsuppAntidiag] at hα
    have hα' : ∑ i, α i = δ - 2 := hα.1
    have hα3 : α 0 + α 1 + α 2 = δ - 2 := by rw [← Fin.sum_univ_three]; exact hα'
    simp only [jacobian_minor_family]
    have := ternary_det_homogeneous (M := ternary_polynomial_matrix (δ - 1) α fun i => pderiv i G)
      (d := fun j => δ - 1 - (α j + 1)) (fun i j => homogeneous_exponent_quotient (by omega) _ j)
    convert this using 1
    omega

private def ternary_polynomial_condition (k : ℕ) (p : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) :
    Prop :=
  ∀ γ, (p.coeff γ).IsHomogeneous k

variable {p q : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)} {k l : ℕ}

private theorem ternary_polynomial_condition.add (hp : ternary_polynomial_condition k p) (hq : ternary_polynomial_condition k q) :
    ternary_polynomial_condition k (p + q) := fun γ => (hp γ).add (hq γ)

private theorem ternary_polynomial_condition.fg_adjoin_and_is_transcendence_basis (hp : ternary_polynomial_condition k p) (hq : ternary_polynomial_condition k q) :
    ternary_polynomial_condition k (p - q) := fun γ => by
  rw [MvPolynomial.coeff_sub]; exact (hp γ).sub (hq γ)

private theorem ternary_polynomial_condition.mul (hp : ternary_polynomial_condition k p) (hq : ternary_polynomial_condition l q) :
    ternary_polynomial_condition (k + l) (p * q) := fun γ => by
  rw [MvPolynomial.coeff_mul]; exact IsHomogeneous.sum _ _ _ fun x _ => (hp x.1).mul (hq x.2)

private theorem ternary_condition_sum {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))
    (h : ∀ i ∈ s, ternary_polynomial_condition k (f i)) : ternary_polynomial_condition k (∑ i ∈ s, f i) := fun γ => by
  rw [MvPolynomial.coeff_sum]; exact IsHomogeneous.sum _ _ _ fun i hi => h i hi γ

private theorem ternary_condition_monomial {s : Fin 3 →₀ ℕ} {a : MvPolynomial (Fin 3 →₀ ℕ) ℤ}
    (ha : a.IsHomogeneous k) : ternary_polynomial_condition k (monomial s a) := fun γ => by
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [ha, isHomogeneous_zero _ _ _]

private theorem ternary_polynomial_condition.bounded_of_pderiv_relations (hp : ternary_polynomial_condition k p) (i : Fin 3) :
    ternary_polynomial_condition k (pderiv i p) := by
  rw [MvPolynomial.as_sum p, map_sum]
  refine ternary_condition_sum _ _ fun s _ => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine ternary_condition_monomial ?_
  rw [← nsmul_eq_mul', ← mem_homogeneousSubmodule]
  exact nsmul_mem ((mem_homogeneousSubmodule _ _).2 (hp s)) _

private theorem ternary_polynomial_condition.coordinate_polynomial_transform_1 (hp : ternary_polynomial_condition k p) (n : ℕ)
    (α : Fin 3 →₀ ℕ) (j : Fin 3) : ternary_polynomial_condition k (coordinate_polynomial_transform_1 n α p j) := by
  unfold PolynomialDegree_7.coordinate_polynomial_transform_1
  refine ternary_condition_sum _ _ fun μ _ => ?_
  split_ifs
  · exact ternary_condition_monomial (hp μ)
  · exact fun _ => isHomogeneous_zero _ _ _

private theorem ternary_condition_det
    {M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ))}
    (h : ∀ i j, ternary_polynomial_condition 1 (M i j)) : ternary_polynomial_condition 3 M.det := by
  rw [det_fin_three]
  refine ternary_polynomial_condition.fg_adjoin_and_is_transcendence_basis (ternary_polynomial_condition.add (ternary_polynomial_condition.add
    (ternary_polynomial_condition.fg_adjoin_and_is_transcendence_basis (ternary_polynomial_condition.fg_adjoin_and_is_transcendence_basis ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact ((h _ _).mul (h _ _)).mul (h _ _)

private theorem ternary_polynomial_bound (δ : ℕ) : ternary_polynomial_condition 1 (universal_ternary_form δ) :=
  ternary_condition_sum _ _ fun _ _ => ternary_condition_monomial (isHomogeneous_X _ _)

private def summand_weight {δ : ℕ} : degree_index_type δ → ℕ
  | .inl _ => 1
  | .inr _ => 3

private theorem universal_summand_weight_condition (δ : ℕ) (r : degree_index_type δ) :
    ternary_polynomial_condition (summand_weight r) (jacobian_minor_family δ (universal_ternary_form δ) r) := by
  rcases r with ⟨i, β⟩ | α
  · have := (ternary_condition_monomial (s := β.1) (isHomogeneous_one _ _)).mul
      ((ternary_polynomial_bound δ).bounded_of_pderiv_relations i)
    simpa [jacobian_minor_family, summand_weight] using this
  · exact ternary_condition_det fun i j => ((ternary_polynomial_bound δ).bounded_of_pderiv_relations i).coordinate_polynomial_transform_1 _ _ _

private theorem sum_summand_weights {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ c, summand_weight (polynomial_index_equiv δ c) = 3 * (δ - 1) ^ 2 := by
  rw [Equiv.sum_comp (polynomial_index_equiv δ) summand_weight, Fintype.sum_sum_type]
  simp only [summand_weight, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul, mul_one, card_bounded_multiindices_eq_sum_multichoose, card_bounded_multiindices_eq_choose_two]
  rcases Nat.lt_or_ge δ 3 with h | h
  · obtain rfl : δ = 2 := by omega
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 * 3 : ℕ) : ℚ) = ((3 * (k + 2) ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [key, key]; push_cast; ring
    exact_mod_cast this

theorem universal_determinant_homogeneous {δ : ℕ} (hδ : 2 ≤ δ) :
    (ternary_coefficient_polynomial δ).IsHomogeneous (3 * (δ - 1) ^ 2) := by
  have hentry : ∀ c γ, ((ternary_polynomial_matrix_1 δ (universal_ternary_form δ)) c γ).IsHomogeneous
      (summand_weight (polynomial_index_equiv δ c)) :=
    fun c γ => universal_summand_weight_condition δ (polynomial_index_equiv δ c) γ.1
  rw [← sum_summand_weights hδ]
  unfold ternary_coefficient_polynomial
  rw [det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, ← mem_homogeneousSubmodule]
  refine zsmul_mem ?_ _
  rw [mem_homogeneousSubmodule]
  have := IsHomogeneous.prod Finset.univ (fun i => ternary_polynomial_matrix_1 δ (universal_ternary_form δ) (σ i) i)
    (fun i => summand_weight (polynomial_index_equiv δ (σ i))) (fun i _ => hentry _ _)
  rwa [Equiv.sum_comp σ (fun c => summand_weight (polynomial_index_equiv δ c))] at this

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.number_ring_ideal_factorization_condition.MvPolynomialVariables
