import P.ExistsGeometricBoundOfGenerators_M51020
import P.CoefficientHeightMonomialLe_M81379

noncomputable section
namespace w_arith.RelativeForm_1.PolynomialFamilies
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

theorem coefficient_height_rename_3 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    coefficient_height (rename f P) = coefficient_height P := by
  classical
  unfold coefficient_height
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem coefficient_height_add_le_1 {σ : Type} (P Q : MvPolynomial σ ℤ) : coefficient_height (P - Q) ≤ coefficient_height P + coefficient_height Q := by
  rw [sub_eq_add_neg]
  exact (coefficient_height_add_le _ _).trans (by rw [coefficient_height_neg])

theorem projective_condition_variable_1 {σ : Type} (n : σ) : projective_point_field_condition 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, coefficient_height_monomial_le]
  norm_num

theorem variable_sub_constant_height_bound {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) : projective_point_field_condition 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (coefficient_height_add_le_1 _ _).trans ?_⟩
  rw [X, C_apply, coefficient_height_monomial_le, coefficient_height_monomial_le]
  norm_num
  omega

theorem degree_height_aeval_le {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, projective_point_field_condition 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ coefficient_height (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (monomial_substitution_degree_and_height Φ hΦ m _).1.trans (hm m hm'))
  · refine (coefficient_height_sum_le_2 _ _).trans ?_
    calc ∑ m ∈ P.support, coefficient_height (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (monomial_substitution_degree_and_height Φ hΦ m _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : PointedFieldExtension (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem geometric_generator_degree_bound (l : Fin d) : projective_point_field_condition 2 1 (exists_geometric_bound_of_generators 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [generator_image_eq_variable]
    exact projective_condition_variable_1 _
  · rw [generator_eq_variant_sub_shift 𝓛 a ξ ⟨l, h⟩, variant_polynomial]
    exact variable_sub_constant_height_bound _ (nat_abs_shift_le_one a l)

theorem generic_point_polynomial_representation (m : 𝓛.γ ⊕ Fin d) :
    projective_point_field_condition 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (exists_geometric_bound_of_generators 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ uniform_derivation_property 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact projective_condition_variable_1 _
  · have h := geometric_generator_degree_bound 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans h.1, by rw [Sum.elim_inr, coefficient_height_rename_3 Sum.inr_injective]; exact h.2⟩

theorem lift_degree_and_height_bound {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : Bounded_1 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ coefficient_height (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  degree_height_aeval_le _ (generic_point_polynomial_representation 𝓛 a ξ) hP

theorem bounded_rename_of_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded_1 b P) : Bounded_1 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (coefficient_height_rename_3 hf P).trans_le hP.2⟩

theorem presentation_relation_bounded {g e : ℕ} (hg : 𝓛.Pol_100 g) (h_loc_3428 : e ≤ g) (hξ : ∀ i, Bounded_1 e (ξ i)) (δ : Variants_1 𝓛 a ξ) :
    Bounded_1 (2 * g + 1) (presentation_relation 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := lift_degree_and_height_bound 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [presentation_relation, variant_polynomial, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (coefficient_height_add_le_1 _ _).trans ?_⟩
    rw [X, coefficient_height_monomial_le, coefficient_height_one]
    omega
  · have h := lift_degree_and_height_bound 𝓛 a ξ (bounded_rename_of_le Sum.inr_injective (hξ z.1))
    rw [presentation_relation, variant_polynomial, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (h.1.trans (by omega))),
      (coefficient_height_add_le_1 _ _).trans ?_⟩
    rw [X, coefficient_height_monomial_le]
    have := (h.2.trans (h2 e h_loc_3428))
    simp only [Int.natAbs_one]
    omega

theorem binary_witt_polynomial_size_bound {g e : ℕ} (hg : 𝓛.Pol_100 g) (h_loc_3428 : e ≤ g) (hξ : ∀ i, Bounded_1 e (ξ i)) :
    (binary_witt_polynomials 𝓛 a ξ).Pol_100 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [binary_witt_polynomials], by simp [binary_witt_polynomials]⟩,
    fun j => presentation_relation_bounded 𝓛 a ξ hg h_loc_3428 hξ (exists_weighted_enumeration 𝓛 a ξ j)⟩

theorem exists_bounded_generic_point_polynomial {e : ℕ} (he : 0 < e) (hξ : ∀ i, Bounded_1 e (ξ i)) (l : uniform_derivation_property 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, Bounded_1 e P ∧ exi_109 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [exi_109]⟩
    have := (projective_condition_variable_1 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [exi_109, Sum.elim_inr]
    rcases exists_weighted_enumeration 𝓛 a ξ j with u | _ | z
    · have hs := variable_sub_constant_height_bound u.1 (t := -shift a u.1) (by simpa using nat_abs_shift_le_one a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [shifted_polynomial_coordinates]
    · exact ⟨1, ⟨by simp, by rw [← coefficient_height, coefficient_height_one]; exact Nat.one_le_two_pow⟩, by simp [shifted_polynomial_coordinates]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end w_arith.RelativeForm_1.PolynomialFamilies
