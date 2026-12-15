import P.TotalDegreePderivLeOfLeSucc_M02608

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3

open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

variable {s m : ℕ}

def relation_exponent_vector_1 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) : RelationTerm (fun _ : Fin s => m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v =>
    if h : v.1.2 = 0 then k v.1.1 else
      a (v.1.1, ⟨v.1.2 - 1, by have := v.2; simp only at this; omega⟩)

private theorem extended_exponent_zero (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) :
    relation_exponent_vector_1 a k ⟨(i, 0), Nat.succ_pos m⟩ = k i := by
  simp [relation_exponent_vector_1]

private theorem extended_exponent_succ (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) (j : Fin m) :
    relation_exponent_vector_1 a k ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩ = a (i, j) := by
  simp [relation_exponent_vector_1]

private theorem relation_exponent_vector_injective :
    Function.Injective fun x : (Fin s × Fin m →₀ ℕ) × (Fin s → ℕ) => relation_exponent_vector_1 x.1 x.2 := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  have hk : k = k' := funext fun i => by
    simpa only [extended_exponent_zero] using DFunLike.congr_fun h ⟨(i, 0), Nat.succ_pos m⟩
  have ha : a = a' := Finsupp.ext fun v => by
    simpa only [extended_exponent_succ] using
      DFunLike.congr_fun h ⟨(v.1, (v.2 : ℕ) + 1), Nat.succ_lt_succ v.2.isLt⟩
  rw [hk, ha]

private def relation_term_equiv (s m : ℕ) : Fin s × Fin (m + 1) ≃ RelationTerm (fun _ : Fin s => m + 1) where
  toFun x := ⟨(x.1, x.2), x.2.isLt⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem prod_split_initial {M : Type} [CommMonoid M] (φ : RelationTerm (fun _ : Fin s => m + 1) → M) :
    ∏ v, φ v = ∏ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ *
      ∏ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (relation_term_equiv s m).prod_comp, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_succ _

private theorem sum_coordinates_zero_succ {M : Type} [AddCommMonoid M] (φ : RelationTerm (fun _ : Fin s => m + 1) → M) :
    ∑ v, φ v = ∑ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ +
      ∑ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) :=
  prod_split_initial (M := Multiplicative M) φ

private theorem cast_coordinate_weight_eq_sum (p : ℕ) (i : Fin s) (a : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) a = ∑ j : Fin m, a (i, j) * p ^ ((j : ℕ) + 1) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [IntegralPolynomialModel.relation_coefficient, mul_ite]

private theorem weighted_degree_encoding_le (p : ℕ) [Fact p.Prime] (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) {d : ℕ}
    (hk : ∀ i, k i ≤ p ^ m) (ha : ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) a ≤ d * p ^ m) :
    finrank_adjoin_le_card_of_galois_labels p (1 : Fin s → ℝ) (relation_exponent_vector_1 a k) ≤ ((s * (d + 1) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : finrank_adjoin_le_card_of_galois_labels p (1 : Fin s → ℝ) (relation_exponent_vector_1 a k) =
      (∑ v, (relation_exponent_vector_1 a k v : ℝ) * (p : ℝ) ^ (v.1.2 + 1)) / (p : ℝ) ^ (m + 1) := by
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul, nsmul_eq_mul]
    ring
  rw [key, div_le_iff₀ (pow_pos hp _), sum_coordinates_zero_succ]
  simp only [extended_exponent_zero, extended_exponent_succ]
  calc ∑ i : Fin s, ((k i : ℝ) * (p : ℝ) ^ (0 + 1) +
        ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1))
      ≤ ∑ _i : Fin s, ((p : ℝ) ^ m * p + p * (d * (p : ℝ) ^ m)) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
        · rw [zero_add, pow_one]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i) hp.le
        · have hw : ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1) =
              p * (Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) a : ℝ) := by
            rw [cast_coordinate_weight_eq_sum]
            push_cast
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hw]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) hp.le
    _ = ((s * (d + 1) : ℕ) : ℝ) * (p : ℝ) ^ (m + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

variable (K : Type) [Field K]

def coefficient_assembly (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) :
    (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] Pol_101 K (fun _ : Fin s => m + 1) :=
  Fintype.linearCombination K fun x => monomial (relation_exponent_vector_1 x.1.1 fun i => (x.2 i : ℕ)) 1

def specialized_monomial_linear_map {R : Type} [CommRing R] [Algebra K R] (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    (ξ : Fin s → R) : (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] IntegralPolynomialModel.polynomial_coordinate_ring R s m :=
  Fintype.linearCombination K fun x => monomial x.1.1 (∏ i, ξ i ^ (x.2 i : ℕ))

private theorem coeff_encoded_polynomial_1 (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    (u : A × (Fin s → Fin (n + 1)) → K) (x : A × (Fin s → Fin (n + 1))) :
    (coefficient_assembly K A n u).coeff (relation_exponent_vector_1 x.1.1 fun i => (x.2 i : ℕ)) = u x := by
  rw [coefficient_assembly, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => ?_]
  · simp
  refine smul_eq_zero_of_right _ (ite_eq_right fun h => hy ?_)
  have h' := relation_exponent_vector_injective (a₁ := (y.1.1, fun i => (y.2 i : ℕ)))
    (a₂ := (x.1.1, fun i => (x.2 i : ℕ))) h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext (Subtype.ext h'.1) (funext fun i => Fin.ext (congr_fun h'.2 i))

theorem polynomial_of_coeffs_ne_zero (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    {u : A × (Fin s → Fin (n + 1)) → K} (hu : u ≠ 0) : coefficient_assembly K A n u ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
  intro h
  exact hx (by simpa [h] using (coeff_encoded_polynomial_1 K A n u x).symm)

theorem polynomial_of_coeffs_mem_filtration (p : ℕ) [Fact p.Prime] {A : Finset (Fin s × Fin m →₀ ℕ)} {d : ℕ}
    (hA : ∀ a ∈ A, ∀ i, Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) a ≤ d * p ^ m)
    (u : A × (Fin s → Fin (p ^ m + 1)) → K) :
    coefficient_assembly K A (p ^ m) u ∈ weight_filtration_1 p (fun _ : Fin s => m + 1) K 1 ((s * (d + 1) : ℕ) : ℝ) := by
  rw [coefficient_assembly, Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  rw [Set.mem_ofPred_eq, Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))]
  exact weighted_degree_encoding_le p _ _ (fun i => Nat.lt_succ_iff.1 (x.2 i).isLt) (hA _ x.1.2)

theorem witt_lift_eval (p : ℕ) [Fact p.Prime] {R A : Type} [CommRing R] [Algebra K R] [CommRing A]
    [Algebra K A] (B : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (ξ : Fin s → R) (f : R →ₐ[K] A)
    (x : Fin s → WittVector p A) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (u : B × (Fin s → Fin (n + 1)) → K) :
    ev K (fun _ : Fin s => m + 1) x (coefficient_assembly K B n u) =
      eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (specialized_monomial_linear_map K B n ξ u) := by
  rw [coefficient_assembly, specialized_monomial_linear_map, Fintype.linearCombination_apply, Fintype.linearCombination_apply,
    map_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, smul_monomial, eval₂_monomial, ev, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), prod_split_initial,
    Fintype.prod_prod_type, Finset.prod_mul_distrib]
  simp only [extended_exponent_zero, extended_exponent_succ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_prod,
    map_pow, ← hx, smul_mul_assoc]

theorem frame_coefficient_formula {R : Type} [CommRing R] [Algebra K R] {H : ℕ} (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1
    K R s H)
    (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {ξ : Fin s → R} (hξ : ∀ i, ξ i ∈ Φ.space 1)
    (u : A × (Fin s → Fin (n + 1)) → K) (b : Fin s × Fin m →₀ ℕ) :
    (specialized_monomial_linear_map K A n ξ u).coeff b ∈ Φ.space (s * n) ∧ (b ∉ A → (specialized_monomial_linear_map K A n ξ u).coeff b = 0) :=
        by
  rw [specialized_monomial_linear_map, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  refine ⟨Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_, fun hb => ?_⟩
  · split_ifs
    · refine Φ.mono ?_ (product_mem_graded_space Φ _ _ _ fun i _ => by simpa using pow_mem_growth_filtration Φ (hξ i) _)
      calc ∑ i, (x.2 i : ℕ) ≤ ∑ _i : Fin s, n :=
            Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (x.2 i).isLt
        _ = s * n := by simp
    · exact zero_mem _
  · refine Finset.sum_eq_zero fun x _ => ?_
    exact smul_eq_zero_of_right _ <|
      ite_eq_right fun h : (x.1 : Fin s × Fin m →₀ ℕ) = b => hb (h ▸ x.1.2)

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3
