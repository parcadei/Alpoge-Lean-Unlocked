module
public import P.JacobianSystem_M69832
public import P.ExistsSubstitutionDifference_M31310

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aeval_map_int_coefficients (P : WeightedGenerators g M) (F : MvPolynomial P.sta_100 ℤ) :
    aeval P.standard_monomial (map_int_coefficients ℚ F) = aeval P.standard_monomial F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [map_int_coefficients]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem exists_map_int_eq_pos_nat_mul_mv_polynomial {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem standard_monomial_relation_mem_span (P : WeightedGenerators g M) {m : ℕ}
    (f : Fin m → MvPolynomial P.sta_100 ℤ)
    (hlo_136 : ∀ F ∈ P.valuation_approximation_of_dedekind, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    {Q : MvPolynomial P.sta_100 ℚ} (hQ : aeval P.standard_monomial Q = 0) :
    Q ∈ Ideal.span (Set.range fun j => map_int_coefficients ℚ (f j)) := by
  obtain ⟨N, hN, z, hz⟩ := exists_map_int_eq_pos_nat_mul_mv_polynomial Q
  have hzI : z ∈ P.valuation_approximation_of_dedekind := by
    refine RingHom.mem_ker.mpr ?_
    rw [← aeval_map_int_coefficients, hz, map_mul, hQ, mul_zero]
  obtain ⟨n, hn, hnz⟩ := hlo_136 z hzI
  have hmem : map_int_coefficients ℚ (n • z) ∈ Ideal.span (Set.range fun j => map_int_coefficients ℚ (f j)) := by
    have h := Ideal.mem_map_of_mem (map_int_coefficients ℚ) hnz
    rw [Ideal.map_span, ← Set.range_comp] at h
    exact h
  have com_102 : map_int_coefficients ℚ (n • z) = C ((n : ℚ) * N) * Q := by
    rw [nsmul_eq_mul, map_mul, map_natCast, hz]
    simp only [map_mul, map_natCast]
    ring
  have eva_108 : (n : ℚ) * N ≠ 0 := by positivity
  have hQ' : Q = C (((n : ℚ) * N)⁻¹) * map_int_coefficients ℚ (n • z) := by
    rw [com_102, ← mul_assoc, ← C_mul, inv_mul_cancel₀ eva_108, C_1, one_mul]
  rw [hQ']
  exact Ideal.mul_mem_left _ _ hmem
def weighted_generator_transform (P : WeightedGenerators g M) {m : ℕ} (f : Fin m → MvPolynomial P.sta_100 ℤ)
    (σ₀ : Der_100 g 2 → Der_100 g M) : Ideal (MvPolynomial P.sta_100 ℚ) :=
  Ideal.span (Set.range fun o : Option (Fin m) =>
    o.elim (map_int_coefficients ℚ (characteristic_variable_polynomial (η := P.η) σ₀)) fun j => map_int_coefficients ℚ (f j))

theorem weighted_generator_level_change {P : WeightedGenerators g M} {m : ℕ} (f : Fin m → MvPolynomial P.sta_100 ℤ)
    (hf : ∀ j, f j ∈ P.valuation_approximation_of_dedekind) (hlo_136 : ∀ F ∈ P.valuation_approximation_of_dedekind, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : Der_100 g 2 → Der_100 g M) (n₂ : (Der_100 g 2 → Der_100 g M) → ℤ) :
    ConjugateTorusForms P σ₀ n₂ ↔ derivation_index_compatibility σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → derivation_index_compatibility σ) ∧
      (rank_reindex_matrix M σ₀).1 ≠ 0 ∧ polynomial_index_of_multiplicities M n₂ ≠ 0 ∧
        ∀ x, map_int_coefficients ℚ (derivation_exponent_polynomial (η := P.η) n₂) * x ∈ weighted_generator_transform P f σ₀ → x ∈ weighted_generator_transform P f σ₀ := by
  have h_loc_3608 : ∀ Q : MvPolynomial P.sta_100 ℚ, aeval P.standard_monomial Q ∈ P.ring := fun Q => by
    rw [WeightedGenerators.ring, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨Q, rfl⟩
  set ψ : MvPolynomial P.sta_100 ℚ →+* P.ring :=
    (aeval P.standard_monomial : MvPolynomial P.sta_100 ℚ →ₐ[ℚ] relative_polynomial g).toRingHom.codRestrict P.ring h_loc_3608 with h_loc_18013
  have h_loc_13641 : ∀ Q, (ψ Q : relative_polynomial g) = aeval P.standard_monomial Q := fun Q => rfl
  have hψs : Function.Surjective ψ := by
    intro y
    have hy : (y : relative_polynomial g) ∈ (aeval P.standard_monomial : MvPolynomial P.sta_100 ℚ →ₐ[ℚ] relative_polynomial g).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact y.2
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨Q, Subtype.ext hQ⟩
  have ht : (ψ (map_int_coefficients ℚ (characteristic_variable_polynomial (η := P.η) σ₀)) : relative_polynomial g) =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1 := by
    rw [h_loc_13641, aeval_map_int_coefficients, P.standard_monomial_eval_of_rank]
  have hc : (ψ (map_int_coefficients ℚ (derivation_exponent_polynomial (η := P.η) n₂)) : relative_polynomial g) =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) := by
    rw [h_loc_13641, aeval_map_int_coefficients, P.aeval_standard_monomial_transform]
  set t := map_int_coefficients ℚ (characteristic_variable_polynomial (η := P.η) σ₀) with h_arg_10601
  set c := map_int_coefficients ℚ (derivation_exponent_polynomial (η := P.η) n₂) with h_arg_12545
  set I := weighted_generator_transform P f σ₀ with h_arg_6165
  set J : Ideal P.ring := Ideal.span {ψ t} with h_loc_2352
  have h_mem_796 : t ∈ I := Ideal.subset_span ⟨none, rfl⟩
  have hKI : Ideal.span (Set.range fun j => map_int_coefficients ℚ (f j)) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨some j, rfl⟩)
  set π : MvPolynomial P.sta_100 ℚ →+* P.ring ⧸ J := (Ideal.Quotient.mk J).comp ψ with h_arg_5047
  have h_surj_33 : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hψs
  have hπ : ∀ x, π x = 0 ↔ x ∈ I := by
    intro x
    rw [h_arg_5047, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, h_loc_2352, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hψs y
      have h : aeval P.standard_monomial z * aeval P.standard_monomial t = aeval P.standard_monomial x := congrArg Subtype.val hy
      have exists_det_difference_representation : x - z * t ∈ Ideal.span (Set.range fun j => map_int_coefficients ℚ (f j)) := by
        refine standard_monomial_relation_mem_span P f hlo_136 ?_
        rw [map_sub, map_mul, h, sub_self]
      have hsum := I.add_mem (hKI exists_det_difference_representation) (I.mul_mem_left z h_mem_796)
      rwa [sub_add_cancel] at hsum
    · intro hx
      have hle : I ≤ J.comap ψ := Ideal.span_le.mpr (by
        rintro _ ⟨o, rfl⟩
        cases o with
        | none => exact Ideal.subset_span (Set.mem_singleton _)
        | some j =>
          have h0 : ψ (map_int_coefficients ℚ (f j)) = 0 :=
            Subtype.ext (by rw [h_loc_13641, aeval_map_int_coefficients]; exact RingHom.mem_ker.mp (hf j))
          show ψ (map_int_coefficients ℚ (f j)) ∈ J
          rw [h0]
          exact J.zero_mem)
      exact Ideal.mem_span_singleton'.mp (hle hx)
  have hreg : IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) ↔ ∀ x, c * x ∈ I → x ∈ I := by
    have h_loc_17325 : Ideal.Quotient.mk J (ψ c) = π c := rfl
    rw [h_loc_17325]
    constructor
    · intro h x hx
      rw [← hπ] at hx ⊢
      refine h (?_ : π c • π x = π c • 0)
      simp only [smul_eq_mul, mul_zero]
      rw [← map_mul, hx]
    · intro h
      refine fun a b hab => ?_
      obtain ⟨x, rfl⟩ := h_surj_33 a
      obtain ⟨y, rfl⟩ := h_surj_33 b
      simp only [smul_eq_mul] at hab
      rw [← map_mul, ← map_mul] at hab
      rw [← sub_eq_zero, ← map_sub, hπ]
      apply h
      rw [← hπ, mul_sub, map_sub, hab, sub_self]
  have szp_100 : (∀ x₁ x₂ : P.ring,
      (x₁ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1 →
      (x₂ : relative_polynomial g) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) ↔
        IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) := by
    constructor
    · intro h
      exact h _ _ ht hc
    · intro h x₁ x₂ h₁ h₂
      obtain rfl : x₁ = ψ t := Subtype.ext (h₁.trans ht.symm)
      obtain rfl : x₂ = ψ c := Subtype.ext (h₂.trans hc.symm)
      exact h
  unfold ConjugateTorusForms
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (szp_100.trans hreg))))

end w_arith.AbelianHeights_1.PolynomialRelations_11
