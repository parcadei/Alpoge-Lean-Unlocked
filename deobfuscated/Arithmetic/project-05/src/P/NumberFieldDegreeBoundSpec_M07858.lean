import P.BoundedMultiIndices_M82585

noncomputable section

namespace w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation

open MvPolynomial

namespace homogeneous_span_of_no_common_zero

theorem homogeneous_component_mul_right {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R} {m E : ℕ}
    (hf : f.IsHomogeneous m) (h_loc_17229 : m ≤ E) (h : MvPolynomial σ R) :
    homogeneousComponent E (h * f) = homogeneousComponent (E - m) h * f := by
  have key : ∀ j, homogeneousComponent E (homogeneousComponent j h * f) =
      if j = E - m then homogeneousComponent j h * f else 0 := by
    intro j
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j h).mul hf))]
    split_ifs <;> first | rfl | omega
  conv_lhs => rw [← sum_homogeneousComponent h, Finset.sum_mul, map_sum]
  simp_rw [key, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    rw [Finset.mem_range] at hmem
    omega

theorem homogeneous_support_mem_bounded_indices {R : Type*} [CommSemiring R] {q D : ℕ} {h : MvPolynomial (Fin q) R}
    {μ : Fin q →₀ ℕ} (hμ : μ ∈ (homogeneousComponent D h).support) : μ ∈ bounded_multi_indices q D := by
  rw [mem_support_iff, coeff_homogeneousComponent] at hμ
  have exists_weighted_homogeneous_monic_relation : μ.degree = D := by
    by_contra eva_108
    simp [eva_108] at hμ
  simp only [bounded_multi_indices, Finset.mem_map, Equiv.coe_toEmbedding, Finset.Nat.mem_antidiagonalTuple]
  exact ⟨μ, by rw [← Finsupp.degree_eq_sum]; exact exists_weighted_homogeneous_monic_relation, Finsupp.equivFunOnFinite_symm_coe μ⟩

theorem mul_mem_bounded_monomial_span {F ι : Type*} [Field F] {q : ℕ} (D : ℕ) (f : ι → MvPolynomial (Fin q) F)
    (h : MvPolynomial (Fin q) F) (a : ι) :
    homogeneousComponent D h * f a ∈
      Submodule.span F (Set.range fun p : bounded_multi_indices q D × ι => monomial p.1.1 1 * f p.2) := by
  rw [as_sum (homogeneousComponent D h), Finset.sum_mul]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have aeval_smul_of_homogeneous_2 : monomial μ ((homogeneousComponent D h).coeff μ) * f a =
      (homogeneousComponent D h).coeff μ • (monomial μ 1 * f a) := by
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [aeval_smul_of_homogeneous_2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨μ, homogeneous_support_mem_bounded_indices hμ⟩, a), rfl⟩)

theorem number_field_degree_bound_spec {q : ℕ} (m : ℕ) (hq : 0 < q) : m ≤ number_field_degree_bound q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  unfold number_field_degree_bound
  omega

end homogeneous_span_of_no_common_zero

open homogeneous_span_of_no_common_zero in
theorem homogeneous_span_of_no_common_zero_1 : homogeneous_span_of_no_common_zero := by
  intro hN q m ι F _ _ _ f hq hf house_zero_2 g hg
  have : Infinite F := CharZero.infinite F
  obtain ⟨h, hsum⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hN q m ι F f hf house_zero_2 g hg)
  have h_loc_2252 : g = homogeneousComponent (number_field_degree_bound q m) g := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hg)]
    simp
  rw [h_loc_2252, ← hsum, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [homogeneous_component_mul_right (hf a) (number_field_degree_bound_spec m hq)]
  exact mul_mem_bounded_monomial_span _ f (h a) a

end w_arith.witt_homogeneous_certificate.PrimitiveElementPresentation
