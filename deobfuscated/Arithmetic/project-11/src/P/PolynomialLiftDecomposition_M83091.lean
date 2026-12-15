import P.ExistsCoeffsMulCoordinate_M51532

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial Module

section
variable {K : Type} [Field K]

private def polynomial_coefficient_map (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

private theorem polynomial_coefficient_map_apply (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    polynomial_coefficient_map G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [polynomial_coefficient_map]

private def polynomial_lift_step (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (polynomial_coefficient_map G E i x)

private def iterated_polynomial_reduction (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

private theorem polynomial_lift_decomposition {G : K[X][X]} (hG : G.Monic) {N : ℕ}
    (hN : G.natDegree = N) (lie_103 : N ≠ 0) (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * iterated_polynomial_reduction G E N x + polynomial_lift_step G E N x := by
  have continuous_matrix_eq : G ≠ 1 := by
    rintro rfl
    exact lie_103 (by simpa using hN.symm)
  have h : x %ₘ G = C E * iterated_polynomial_reduction G E N x + polynomial_lift_step G E N x := by
    rw [as_sum_range' (x %ₘ G) N (hN ▸ natDegree_modByMonic_lt x hG continuous_matrix_eq), iterated_polynomial_reduction, polynomial_lift_step,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polynomial_coefficient_map_apply, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div]
  linear_combination -(modByMonic_add_div x G) + h

private theorem polynomial_lift_step_coeff (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (polynomial_lift_step G E N x).coeff i = if i < N then polynomial_coefficient_map G E i x else 0 := by
  simp [polynomial_lift_step, coeff_monomial]

private def bivariate_of_coefficients_1 (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N,
    ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

private theorem assemble_polynomial_eq_sum_monomials (N M : ℕ) (v : Fin N → degreeLT K M) :
    bivariate_of_coefficients_1 N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [bivariate_of_coefficients_1, LinearMap.sum_apply]

private def quotient_evaluation_linear_map (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq',
        RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h,
      Ideal.Quotient.mk_algebraMap]

private theorem adjoin_root_quotient_apply (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    quotient_evaluation_linear_map G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

private theorem exists_common_kernel_vector_of_rank_gt {ι D Q : Type} [Fintype ι] [AddCommGroup D]
    [Module K D] [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K)
    (φ : D →ₗ[K] Q) (h : Fintype.card ι < finrank K (LinearMap.range φ)) :
    ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := fun v wed_100 => by
    rw [LinearMap.mem_ker] at wed_100 ⊢
    by_contra eva_108
    exact hcon ⟨v, fun j => by simpa using congrFun wed_100 j, eva_108⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

private theorem nat_degree_le_of_top_coeff_zero {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

private theorem card_paired_triangular_indices (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring

private theorem ideal_degree_sum_lt_mul_two_mul_add_one {p a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hp : 12 * a * N ^ 2 < p) :
    2 * (N * (ideal_degree_bound_2 p N + 2 * a * N)) + N * (2 * p) + a * (N * (N - 1)) <
      p * (2 * N + 1) := by
  have hk : ideal_degree_bound_2 p N * (4 * N) + 1 ≤ p + 4 * N := by
    have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
    unfold ideal_degree_bound_2
    omega
  have hT : a * (N * (N - 1)) ≤ a * (N * N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h_le_7697 : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
  have hp' : 12 * (a * (N * N)) < p := by nlinarith
  nlinarith

end

theorem prime_cutoff_bound_polynomials {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : MonicDegreeHypotheses p a N G b c Δ) (hp : 12 * a * N ^ 2 < p) :
    ∃ q qs definable_chart_fiber_condition R R' : K[X][X], prime_cutoff_bound p G b c Δ q qs definable_chart_fiber_condition R R' ∧
      polynomial_congruence_condition_2 p a N ((ideal_degree_bound_2 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G
        ∣ R' := by
  have lie_103 : N ≠ 0 := by have := hA.two_le; omega
  have hδ : 0 < p * (a * N * (N - 1)) := Nat.mul_pos (Fact.out : p.Prime).pos
    (Nat.mul_pos (Nat.mul_pos hA.one_le (by omega)) (by have := hA.two_le; omega))
  have h_ne_zero_829 : Δ ≠ 0 := by
    rintro rfl
    have h := hA.nat_degree_delta
    rw [natDegree_zero] at h
    exact hδ.ne' (by rw [← h, mul_zero])
  set E := Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹ with hE
  set w := (leadingCoeff (Δ ^ p))⁻¹
  have h_loc_3361 : E.Monic := monic_mul_leadingCoeff_inv (pow_ne_zero _ h_ne_zero_829)
  have hM : E.natDegree = p * (a * N * (N - 1)) := by
    rw [hE, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ h_ne_zero_829))),
      natDegree_pow, hA.nat_degree_delta]
  have number_field_polynomial_4 : E ≠ 1 := by
    rintro h
    rw [h, natDegree_one] at hM
    exact hδ.ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      hA.irreducible)
  have h_loc_3592 : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.dvd_const_sub_mul_derivative
  have analytic_polynomial_condition_of_special_linear : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, h_loc_3592, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 h_ne_zero_829)
    rw [natDegree_C, hA.natDegree_eq] at h2
    exact lie_103 (Nat.le_zero.1 h2)
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := fun z => by
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [hE, map_mul, map_pow, h_loc_3592]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, polynomial_coefficient_map G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, polynomial_coefficient_map_apply, ← degree_eq_natDegree h_loc_3361.ne_zero]
    exact degree_modByMonic_lt _ h_loc_3361
  have hlt : ∀ i x, (polynomial_coefficient_map G E i x).natDegree < E.natDegree := fun i x => by
    rw [polynomial_coefficient_map_apply]
    exact natDegree_modByMonic_lt _ h_loc_3361 number_field_polynomial_4
  set S := bivariate_of_coefficients_1 N E.natDegree (K := K)
  have hsurj : LinearMap.range ((quotient_evaluation_linear_map G I).comp S) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨polynomial_coefficient_map G E i x, hmem i x⟩, ?_⟩
    have h1 : S (fun i => ⟨polynomial_coefficient_map G E i x, hmem i x⟩) = polynomial_lift_step G E N x := by
      rw [assemble_polynomial_eq_sum_monomials, polynomial_lift_step]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (polynomial_coefficient_map G E i x)) N
    have hx := polynomial_lift_decomposition hA.monic hA.natDegree_eq lie_103 E x
    rw [LinearMap.comp_apply, h1, adjoin_root_quotient_apply, Ideal.Quotient.eq, ← map_sub,
      show polynomial_lift_step G E N x - x = -(C E * iterated_polynomial_reduction G E N x) - G * (x /ₘ G) by
        linear_combination -hx,
      map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  set φ := (LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (differentiate_coefficients G ^ p)))).comp
    ((quotient_evaluation_linear_map G I).comp S)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range φ) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact disjoint_coordinate_field_criterion K p a N G b c Δ hA hp
  set k := ideal_degree_bound_2 p N + 2 * a * N
  set h_loc_15835 := fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
    ((polynomial_coefficient_map G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp S))
  set h_loc_17773 := fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) =>
    (lcoeff K (E.natDegree - 1 - j.2)).comp
      ((polynomial_coefficient_map G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * differentiate_coefficients G ^ p))).comp S))
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕
      (Σ i : Fin N, Fin (k + 2 * p + a * i))) < p * (2 * N + 1) := by
    rw [card_paired_triangular_indices]
    exact ideal_degree_sum_lt_mul_two_mul_add_one hA.one_le hA.two_le hp
  obtain ⟨v, wed_100, hφ⟩ :=
    exists_common_kernel_vector_of_rank_gt (Sum.elim h_loc_15835 h_loc_17773) φ (hcard.trans_le hrank)
  set qs := S v
  have h_loc_5266 : ∀ i (hi : i < N), ∀ m < k + a * i,
      (polynomial_coefficient_map G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => wed_100 (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have h_loc_5510 : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (polynomial_coefficient_map G E i (-(b ^ p * differentiate_coefficients G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => wed_100 (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hx1 := polynomial_lift_decomposition hA.monic hA.natDegree_eq lie_103 E (-(b ^ p * c) * qs)
  have hx2 := polynomial_lift_decomposition hA.monic hA.natDegree_eq lie_103 E
    (-(b ^ p * differentiate_coefficients G ^ p) * qs)
  have h_loc_9554 : C E = C (Δ ^ p) * C (C w) := by rw [hE, map_mul]
  rw [h_loc_9554] at hx1 hx2
  set definable_chart_fiber_condition := -(C (C w) * iterated_polynomial_reduction G E N (-(b ^ p * differentiate_coefficients G ^ p) * qs))
  set R' := polynomial_lift_step G E N (-(b ^ p * differentiate_coefficients G ^ p) * qs)
  have h_loc_15120 : G ∣ C (Δ ^ p) * definable_chart_fiber_condition - b ^ p * differentiate_coefficients G ^ p * qs - R' :=
    ⟨(-(b ^ p * differentiate_coefficients G ^ p) * qs) /ₘ G, by linear_combination hx2⟩
  have h_loc_17619 : ∀ (x : K[X][X]) (j : ℕ),
      (∀ i (hi : i < N), ∀ m < k + j + a * i,
        (polynomial_coefficient_map G E i x).coeff (E.natDegree - 1 - m) = 0) →
      iterated_polynomial_condition_1 a ((p * (a * N * (N - 1)) : ℕ) - (k : ℤ) - j) (polynomial_lift_step G E N x) := by
    intro x j hc i hi
    rw [polynomial_lift_step_coeff] at hi ⊢
    split_ifs at hi ⊢ with nonnegative_scale_3
    · have h := nat_degree_le_of_top_coeff_zero (hlt _ _) (hc i nonnegative_scale_3) hi
      rw [hM] at h
      have h' : ((polynomial_coefficient_map G E i x).natDegree + (k + j + a * i) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    · exact absurd rfl hi
  refine ⟨-(C (C w) * iterated_polynomial_reduction G E N (-(b ^ p * c) * qs)), qs, definable_chart_fiber_condition,
    polynomial_lift_step G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, h_loc_15120⟩,
    ⟨by simpa using h_loc_17619 _ 0 (by simpa using h_loc_5266),
      by simpa [R'] using h_loc_17619 _ (2 * p) h_loc_5510⟩, ?_⟩
  intro hdvd
  apply hφ
  have h4 := AdjoinRoot.mk_eq_mk.mpr (by simpa using dvd_add h_loc_15120 hdvd :
    G ∣ C (Δ ^ p) * definable_chart_fiber_condition - b ^ p * differentiate_coefficients G ^ p * qs)
  have h5 : AdjoinRoot.mk G (differentiate_coefficients G ^ p * qs) =
      AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G definable_chart_fiber_condition := by
    apply mul_left_cancel₀ (pow_ne_zero p analytic_polynomial_condition_of_special_linear)
    simp only [map_mul, map_pow, h_loc_3592] at h4 ⊢
    linear_combination -h4
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, adjoin_root_quotient_apply]
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end ExplicitBounds_1.Curves_1
