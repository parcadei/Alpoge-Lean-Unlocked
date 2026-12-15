module
public import P.PolynomialSpecializationObstruction_M32748

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial Corollaries_1.Curves_1 IntermediateField

namespace number_field_polynomial_degree_bound_1

theorem integral_projective_family_universal {k : Type} [Field k] (G : k[X][X]) (hpos : 0 < G.natDegree)
    (hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IntegralProjectiveFamily G t y := by
  set P := G.map (algebraMap k[X] (FractionRing k[X])) with hP
  have : Fact (Irreducible P) := ⟨hirr⟩
  set t : AdjoinRoot P := algebraMap (FractionRing k[X]) (AdjoinRoot P) (algebraMap k[X] _ X) with ht
  have h_loc_21108 : ∀ p : k[X], aeval t p =
      algebraMap (FractionRing k[X]) (AdjoinRoot P) (algebraMap k[X] (FractionRing k[X]) p) := by
    intro p
    rw [ht, aeval_algebraMap_apply, aeval_algebraMap_apply, aeval_X_left_apply]
  have hinj : Function.Injective
      (fun p : k[X] => algebraMap (FractionRing k[X]) (AdjoinRoot P) (algebraMap k[X] (FractionRing k[X]) p)) :=
    (algebraMap (FractionRing k[X]) (AdjoinRoot P)).injective.comp (IsFractionRing.injective k[X] _)
  have hmem : ∀ l : FractionRing k[X], algebraMap (FractionRing k[X]) (AdjoinRoot P) l ∈ k⟮t⟯ := by
    intro l
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective k[X] l
    rw [map_div₀, ← h_loc_21108, ← h_loc_21108]
    exact div_mem (algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k t))
      (algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k t))
  refine ⟨AdjoinRoot P, inferInstance, inferInstance, t, AdjoinRoot.root P, ?_, ?_, ?_, hpos, ?_⟩
  · rintro ⟨p, hp, h0⟩
    rw [h_loc_21108] at h0
    exact hp (hinj (by simpa using h0))
  · rw [eq_top_iff]
    rintro x -
    induction x using AdjoinRoot.induction_on with
    | ih q =>
    rw [← AdjoinRoot.aeval_eq]
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n l =>
      rw [aeval_monomial]
      refine mul_mem (adjoin.mono _ _ _ (by simp) (hmem l)) (pow_mem (subset_adjoin _ _ (by simp)) n)
  · have h : (aeval t : k[X] →ₐ[k] AdjoinRoot P).toRingHom =
        (algebraMap (FractionRing k[X]) (AdjoinRoot P)).comp (algebraMap k[X] (FractionRing k[X])) :=
      RingHom.ext h_loc_21108
    rw [h, ← eval₂_map, ← hP]
    exact AdjoinRoot.eval₂_root P
  · have hP0 : P ≠ 0 := hirr.ne_zero
    have h1 : P.natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (IsFractionRing.injective k[X] _) G
    have h2 : Module.finrank (FractionRing k[X]) (AdjoinRoot P) = P.natDegree := by
      rw [(AdjoinRoot.powerBasis hP0).finrank, AdjoinRoot.powerBasis_dim]
    have hle : k⟮t⟯ ≤ (IsScalarTower.toAlgHom k (FractionRing k[X]) (AdjoinRoot P)).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨algebraMap k[X] _ X, rfl⟩
    let i : FractionRing k[X] →+* k⟮t⟯ := (algebraMap (FractionRing k[X]) (AdjoinRoot P)).codRestrict k⟮t⟯ hmem
    have hi : Function.Bijective i := by
      refine ⟨fun a b hab => (algebraMap (FractionRing k[X]) (AdjoinRoot P)).injective
        (congrArg Subtype.val hab), ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨l, rfl⟩ := hle hx
      exact ⟨l, rfl⟩
    rw [← h1, ← h2]
    exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective i hi) (RingEquiv.refl _) rfl


theorem exists_multiplier_lifting_polynomial {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (M : Submonoid R)
    (hS : ∀ s : S, ∃ m ∈ M, i m * s ∈ Set.range i) (p : S[X]) :
    ∃ m ∈ M, C (i m) * p ∈ lifts i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, hpa⟩ := hp
    obtain ⟨b, hb, hqb⟩ := hq
    refine ⟨a * b, M.mul_mem ha hb, ?_⟩
    have h : C (i (a * b)) * (p + q) = C (i b) * (C (i a) * p) + C (i a) * (C (i b) * q) := by
      simp only [map_mul]; ring
    rw [h]
    exact add_mem (mul_mem (C_mem_lifts i b) hpa) (mul_mem (C_mem_lifts i a) hqb)
  | monomial n s =>
    obtain ⟨m, hm, hs⟩ := hS s
    exact ⟨m, hm, by rw [C_mul_monomial]; exact monomial_mem_lifts n hs⟩

variable (R : Type) [CommRing R]

def polynomial_fraction_map_1 : R[X] →+* FractionRing (FractionRing R)[X] :=
  (algebraMap (FractionRing R)[X] (FractionRing (FractionRing R)[X])).comp
    (mapRingHom (algebraMap R (FractionRing R)))

theorem canonical_ring_map_injective : Function.Injective (polynomial_fraction_map_1 R) := by
  rw [polynomial_fraction_map_1, RingHom.coe_comp, coe_mapRingHom]
  exact (IsFractionRing.injective _ _).comp (map_injective _ (IsFractionRing.injective R _))

theorem exists_regular_denominator_1 [IsDomain R] (l : FractionRing (FractionRing R)[X]) :
    ∃ m ∈ nonZeroDivisors R[X], polynomial_fraction_map_1 R m * l ∈ Set.range (polynomial_fraction_map_1 R) := by
  have hR : ∀ s : FractionRing R, ∃ m ∈ nonZeroDivisors R,
      algebraMap R _ m * s ∈ Set.range (algebraMap R (FractionRing R)) := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) s
    exact ⟨b, b.2, a, by rw [mul_comm]; exact hab.symm⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (FractionRing R)[X]) l
  obtain ⟨a, ha, hx⟩ := exists_multiplier_lifting_polynomial _ _ hR x
  obtain ⟨b, hb, hy⟩ := exists_multiplier_lifting_polynomial _ _ hR (y : (FractionRing R)[X])
  obtain ⟨x', hx'⟩ := (mem_lifts _).1 hx
  obtain ⟨y', hy'⟩ := (mem_lifts _).1 hy
  have hy0 : y' ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hy'
    exact hy'.elim (fun h => nonZeroDivisors.ne_zero hb (by simpa using h))
      (nonZeroDivisors.ne_zero y.2)
  refine ⟨C a * y', mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (C_ne_zero.2 (nonZeroDivisors.ne_zero ha)) hy0),
    C b * x', ?_⟩
  simp only [polynomial_fraction_map_1, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, hx', hy', map_mul]
  linear_combination (-algebraMap (FractionRing R)[X] (FractionRing (FractionRing R)[X]) (C (algebraMap R _ a)) *
    algebraMap (FractionRing R)[X] (FractionRing (FractionRing R)[X]) (C (algebraMap R _ b))) * hxy

theorem exists_scaled_factorization [IsDomain R] (G : R[X][X]) (hpos : 0 < G.natDegree)
    (hirr : ¬ Irreducible (G.map (polynomial_fraction_map_1 R))) :
    ∃ (A B : R[X][X]) (d : R[X]), d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * G := by
  have hinj := canonical_ring_map_injective R
  have exists_weighted_homogeneous_monic_relation : (G.map (polynomial_fraction_map_1 R)).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hunit : ¬ IsUnit (G.map (polynomial_fraction_map_1 R)) := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at exists_weighted_homogeneous_monic_relation; omega
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, G.map (polynomial_fraction_map_1 R) = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hunit
  have hP0 : G.map (polynomial_fraction_map_1 R) ≠ 0 := fun h => by rw [h, natDegree_zero] at exists_weighted_homogeneous_monic_relation; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, zero_mul])
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, mul_zero])
  obtain ⟨α, hα, hA⟩ := exists_multiplier_lifting_polynomial _ _ (exists_regular_denominator_1 R) a
  obtain ⟨β, hβ, hB⟩ := exists_multiplier_lifting_polynomial _ _ (exists_regular_denominator_1 R) b
  obtain ⟨A, hA⟩ := (mem_lifts _).1 hA
  obtain ⟨B, hB⟩ := (mem_lifts _).1 hB
  have h_loc_5107 : A.natDegree = a.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj A, hA,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hα))]
  have h_loc_9944 : B.natDegree = b.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj B, hB,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hβ))]
  refine ⟨A, B, α * β, mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ),
    h_loc_5107 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha0 ha),
    h_loc_9944 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit analytic_polynomial_condition_of_special_linear hb), ?_⟩
  apply map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, hA, hB, Polynomial.map_C, hab, map_mul, C_mul]
  ring

def quotient_bivariate_polynomial {n : ℕ} (℘ : Ideal (coefficient_index_type n)) : (coefficient_index_type n ⧸ ℘)[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    C (C (Ideal.Quotient.mk ℘ (MvPolynomial.X p))) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

theorem specialization_eq_sum_monomials_1 {n : ℕ} (℘ : Ideal (coefficient_index_type n)) {S : Type} [CommRing S] (ψ : coefficient_index_type n ⧸ ℘ →+* S) :
    (quotient_bivariate_polynomial ℘).map (mapRingHom ψ) = ∑ p : Fin (n + 1) × Fin (n + 1),
      C (C (ψ (Ideal.Quotient.mk ℘ (MvPolynomial.X p)))) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) := by
  simp [quotient_bivariate_polynomial, Polynomial.map_sum]

theorem polynomial_map_to_prime_local_ring {n : ℕ} (℘ : Ideal (coefficient_index_type n)) [℘.IsPrime] :
    prime_local_polynomial ℘ = (quotient_bivariate_polynomial ℘).map (mapRingHom (algebraMap (coefficient_index_type n ⧸ ℘) (prime_local_ring ℘))) := by
  rw [specialization_eq_sum_monomials_1]; rfl

theorem sum_indexed_monomials_eq {F : Type} [Field F] {n : ℕ} {G : F[X][X]} (hG : DegreeLe_1 G n) :
    ∑ p : Fin (n + 1) × Fin (n + 1), C (C (indexed_coefficients n G p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) = G := by
  have hsum : ∀ {S : Type} [Semiring S] (q : S[X]), q.natDegree ≤ n →
      q = ∑ i : Fin (n + 1), C (q.coeff i) * X ^ (i : ℕ) := fun q hq => by
    rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i)]
    exact as_sum_range_C_mul_X_pow' q (Nat.lt_succ_of_le hq)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [hsum G hG.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [hsum (G.coeff j) (hG.2 j), map_sum, Finset.sum_mul]
  simp only [indexed_coefficients, C_mul]

theorem exists_specialization_avoiding_zero {F : Type} [Field F] [CharZero F] {n : ℕ} {℘ : Ideal (coefficient_index_type n)}
    {f : coefficient_index_type n} {G : F[X][X]} (hG : DegreeLe_1 G n) (h : polynomial_index_relation ℘ f (indexed_coefficients n G)) :
    ∃ φ : coefficient_index_type n ⧸ ℘ →+* F, φ (Ideal.Quotient.mk ℘ f) ≠ 0 ∧ (quotient_bivariate_polynomial ℘).map (mapRingHom φ) = G := by
  refine ⟨Ideal.Quotient.lift ℘ (MvPolynomial.aeval (indexed_coefficients n G)).toRingHom h.1, ?_, ?_⟩
  · simpa using h.2
  · rw [specialization_eq_sum_monomials_1]
    simpa using sum_indexed_monomials_eq hG

theorem finrank_le_degree_of_relation {F K : Type} [Field F] [Field K] [Algebra F K] {G H : F[X][X]} {t y : K}
    (hG : IntegralProjectiveFamily G t y) (hH : H ≠ 0) (scaled_root_bound : H.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0) :
    Module.finrank F⟮t⟯ K ≤ H.natDegree := by
  let g : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hg : ∀ p : F[X], algebraMap F⟮t⟯ K (g p) = aeval t p := fun p => by
    simp only [g, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hginj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun p hp => ?_
    by_contra hp0
    exact hG.transcendental ⟨p, hp0, by rw [← hg, hp, map_zero]⟩
  have h_ne_zero_368 : H.map g ≠ 0 := (Polynomial.map_ne_zero_iff hginj).2 hH
  have hQ : aeval y (H.map g) = 0 := by
    rw [aeval_def, eval₂_map]
    convert scaled_root_bound using 2
    exact RingHom.ext hg
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hG.adjoin_eq
  have hint : IsIntegral F⟮t⟯ y := IsAlgebraic.isIntegral ⟨H.map g, h_ne_zero_368, hQ⟩
  have hfin := adjoin.finrank hint
  rw [htop, finrank_top'] at hfin
  rw [hfin, ← natDegree_map_eq_of_injective hginj H]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ h_ne_zero_368 hQ)

theorem specialization_degree_of_leading_coeff_ne_zero {R F K : Type} [CommRing R] [Field F] [Field K] [Algebra F K] (φ : R →+* F)
    {Q A B : R[X][X]} {d : R[X]} (hAB : A * B = C d * Q) (hA : 0 < A.natDegree) (hB : 0 < B.natDegree)
    (hd : φ d.leadingCoeff ≠ 0) (h_loc_10252 : φ A.leadingCoeff.leadingCoeff ≠ 0)
    (hle_127 : φ B.leadingCoeff.leadingCoeff ≠ 0) (t y : K) :
    ¬ IntegralProjectiveFamily (Q.map (mapRingHom φ)) t y := by
  intro hG
  have eva_108 : ∀ p : R[X], φ p.leadingCoeff ≠ 0 → p.map φ ≠ 0 := fun p hp h0 => hp (by
    rw [leadingCoeff, ← coeff_map, h0, coeff_zero])
  have h_loc_5107 := natDegree_map_of_leadingCoeff_ne_zero (mapRingHom φ) (eva_108 _ h_loc_10252)
  have h_loc_9944 := natDegree_map_of_leadingCoeff_ne_zero (mapRingHom φ) (eva_108 _ hle_127)
  have h_ne_zero_861 : A.map (mapRingHom φ) ≠ 0 := ne_zero_of_natDegree_gt (h_loc_5107 ▸ hA)
  have hB0 : B.map (mapRingHom φ) ≠ 0 := ne_zero_of_natDegree_gt (h_loc_9944 ▸ hB)
  have is_unit_of_matrix_base_change : A.map (mapRingHom φ) * B.map (mapRingHom φ) = C (d.map φ) * Q.map (mapRingHom φ) := by
    rw [← Polynomial.map_mul, hAB, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom]
  have exists_weighted_homogeneous_monic_relation : (Q.map (mapRingHom φ)).natDegree = A.natDegree + B.natDegree := by
    rw [← natDegree_C_mul (eva_108 _ hd), ← is_unit_of_matrix_base_change, natDegree_mul h_ne_zero_861 hB0, h_loc_5107, h_loc_9944]
  have scaled_root_bound := congrArg (eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) is_unit_of_matrix_base_change
  rw [eval₂_mul, eval₂_mul, hG.root, mul_zero, mul_eq_zero] at scaled_root_bound
  have hfin := hG.natDegree_eq
  rcases scaled_root_bound with h | h
  · have := finrank_le_degree_of_relation hG h_ne_zero_861 h
    omega
  · have := finrank_le_degree_of_relation hG hB0 h
    omega

theorem quotient_specialization_factorization {n : ℕ} (℘ : Ideal (coefficient_index_type n)) [℘.IsPrime]
    (hno : ¬ ∃ (K : Type) (_ : Field K) (_ : Algebra (prime_local_ring ℘) K) (t y : K), IntegralProjectiveFamily (prime_local_polynomial ℘) t y) :
    (quotient_bivariate_polynomial ℘).natDegree = 0 ∨ ∃ (A B : (coefficient_index_type n ⧸ ℘)[X][X]) (d : (coefficient_index_type n ⧸ ℘)[X]),
      d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * quotient_bivariate_polynomial ℘ := by
  rcases Nat.eq_zero_or_pos (quotient_bivariate_polynomial ℘).natDegree with h0 | hpos
  · exact Or.inl h0
  refine Or.inr (exists_scaled_factorization _ _ hpos fun hirr => hno ?_)
  have exists_weighted_homogeneous_monic_relation : 0 < (prime_local_polynomial ℘).natDegree := by
    rw [polynomial_map_to_prime_local_ring, natDegree_map_eq_of_injective (map_injective _ (IsFractionRing.injective _ _))]
    exact hpos
  refine integral_projective_family_universal _ exists_weighted_homogeneous_monic_relation ?_
  rw [polynomial_map_to_prime_local_ring, Polynomial.map_map]
  exact hirr

end number_field_polynomial_degree_bound_1

open number_field_polynomial_degree_bound_1 in
theorem polynomial_degree_bound_holds_1 : number_field_polynomial_degree_bound_1 := by
  intro n ℘ _ hno
  rcases quotient_specialization_factorization ℘ hno with h0 | ⟨A, B, d, hd, hA, hB, hAB⟩
  · refine ⟨1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).2 h), ?_⟩
    intro F _ _ K _ _ G t y hG hle hst
    obtain ⟨φ, -, hφ⟩ := exists_specialization_avoiding_zero hle hst
    have h_le_5681 := natDegree_map_le (f := mapRingHom φ) (p := quotient_bivariate_polynomial ℘)
    rw [hφ, h0] at h_le_5681
    exact absurd hG.natDegree_pos (by omega)
  · have h_loc_10252 : A.leadingCoeff.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hA))
    have hle_127 : B.leadingCoeff.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hB))
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective
      (d.leadingCoeff * A.leadingCoeff.leadingCoeff * B.leadingCoeff.leadingCoeff)
    refine ⟨f, fun h => ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, hf] at h
      exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hd) h_loc_10252) hle_127 h
    · intro F _ _ K _ _ G t y hG hle hst
      obtain ⟨φ, h_ne_zero_347, hφ⟩ := exists_specialization_avoiding_zero hle hst
      rw [hf, map_mul, map_mul] at h_ne_zero_347
      rw [← hφ] at hG
      exact specialization_degree_of_leading_coeff_ne_zero φ hAB hA hB (left_ne_zero_of_mul (left_ne_zero_of_mul h_ne_zero_347))
        (right_ne_zero_of_mul (left_ne_zero_of_mul h_ne_zero_347)) (right_ne_zero_of_mul h_ne_zero_347) t y hG
end w_arith.tower_pairing_criterion
