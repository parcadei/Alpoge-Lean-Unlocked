module
public import P.ExistsMonicPolynomialRelation_M14220
public import P.LinearIndependentComplexOfAdjoin_M31816
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private def bounded_polynomial_subspace (g M D : ℕ) : Submodule ℂ (polynomial_index_space_1 g) :=
  Submodule.span ℂ {F | F ∈ rational_polynomial_subalgebra g M ∧ ∃ e < D, period_degree_condition e F}

private theorem bounded_polynomial_subspace_mono {M A B : ℕ} (h : A ≤ B) : bounded_polynomial_subspace g M A ≤ bounded_polynomial_subspace g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem mem_bounded_subspace_of_degree_lt {M D e : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ rational_polynomial_subalgebra g M)
    (hd : period_degree_condition e F) (he : e < D) : F ∈ bounded_polynomial_subspace g M D :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem bounded_polynomial_subspace_zero (g M : ℕ) : bounded_polynomial_subspace g M 0 = ⊥ := by
  rw [bounded_polynomial_subspace, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem bounded_polynomial_subspace_succ (g M D : ℕ) : bounded_polynomial_subspace g M (D + 1) = bounded_polynomial_subspace g M D ⊔ bounded_monomial_span g M D := by
  rw [bounded_polynomial_subspace, bounded_polynomial_subspace, bounded_monomial_span, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one D), hd⟩
    · exact ⟨hF, D, Nat.lt_add_one D, hd⟩

private theorem bounded_polynomial_subspace_finrank_le {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (bounded_monomial_span g M d) ∧
      Module.finrank ℂ (bounded_monomial_span g M d) ≤ C * (d + 1) ^ n) (D : ℕ) :
    FiniteDimensional ℂ (bounded_polynomial_subspace g M D) ∧ Module.finrank ℂ (bounded_polynomial_subspace g M D) ≤ D * (C * D ^ n) := by
  induction D with
  | zero =>
    rw [bounded_polynomial_subspace_zero]
    exact ⟨inferInstance, by simp⟩
  | succ D ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨h_loc_13710, hle'⟩ := hC D
    rw [bounded_polynomial_subspace_succ]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : D ^ n ≤ (D + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ D) n
    calc Module.finrank ℂ (bounded_polynomial_subspace g M D) + Module.finrank ℂ (bounded_monomial_span g M D)
        ≤ D * (C * D ^ n) + C * (D + 1) ^ n := add_le_add hle hle'
      _ ≤ D * (C * (D + 1) ^ n) + C * (D + 1) ^ n := by gcongr
      _ = (D + 1) * (C * (D + 1) ^ n) := by ring

private theorem mul_mem_bounded_polynomial_subspace {M A B : ℕ} {F G : polynomial_index_space_1 g} (hF : F ∈ bounded_polynomial_subspace g M A)
    (hG : G ∈ bounded_polynomial_subspace g M B) : F * G ∈ bounded_polynomial_subspace g M (A + B) := by
  have h : bounded_polynomial_subspace g M A * bounded_polynomial_subspace g M B ≤ bounded_polynomial_subspace g M (A + B) := by
    rw [bounded_polynomial_subspace, bounded_polynomial_subspace, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', lie_bracket_eq_zero_of_ne, hd'⟩, rfl⟩
    exact mem_bounded_subspace_of_degree_lt (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem one_mem_bounded_polynomial_subspace (g M : ℕ) : (1 : polynomial_index_space_1 g) ∈ bounded_polynomial_subspace g M 1 :=
  mem_bounded_subspace_of_degree_lt (one_mem _) (by simpa using constant_has_degree_zero (g := g) 1) Nat.zero_lt_one

private theorem pow_mem_bounded_polynomial_subspace {M D : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ bounded_polynomial_subspace g M D) (a : ℕ) :
    F ^ a ∈ bounded_polynomial_subspace g M (D * a + 1) := by
  induction a with
  | zero => simpa using one_mem_bounded_polynomial_subspace g M
  | succ a ih =>
    rw [pow_succ]
    have h := mul_mem_bounded_polynomial_subspace ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem exists_degree_of_mem_period_subalgebra {M : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ bounded_period_subalgebra g M) :
    ∃ D, F ∈ bounded_polynomial_subspace g M D := by
  rw [bounded_period_subalgebra] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨D, G, hG, rfl⟩ := finite_level_condition_holds g M F hF
    exact ⟨D, Submodule.sum_mem _ fun d hd => mem_bounded_subspace_of_degree_lt (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_bounded_polynomial_subspace g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (bounded_polynomial_subspace_mono (Nat.le_add_right A B) hA)
      (bounded_polynomial_subspace_mono (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, mul_mem_bounded_polynomial_subspace hA hB⟩

private theorem coordinate_mem_bounded_polynomial_subspace {M : ℕ} (N : IndependentRationalCombinations g M) (i : polynomial_grid g) :
    N.gram_form_eq_quadratic_of_sum i ∈ bounded_polynomial_subspace g M 2 :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (mem_bounded_subspace_of_degree_lt (derivation_matrix_mem M a) (theta_constant_period_degree M a) one_lt_two)

private theorem prod_pow_mem_bounded_subspace {M : ℕ} (N : IndependentRationalCombinations g M) (k : ℕ)
    (f : polynomial_grid g → Fin (k + 1)) :
    ∏ i, N.gram_form_eq_quadratic_of_sum i ^ (f i : ℕ) ∈ bounded_polynomial_subspace g M (Fintype.card (polynomial_grid g) * (2 * k + 1) + 1) := by
  classical
  have key : ∀ s : Finset (polynomial_grid g),
      ∏ i ∈ s, N.gram_form_eq_quadratic_of_sum i ^ (f i : ℕ) ∈ bounded_polynomial_subspace g M (s.card * (2 * k + 1) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_bounded_polynomial_subspace g M
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have ten_101 : N.gram_form_eq_quadratic_of_sum a ^ (f a : ℕ) ∈ bounded_polynomial_subspace g M (2 * k + 1) :=
        bounded_polynomial_subspace_mono (by have := (f a).is_lt; omega) (pow_mem_bounded_polynomial_subspace (coordinate_mem_bounded_polynomial_subspace N a) (f a))
      have h := mul_mem_bounded_polynomial_subspace ten_101 ih
      refine bounded_polynomial_subspace_mono (le_of_eq ?_) h
      ring
  exact key Finset.univ

private theorem dimension_bound_of_monomial_span {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (bounded_monomial_span g M d) ∧
      Module.finrank ℂ (bounded_monomial_span g M d) ≤ C * (d + 1) ^ Fintype.card (upper_triangular_indices g))
    (N : IndependentRationalCombinations g M) {ι : Type*} [Fintype ι] (y : ι → polynomial_index_space_1 g)
    (hy : ∀ i, y i ∈ bounded_period_subalgebra g M)
    (hind : ∀ p : ι → MvPolynomial (polynomial_grid g) ℂ,
      ∑ i, MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum (p i) * y i = 0 → ∀ i, p i = 0) :
    Fintype.card ι ≤ C * (2 * Fintype.card (polynomial_grid g) + 1) ^ Fintype.card (polynomial_grid g) := by
  classical
  choose D hD using fun i => exists_degree_of_mem_period_subalgebra (hy i)
  set k := ∑ i, D i with hk
  set m := Fintype.card (polynomial_grid g) with hm
  set n := Fintype.card (upper_triangular_indices g) with hn
  have hmn : m = n + 1 := by simp [hm, hn]
  set L := m * (2 * k + 1) + 1 + k with hL
  let v : (polynomial_grid g → Fin (k + 1)) × ι → polynomial_index_space_1 g := fun p => (∏ i, N.gram_form_eq_quadratic_of_sum i ^ (p.1 i : ℕ)) * y p.2
  have wed_100 : ∀ p, v p ∈ bounded_polynomial_subspace g M L := fun p =>
    mul_mem_bounded_polynomial_subspace (prod_pow_mem_bounded_subspace N k p.1)
      (bounded_polynomial_subspace_mono (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ p.2)) (hD p.2))
  let e : (polynomial_grid g → Fin (k + 1)) → (polynomial_grid g →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    let q : ι → MvPolynomial (polynomial_grid g) ℂ := fun i => ∑ f, MvPolynomial.monomial (e f) (c (f, i))
    have hq : ∑ i, MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum (q i) * y i = 0 := by
      rw [← hc, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Algebra.smul_def,
        mul_assoc]
      simp [e, v]
    have h := congrArg (fun r : MvPolynomial (polynomial_grid g) ℂ => r.coeff (e p.1)) (hind q hq p.2)
    simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff] using h
  obtain ⟨hfin, hle⟩ := bounded_polynomial_subspace_finrank_le hC L
  have hw : LinearIndependent ℂ (fun p => (⟨v p, wed_100 p⟩ : bounded_polynomial_subspace g M L)) :=
    LinearIndependent.of_comp (bounded_polynomial_subspace g M L).subtype hli
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have h_loc_21788 : L ≤ (2 * m + 1) * (k + 1) := by rw [hL]; nlinarith
  have h1 : (k + 1) ^ m * Fintype.card ι ≤ C * L ^ m := by
    calc (k + 1) ^ m * Fintype.card ι ≤ L * (C * L ^ n) := hcard.trans hle
      _ = C * L ^ m := by rw [hmn, pow_succ]; ring
  have h2 : C * L ^ m ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hpos : 0 < (k + 1) ^ m := by positivity
  have h3 : (k + 1) ^ m * Fintype.card ι ≤ (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by
    calc (k + 1) ^ m * Fintype.card ι ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := h1.trans h2
      _ = (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

universe u in
private theorem integral_extension_of_injective_map {P : Type*} {A : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [CharZero P] [CommRing A] [IsDomain A] [Algebra P A]
    (hinj : Function.Injective (algebraMap P A)) (hint : ∀ a : A, IsIntegral P a) (n : ℕ)
    (h_loc_18314 : ∀ (ι : Type u) [Fintype ι] (y : ι → A),
      (∀ p : ι → P, ∑ i, p i • y i = 0 → ∀ i, p i = 0) → Fintype.card ι ≤ n) :
    Module.Finite P A := by
  classical
  have h_loc_18930 : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective A _
  have hPL : Function.Injective (algebraMap P (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq P A (FractionRing A)]
    exact h_loc_18930.comp hinj
  have : FaithfulSMul P (FractionRing A) := (faithfulSMul_iff_algebraMap_injective _ _).2 hPL
  let _ : Algebra (FractionRing P) (FractionRing A) := FractionRing.liftAlgebra P _
  have : CharZero (FractionRing P) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective P (FractionRing P))
  have hfd : FiniteDimensional (FractionRing P) (FractionRing A) := by
    refine Module.rank_lt_aleph0_iff.1
      ((rank_le (n := n) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) s
    choose z hz using hb
    have analytic_polynomial_condition_of_special_linear : algebraMap A (FractionRing A) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hc := h_loc_18314 s (fun x => z x x.2) fun p hp x => ?_
    · simpa using hc
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_zero]
    refine Fintype.linearIndependent_iff.1 hs (fun x => algebraMap P (FractionRing P) (p x)) ?_ x
    have h1 := congrArg (algebraMap A (FractionRing A)) hp
    rw [map_sum, map_zero] at h1
    apply mul_right_injective₀ analytic_polynomial_condition_of_special_linear
    simp only [mul_zero, Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def (p x), map_mul, hz x x.2, Algebra.smul_def (b : A) (x : FractionRing A),
      ← IsScalarTower.algebraMap_apply P A (FractionRing A),
      IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing A), Algebra.smul_def]
    ring
  have : Module.Finite P (integralClosure P (FractionRing A)) :=
    IsIntegralClosure.finite P (FractionRing P) (FractionRing A) (integralClosure P (FractionRing A))
  let ψ : A →ₗ[P] integralClosure P (FractionRing A) :=
    { toFun := fun a => ⟨algebraMap A (FractionRing A) a, (hint a).map (IsScalarTower.toAlgHom P A _)⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun r a => Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply P A (FractionRing A)]) }
  have hψ : Function.Injective ψ := fun a b hab => h_loc_18930 (congrArg Subtype.val hab)
  have : IsNoetherian P A := isNoetherian_of_ker_bot ψ (LinearMap.ker_eq_bot.2 hψ)
  exact Module.IsNoetherian.finite P A

private theorem period_algebra_of_monic_relations {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (bounded_monomial_span g M d) ∧
      Module.finrank ℂ (bounded_monomial_span g M d) ≤ C * (d + 1) ^ Fintype.card (upper_triangular_indices g))
    (N : IndependentRationalCombinations g M)
    (hν : ∀ y ∈ bounded_period_subalgebra g M, ∃ ν : Polynomial (MvPolynomial (polynomial_grid g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom y ν = 0) :
    Algebra.FiniteType ℂ (bounded_period_subalgebra g M) := by
  classical
  have h_mem_1805 : ∀ i, N.gram_form_eq_quadratic_of_sum i ∈ bounded_period_subalgebra g M := fun i =>
    Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (derivation_matrix_mem M a)) _
  let φ : MvPolynomial (polynomial_grid g) ℂ →ₐ[ℂ] bounded_period_subalgebra g M :=
    MvPolynomial.aeval fun i => (⟨N.gram_form_eq_quadratic_of_sum i, h_mem_1805 i⟩ : bounded_period_subalgebra g M)
  have hcomp : (bounded_period_subalgebra g M).val.comp φ = MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum :=
    MvPolynomial.algHom_ext fun i => by simp [φ]
  have h_loc_4289 : ∀ p, (φ p : polynomial_index_space_1 g) = MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum p := fun p =>
    congrArg (fun ψ : MvPolynomial (polynomial_grid g) ℂ →ₐ[ℂ] polynomial_index_space_1 g => ψ p) hcomp
  have h_inj_167 : Function.Injective φ := by
    intro p q hpq
    have h := congrArg (fun a : bounded_period_subalgebra g M => (a : polynomial_index_space_1 g)) hpq
    simp only [h_loc_4289] at h
    exact N.algebraic_independent_of_independent_triple h
  let _ : Algebra (MvPolynomial (polynomial_grid g) ℂ) (bounded_period_subalgebra g M) := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (polynomial_grid g) ℂ) (bounded_period_subalgebra g M) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hint : ∀ a : bounded_period_subalgebra g M, IsIntegral (MvPolynomial (polynomial_grid g) ℂ) a := by
    intro a
    obtain ⟨ν, h_monic_17, exi_115⟩ := hν a a.2
    refine ⟨ν, h_monic_17, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ ν (algebraMap (MvPolynomial (polynomial_grid g) ℂ) (bounded_period_subalgebra g M))
      (bounded_period_subalgebra g M).val.toRingHom a
    have h_loc_1577 : (bounded_period_subalgebra g M).val.toRingHom.comp (algebraMap (MvPolynomial (polynomial_grid g) ℂ) (bounded_period_subalgebra g M)) =
        (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom :=
      RingHom.ext h_loc_4289
    change (bounded_period_subalgebra g M).val.toRingHom
      (Polynomial.eval₂ (algebraMap (MvPolynomial (polynomial_grid g) ℂ) (bounded_period_subalgebra g M)) a ν) = 0
    rw [h1, h_loc_1577]
    exact exi_115
  have : Module.Finite (MvPolynomial (polynomial_grid g) ℂ) (bounded_period_subalgebra g M) :=
    integral_extension_of_injective_map h_inj_167 hint _ fun ι _ y hy => by
      refine dimension_bound_of_monomial_span hC N (fun i => (y i : polynomial_index_space_1 g)) (fun i => (y i).2) fun p hp => hy p ?_
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, MulMemClass.coe_mul]
      exact congrArg (· * (y i : polynomial_index_space_1 g)) (h_loc_4289 (p i))
  exact Algebra.FiniteType.trans (S := MvPolynomial (polynomial_grid g) ℂ) inferInstance inferInstance

theorem finite_type_period_subalgebra {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    Algebra.FiniteType ℂ (bounded_period_subalgebra g M) := by
  obtain ⟨N⟩ := nonempty_independent_combinations hL
  obtain ⟨C, hC⟩ := finrank_monomial_span_le hL
  refine period_algebra_of_monic_relations hC N fun y hy => ?_
  obtain ⟨ν, δ, h_monic_17, -, exi_115, -⟩ := IndependentRationalCombinations.exists_monic_polynomial_relation hL N y hy
  exact ⟨ν, h_monic_17, exi_115⟩

theorem eventually_finite_type_period_algebra (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Algebra.FiniteType ℂ (bounded_period_subalgebra g M) := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => finite_type_period_subalgebra (h_loc_3537 M hM first_period_eq h4)⟩

private abbrev polynomial_index_subalgebra (g M : ℕ) : Subalgebra ℚ (polynomial_index_space_1 g) :=
  Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M))

private theorem residue_character_component_is_primitive_root {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (residue_character_component M) (8 * M ^ 2) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
  rw [residue_character_component]
  convert h using 3
  push_cast
  ring

private theorem cast_mem_character_adjoin {M : ℕ} (hM : 0 < M) (k : IntermediateField.adjoin ℚ {residue_character_component M}) :
    (k : ℂ) ∈ Algebra.adjoin ℚ {residue_character_component M} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((residue_character_component_is_primitive_root hM).isIntegral (by positivity)).tower_top.isAlgebraic]
  exact k.2

private theorem algebra_map_mem_character_subalgebra {M : ℕ} {S : Subalgebra ℚ (polynomial_index_space_1 g)}
    (hS : algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M) ∈ S) {k : ℂ} (hk : k ∈ Algebra.adjoin ℚ {residue_character_component M}) :
    algebraMap ℂ (polynomial_index_space_1 g) k ∈ S := by
  induction hk using Algebra.adjoin_induction with
  | mem k hk => rwa [Set.mem_singleton_iff.1 hk]
  | algebraMap q =>
    rw [← IsScalarTower.algebraMap_apply]
    exact S.algebraMap_mem q
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

private theorem mem_span_adjoin_residue {M : ℕ} (hM : 0 < M) {T : Set (polynomial_index_space_1 g)} (hT : T ⊆ rational_polynomial_subalgebra g M)
    {y : polynomial_index_space_1 g} (hy : y ∈ rational_polynomial_subalgebra g M) (hyT : y ∈ Submodule.span ℂ T) :
    y ∈ Submodule.span (IntermediateField.adjoin ℚ {residue_character_component M}) T := by
  classical
  set K := IntermediateField.adjoin ℚ {residue_character_component M}
  obtain ⟨b, h_loc_2699, hlo_136, hli⟩ := exists_linearIndependent K T
  by_contra hnot
  rw [← hlo_136] at hnot
  have hyb : y ∉ b := fun h => hnot (Submodule.subset_span h)
  have h_linIndep_29 : LinearIndepOn K id (insert y b) := (linearIndepOn_id_insert hyb).2 ⟨hli, hnot⟩
  have hmem : ∀ x : (insert y b : Set (polynomial_index_space_1 g)), (x : polynomial_index_space_1 g) ∈ rational_polynomial_subalgebra g M := by
    rintro ⟨x, hx | hx⟩
    · exact hx ▸ hy
    · exact hT (h_loc_2699 hx)
  have hC : LinearIndepOn ℂ id (insert y b) := linear_independent_complex_of_adjoin hM _ _ hmem h_linIndep_29
  refine ((linearIndepOn_id_insert hyb).1 hC).2 ((Submodule.span_le.2 fun x hx => ?_) hyT)
  have hx : x ∈ Submodule.span K b := hlo_136 ▸ Submodule.subset_span hx
  exact Submodule.span_le_restrictScalars K ℂ b hx

private theorem is_integral_of_pow_eq_sum {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {y : B} {m : ℕ}
    (c : ℕ → B) (hc : ∀ i, c i ∈ integralClosure R B) (hy : y ^ m = ∑ i ∈ Finset.range m, c i * y ^ i) :
    IsIntegral R y := by
  let c' : Fin m → integralClosure R B := fun j => -⟨c j, hc j⟩
  have hyA : IsIntegral (integralClosure R B) y := by
    refine ⟨Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c'), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [hy, Finset.sum_range, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    change c j * y ^ (j : ℕ) + ((-⟨c j, hc j⟩ : integralClosure R B) : B) * y ^ (j : ℕ) = 0
    rw [NegMemClass.coe_neg, neg_mul, add_neg_cancel]
  exact isIntegral_trans y hyA

private theorem integral_of_period_relation {M : ℕ} (hM : 0 < M) (N : IndependentRationalCombinations g M)
    (hν : ∀ y ∈ bounded_period_subalgebra g M, ∃ ν : Polynomial (MvPolynomial (polynomial_grid g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom y ν = 0)
    {y : polynomial_index_space_1 g} (hy : y ∈ rational_polynomial_subalgebra g M) : y ∈ integralClosure (polynomial_index_subalgebra g M) (polynomial_index_space_1 g) := by
  classical
  obtain ⟨ν, h_monic_17, exi_115⟩ := hν y (Algebra.subset_adjoin hy)
  set m := ν.natDegree
  have h_loc_13862 : (polynomial_index_subalgebra g M : Set (polynomial_index_space_1 g)) ⊆ rational_polynomial_subalgebra g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact derivation_matrix_mem M a)
  have complex_function_pairing : ∀ p : MvPolynomial (polynomial_grid g) ℂ,
      MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum p ∈ Submodule.span ℂ (polynomial_index_subalgebra g M : Set (polynomial_index_space_1 g)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span (one_mem _))
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      have hf : N.gram_form_eq_quadratic_of_sum i ∈ Submodule.span ℂ (polynomial_index_subalgebra g M : Set (polynomial_index_space_1 g)) :=
        Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Algebra.subset_adjoin ⟨a, rfl⟩))
      have h := Submodule.mul_mem_mul hp hf
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem ha hb
  let T : Set (polynomial_index_space_1 g) := {z | ∃ r ∈ polynomial_index_subalgebra g M, ∃ i < m, z = r * y ^ i}
  have hT : T ⊆ rational_polynomial_subalgebra g M := by
    rintro _ ⟨r, hr, i, -, rfl⟩
    exact mul_mem (h_loc_13862 hr) (pow_mem hy i)
  have h_exists_164 : ∀ z ∈ Submodule.span ℂ (polynomial_index_subalgebra g M : Set (polynomial_index_space_1 g)), ∀ i < m,
      z * y ^ i ∈ Submodule.span ℂ T := by
    intro z hz i hi
    induction hz using Submodule.span_induction with
    | mem r hr => exact Submodule.subset_span ⟨r, hr, i, hi, rfl⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have hyT : y ^ m ∈ Submodule.span ℂ T := by
    rw [h_monic_17.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at exi_115
    rw [eq_neg_of_add_eq_zero_left exi_115]
    refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact h_exists_164 _ (complex_function_pairing _) i (Finset.mem_range.1 hi)
  have hlo_123 := mem_span_adjoin_residue hM hT (pow_mem hy m) hyT
  have hRA : ∀ r ∈ polynomial_index_subalgebra g M, r ∈ integralClosure (polynomial_index_subalgebra g M) (polynomial_index_space_1 g) :=
    fun r hr => isIntegral_algebraMap (x := (⟨r, hr⟩ : polynomial_index_subalgebra g M))
  have h_mem_1368 : algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M) ∈ integralClosure (polynomial_index_subalgebra g M) (polynomial_index_space_1 g) := by
    have h := ((residue_character_component_is_primitive_root hM).isIntegral (by positivity)).map
      (algebraMap ℂ (polynomial_index_space_1 g)).toIntAlgHom
    exact h.tower_top
  have hsum : ∀ z ∈ Submodule.span (IntermediateField.adjoin ℚ {residue_character_component M}) T,
      ∃ c : ℕ → polynomial_index_space_1 g, (∀ i, c i ∈ integralClosure (polynomial_index_subalgebra g M) (polynomial_index_space_1 g)) ∧
        z = ∑ i ∈ Finset.range m, c i * y ^ i := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, i, hi, rfl⟩ := hz
      refine ⟨fun j => if j = i then r else 0, fun j => ?_, ?_⟩
      · show (if j = i then r else 0) ∈ integralClosure (polynomial_index_subalgebra g M) (polynomial_index_space_1 g)
        split_ifs
        · exact hRA r hr
        · exact zero_mem _
      · simp [Finset.mem_range.2 hi]
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨c', hc', rfl⟩ := hb
      exact ⟨c + c', fun i => add_mem (hc i) (hc' i), by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul k a _ ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      have hk : algebraMap ℂ (polynomial_index_space_1 g) (k : ℂ) ∈ integralClosure (polynomial_index_subalgebra g M) (polynomial_index_space_1 g) :=
        algebra_map_mem_character_subalgebra (S := (integralClosure (polynomial_index_subalgebra g M) (polynomial_index_space_1 g)).restrictScalars ℚ) h_mem_1368
          (cast_mem_character_adjoin hM k)
      refine ⟨fun i => algebraMap ℂ (polynomial_index_space_1 g) (k : ℂ) * c i, fun i => mul_mem hk (hc i), ?_⟩
      change algebraMap ℂ (polynomial_index_space_1 g) (k : ℂ) * _ = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  obtain ⟨c, hc, h_mem_2362⟩ := hsum _ hlo_123
  exact is_integral_of_pow_eq_sum c hc h_mem_2362

private theorem exists_generators_rational_subalgebra {M : ℕ} (hM : 0 < M) (hfin : Algebra.FiniteType ℂ (bounded_period_subalgebra g M)) :
    ∃ G : Finset (polynomial_index_space_1 g), (G : Set (polynomial_index_space_1 g)) ⊆ rational_polynomial_subalgebra g M ∧
      rational_polynomial_subalgebra g M ≤ Algebra.adjoin ℚ (G : Set (polynomial_index_space_1 g)) := by
  classical
  obtain ⟨t, ht⟩ := hfin.out
  have hlo_136 : ∀ a : bounded_period_subalgebra g M, ∃ T : Finset (polynomial_index_space_1 g), (T : Set (polynomial_index_space_1 g)) ⊆ rational_polynomial_subalgebra g M ∧
      (a : polynomial_index_space_1 g) ∈ Submodule.span ℂ (T : Set (polynomial_index_space_1 g)) := by
    intro a
    have ha : (a : polynomial_index_space_1 g) ∈ Algebra.adjoin ℂ (rational_polynomial_subalgebra g M : Set (polynomial_index_space_1 g)) := a.2
    have nonvanishing_on_closed_ball_of_frequently : Submonoid.closure (rational_polynomial_subalgebra g M : Set (polynomial_index_space_1 g)) = (rational_polynomial_subalgebra g M).toSubmonoid :=
      Submonoid.closure_eq (rational_polynomial_subalgebra g M).toSubmonoid
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, nonvanishing_on_closed_ball_of_frequently] at ha
    exact Submodule.mem_span_finite_of_mem_span ha
  choose T hT h_le_4924 using hlo_136
  set S := t.biUnion T
  have hS : (S : Set (polynomial_index_space_1 g)) ⊆ rational_polynomial_subalgebra g M := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.1 hx
    exact hT a hxa
  have hCS : bounded_period_subalgebra g M ≤ Algebra.adjoin ℂ (S : Set (polynomial_index_space_1 g)) := by
    intro y hy
    have hy' : (⟨y, hy⟩ : bounded_period_subalgebra g M) ∈ Algebra.adjoin ℂ (t : Set (bounded_period_subalgebra g M)) :=
      ht ▸ Algebra.mem_top
    have is_unit_of_matrix_base_change : y ∈ (Algebra.adjoin ℂ (t : Set (bounded_period_subalgebra g M))).map (bounded_period_subalgebra g M).val :=
      Subalgebra.mem_map.2 ⟨_, hy', rfl⟩
    rw [AlgHom.map_adjoin] at is_unit_of_matrix_base_change
    refine Algebra.adjoin_le ?_ is_unit_of_matrix_base_change
    rintro _ ⟨a, ha, rfl⟩
    exact (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin ℂ (S : Set (polynomial_index_space_1 g))))).2
      (fun x hx => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)) (h_le_4924 a)
  set ζ := algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)
  refine ⟨insert ζ S, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset (residue_character_mem_subalgebra M) hS
  have h_loc_2217 : Submonoid.closure (S : Set (polynomial_index_space_1 g)) ≤
      (Algebra.adjoin ℚ ((insert ζ S : Finset (polynomial_index_space_1 g)) : Set (polynomial_index_space_1 g))).toSubmonoid :=
    Submonoid.closure_le.2 fun x hx => Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  have hζ : ζ ∈ Algebra.adjoin ℚ ((insert ζ S : Finset (polynomial_index_space_1 g)) : Set (polynomial_index_space_1 g)) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self ζ S))
  intro y hy
  have h_loc_14410 : y ∈ Algebra.adjoin ℂ (S : Set (polynomial_index_space_1 g)) := hCS (Algebra.subset_adjoin hy)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h_loc_14410
  obtain ⟨U, h_loc_11555, hyU⟩ := Submodule.mem_span_finite_of_mem_span h_loc_14410
  have h_loc_10601 : (U : Set (polynomial_index_space_1 g)) ⊆ rational_polynomial_subalgebra g M := fun x hx =>
    (Submonoid.closure_le.2 hS : Submonoid.closure (S : Set (polynomial_index_space_1 g)) ≤ (rational_polynomial_subalgebra g M).toSubmonoid) (h_loc_11555 hx)
  have hlo_123 := mem_span_adjoin_residue hM h_loc_10601 hy hyU
  clear hy h_loc_14410 hyU
  induction hlo_123 using Submodule.span_induction with
  | mem x hx => exact h_loc_2217 (h_loc_11555 hx)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul k x _ hx =>
    change algebraMap ℂ (polynomial_index_space_1 g) (k : ℂ) * x ∈ _
    exact mul_mem (algebra_map_mem_character_subalgebra hζ (cast_mem_character_adjoin hM k)) hx

theorem submodule_condition_of_finite_size {g M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) : field_level_condition g M := by
  classical
  have first_period_eq : 0 < M := hL.localized_indicator_weight_sub_eq
  obtain ⟨N⟩ := nonempty_independent_combinations hL
  have hν : ∀ y ∈ bounded_period_subalgebra g M, ∃ ν : Polynomial (MvPolynomial (polynomial_grid g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom y ν = 0 := fun y hy => by
    obtain ⟨ν, δ, h_monic_17, -, exi_115, -⟩ := IndependentRationalCombinations.exists_monic_polynomial_relation hL N y hy
    exact ⟨ν, h_monic_17, exi_115⟩
  obtain ⟨G, h_loc_24413, h_loc_22470⟩ := exists_generators_rational_subalgebra first_period_eq (finite_type_period_subalgebra hL)
  obtain ⟨s, hs⟩ := fg_adjoin_of_finite (R := polynomial_index_subalgebra g M) G.finite_toSet
    fun x hx => integral_of_period_relation first_period_eq N hν (h_loc_24413 hx)
  refine ⟨s, ?_⟩
  rw [hs, Subalgebra.coe_toSubmodule]
  ext y
  constructor
  · intro hy
    have hsub : (G : Set (polynomial_index_space_1 g)) ⊆
        ((Algebra.adjoin (polynomial_index_subalgebra g M) (G : Set (polynomial_index_space_1 g))).restrictScalars ℚ : Set (polynomial_index_space_1 g)) :=
      Algebra.subset_adjoin
    exact Algebra.adjoin_le hsub (h_loc_22470 hy)
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact h_loc_24413 hx
    | algebraMap r =>
      exact Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact derivation_matrix_mem M a) r.2
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb

theorem eventually_period_submodule_condition (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    field_level_condition g M := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h4 => submodule_condition_of_finite_size (h_loc_3537 M hM first_period_eq h4)⟩

end w_arith.AbelianHeights_1
