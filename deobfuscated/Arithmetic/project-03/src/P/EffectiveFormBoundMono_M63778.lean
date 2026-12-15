module
public import P.ExistsSimpleLieAlgebraRealization_M68455
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat Pointwise

variable {g M : ℕ}

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial σ ℤ} (h : Bounded_1 a F) :
    Bounded_1 b F :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem degree_coeff_bound_variable {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded_1 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hab hb, hz⟩

private theorem nat_abs_cyclotomic_coeff_le {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ((Polynomial.cyclotomic n ℤ).coeff i).natAbs ≤ 2 ^ n := by
  have hm := Polynomial.cyclotomic.monic n ℤ
  have hroots : ∀ z ∈ ((Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ 1 := by
    intro z hz
    rw [Polynomial.map_cyclotomic] at hz
    have : NeZero (n : ℂ) := ⟨by exact_mod_cast hn.ne'⟩
    rw [Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero n ℂ), Polynomial.isRoot_cyclotomic_iff] at hz
    exact (hz.norm'_eq_one hn.ne').le
  have h := Polynomial.coeff_le_of_roots_le i hm (IsAlgClosed.splits _) hroots
  rw [Polynomial.coeff_map, one_pow, one_mul, eq_intCast, Complex.norm_intCast] at h
  have h2 : (((Polynomial.cyclotomic n ℤ).natDegree.choose i : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num)
      ((Polynomial.natDegree_cyclotomic n ℤ).le.trans (Nat.totient_le n)))
  have h3 : (((Polynomial.cyclotomic n ℤ).coeff i).natAbs : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans h2
  exact_mod_cast h3

private def relative_polynomial_period_hom (g : ℕ) : relative_polynomial g →+* period_scalar_algebra g := period_fraction_map g

private theorem witt_constraint_standard_monomial (P : WeightedGenerators g M) :
    witt_constraint_polynomials (fun l => period_fraction_map g (P.standard_monomial l)) = P.valuation_approximation_of_dedekind := by
  ext G
  have h : aeval (fun l => relative_polynomial_period_hom g (P.standard_monomial l)) G = relative_polynomial_period_hom g (aeval P.standard_monomial G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]
  change aeval (fun l => relative_polynomial_period_hom g (P.standard_monomial l)) G = 0 ↔ _
  rw [h, map_eq_zero_iff _ (relative_polynomial_period_hom g).injective, P.mem_ideal_iff_aeval_eq_zero]

private theorem standard_monomial_relation (P : WeightedGenerators g M) (k : Type) [Field k] (ω : k) :
    exists_nearby_value_with_bounded_finset (fun l => period_fraction_map g (P.standard_monomial l)) (X (Sum.inr P.root)) ω = weighted_relation_ideal P k ω := by
  rw [exists_nearby_value_with_bounded_finset, witt_constraint_standard_monomial]
  rfl

private theorem aeval_zero_weight_eq_component {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have mul_vec_mem_kernel : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 mul_vec_mem_kernel).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem standard_monomial_degree_bound (P : WeightedGenerators g M) (s : P.sta_100) :
    relative_degree_bound_2 (P.weighted_norm_mul_le s) (P.standard_monomial s) := by
  cases s with
  | inl a => exact relative_degree_algebra_map (theta_constant_period_degree M a)
  | inr y => exact P.generator_weight_condition y

private def standard_monomial_endomorphism (P : WeightedGenerators g M) (R : Type) [CommRing R] :
    MvPolynomial P.sta_100 R →ₐ[R] MvPolynomial P.sta_100 R :=
  aeval fun i => if P.weighted_norm_mul_le i = 0 then X i else 0

private theorem standard_monomial_mem_approximation (P : WeightedGenerators g M) {G : MvPolynomial P.sta_100 ℤ} (hG : G ∈ P.valuation_approximation_of_dedekind) :
    standard_monomial_endomorphism P ℤ G ∈ P.valuation_approximation_of_dedekind := by
  rw [standard_monomial_endomorphism, aeval_zero_weight_eq_component, P.mem_ideal_iff_aeval_eq_zero]
  exact aeval_weighted_component_eq_zero_2 (standard_monomial_degree_bound P) ((P.mem_ideal_iff_aeval_eq_zero G).1 hG) 0

private theorem standard_monomial_eq_zero (P : WeightedGenerators g M) {G : MvPolynomial P.sta_100 ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.weighted_norm_mul_le d) : standard_monomial_endomorphism P ℤ G = 0 := by
  classical
  rw [standard_monomial_endomorphism, aeval_zero_weight_eq_component, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem standard_monomial_map_int_cast (P : WeightedGenerators g M) (k : Type) [CommRing k] (G : MvPolynomial P.sta_100 ℤ) :
    standard_monomial_endomorphism P k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (standard_monomial_endomorphism P ℤ G) := by
  set f := (standard_monomial_endomorphism P k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (standard_monomial_endomorphism P ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', standard_monomial_endomorphism, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem weighted_relation_ideal_comap (P : WeightedGenerators g M) {k : Type} [Field k] (ω : k) :
    weighted_relation_ideal P k ω ≤ (weighted_relation_ideal P k ω).comap (standard_monomial_endomorphism P k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, standard_monomial_map_int_cast]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (standard_monomial_mem_approximation P hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : standard_monomial_endomorphism P k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [standard_monomial_endomorphism, WeightedGenerators.weighted_norm_mul_le, P.root_weight_eq_zero]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem exists_weighted_homogeneous_pair (P : WeightedGenerators g M) {k : Type} [Field k] (ω : k)
    [Nontrivial (MvPolynomial P.sta_100 k ⧸ weighted_relation_ideal P k ω)]
    {G₁ G₂ : MvPolynomial P.sta_100 ℤ} {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    (hG₁ : G₁.IsWeightedHomogeneous P.weighted_norm_mul_le d₁) (hG₂ : G₂.IsWeightedHomogeneous P.weighted_norm_mul_le d₂) :
    Ideal.span {Ideal.Quotient.mk (weighted_relation_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (weighted_relation_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  let π := Ideal.quotientMap (weighted_relation_ideal P k ω) (standard_monomial_endomorphism P k).toRingHom
    (weighted_relation_ideal_comap P ω)
  have exists_det_difference_representation : ∀ (G : MvPolynomial P.sta_100 ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.weighted_norm_mul_le d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, standard_monomial_map_int_cast,
      standard_monomial_eq_zero P hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (weighted_relation_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (weighted_relation_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact exists_det_difference_representation G₁ d₁ h₁ hG₁; exact exists_det_difference_representation G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.sta_100 k ⧸ weighted_relation_ideal P k ω) ∈ RingHom.ker π :=
    hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private theorem is_regular_pair {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have hlo_136 : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ hlo_136).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem quotient_mk_zero_iff_mem_sup {R : Type*} [CommRing R] (F : Ideal R) (a t : R) :
    Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F t) = 0 ↔
      t ∈ F ⊔ Ideal.span {a} := by
  rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]

private theorem is_smul_regular_quotient_of_cancel {R : Type*} [CommRing R] {F : Ideal R} {a b : R}
    (h : ∀ x, b * x ∈ F ⊔ Ideal.span {a} → x ∈ F ⊔ Ideal.span {a}) :
    IsSMulRegular ((R ⧸ F) ⧸ Ideal.span {Ideal.Quotient.mk F a}) (Ideal.Quotient.mk F b) := by
  intro z₁ z₂ hz
  obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
  obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
  obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← mul_sub, quotient_mk_zero_iff_mem_sup] at hz
  rw [← sub_eq_zero, ← map_sub, ← map_sub, quotient_mk_zero_iff_mem_sup]
  exact h _ hz

theorem rank_coefficient_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : polynomial_growth_condition_2 G) {P : WeightedGenerators g M}
    {s B : ℕ} (hP : WeightedGeneratorSizeBound P s) (hsB : s ≤ B) (hlo_168 : polynomial_level_condition g M)
    {σ₀ : Der_100 g 2 → Der_100 g M} {n₂ : (Der_100 g 2 → Der_100 g M) → ℤ}
    (h_loc_7251 : ConjugateTorusForms P σ₀ n₂)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.sta_100 ℤ)
    (hW : ∀ f, aeval P.standard_monomial (W f) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (frame_index M f))
    (h_le_6269 : ∀ f, Bounded_1 B (W f)) (D : (Fin g → Der_100 g M) → MvPolynomial P.sta_100 ℤ)
    (hD : ∀ E, aeval P.standard_monomial (D E) = c * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_index_polynomial M E))
    (h_loc_20842 : ∀ E, Bounded_1 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.sta_100 ℤ)
    (hch : ∀ k, ∃ n : (Der_100 g 2 → Der_100 g M) → ℤ, (∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) ∧
      aeval P.standard_monomial (ch k) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n))
    (h_le_3899 : ∀ k, Bounded_1 B (ch k))
    (k₁ k₂ : Fin r) (hk₁ : aeval P.standard_monomial (ch k₁) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_reindex_matrix M σ₀).1)
    (hk₂ : aeval P.standard_monomial (ch k₂) = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n₂))
    (hh₁ : (ch k₁).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g)) (hh₂ : (ch k₂).IsWeightedHomogeneous P.weighted_norm_mul_le (4 ^ g)) :
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        (weighted_relation_ideal P k ω).IsPrime ∧
        (∀ k', ch k' ∉ P.valuation_approximation_of_dedekind → MvPolynomial.map (Int.castRingHom k) (ch k') ∉ weighted_relation_ideal P k ω) ∧
        (∀ f, W f ∉ P.valuation_approximation_of_dedekind → MvPolynomial.map (Int.castRingHom k) (W f) ∉ weighted_relation_ideal P k ω) ∧
        (∀ E, D E ∉ P.valuation_approximation_of_dedekind → MvPolynomial.map (Int.castRingHom k) (D E) ∉ weighted_relation_ideal P k ω) ∧
        RingTheory.Sequence.IsRegular (MvPolynomial P.sta_100 k ⧸ weighted_relation_ideal P k ω)
          [Ideal.Quotient.mk (weighted_relation_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₁)),
            Ideal.Quotient.mk (weighted_relation_ideal P k ω) (MvPolynomial.map (Int.castRingHom k) (ch k₂))] := by
  classical
  have h_loc_6093 : integral_field_comparison G := hT.2.2.2.2.2.2.1
  obtain ⟨τ, hτ, y, hy, extended_function_family⟩ := hP.sized
  let NaturalMatrixEmbedding : FinitelyIndexedField := FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy
  let w : P.sta_100 → period_scalar_algebra g := fun l => period_fraction_map g (P.standard_monomial l)
  set b := G^[2] B with h_arg_11181
  have hg2 : 2 ≤ g := hlo_168.1
  have first_period_eq : 0 < M := hlo_168.2.1
  have exists_bounded_automorphy_factor_1 := hP.level
  have h_loc_7283 : B ≤ b := hG.le_iterate_of_growth 2 B
  have qua_113 : s ≤ b := hsB.trans h_loc_7283
  have h_loc_9582 : 8 ≤ G^[1] B := by
    refine le_trans ?_ (hG.2 B)
    calc 8 ≤ (B + 2) ^ 2 := by nlinarith
      _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_6716 : M ^ 2 ≤ G^[1] B := hG.pow_le_span_bounded_monomials (i := 0) (by simp; omega) (by simp; omega)
  have h_le_6519 : 8 * M ^ 2 ≤ b := hG.mat_101 (i := 1) h_loc_9582 h_le_6716
  have h_loc_10169 : NaturalMatrixEmbedding.Inv_100 b w := by
    refine ⟨extended_function_family.1.trans qua_113, le_trans ?_ (extended_function_family.2.1.trans qua_113), fun l => alg_111 qua_113 (extended_function_family.2.2 (Sum.inl l))⟩
    exact Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have hu : Bounded_1 b (X (Sum.inr P.root) : MvPolynomial P.sta_100 ℤ) := degree_coeff_bound_variable (by omega) _
  have h_loc_15185 : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).Monic := Polynomial.cyclotomic.monic _ ℤ
  have h_cont_57 : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ b :=
    ((Polynomial.natDegree_cyclotomic _ ℤ).le.trans (Nat.totient_le _)).trans h_le_6519
  have h_cont_19 : ∀ i, ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).coeff i).natAbs ≤ 2 ^ b := fun i =>
    (nat_abs_cyclotomic_coeff_le (by positivity) i).trans (Nat.pow_le_pow_right (by norm_num) h_le_6519)
  have hζ : IsPrimitiveRoot (w (Sum.inr P.root)) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
    push_cast at h
    have h' := h.map_of_injective ((relative_polynomial_period_hom g).comp (algebraMap ℂ (relative_polynomial g))).injective
    convert h' using 1
    simp only [w, WeightedGenerators.standard_monomial, Sum.elim_inr, P.general_position_singleton_of_pow_eq_one, residue_character_component]
    rfl
  have hrel : Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.sta_100 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      witt_constraint_polynomials w := by
    rw [RingHom.mem_ker, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact (hζ.isRoot_cyclotomic (by positivity))
  have hcx : ∀ ω : ℂ, Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
      (exists_nearby_value_with_bounded_finset w (X (Sum.inr P.root)) ω).IsPrime := fun ω hω => by
    rw [standard_monomial_relation]
    exact weighted_relation_ideal_is_prime hlo_168 P ω hω
  have key := h_loc_6093 NaturalMatrixEmbedding b P.sta_100 w (X (Sum.inr P.root)) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) h_loc_10169 hu h_loc_15185 h_cont_57
    h_cont_19 hrel hcx
  have h_loc_1919 : G b = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun p hp h_loc_6042 => ?_⟩
  have polynomial_estimate_of_embedding_weights : b < p := by
    by_contra hle
    exact h_loc_6042 (Nat.dvd_factorial hp.pos ((not_lt.1 hle).trans (h_loc_1919 ▸ (hG.weight_lt_of_boundary_bound b).le)))
  have h_le_3883 : ¬p ∣ 8 * M ^ 2 := fun h => absurd (Nat.le_of_dvd (by positivity) h) (by omega)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  have hk : ((G b)! : k) ≠ 0 := by
    rw [h_loc_1919, Ne, CharP.cast_eq_zero_iff k p]
    exact h_loc_6042
  obtain ⟨hprime, hout⟩ := key k ω hk hω
  rw [standard_monomial_relation] at hprime hout
  have h_loc_11528 : ∀ h, Bounded_1 B h → h ∉ P.valuation_approximation_of_dedekind →
      MvPolynomial.map (Int.castRingHom k) h ∉ weighted_relation_ideal P k ω := fun h hb hn =>
    (hout h (effective_form_bound_mono h_loc_7283 hb) (by rwa [witt_constraint_standard_monomial])).1
  have hc₁ : ch k₁ ∉ P.valuation_approximation_of_dedekind := by
    rw [P.mem_ideal_iff_aeval_eq_zero, hk₁]
    exact fun h => h_loc_7251.2.2.1 ((map_eq_zero_iff _ (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g))).1 h)
  refine ⟨hprime, fun k' hk' => h_loc_11528 _ (h_le_3899 k') hk', fun f hf => h_loc_11528 _ (h_le_6269 f) hf,
    fun E hE => h_loc_11528 _ (h_loc_20842 E) hE, ?_⟩
  have hreg := (hout (ch k₁) (effective_form_bound_mono h_loc_7283 (h_le_3899 k₁)) (by rwa [witt_constraint_standard_monomial])).2 (ch k₂)
    (effective_form_bound_mono h_loc_7283 (h_le_3899 k₂)) (standard_monomial_evaluation_compatibility h_loc_7251 (ch k₁) (ch k₂) hk₁ hk₂)
  have : IsDomain (MvPolynomial P.sta_100 k ⧸ weighted_relation_ideal P k ω) := Ideal.Quotient.isDomain _
  refine is_regular_pair ?_ (is_smul_regular_quotient_of_cancel hreg)
    (exists_weighted_homogeneous_pair P ω (by positivity) (by positivity) hh₁ hh₂)
  intro x y hxy
  exact mul_left_cancel₀ (fun h0 => h_loc_11528 _ (h_le_3899 k₁) hc₁ (Ideal.Quotient.eq_zero_iff_mem.1 h0)) hxy

end w_arith.AbelianHeights_1.PolynomialRelations_11
