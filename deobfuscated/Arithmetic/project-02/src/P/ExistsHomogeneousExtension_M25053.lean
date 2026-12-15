module
public import P.ProjectiveAdditionCondition_M61995
public import P.AevalSmulOfIsHomogeneous_M12999
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial PolynomialComposition_4 ValuationRestriction_14 w_arith.V.PolynomialFieldExtensions

namespace ValuationSubringForms

section exists_forall_of_finite_prefix
variable {t : ℕ}

theorem mem_of_pow_mem_1 {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem coordinate_retraction_pow {L : Type} [Field L] (w : Fin t → Lˣ) (n : ℕ) : exists_embedding_tensor_retraction (w ^ n) = fun l => exists_embedding_tensor_retraction w l ^ n :=
  ext_double_index (by simp) (fun i => by simp) fun i => by simp [inv_pow]

theorem smul_div_zero_coord {L : Type} [Field L] {c : L} (hc : c ≠ 0) (x : Fin (t + t + 1) → L) (hx : x 0 = 1)
    (l : Fin (t + t + 1)) : (c • x) l / (c • x) 0 = x l := by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx, mul_one, mul_div_cancel_left₀ _ hc]

end exists_forall_of_finite_prefix

section divisor

def ternary_polynomial : MvPolynomial (Fin (1 + 1 + 1)) ℚ := X (block_index_2 0) + X (double_index_embedding 0) - C 3 * X 0

theorem linear_form_is_homogeneous_1 : ternary_polynomial.IsHomogeneous 1 :=
  ((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_C_mul_X _ _)

private theorem rational_differential_relation {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra eva_108
  push_neg at eva_108
  have h_loc_5629 : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := h_loc_5629 c₀ f (eva_108 0)
  have h1 := h_loc_5629 c₁ (D f) (eva_108 1)
  have h2 := h_loc_5629 c₂ (D (D f)) (eva_108 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem projective_chain_estimate (O : ValuationSubring (rational_function_field_over_rat 1)) (hO : ∀ c : ℚ, algebraMap ℚ (rational_function_field_over_rat 1) c ∈ O)
    {b : Fin (1 + 1 + 1)} (hb : b = 0 ∨ b = block_index_2 0 ∨ b = double_index_embedding 0) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (parameter_derivation 1 0)).foldr (fun D g => D g)
      (aeval (fun l => symmetric_index_map 1 l / symmetric_index_map 1 b) ternary_polynomial)) := by
  set P := (period_variable 1 0 : rational_function_field_over_rat 1)
  have hP0 : P ≠ 0 := (period_variable 1 0).ne_zero
  have hP : parameter_derivation 1 0 P = P := period_variable_fixed 0
  have hQ : parameter_derivation 1 0 P⁻¹ = -P⁻¹ := period_variable_inv_neg 0
  have h3 : parameter_derivation 1 0 (3 : rational_function_field_over_rat 1) = 0 := by
    simpa using (parameter_derivation 1 0).map_natCast 3
  have hf : aeval (fun l => symmetric_index_map 1 l / symmetric_index_map 1 b) ternary_polynomial =
      P / symmetric_index_map 1 b + P⁻¹ / symmetric_index_map 1 b - 3 * (1 / symmetric_index_map 1 b) := by
    simp only [ternary_polynomial, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, symmetric_index_map,
      retraction_block_index, retraction_double_index, retraction_zero]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => symmetric_index_map 1 l / symmetric_index_map 1 0) ternary_polynomial = P + P⁻¹ - 3 := by
      rw [hf, show symmetric_index_map 1 0 = 1 from retraction_zero _]
      ring
    rw [hf']
    refine rational_differential_relation O hO _ _ (-1 / 3) 0 (1 / 3) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, h3, map_div₀, map_one, map_zero, map_ofNat]
    ring
  · have hf' : aeval (fun l => symmetric_index_map 1 l / symmetric_index_map 1 (block_index_2 0)) ternary_polynomial =
        1 + P⁻¹ * P⁻¹ - 3 * P⁻¹ := by
      rw [hf, show symmetric_index_map 1 (block_index_2 0) = P from retraction_block_index _ _, div_self hP0]
      ring
    rw [hf']
    refine rational_differential_relation O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => symmetric_index_map 1 l / symmetric_index_map 1 (double_index_embedding 0)) ternary_polynomial =
        P * P + 1 - 3 * P := by
      rw [hf, show symmetric_index_map 1 (double_index_embedding 0) = P⁻¹ from retraction_double_index _ _, div_self (inv_ne_zero hP0)]
      field_simp
    rw [hf']
    refine rational_differential_relation O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem symmetric_linear_form_relation : (filtered_piece_le_homogeneous_image ℚ 1).pointed_polynomial_condition 0 (symmetric_index_map 1) (fun _ : Unit => ternary_polynomial) := by
  intro O b hO _ _
  have hb : b = 0 ∨ b = block_index_2 0 ∨ b = double_index_embedding 0 := by
    rcases double_block_index_cases b with h | ⟨a, h⟩ | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h, Fin.fin_one_eq_zero a]))
    · exact Or.inr (Or.inr (by rw [h, Fin.fin_one_eq_zero a]))
  obtain ⟨n, hn⟩ := projective_chain_estimate O hO hb
  exact ⟨(), List.replicate n (parameter_derivation 1 0), fun D hD a' =>
    (List.eq_of_mem_replicate hD) ▸ symmetric_coefficient_mem_rational_range 0 a', hn⟩

def defining_polynomial : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1

theorem defining_polynomial_irreducible : Irreducible defining_polynomial := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · have h : defining_polynomial.natDegree = 2 := by unfold defining_polynomial; compute_degree!
    rw [h]
    decide
  · have h : x ^ 2 - 3 * x + 1 = 0 := by simpa [defining_polynomial] using hx
    have hsq : IsSquare (5 : ℚ) := ⟨2 * x - 3, by linear_combination (-4) * h⟩
    have h5 : IsSquare (5 : ℤ) := by simpa using (Rat.isSquare_iff.1 hsq).1
    obtain ⟨r, hr⟩ := h5
    have h1 : r ≤ 2 := by nlinarith
    have h2 : -2 ≤ r := by nlinarith
    interval_cases r <;> norm_num at hr

instance : Fact (Irreducible defining_polynomial) := ⟨defining_polynomial_irreducible⟩

theorem root_mul_three_sub_root : AdjoinRoot.root defining_polynomial * (3 - AdjoinRoot.root defining_polynomial) = 1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of defining_polynomial) (AdjoinRoot.root defining_polynomial)
      (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) = 0 := AdjoinRoot.eval₂_root defining_polynomial
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  rw [map_ofNat] at h
  linear_combination -h

def transform_padic_unit : (AdjoinRoot defining_polynomial)ˣ := Units.mkOfMulEqOne _ _ root_mul_three_sub_root

def adjoin_root_triple : Fin (1 + 1 + 1) → AdjoinRoot defining_polynomial := exists_embedding_tensor_retraction fun _ => transform_padic_unit

theorem adjoin_root_triple_zero : adjoin_root_triple 0 = 1 := retraction_zero _

theorem adjoin_root_triple_block_zero : adjoin_root_triple (block_index_2 0) = AdjoinRoot.root defining_polynomial := retraction_block_index _ _

theorem adjoin_root_triple_double_index : adjoin_root_triple (double_index_embedding 0) = 3 - AdjoinRoot.root defining_polynomial := by
  rw [adjoin_root_triple, retraction_double_index]
  exact inv_eq_of_mul_eq_one_right root_mul_three_sub_root

def exists_homogeneous_extension (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : MvPolynomial (Fin (1 + 1 + 1)) ℚ :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X 0 ^ (p.totalDegree - d) * homogeneousComponent d p

theorem homogenize_is_homogeneous (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) :
    (exists_homogeneous_extension p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have h := ((isHomogeneous_X ℚ (0 : Fin (1 + 1 + 1))).pow (p.totalDegree - d)).mul
    (homogeneousComponent_isHomogeneous d p)
  rwa [one_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))] at h

theorem aeval_weighted_homogenization_1 {L : Type} [CommRing L] [Algebra ℚ L] {x : Fin (1 + 1 + 1) → L} (hx : x 0 = 1)
    (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : aeval x (exists_homogeneous_extension p) = aeval x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [exists_homogeneous_extension, map_sum, map_mul, map_pow, aeval_X, hx, one_pow, one_mul]

theorem aeval_triple_eq_zero_of_symmetric_relation {p : MvPolynomial (Fin (1 + 1 + 1)) ℚ} (hp : aeval (symmetric_index_map 1) p = 0) :
    aeval adjoin_root_triple p = 0 := by
  have h : aeval (symmetric_index_map 1) (exists_homogeneous_extension p) = 0 := by
    rw [aeval_weighted_homogenization_1 (x := symmetric_index_map 1) (retraction_zero _), hp]
  rw [← aeval_weighted_homogenization_1 (x := adjoin_root_triple) adjoin_root_triple_zero]
  exact aeval_embedding_eq_zero (homogenize_is_homogeneous p) h _

theorem aeval_triple_linear_form_eq_zero : aeval adjoin_root_triple ternary_polynomial = 0 := by
  simp only [ternary_polynomial, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, adjoin_root_triple_zero,
    adjoin_root_triple_block_zero, adjoin_root_triple_double_index]
  ring

abbrev ternary_relation_ideal : Ideal (MvPolynomial (Fin (1 + 1 + 1)) ℚ) :=
  RingHom.ker (aeval (R := ℚ) (symmetric_index_map 1)) ⊔ Ideal.span {ternary_polynomial}

theorem relations_le_ker_aeval : ternary_relation_ideal ≤ RingHom.ker (aeval (R := ℚ) adjoin_root_triple) :=
  sup_le (fun _ hp => RingHom.mem_ker.2 (aeval_triple_eq_zero_of_symmetric_relation (RingHom.mem_ker.1 hp)))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 aeval_triple_linear_form_eq_zero)))

def ternary_coordinate_polynomial (l : Fin (1 + 1 + 1)) : Polynomial ℚ :=
  if l = block_index_2 0 then Polynomial.X else if l = double_index_embedding 0 then 3 - Polynomial.X else 1

theorem ker_aeval_adjoin_root_triple : RingHom.ker (aeval (R := ℚ) adjoin_root_triple) ≤ ternary_relation_ideal := by
  intro p hp
  rw [RingHom.mem_ker] at hp
  let σ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (1 + 1 + 1)) ℚ := Polynomial.aeval (X (block_index_2 0))
  let m := Ideal.Quotient.mk ternary_relation_ideal
  have exists_det_difference_representation : ∀ q, aeval (symmetric_index_map 1) q = 0 → m q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (RingHom.mem_ker.2 hq))
  have hg0 : symmetric_index_map 1 0 = 1 := retraction_zero _
  have hgu : symmetric_index_map 1 (block_index_2 0) = period_variable 1 0 := retraction_block_index _ _
  have h_loc_6259 : symmetric_index_map 1 (double_index_embedding 0) = (period_variable 1 0 : rational_function_field_over_rat 1)⁻¹ := retraction_double_index _ _
  have h0 : m (X 0) = 1 := by
    have := exists_det_difference_representation (X 0 - 1) (by simp [hg0])
    rwa [map_sub, map_one, sub_eq_zero] at this
  have huv : m (X (block_index_2 0)) * m (X (double_index_embedding 0)) = 1 := by
    have := exists_det_difference_representation (X (block_index_2 0) * X (double_index_embedding 0) - 1) (by simp [hgu, h_loc_6259, (period_variable 1 0).ne_zero])
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  have hs : m (X (block_index_2 0)) + m (X (double_index_embedding 0)) - 3 * m (X 0) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl) : ternary_polynomial ∈ ternary_relation_ideal)
    rwa [ternary_polynomial, show (C 3 : MvPolynomial (Fin (1 + 1 + 1)) ℚ) = 3 from map_ofNat C 3, map_sub, map_add,
      map_mul, map_ofNat] at this
  have ring_hom_ext_of_surjective_mod : (Ideal.Quotient.mkₐ ℚ ternary_relation_ideal).comp (σ.comp (aeval ternary_coordinate_polynomial)) = Ideal.Quotient.mkₐ ℚ ternary_relation_ideal := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hvu : double_index_embedding (0 : Fin 1) ≠ block_index_2 0 := by decide
    rcases double_block_index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [AlgHom.comp_apply, aeval_X, ternary_coordinate_polynomial, if_neg (block_index_ne_zero 0).symm,
        if_neg (double_index_embedding_ne_zero 0).symm, map_one, Ideal.Quotient.mkₐ_eq_mk]
      exact h0.symm
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [σ, ternary_coordinate_polynomial]
    · obtain rfl := Fin.fin_one_eq_zero i
      have hc : ternary_coordinate_polynomial (double_index_embedding 0) = 3 - Polynomial.X := by simp [ternary_coordinate_polynomial, hvu]
      simp only [AlgHom.comp_apply, aeval_X, hc, Ideal.Quotient.mkₐ_eq_mk, σ, map_sub, map_ofNat, Polynomial.aeval_X]
      linear_combination -hs - 3 * h0
  have hp' : m p = m (σ (aeval ternary_coordinate_polynomial p)) := by
    have := congrArg (fun f => f p) ring_hom_ext_of_surjective_mod
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this.symm
  have hσ : ∀ q, aeval adjoin_root_triple (σ q) = AdjoinRoot.mk defining_polynomial q := fun q => by
    change aeval adjoin_root_triple (Polynomial.aeval (X (block_index_2 0)) q) = _
    rw [← Polynomial.aeval_algHom_apply, aeval_X, adjoin_root_triple_block_zero]
    exact AdjoinRoot.aeval_eq q
  have hdiff : aeval adjoin_root_triple (p - σ (aeval ternary_coordinate_polynomial p)) = 0 :=
    RingHom.mem_ker.1 (relations_le_ker_aeval (Ideal.Quotient.eq.1 hp'))
  rw [map_sub, hp, zero_sub, neg_eq_zero, hσ, AdjoinRoot.mk_eq_zero] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hq : m (σ defining_polynomial) = 0 := by
    simp only [defining_polynomial, σ, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat,
      map_one]
    linear_combination m (X (block_index_2 0)) * hs - huv + 3 * m (X (block_index_2 0)) * h0
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [hp', hr, map_mul, map_mul, hq, zero_mul]

theorem reduced_period_matrix_linear_form : (filtered_piece_le_homogeneous_image ℚ 1).Med_100 (symmetric_index_map 1) ternary_polynomial := by
  intro b hb _
  obtain rfl := index_neighborhood_empty_iff.1 hb
  have hξ : (fun l => symmetric_index_map 1 l / symmetric_index_map 1 0) = symmetric_index_map 1 := by
    funext l
    rw [show symmetric_index_map 1 0 = 1 from retraction_zero _, div_one]
  rw [hξ]
  change ternary_relation_ideal.IsRadical
  rw [le_antisymm relations_le_ker_aeval ker_aeval_adjoin_root_triple]
  exact (RingHom.ker_isPrime _).isRadical

end divisor

end ValuationSubringForms

open ValuationSubringForms in
theorem prime_submodule_criterion (k : Type) [Field k] (t : ℕ) (G : (filtered_piece_le_homogeneous_image k t).CompleteProjectiveAdditionLaws)
    (hG : ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.FieldValuedPoint L ≃+ Additive (Fin t → Lˣ),
      ∀ P w, e P = .ofMul w ↔ P.BaseChangeCompatibility (exists_embedding_tensor_retraction w)) : G.projective_addition_condition := by
  refine ⟨∅, fun L _ _ O _ n P x y hn hx hy ⟨o, ho, _, h_mem_1530⟩ => ?_⟩
  obtain rfl := index_neighborhood_empty_iff.1 ho
  obtain ⟨e, he⟩ := hG L
  have hP : P.BaseChangeCompatibility (exists_embedding_tensor_retraction (Additive.toMul (e P))) := (he P _).1 rfl
  have h_le_6114 : (n • P).BaseChangeCompatibility (exists_embedding_tensor_retraction (Additive.toMul (e P) ^ n)) :=
    (he _ _).1 (by rw [map_nsmul, ofMul_pow, ofMul_toMul])
  obtain ⟨c, hc, rfl⟩ := hP.exists_nonzero_smul_of_common_image hx
  obtain ⟨d, hd, rfl⟩ := h_le_6114.exists_nonzero_smul_of_common_image hy
  refine ⟨0, index_neighborhood_empty_iff.2 rfl, by simpa using hc, fun l => ?_⟩
  have hl := h_mem_1530 l
  rw [smul_div_zero_coord hd _ (retraction_zero _), coordinate_retraction_pow] at hl
  rw [smul_div_zero_coord hc _ (retraction_zero _)]
  exact mem_of_pow_mem_1 O hn hl

open ValuationSubringForms in
theorem unary_form_valuation_condition : ∃ ξ : Fin (1 + 1 + 1) → rational_function_field_over_rat 1, (filtered_piece_le_homogeneous_image ℚ 1).normalized_at 0 ξ ∧
    ternary_polynomial.IsHomogeneous 1 ∧ (filtered_piece_le_homogeneous_image ℚ 1).Med_100 ξ ternary_polynomial ∧
    (filtered_piece_le_homogeneous_image ℚ 1).pointed_polynomial_condition 0 ξ (fun _ : Unit => ternary_polynomial) :=
  ⟨symmetric_index_map 1, cyclotomic_coordinate_criterion 1, linear_form_is_homogeneous_1, reduced_period_matrix_linear_form, symmetric_linear_form_relation⟩

end Corollaries_1.LogCotangent_1
