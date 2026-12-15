import P.ExistsValuationAdaptedCoordinates_M57778
import P.FinrankAdjoinLeCardOfGaloisLabels_M86264
import P.FinrankAdjoinLeCardOfGaloisLabels_M13486
import P.ContDiffAtComplexLinearApply_M90400

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FilteredSubspace.V
open IntermediateField GT ValuedFieldExtensions_6 Set UniformBounds_1 UniformBounds_1.AlgebraicSubextensions Module
open MvPolynomial (aeval totalDegree optionEquivLeft)
open Fintype (card)
theorem exists_exponential_counting_parameters {s S C : ℕ} (e : S = (s + 1) ^ (s + 1)) (h : C ≤ W.AdicFiberLiftingHypotheses 6 (100 ^ 3 * (S + 1)) S) : C ≤ ack 8 (s + 1) := by
  obtain ⟨a1, a2⟩ := W.exi_138 (k := 6) (x := s) le_rfl
  have a3 := (W.exi_138 (k := 6) (x := ack 6 s) le_rfl).1
  have le_one_sub_inv_mul : ack 6 (ack 6 s) ≤ ack 8 s := ((ack_mono_right 6 (ack_mono_left s (by omega))).trans_eq (ack_succ_succ 6 s).symm).trans (ack_succ_right_le_ack_succ_left 7 s)
  refine (h.trans W.lifting_bound_le_ackermann).trans ((ack_mono_right 7 (le_trans ?_ (a3.trans le_one_sub_inv_mul))).trans_eq (ack_succ_succ 7 s).symm)
  have iterate_two_pow_le_ack : S ≤ ack 6 s := e.trans_le (((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans a1)
  generalize ack 6 s = A at a2 iterate_two_pow_le_ack ⊢
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 3 + 1 ≤ A + 2 by omega))
  have := Nat.mul_le_mul_right (A + 2) (Nat.pow_le_pow_left (show 250 ≤ A + 2 by omega) 3)
  rw [pow_succ (A + 2)]
  omega
variable {q k F K Ω R Ω' R' σ τ κ : Type} [Field q] [Field k] [Field F] [Field K] [Field Ω] [Field R] [Field Ω'] [Field R'] {s : ℕ}
theorem ev [Algebra k R] [Algebra F R'] (j : R →+* R') (f : k →+* F) (hc : ∀ c, j (algebraMap k R c) = algebraMap F R' (f c)) (x : σ → R) (P : MvPolynomial σ k) :
    aeval (j ∘ x) (MvPolynomial.map f P) = j (aeval x P) := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, show (algebraMap F R').comp f = j.comp (algebraMap k R) from RingHom.ext fun c => (hc c).symm]
  rfl
theorem coefficient_bound_of_algebraic_independence (f : k →+* F) (P : MvPolynomial σ k) : (MvPolynomial.map f P).totalDegree = P.totalDegree := by
  rw [totalDegree, totalDegree, MvPolynomial.support_map_of_injective P f.injective]
variable [Fintype σ] [Fintype τ] [Fintype κ]
theorem eval_two_relation_of_algebraic_coefficients [Algebra q k] (P : MvPolynomial σ k) (l : P.totalDegree ≤ s) : ∃ (k₀ : IntermediateField q k) (P₀ : MvPolynomial σ k₀), extension_valuation_condition q k₀ ∧
    Algebra.trdeg q k₀ ≤ ((s + 1) ^ card σ : ℕ) ∧ MvPolynomial.map (algebraMap k₀ k) P₀ = P := by
  classical
  let E := adjoin q (range fun α : P.support => P.coeff α)
  let c : P.support → E := fun α => ⟨P.coeff α, subset_adjoin _ _ ⟨α, rfl⟩⟩
  have top : adjoin q (range c) = ⊤ := polynomial_reduction_of_local_bounds E _ (adjoin.mono _ _ _ (range_subset_iff.2 fun α => ⟨c α, ⟨α, rfl⟩, rfl⟩))
  obtain ⟨P₀, e⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap E k) (x := P)).2 fun a m => by
    obtain ⟨α, u, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 m
    exact ⟨c ⟨α, u⟩, rfl⟩
  have := GeneratedSubfields.uniform_matrix_estimate_of_arithmetic (Algebra.adjoin q (range c)) top fun x m => isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin m⟩ : Algebra.adjoin q (range c))
  refine ⟨E, P₀, show (⊤ : IntermediateField q E).FG from top ▸ fg_adjoin_of_finite (finite_range c),
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk q (range c)).trans (Cardinal.mk_range_le.trans ?_), e⟩
  rw [Cardinal.mk_coe_finset, Nat.cast_le]
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (s + 1)) (fun α : σ →₀ ℕ => (α : σ → ℕ)) (fun α m => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (((MvPolynomial.monomial_le_degreeOf i m).trans (MvPolynomial.degreeOf_le_totalDegree P i)).trans l)))) DFunLike.coe_injective.injOn).trans_eq ?_
  simp
section
variable [Algebra k K] {z : σ → K}
theorem valuation_aeval_le_height_pow {O : ValuationSubring K} (o : Over k O) {p : MvPolynomial σ k} (l : p.totalDegree ≤ s) : O.valuation (aeval z p) ≤ ht z O ^ s := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine O.valuation.map_sum_le fun α m => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans ((Finset.prod_le_prod fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (log_height_le_of_comparison z O i) _)).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ (one_le_height z O) (((Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (MvPolynomial.le_totalDegree m)).trans l)
theorem degree_bound_of_polynomial_relation {θ : K} {P : MvPolynomial (Option σ) k} (definable_formula_forall_of_reindex : AlgebraicIndependent k z) (top : adjoin k (range fun o : Option σ => o.elim θ z) = ⊤) (p0 : P ≠ 0)
    (e : aeval (fun o : Option σ => o.elim θ z) P = 0) (l : P.totalDegree ≤ s) : IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧ adjoin k (insert θ (range z)) = ⊤ ∧
      ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![θ] O ≤ ht z O ^ s := by
  rw [PolynomialValuations_1.S.opt] at e
  have q0 : optionEquivLeft k σ P ≠ 0 := (EmbeddingLike.map_ne_zero_iff).2 p0
  have bracket_quadratic_form_le : (optionEquivLeft k σ P).natDegree ≤ s := (MvPolynomial.natDegree_optionEquivLeft _ P).trans_le ((MvPolynomial.degreeOf_le_totalDegree P _).trans l)
  have definable_formula_exists_arrays := fun i => (MvPolynomial.totalDegree_coeff_optionEquivLeft_le _ _ P i).trans l
  generalize optionEquivLeft k σ P = Q at e q0 bracket_quadratic_form_le definable_formula_exists_arrays
  let ψ : MvPolynomial σ k →+* adjoin k (range z) := (aeval z).toRingHom.codRestrict _ fun p => algebra_adjoin_le_adjoin _ _ ((Algebra.adjoin_range_eq_range_aeval k z).ge ⟨p, rfl⟩)
  have c0 : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff fun a b h => definable_formula_forall_of_reindex (congrArg Subtype.val h)).2 q0
  have c1 : Polynomial.aeval θ (Q.map ψ) = 0 := (Polynomial.eval₂_map _ _ _).trans e
  have al : IsAlgebraic (adjoin k (range z)) θ := ⟨_, c0, c1⟩
  have t1 : adjoin (adjoin k (range z)) {θ} = ⊤ := top_unique ((adjoin_eq_top_of_adjoin_eq_top k top).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (Option.forall.2
    ⟨subset_adjoin _ _ rfl, fun i => IntermediateField.algebraMap_mem _ (⟨z i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (range z))⟩))))
  refine ⟨definable_formula_forall_of_reindex.isTranscendenceBasis_iff_isAlgebraic.2 (GeneratedSubfields.uniform_matrix_estimate_of_arithmetic _ top (forall_mem_range.2 (Option.forall.2 ⟨isAlgebraic_adjoin_iff.1 al, fun i =>
    isAlgebraic_adjoin_iff.1 (is_algebraic_of_mem_2 (subset_adjoin _ _ ⟨i, rfl⟩))⟩))), ?_, top_unique (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 (Option.forall.2
      ⟨.inl rfl, fun i => .inr ⟨i, rfl⟩⟩)))), aeval z Q.leadingCoeff, fun h => Polynomial.leadingCoeff_ne_zero.2 q0 (definable_formula_forall_of_reindex (h.trans (map_zero _).symm)), fun O o => ?_⟩
  · rw [← finrank_top', ← t1, adjoin.finrank al.isIntegral]
    exact ((Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ θ c0 c1)).trans Polynomial.natDegree_map_le).trans bracket_quadratic_form_le
  obtain ⟨β, m, h_ne_zero_720, h⟩ := exists_valuation_eq_height ![θ] O
  have h1 := (one_le_height ![θ] O).trans_eq h.symm
  rw [← h]
  rcases m with rfl | ⟨i, rfl⟩
  · rw [map_one, mul_one]
    exact valuation_aeval_le_height_pow o (definable_formula_exists_arrays _)
  rw [Matrix.cons_val_fin_one] at h1 ⊢
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  refine le_of_mul_le_mul_right (a := O.valuation θ ^ Q.natDegree) ?_ (pow_pos (zero_lt_one.trans_le h1) _)
  rw [mul_right_comm, ← map_pow, ← map_mul, ← map_mul]
  refine (congrArg (fun a => O.valuation (a * θ)) e).ge.trans ?_
  rw [neg_mul, Valuation.map_neg, Finset.sum_mul]
  refine O.valuation.map_sum_le fun i m => ?_
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (valuation_aeval_le_height_pow o (definable_formula_exists_arrays i)) (pow_le_pow_right₀ h1 (Finset.mem_range.1 m))
end
variable [Algebra Ω R]
abbrev indexed_univariate_polynomial (t : τ → Ω) (y : κ → R) (θ : R) : Option (τ ⊕ κ) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) y))
structure IsHypersurfacePresentation [Algebra k Ω] [Algebra k R] (t : τ → Ω) (y : κ → R) (θ : R) (P : MvPolynomial (Option (τ ⊕ κ)) k) : Prop where
  inu_100 : AlgebraicIndependent k t
  yi : AlgebraicIndependent Ω y
  top : adjoin k (range (indexed_univariate_polynomial t y θ)) = ⊤
  ne : P ≠ 0
  ev : aeval (indexed_univariate_polynomial t y θ) P = 0
variable [Algebra k Ω] [Algebra k R] [IsScalarTower k Ω R] {t : τ → Ω} {y : κ → R} {θ : R} {P : MvPolynomial (Option (τ ⊕ κ)) k}
omit [Fintype τ] [Fintype κ] in
theorem IsHypersurfacePresentation.definable_formula_forall_of_reindex (h : IsHypersurfacePresentation t y θ P) : AlgebraicIndependent k (Sum.elim (algebraMap Ω R ∘ t) y) := by
  have := (h.inu_100.sumElim_comp h.yi).comp Sum.swap Sum.swap_leftInverse.injective
  rwa [Sum.elim_swap] at this
theorem IsHypersurfacePresentation.transcendence_under_algebraic_extension (h : IsHypersurfacePresentation t y θ P) : IsTranscendenceBasis k t ∧ IsTranscendenceBasis Ω y ∧ extension_valuation_condition k Ω ∧ extension_valuation_condition Ω R := by
  have e := (trdeg_add_eq k Ω (A := R)).trans (degree_bound_of_polynomial_relation h.definable_formula_forall_of_reindex h.top h.ne h.ev le_rfl).1.cardinalMk_eq_trdeg.symm
  have a := h.inu_100.cardinalMk_le_trdeg
  have b := h.yi.cardinalMk_le_trdeg
  have f : extension_valuation_condition k R := show (⊤ : IntermediateField k R).FG from h.top ▸ fg_adjoin_of_finite (finite_range _)
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id] at e
  refine ⟨h.inu_100.isTranscendenceBasis_of_trdeg_le_of_finite ((Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.lt_aleph0_of_finite κ)).1 ((add_le_add le_rfl b).trans_eq e)),
    h.yi.isTranscendenceBasis_of_trdeg_le_of_finite ((Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.lt_aleph0_of_finite τ)).1
      ((add_le_add le_rfl a).trans_eq ((add_comm _ _).trans (e.trans (add_comm _ _))))), ?_, f.top Ω⟩
  have := essFiniteType_iff.2 (GT.AdjoinTower.fg_of_le (le_top (a := (⊤ : IntermediateField k Ω).map (IsScalarTower.toAlgHom k Ω R))) f)
  exact essFiniteType_iff.1 (Algebra.EssFiniteType.of_surjective ((⊤ : IntermediateField k Ω).equivMap (IsScalarTower.toAlgHom k Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
theorem IsHypersurfacePresentation.up [Algebra k F] [Algebra F Ω'] [Algebra Ω' R'] [Algebra F R'] [IsScalarTower F Ω' R'] [Algebra k Ω'] [IsScalarTower k F Ω'] [Algebra Ω Ω'] [Algebra Ω R'] [IsScalarTower Ω Ω' R']
    {j₀ : Ω →ₐ[k] Ω'} {j : R →ₐ[Ω] R'} (e : ∀ a, algebraMap Ω Ω' a = j₀ a) (f₀ : IndependentTriple F j₀) (f₁ : IndependentTriple Ω' j) (h : IsHypersurfacePresentation t y θ P) :
    IsHypersurfacePresentation (j₀ ∘ t) (j ∘ y) (j θ) (MvPolynomial.map (algebraMap k F) P) := by
  have e1 : ∀ a, j (algebraMap Ω R a) = algebraMap Ω' R' (j₀ a) := fun a => by rw [j.commutes, ← e, ← IsScalarTower.algebraMap_apply]
  have e2 : ∀ c, j (algebraMap k R c) = algebraMap F R' (algebraMap k F c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k Ω R, e1, j₀.commutes, IsScalarTower.algebraMap_apply k F Ω', ← IsScalarTower.algebraMap_apply]
  have ex : indexed_univariate_polynomial (j₀ ∘ t) (j ∘ y) (j θ) = (j : R →+* R') ∘ indexed_univariate_polynomial t y θ := funext fun o => by
    rcases o with _ | i | i
    exacts [rfl, (e1 _).symm, rfl]
  refine ⟨(transcendence_basis_comp_of_independent f₀ h.transcendence_under_algebraic_extension.1).1, (transcendence_basis_comp_of_independent f₁ h.transcendence_under_algebraic_extension.2.1).1, ?_, fun z => h.ne (MvPolynomial.map_injective _ (algebraMap k F).injective (z.trans (map_zero _).symm)), ?_⟩
  all_goals rw [ex]
  · obtain ⟨E, hE⟩ : ∃ E, E = adjoin F (range ((j : R →+* R') ∘ indexed_univariate_polynomial t y θ)) := ⟨_, rfl⟩
    have m1 : ∀ r, j r ∈ E := fun r => adjugate_entry_mem (j : R →+* R') E.toSubfield (fun c => (e2 c).symm ▸ E.algebraMap_mem _)
      (forall_mem_range.2 fun o => hE.ge (subset_adjoin _ _ ⟨o, rfl⟩)) (h.top.ge mem_top)
    have dot_product_singleton_words : ∀ w, algebraMap Ω' R' w ∈ E := fun w => adjugate_entry_mem (algebraMap Ω' R') E.toSubfield (fun c => IsScalarTower.algebraMap_apply F Ω' R' c ▸ E.algebraMap_mem c)
      (forall_mem_range.2 fun a => e1 a ▸ m1 _) (f₀.1.ge mem_top)
    exact hE ▸ top_unique fun a _ => adjugate_entry_mem (RingHom.id _) E.toSubfield dot_product_singleton_words (forall_mem_range.2 m1) (f₁.1.ge mem_top)
  · rw [V.ev (j : R →+* R') _ e2, h.ev, map_zero]
theorem IsHypersurfacePresentation.exi_145 [Algebra q k] [Algebra q Ω] [Algebra q R] [IsScalarTower q k Ω] [IsScalarTower q Ω R] {P₀ : MvPolynomial (Option (τ ⊕ κ)) q} (h : IsHypersurfacePresentation t y θ (MvPolynomial.map (algebraMap q k) P₀))
    (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) : ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R) (t₀ : τ → Ω₀) (y₀ : κ → R₀) (measure_parameter : R₀), IsHypersurfacePresentation t₀ y₀ measure_parameter P₀ ∧ IndependentTriple Ω R₀.val ∧ GeometricReductionHypotheses Ω₀ R₀ := by
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ adjoin q (range (indexed_univariate_polynomial t y θ)) :=
    ⟨(adjoin q (range (indexed_univariate_polynomial t y θ))).comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  obtain ⟨R₀, h₁⟩ : ∃ R₀ : IntermediateField Ω₀ R, ∀ a, a ∈ R₀ ↔ a ∈ adjoin q (range (indexed_univariate_polynomial t y θ)) :=
    ⟨(adjoin q (range (indexed_univariate_polynomial t y θ))).toSubfield.toIntermediateField fun c => (h₀ c.1).1 c.2, fun _ => Iff.rfl⟩
  have m := fun o => subset_adjoin q _ (mem_range_self (f := indexed_univariate_polynomial t y θ) o)
  let t₀ : τ → Ω₀ := fun i => ⟨t i, (h₀ _).2 (m (some (.inl i)))⟩
  let y₀ : κ → R₀ := fun i => ⟨y i, (h₁ _).2 (m (some (.inr i)))⟩
  let measure_parameter : R₀ := ⟨θ, (h₁ _).2 (m none)⟩
  have ex : (R₀.val : R₀ →+* R) ∘ indexed_univariate_polynomial t₀ y₀ measure_parameter = indexed_univariate_polynomial t y θ := funext fun o => by
    rcases o with _ | i | i <;> rfl
  have d : IsHypersurfacePresentation t₀ y₀ measure_parameter P₀ := ⟨.of_comp Ω₀.val (h.inu_100.restrictScalars (algebraMap q k).injective), .of_comp R₀.val (h.yi.restrictScalars (algebraMap Ω₀ Ω).injective),
    top_unique fun a _ => by
      obtain ⟨b, u, v⟩ := (adjoin_map q (range (indexed_univariate_polynomial t₀ y₀ measure_parameter)) (R₀.val.restrictScalars q)).ge (show a.1 ∈ _ by
        rw [← range_comp]
        exact (congrArg (fun f => a.1 ∈ adjoin q (range f)) ex).mpr ((h₁ _).1 a.2))
      exact (Subtype.ext v : b = a) ▸ u,
    fun z => h.ne (by rw [z, map_zero]), (R₀.val : R₀ →+* R).injective (by
      rw [← V.ev (R₀.val : R₀ →+* R) (algebraMap q k) fun c => (IsScalarTower.algebraMap_apply q Ω R c).trans (by
        rw [IsScalarTower.algebraMap_apply q k Ω, ← IsScalarTower.algebraMap_apply]), ex, h.ev, map_zero])⟩
  refine ⟨Ω₀, R₀, t₀, y₀, measure_parameter, d, ⟨top_unique ((adjoin_eq_top_of_adjoin_eq_top k h.top).ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun o => ⟨⟨_, (h₁ _).2 (m o)⟩, rfl⟩))),
    h.transcendence_under_algebraic_extension.2.1.cardinalMk_eq_trdeg.symm.trans d.transcendence_under_algebraic_extension.2.1.cardinalMk_eq_trdeg⟩, fun a al => ?_⟩
  obtain ⟨x, hx⟩ := mem_bot.1 (exists_iterate_stable_prime_subset a ((al.algebraMap (A := R)).tower_top Ω))
  exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ (h₁ _).1 a.2)⟩, Subtype.ext hx⟩
variable (k Ω R) in
abbrev RationalBoxApproximation (n : ℕ) : Prop := embedding_family_condition k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, GeneralType_1 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
variable (k Ω R) in
def CartierOperator (n : ℕ) : Prop := ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : Fin n → R →ₐ[Ω] L), DerivationEmbeddingFamily ι ∧ ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →+* L),
  (∀ x, c (algebraMap k C x) = algebraMap Ω L (algebraMap k Ω x)) ∧ GeneralType_1 k C ∧ ∀ a : L, IsAlgebraic (adjoin Ω (range c)) a
variable (sub : parabolic_automorphism_condition) (down : mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : prime_arithmetic_condition) (pow : differential_span_height_comparison) (cmp : UniformBounds_1.general_type_finite_sup_condition) (exists_independent_descent : number_field_prime_condition_16) {n : ℕ}
section
omit [Algebra k R] [IsScalarTower k Ω R]
include pow
theorem cartier_operator_of_perfect_field [CharZero Ω] (f : extension_valuation_condition Ω R) (h : RationalBoxApproximation k Ω R n) : CartierOperator k Ω R n := by
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R f (Fin n)
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨W, g, a⟩ := h L ι p
  refine ⟨L, _, _, ι, p, W, _, _, algebraMap W L, fun _ => rfl, g, ?_⟩
  rw [show range (algebraMap W L) = W from Subtype.range_coe]
  exact a.isAlgebraic
include sub cmp
theorem all {Ω₀ R₀ : Type} [Field Ω₀] [Field R₀] [CharZero q] [Algebra q k] [Algebra q Ω₀] [Algebra Ω₀ Ω] [Algebra Ω₀ R] [IsScalarTower Ω₀ Ω R] [Algebra Ω₀ R₀]
    (hq : ∀ x : q, algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x)) (j : R₀ →ₐ[Ω₀] R) (fr : UniformBounds_1.IndependentTriple Ω j) (f₀ : extension_valuation_condition Ω₀ R₀) (h_arg_10841 : GeometricReductionHypotheses Ω₀ R₀)
    (f : extension_valuation_condition Ω R) (exists_iterate_stable_prime_subset : GeometricReductionHypotheses Ω R) (n0 : 0 < n) (h : CartierOperator q Ω₀ R₀ n) {n' : ℕ} (le : n ≤ n') : RationalBoxApproximation k Ω R n' := by
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q k
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q Ω₀
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨L₀, _, _, ι₀, p₀, C, _, _, c, hc, scaled_degree_difference_correction, al⟩ := h
  intro L _ _ _ _ ι p
  let _ : Algebra Ω₀ L := ((algebraMap Ω L).comp (algebraMap Ω₀ Ω)).toAlgebra
  have : IsScalarTower Ω₀ Ω L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L := ((algebraMap k L).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨κ, _, y, hy⟩ := GeneratedSubfields.exists_finite_transcendence_basis f₀
  obtain ⟨E, _, _, v, ι₁, p₁, e₁⟩ := exists_extension_of_independent_images (fun i => ((ι i).restrictScalars Ω₀).comp j) hy
    (((pow.2 Ω R f exists_iterate_stable_prime_subset L _ ι p).2.2.2.1 κ _ (transcendence_basis_comp_of_independent fr hy)).1.restrictScalars (algebraMap Ω₀ Ω).injective)
  choose α hα using fun e : Fin n ↪ Fin n' => (pow.2 Ω₀ R₀ f₀ h_arg_10841 L₀ _ ι₀ p₀).2.2.2.2.2.2 E _ ι₁ e p₁
  let β : (Fin n ↪ Fin n') → C →ₐ[q] L := fun e => ⟨((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L).comp c, fun x => ((congrArg (v.comp (α e)) (hc x)).trans ((v.comp (α e)).commutes _)).trans
    ((congrArg (algebraMap Ω L) (hq x)).trans (IsScalarTower.algebraMap_apply k Ω L _).symm)⟩
  have h1 (x : Ω) : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (algebraMap Ω L x) := is_algebraic_of_mem_2 (IntermediateField.algebraMap_mem _ x)
  refine ⟨⨆ e, adjoin k (range (β e)), cmp k L _ _ fun e => closed_of_homogeneous_reparametrization sub (β e) scaled_degree_difference_correction, ⟨fun a => algebraic_image_of_adjoin (RingHom.id L) h1 (fun b m => ?_) ((adjoin_iunion_range_eq_top p).ge mem_top)⟩⟩
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
  refine algebraic_image_of_adjoin (ι i : R →+* L) (fun x => ((ι i).commutes x).symm ▸ h1 x) (forall_mem_range.2 fun r => ?_) (fr.1.ge mem_top)
  obtain ⟨e, rfl⟩ : ∃ e : Fin n ↪ Fin n', e ⟨0, n0⟩ = i := ⟨(Fin.castLEEmb le).trans (Equiv.swap (Fin.castLE le ⟨0, n0⟩) i).toEmbedding, Equiv.swap_apply_left (Fin.castLE le ⟨0, n0⟩) i⟩
  have h2 : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (v (α e (ι₀ ⟨0, n0⟩ r))) :=
    is_algebraic_map_of_algebraic_constants ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun d => algebraic_image_of_adjoin (S := range c) ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun x => ((v.comp (α e)).commutes x).symm ▸ h1 (algebraMap Ω₀ Ω x))
      (forall_mem_range.2 fun b => is_algebraic_of_mem_2 (subset_adjoin Ω _ (le_iSup (fun e => adjoin k (range (β e))) e (subset_adjoin k (range (β e)) ⟨b, rfl⟩)))) d.2) (al _)
  rw [hα, e₁] at h2
  exact h2
end
def power_series_evaluation_condition (P : MvPolynomial (Option (τ ⊕ κ)) k) (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] [Algebra k Ω], Prop) : Prop :=
  ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] [Algebra k Ω] [Algebra k R] [IsScalarTower k Ω R] (t : τ → Ω) (y : κ → R) θ, IsHypersurfacePresentation t y θ P → GeometricReductionHypotheses Ω R → GeneralType_1 Ω R → Q Ω R
include sub down exists_ring_model_of_product_independence pow exists_independent_descent in
theorem polynomial_root_divisibility [CharZero k] [Algebra k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] (hn : power_series_evaluation_condition (MvPolynomial.map (algebraMap k F) P) fun Ω R _ _ _ _ => RationalBoxApproximation F Ω R n) :
    power_series_evaluation_condition P fun Ω R _ _ _ _ => CartierOperator k Ω R n := by
  intro Ω R _ _ _ _ _ _ t y θ d exists_iterate_stable_prime_subset g
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨-, hy, f, -⟩ := d.transcendence_under_algebraic_extension
  obtain ⟨Ω', _, _, _, _, j₀, f₀⟩ := exists_ring_model_of_product_independence.2 k Ω f F
  let _ : Algebra Ω Ω' := j₀.toRingHom.toAlgebra
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω'
  obtain ⟨R', _, _, _, _, j₁, f₁⟩ := exists_ring_model_of_product_independence.2 Ω R g.1 Ω'
  let _ : Algebra F R' := ((algebraMap Ω' R').comp (algebraMap F Ω')).toAlgebra
  have : IsScalarTower F Ω' R' := .of_algebraMap_eq fun _ => rfl
  have definable_relation_of_terms : extension_valuation_condition Ω' R' := exists_number_field_containing_algebraic j₁ g.1 f₁.1
  have h_loc_14582 := (exists_ring_model_of_product_independence.1 Ω Ω' R' R j₁ g.1 exists_iterate_stable_prime_subset f₁).1
  obtain ⟨L', _, _, ι', p'⟩ := pow.1 Ω' R' definable_relation_of_terms (Fin n)
  let _ : Algebra F L' := ((algebraMap Ω' L').comp (algebraMap F Ω')).toAlgebra
  have : IsScalarTower F Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra Ω L' := ((algebraMap Ω' L').comp (algebraMap Ω Ω')).toAlgebra
  have : IsScalarTower Ω Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra k L' := ((algebraMap Ω' L').comp (algebraMap k Ω')).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (IsScalarTower.algebraMap_apply k F Ω' c)
  have : IsScalarTower k Ω L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (j₀.commutes c).symm
  obtain ⟨W, inv_mem_and_exists_lift, scale_by_seven_fifths⟩ := hn Ω' R' _ _ _ (d.up (fun _ => rfl) f₀ f₁) h_loc_14582 (det_valuation_bound_of_submatrix sub j₁ g f₁.1) L' ι' p'
  obtain ⟨L, _, _, v, ι, p, e⟩ := exists_extension_of_independent_images (fun i => ((ι' i).restrictScalars Ω).comp j₁) hy
    (((pow.2 Ω' R' definable_relation_of_terms h_loc_14582 L' _ ι' p').2.2.2.1 κ _ (transcendence_basis_comp_of_independent f₁ hy)).1.restrictScalars (algebraMap Ω Ω').injective)
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq fun _ => rfl
  have top : adjoin F (range (v.restrictScalars k)) = ⊤ := by
    have m1 (x : Ω') : algebraMap Ω' L' x ∈ adjoin F (range (v.restrictScalars k)) := adjugate_entry_mem (algebraMap Ω' L') (adjoin F (range (v.restrictScalars k))).toSubfield
      (fun c => IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun x => subset_adjoin _ _ ⟨algebraMap Ω L x, v.commutes x⟩) (f₀.1.ge mem_top)
    refine top_unique fun a _ => adjugate_entry_mem (RingHom.id _) (adjoin F (range (v.restrictScalars k))).toSubfield m1 (fun b m => ?_) ((adjoin_iunion_range_eq_top p').ge mem_top)
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
    exact adjugate_entry_mem (ι' i : R' →+* L') (adjoin F (range (v.restrictScalars k))).toSubfield (fun x => ((ι' i).commutes x).symm ▸ m1 x)
      (forall_mem_range.2 fun r => subset_adjoin F (range (v.restrictScalars k)) ⟨ι i r, e i r⟩) (f₁.1.ge mem_top)
  obtain ⟨C, _, _, c, scaled_degree_difference_correction, le⟩ := exists_field_descent down exists_independent_descent (f.trans (pow.2 Ω R g.1 exists_iterate_stable_prime_subset L _ ι p).1) (v.restrictScalars k) top W inv_mem_and_exists_lift
  refine ⟨L, _, _, ι, p, C, _, _, c, c.commutes, scaled_degree_difference_correction, fun a => ?_⟩
  let _ : Algebra L L' := v.toRingHom.toAlgebra
  have m (b : L) (h : b ∈ adjoin Ω (range (c : C →+* L))) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (v b) := (is_algebraic_of_mem_2 h).algebraMap
  have h_mem_2487 (x : Ω) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap Ω L' x) := v.commutes x ▸ m _ (IntermediateField.algebraMap_mem _ x)
  have hq (x : F) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap F L' x) := is_algebraic_map_of_algebraic_constants (algebraMap F L') (fun x => by
    rw [← IsScalarTower.algebraMap_apply k F L', IsScalarTower.algebraMap_apply k Ω L']
    exact h_mem_2487 _) (Algebra.IsAlgebraic.isAlgebraic (R := k) x)
  exact (isAlgebraic_algebraMap_iff (algebraMap L L').injective).1 (is_algebraic_map_of_algebraic_constants (RingHom.id L') (fun d => algebraic_image_of_adjoin (RingHom.id _)
    (fun x => algebraic_image_of_adjoin (algebraMap Ω' L') hq (forall_mem_range.2 h_mem_2487) (f₀.1.ge mem_top))
    (fun w n => algebraic_image_of_adjoin (RingHom.id _) hq (forall_mem_range.2 fun b => m _ (subset_adjoin _ _ ⟨b, rfl⟩)) (le n)) d.2) (scale_by_seven_fifths.isAlgebraic _))
include sub down pow cmp in
theorem rational_box_evaluation_condition [CharZero q] [Algebra q k] {P₀ : MvPolynomial (Option (τ ⊕ κ)) q} (hn : power_series_evaluation_condition P₀ fun Ω R _ _ _ _ => ∃ m > 0, m ≤ n ∧ RationalBoxApproximation q Ω R m) :
    power_series_evaluation_condition (MvPolynomial.map (algebraMap q k) P₀) fun Ω R _ _ _ _ => RationalBoxApproximation k Ω R n := by
  intro Ω R _ _ _ _ _ _ t y θ d exists_iterate_stable_prime_subset g
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k Ω := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨Ω₀, R₀, t₀, y₀, measure_parameter, d₀, fr, h_arg_10841⟩ := d.exi_145 exists_iterate_stable_prime_subset
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q Ω₀
  have f₀ := d₀.transcendence_under_algebraic_extension.2.2.2
  obtain ⟨m, m0, l, h⟩ := hn Ω₀ R₀ t₀ y₀ measure_parameter d₀ h_arg_10841 (down Ω₀ Ω R R₀ R₀.val f₀ fr g)
  exact all (q := q) (k := k) sub pow cmp (fun x => (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm) R₀.val fr f₀ h_arg_10841 g.1 exists_iterate_stable_prime_subset m0 (cartier_operator_of_perfect_field pow f₀ h) l
include sub down exists_ring_model_of_product_independence pow cmp exists_independent_descent in
theorem prime_specialization_of_uniformizer [CharZero k] [CharZero q] (e : q →+* AlgebraicClosure k) (l : P.totalDegree ≤ s) (n0 : 0 < n) (H : ∀ (k₀ : Type) [Field k₀] [Algebra q k₀] (P₀ : MvPolynomial (Option (τ ⊕ κ)) k₀),
    extension_valuation_condition q k₀ → Algebra.trdeg q k₀ ≤ ((s + 1) ^ card (Option (τ ⊕ κ)) : ℕ) → P₀.totalDegree ≤ s → power_series_evaluation_condition P₀ fun Ω R _ _ _ _ => ∃ m > 0, m ≤ n ∧ RationalBoxApproximation k₀ Ω R m) :
    power_series_evaluation_condition P fun Ω R _ _ _ _ => RationalBoxApproximation k Ω R n := by
  intro Ω R _ _ _ _ _ _ t y θ d exists_iterate_stable_prime_subset g
  let _ := e.toAlgebra
  have l' := (coefficient_bound_of_algebraic_independence (algebraMap k (AlgebraicClosure k)) P).trans_le l
  obtain ⟨k₀, P₀, f, tr, component_mul_projection_apply⟩ := eval_two_relation_of_algebraic_coefficients (q := q) _ l'
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero q k₀
  have h := rational_box_evaluation_condition (k := AlgebraicClosure k) sub down pow cmp (H k₀ P₀ f tr ((coefficient_bound_of_algebraic_independence _ P₀).ge.trans (component_mul_projection_apply.symm ▸ l')))
  rw [component_mul_projection_apply] at h
  exact all (q := k) (k := k) (Ω := Ω) (Ω₀ := Ω) (R₀ := R) sub pow cmp (fun _ => rfl) (.id Ω R) ⟨top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩, rfl⟩ g.1 exists_iterate_stable_prime_subset g.1 exists_iterate_stable_prime_subset n0
    (polynomial_root_divisibility sub down exists_ring_model_of_product_independence pow exists_independent_descent h Ω R t y θ d exists_iterate_stable_prime_subset g) le_rfl
end UniformPoints_1.FilteredSubspace.V
