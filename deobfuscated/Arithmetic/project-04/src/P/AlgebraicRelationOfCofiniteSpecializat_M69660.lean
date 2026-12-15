import P.ExistsFiniteCoefficientsOfMemAdjoin_M65272
import P.ExistsAlgClosedValuationExtension_M98927
import P.ContDiffAtSmulFderivApply_M99259
import P.ContDiffAtComplexLinearApply_M90400
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntegralPolynomialExtension.Y
open MvPolynomial IntermediateField Set GT
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
open Fintype (card)
section fields
variable {k F K L σ τ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K]
theorem pow_mul_mem_of_span_mul_le {z : σ → K} {P : MvPolynomial σ k} : P ∈ eval_eq_zero_of_mapped_theta_vanishing k z ↔ aeval z P = 0 := Iff.rfl
theorem quadratic_annihilator_comp_alg_hom {z : σ → K} {x : σ → F} (h : eval_eq_zero_of_mapped_theta_vanishing k z ≤ eval_eq_zero_of_mapped_theta_vanishing k x) (f : τ → σ) : eval_eq_zero_of_mapped_theta_vanishing k (z ∘ f) ≤ eval_eq_zero_of_mapped_theta_vanishing k (x ∘ f) := fun P m => by
  rw [pow_mul_mem_of_span_mul_le, ← aeval_rename] at m ⊢
  exact h m
theorem algebraic_relation_of_cofinite_specializations [IsAlgClosed k] {a : K} (h : IsAlgebraic k a) : ∃ c, algebraMap k K c = a :=
  minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
theorem ext [IsAlgClosed F] [Finite τ] {η' : σ → K} {η : σ → F} (h : eval_eq_zero_of_mapped_theta_vanishing k η' = eval_eq_zero_of_mapped_theta_vanishing k η) (x' : τ → K) {A : MvPolynomial (σ ⊕ τ) k} (hA : A ∉ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim η' x')) :
    ∃ x : τ → F, eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim η' x') ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim η x) ∧ A ∉ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim η x) := by
  obtain ⟨K₀, _, _, h_loc_230, j, j', rfl, rfl⟩ := ValuedFieldExtensions_6.ValuationExtension_4.exists_common_field_of_same_relations h
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (σ ⊕ τ) k → MvPolynomial τ K₀, ∀ (M : Type) [Field M] [Algebra k M] (i : K₀ →ₐ[k] M) (y : τ → M) B,
      eval₂ i.toRingHom y (t B) = aeval (Sum.elim (i ∘ h_loc_230) y) B := ⟨aeval (Sum.elim (C ∘ h_loc_230) X), fun M _ _ i y B => by
    induction B using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
    | mul_X p l hp =>
      rw [map_mul, eval₂_mul, hp, map_mul, aeval_X, aeval_X]
      cases l <;> simp⟩
  let _ := j.toRingHom.toAlgebra
  let _ := j'.toRingHom.toAlgebra
  have : (eval_eq_zero_of_mapped_theta_vanishing K₀ x').IsPrime := RingHom.ker_isPrime _
  have a : t A ∉ vanishingIdeal K₀ (zeroLocus F (eval_eq_zero_of_mapped_theta_vanishing K₀ x')) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    exact fun m => hA ((ht K j x' A).symm.trans m)
  obtain ⟨x, hx⟩ := not_forall.1 a
  obtain ⟨m, n⟩ := not_imp.1 hx
  exact ⟨x, fun B b => (ht F j' x B).symm.trans (m _ ((ht K j x' B).trans b)), fun b => n ((ht F j' x A).trans b)⟩
theorem annihilator_extension (exi_138 : IntegralPolynomialRelations_3.eventual_linear_change_height_criterion) [IsAlgClosed F] [Finite σ] [Finite τ] {η : σ → F} {ξ : τ → F} {I : Ideal (MvPolynomial (σ ⊕ τ) k)} (a : I ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim η ξ))
    (b : ∀ A ∈ eval_eq_zero_of_mapped_theta_vanishing k η, rename Sum.inl A ∈ I) (c : ∀ x, I ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim η x) → eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim η ξ) ≤ eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim η x)) : eval_eq_zero_of_mapped_theta_vanishing k (Sum.elim η ξ) ∈ I.minimalPrimes := by
  refine ⟨⟨RingHom.ker_isPrime _, a⟩, fun q ⟨p, l⟩ l' A m => by_contra fun n => ?_⟩
  obtain ⟨E, _, _, _, _, _, -, h⟩ := exi_138 k F
  obtain ⟨z, rfl⟩ := (h (σ ⊕ τ)).1 q p
  rw [← Sum.elim_comp_inl_inr z] at n l l'
  obtain ⟨x, u, v⟩ := ext (η := η) (le_antisymm (quadratic_annihilator_comp_alg_hom l' Sum.inl) fun B m => by
    have := l (b B m)
    rwa [pow_mul_mem_of_span_mul_le, aeval_rename] at this) _ n
  exact v (c x (l.trans u) m)
theorem exists_field_model_of_ne_bot (ζ : σ → F) {W : IntermediateField k F} (le : W ≤ adjoin k (range ζ)) (eventually_zero_of_wronskian_eq_zero : W ≠ ⊥) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (z : σ → K) (i : W →ₐ[k] K) (u : W),
    eval_eq_zero_of_mapped_theta_vanishing k z = eval_eq_zero_of_mapped_theta_vanishing k ζ ∧ adjoin k (range z) = ⊤ ∧ ¬ ∃ c, algebraMap k K c = i u := by
  obtain ⟨u, m, n⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 eventually_zero_of_wronskian_eq_zero)
  let z : σ → adjoin k (range ζ) := fun i => ⟨ζ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨adjoin k (range ζ), inferInstance, inferInstance, z, inclusion le, ⟨u, m⟩, Ideal.ext fun P => ?_,
    UniformBounds_1.AlgebraicSubextensions.polynomial_reduction_of_local_bounds _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨z i, ⟨i, rfl⟩, rfl⟩)), fun ⟨c, e⟩ => n (mem_bot.2 ⟨c, congrArg Subtype.val e⟩)⟩
  rw [pow_mul_mem_of_span_mul_le, pow_mul_mem_of_span_mul_le, show aeval ζ P = (adjoin k (range ζ)).val (aeval z P) from (comp_aeval_apply z (adjoin k (range ζ)).val P).symm, map_eq_zero (adjoin k (range ζ)).val]
variable [Algebra F L] [Algebra k L] [IsScalarTower k F L]
theorem eval_eq_zero_of_aeval_eq_zero_of_indep (j : K →ₐ[k] L) (li : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) {z : σ → K} {x : σ → F} (h : eval_eq_zero_of_mapped_theta_vanishing k z ≤ eval_eq_zero_of_mapped_theta_vanishing k x)
    {P : MvPolynomial σ F} (hP : aeval (j ∘ z) P = 0) : eval x P = 0 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (((LinearMap.ker (aeval z : _ →ₐ[k] K).toLinearMap).liftQ (aeval x : _ →ₐ[k] F).toLinearMap fun Q m => h m).comp
    (aeval z : _ →ₐ[k] K).toLinearMap.quotKerEquivRange.symm.toLinearMap)
  have e : ∀ Q : MvPolynomial σ k, l (aeval z Q) = aeval x Q := fun Q => by
    have := LinearMap.congr_fun hl ⟨aeval z Q, Q, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    exact this.trans (congrArg _ (LinearMap.quotKerEquivRange_symm_apply_image (aeval z : _ →ₐ[k] K).toLinearMap Q ⟨Q, rfl⟩))
  let ψ := Module.Basis.ofVectorSpace k K
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (li _ ψ ψ.linearIndependent))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L →ₗ[F] F, ∀ v, Λ (j v) = l v := ⟨(Finsupp.linearCombination F (l ∘ ψ)).comp r, LinearMap.congr_fun (ψ.ext (f₁ :=
    (((Finsupp.linearCombination F (l ∘ ψ)).comp r).restrictScalars k).comp j.toLinearMap) (f₂ := l) fun b => by
      have := LinearMap.congr_fun hr (Finsupp.single b 1)
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Function.comp_apply, LinearMap.id_apply] at this
      simp [this])⟩
  have : ∀ P : MvPolynomial σ F, Λ (aeval (j ∘ z) P) = eval x P := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial m c =>
      have a : aeval (j ∘ z) (monomial m c) = c • j (aeval z (monomial m (1 : k))) := by simp [aeval_monomial, Algebra.smul_def, map_finsuppProd]
      rw [a, map_smul, hΛ, e]
      simp [aeval_monomial, eval_monomial]
  rw [← this, hP, map_zero]
theorem eval_frobenius_scaling (j : K →ₐ[k] L) (z : σ → K) (P : MvPolynomial σ k) : aeval (j ∘ z) (MvPolynomial.map (algebraMap k F) P) = j (aeval z P) :=
  (aeval_map_algebraMap F _ P).trans (comp_aeval_apply z j P).symm
variable [IsAlgClosed k] [CharZero k]
theorem adjoin_generator_comparison (down : UniformBounds_1.mv_polynomial_elimination_condition) [Finite σ] (j : K →ₐ[k] L) (definable_formula_forall_of_reindex : ∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) (w : σ → K)
    (g : GeneralType_1 F (adjoin F (range (j ∘ w)))) {u : K} (u0 : ¬ ∃ c, algebraMap k K c = u) (hu : j u ∈ adjoin F (range (j ∘ w))) :
    GeneralType_1 k (adjoin k (range w)) ∧ adjoin k (range w) ≠ ⊥ := by
  rw [range_comp, ← UniformBounds_1.IndependentFieldGenerators.adjoin_image_adjoin_eq_1] at g hu
  refine ⟨?_, fun z => u0 (algebraic_relation_of_cofinite_specializations (by_contra fun n => ?_))⟩
  · have f := essFiniteType_iff.2 (fg_adjoin_of_finite (F := k) (finite_range w))
    generalize adjoin k (range w) = W at g f
    let j' : W →ₐ[k] adjoin F (j '' W) := ⟨(j.comp W.val : W →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, a.2, rfl⟩, fun c => Subtype.ext ((j.comp W.val).commutes c)⟩
    have t : adjoin F (range j') = ⊤ := UniformBounds_1.AlgebraicSubextensions.polynomial_reduction_of_local_bounds _ _ (adjoin.mono _ _ _ fun _ ⟨a, m, e⟩ => ⟨j' ⟨a, m⟩, ⟨_, rfl⟩, e⟩)
    obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' k W
    have i0 : AlgebraicIndependent k (W.val ∘ y) := hy.1.map' (f := W.val) Subtype.val_injective
    have i : AlgebraicIndependent F (j' ∘ y) := AlgebraicIndependent.of_comp (adjoin F (j '' W)).val (definable_formula_forall_of_reindex ι (W.val ∘ y) i0)
    exact down k F _ W j' (fg_top_iff.2 f) ⟨t, (i.isTranscendenceBasis_iff_isAlgebraic.2 (UniformBounds_1.GeneratedSubfields.hypersurface_bound_of_jacobian j' hy t)).cardinalMk_eq_trdeg.symm.trans hy.cardinalMk_eq_trdeg⟩ g
  · have a := algebraicIndependent_unique_type_iff.1 (definable_formula_forall_of_reindex Unit (fun _ => u) (algebraicIndependent_unique_type_iff.2 n))
    rw [z, ← adjoin_empty, UniformBounds_1.IndependentFieldGenerators.adjoin_image_adjoin_eq_1, image_empty, adjoin_empty] at hu
    obtain ⟨c, e⟩ := mem_bot.1 hu
    exact a (e ▸ isAlgebraic_algebraMap c : IsAlgebraic F (j u))
omit [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Field L] in
variable (F) in
theorem up (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) [IsAlgClosed F] (f : UniformBounds_1.extension_valuation_condition k K) : ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L) (j : K →ₐ[k] L),
    (∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) ∧
    ∀ (ι : Type) [Finite ι] (z : ι → K) (P : MvPolynomial ι F), aeval (j ∘ z) P = 0 ↔ ∀ x : ι → F, eval_eq_zero_of_mapped_theta_vanishing k z ≤ eval_eq_zero_of_mapped_theta_vanishing k x → eval x P = 0 := by
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k K f F
  have li := (exists_ring_model_of_product_independence.1 k F L K j f (fun a h => mem_bot.2 (algebraic_relation_of_cofinite_specializations h)) fr).2.1
  refine ⟨L, _, _, _, ‹_›, j, fun ι y h => algebraicIndependent_iff.2 fun P e => MvPolynomial.funext fun x => ?_, fun ι _ z P => ⟨fun e x h => eval_eq_zero_of_aeval_eq_zero_of_indep j li h e, fun h => ?_⟩⟩
  · rw [map_zero]
    exact eval_eq_zero_of_aeval_eq_zero_of_indep j li (fun Q m => by rw [algebraicIndependent_iff.1 h Q m]; exact zero_mem _) e
  have p : (eval_eq_zero_of_mapped_theta_vanishing F (j ∘ z)).IsPrime := RingHom.ker_isPrime _
  have l : (eval_eq_zero_of_mapped_theta_vanishing k z).map (MvPolynomial.map (algebraMap k F)) ≤ eval_eq_zero_of_mapped_theta_vanishing F (j ∘ z) := Ideal.map_le_iff_le_comap.2 fun Q m => (eval_frobenius_scaling j z Q).trans (by rw [pow_mul_mem_of_span_mul_le.1 m, map_zero])
  refine p.radical_le_iff.2 l ((vanishingIdeal_zeroLocus_eq_radical (K := F) _).le fun x m => h x fun Q n => ?_)
  exact (aeval_map_algebraMap F x Q).symm.trans (m _ (Ideal.mem_map_of_mem _ n))
end fields
open E291425 (base_field)
open IntegralPolynomialRelations_3
open FieldCoordinates_2 (NormalizedWeightCoordinates)
variable {K σ μ : Type} [Field K] [Algebra base_field K] {g : ℕ}
theorem coordinate_derivative_of_simple_root (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (o : 1 ≤ g) {P : MvPolynomial (Option Empty) base_field} (p : ZeroFreePolydisc g P) {κ : Empty → K} {a a' : K} (h : aeval (·.elim a κ) P = 0) (h' : aeval (·.elim a' κ) P ≠ 0) :
    ∃ c, NormalizedWeightCoordinates (U 1 g) c ∧ algebraMap base_field K c = a := by
  have e : ∀ b : K, (fun o : Option Empty => o.elim b κ) = fun _ => b := fun b => funext fun o => by
    cases o with
    | none => rfl
    | some x => exact x.elim
  rw [e] at h h'
  have v : ∀ b : K, Polynomial.aeval b (aeval (fun _ => Polynomial.X) P : Polynomial base_field) = aeval (fun _ => b) P := fun b => by
    rw [comp_aeval_apply]
    simp only [Polynomial.aeval_X]
  obtain ⟨c, rfl⟩ := algebraic_relation_of_cofinite_specializations (k := base_field) (a := a) ⟨_, fun z => h' (by rw [← v, z, map_zero]), (v a).trans h⟩
  have i : (fun _ : Option Empty => ()).Injective := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨c, (cont_diff_and_polynomial_of_linear_generators base_field Unit Empty g (by simpa using o)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => h' ?_, p.exists_polynomial_lift_with_support o i, (algebraMap base_field K).injective ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, map_zero, ← h]
    exact comp_aeval_apply _ (Algebra.ofId base_field K) P
theorem lift {a : MvPolynomial σ K} (d : a.totalDegree ≤ g) (h : ∀ α, ∃ c, NormalizedWeightCoordinates g c ∧ algebraMap base_field K c = a.coeff α) : ∃ b, ZeroFreePolydisc g b ∧ MvPolynomial.map (algebraMap base_field K) b = a := by
  classical
  choose c n e using h
  have i := (algebraMap base_field K).injective
  have : MvPolynomial.map (algebraMap base_field K) (∑ α ∈ a.support, monomial α (c α)) = a := by
    simp only [map_sum, map_monomial, e]
    exact a.as_sum.symm
  refine ⟨_, ⟨?_, fun α => ?_⟩, this⟩
  · rw [totalDegree, ← support_map_of_injective _ i, this]
    exact d
  · rw [i ((coeff_map _ _ α).symm.trans ((congrArg (·.coeff α) this).trans (e α).symm))]
    exact n α
theorem fin (finite_closure_of_mul_sub_mul : automorphic_norm_condition) (h_arg_10645 : number_field_place_condition_2) [Fintype σ] [Fintype μ] (cd : card σ + card (σ ⊕ μ) ≤ g) (o : 2 ≤ g) {I : Ideal (MvPolynomial σ base_field)} (hI : ideal_degree_condition g I) {z : σ → K}
    (mp : eval_eq_zero_of_mapped_theta_vanishing base_field z ∈ I.minimalPrimes) {a : Option μ → MvPolynomial σ base_field} (ha : ∀ l, ZeroFreePolydisc g (a l)) (a0 : aeval z (a none) ≠ 0) {w : μ → K}
    (hw : ∀ i, aeval z (a none) * w i = aeval z (a (some i))) {Q : MvPolynomial μ base_field} (q0 : Q ∉ eval_eq_zero_of_mapped_theta_vanishing base_field w) (hQ : ZeroFreePolydisc g Q) (F : IntermediateField ℚ base_field)
    (hF : ∀ l α, (a l).coeff α ∈ F) (h : ∀ y : μ → base_field, (∀ i, y i ∈ F) → eval_eq_zero_of_mapped_theta_vanishing base_field w ≤ eval_eq_zero_of_mapped_theta_vanishing base_field y → eval y Q = 0) :
    ∃ P ∉ eval_eq_zero_of_mapped_theta_vanishing base_field z, ZeroFreePolydisc (U 71 g) P ∧ ∀ y : σ → base_field, (∀ i, y i ∈ F) → I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field y → eval y P = 0 := by
  have c0 := Fintype.card_sum (α := σ) (β := μ)
  have l1 := le_upper_bound 25 g
  have exists_square_decomposition_of_quartic := le_upper_bound 60 g
  have exi_119 := le_upper_bound 69 g
  have m768693 := (h_arg_10645 K σ μ g (by omega)).2.1 I hI
  have cont_diff_at_smul_fderiv_apply : RelativelyClosedPullbackField (U 60 g) (Sum.elim z w) := ((h_arg_10645 K σ (σ ⊕ μ) (U 25 g) (by omega)).1 z _ ⟨by omega, m768693 _ mp⟩ fun l => by
    cases l with
    | inl i => exact quadratic_form_at_coordinate z (by omega) i
    | inr i => exact ⟨_, _, (ha _).mono l1, (ha _).mono l1, a0, hw i⟩).mono (period_block_projection le_rfl)
  obtain ⟨P, p0, hP, exists_monic_division_degree_bound⟩ := ((h_arg_10645 K σ μ (U 69 g) (by omega)).2.2.1 _ mp.1.1).1
  refine ⟨P, p0, hP.mono (period_block_projection le_rfl), fun y m l => by_contra fun n => ?_⟩
  have gp : ∀ A, ZeroFreePolydisc (U 69 g) A → aeval y A = 0 → A ∈ eval_eq_zero_of_mapped_theta_vanishing base_field z := fun A s e => by_contra fun c => by
    obtain ⟨B, rfl⟩ := exists_monic_division_degree_bound A c s
    exact n ((map_mul (aeval y) A B).trans (by rw [e, zero_mul]))
  have : (eval_eq_zero_of_mapped_theta_vanishing base_field y).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, minpoly_eq_of_monic_irreducible, lq⟩ := Ideal.exists_minimalPrimes_le l
  have s : WeightedIrreducibilityBounds (U 69 g) z y := (BoundedCentralizerWitness.self z).cont_diff_at_smul_fderiv_apply ⟨(mp.2 minpoly_eq_of_monic_irreducible.1 ((m768693 q minpoly_eq_of_monic_irreducible).le fun A u v => gp A (v.mono root_submonoid_le) (lq u))).trans lq, gp⟩
  obtain ⟨w', s'⟩ := (finite_closure_of_mul_sub_mul base_field σ μ (U 60 g) (by omega) inferInstance).1 K z y w (s.dist_le_of_approximates_linear (period_block_projection le_rfl))
  have le : eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim z w) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim y w') := cont_diff_at_smul_fderiv_apply.2.le fun A u v => (s' A v).1 u
  have frame_residual : aeval y (a none) ≠ 0 := fun e => a0 ((s _ ((ha _).mono exi_119)).2 e)
  have analytic_relation_fraction : ∀ l, aeval y (a l) ∈ F := fun l => eval₂_mem (fun α _ => hF l α) m
  have combine_invariant_families : ∀ i, w' i ∈ F := fun i => by
    have := @le (rename Sum.inl (a none) * X (Sum.inr i) - rename Sum.inl (a (some i))) (by
      rw [pow_mul_mem_of_span_mul_le, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.2 (hw i))
    rw [pow_mul_mem_of_span_mul_le, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm] at this
    exact (eq_div_of_mul_eq frame_residual this : w' i = _) ▸ div_mem (analytic_relation_fraction _) (analytic_relation_fraction _)
  have := (s' _ ((hQ.mono exists_square_decomposition_of_quartic).exists_polynomial_lift_with_support (by omega) Sum.inr_injective)).2 (by rw [aeval_rename]; exact h w' combine_invariant_families (quadratic_annihilator_comp_alg_hom le Sum.inr))
  rw [aeval_rename] at this
  exact q0 this
open UniformPoints_1.W in
theorem exists_uniform_lattice_bound_1 (u : ∀ i g, U i g ≤ AdicFiberLiftingHypotheses 7 ((20 + 1) * i) g) {C₁ C₂ C₃ : ℕ → ℕ} (b₁ : ∀ s, C₁ s ≤ AdicFiberLiftingHypotheses 8 (100 ^ 1) s) (b₂ : ∀ s, C₂ s ≤ AdicFiberLiftingHypotheses 7 (100 ^ 4) s) (b₃ : ∀ s, C₃ s ≤ AdicFiberLiftingHypotheses 19 (100 ^ 2) s) :
    ∃ g₀ g₂ g₄ : ℕ → ℕ, ∀ s, 3 * (s + C₁ s * s) + C₁ s + 4 ≤ g₀ s ∧ U 1 (C₂ (U 25 (g₀ s)) + U 25 (g₀ s)) ≤ g₂ s ∧ C₃ (U 35 (g₂ s)) + U 35 (g₂ s) ≤ g₄ s ∧
      U 71 (g₄ s) ≤ AdicFiberLiftingHypotheses 19 (100 ^ 3) s := by
  refine ⟨_, _, _, fun s => ⟨le_rfl, le_rfl, le_rfl, ?_⟩⟩
  have a : has_normalized_inverse_data 19 100 s (C₁ s) := (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (j := 0) (b₁ s) .measure_singleton_eq_zero).mono
  have a0 : has_normalized_inverse_data 19 105 s (3 * (s + C₁ s * s) + C₁ s + 4) := .resolution_step_of_smooth (.add (.mul .exists_exponential_counting_parameters (.add .measure_singleton_eq_zero (.mul a .measure_singleton_eq_zero))) a.mono)
  generalize 3 * (s + C₁ s * s) + C₁ s + 4 = g₀ at a0
  have a1 : has_normalized_inverse_data 19 1000 s (U 25 g₀) := (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (u 25 g₀) a0).mono
  generalize U 25 g₀ = g₁ at a1
  have n : has_normalized_inverse_data 19 2 s (100 ^ 4) := .pow .exists_exponential_counting_parameters .exists_exponential_counting_parameters
  have a2 : has_normalized_inverse_data 19 1002 s (C₂ g₁) := has_normalized_inverse_data.iterated_finite_family_bound (k := 18) ((b₂ g₁).trans (adic_fiber_bound_mono (by omega) le_rfl le_rfl)) a1 n.mono
  have a3 : has_normalized_inverse_data 19 2000 s (U 35 (U 1 (C₂ g₁ + g₁))) := (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (u 35 _) (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (u 1 _) (a2.add a1.mono))).mono
  generalize U 35 (U 1 (C₂ g₁ + g₁)) = g₃ at a3
  have le_one_sub_inv_mul : has_normalized_inverse_data 19 12000 s (C₃ g₃) := (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (b₃ g₃) a3).mono
  exact (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (u 71 _) (le_one_sub_inv_mul.add a3.mono)).mono
end UniformPoints_1.IntegralPolynomialExtension.Y
