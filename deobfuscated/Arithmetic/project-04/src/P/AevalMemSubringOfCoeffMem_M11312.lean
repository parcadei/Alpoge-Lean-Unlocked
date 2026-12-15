import P.CompatibleValuationFamily_M23467
import P.QuotientTrdegDropOfPrimeLt_M39277
import P.SymplecticTransformFormula_M29726
import P.ValuationComparisonOfLinearForms_M41823
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem {K : Type} [Field K] (V : ValuationSubring K) (a : K) : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V :=
  V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem comap_valuation_lt_one_iff_9 {K L : Type} [Field K] [Field L] (V : ValuationSubring L) (f : K →+* L) (a : K) :
    (V.comap f).valuation a < 1 ↔ V.valuation (f a) < 1 := by
  simp [valuation_lt_one_iff_eq_zero_or_inv_not_mem]
theorem exists_germ_valuation_subring {I K : Type} [Field K] (U : Ultrafilter I) (V : ValuationSubring K) :
    ∃ V' : ValuationSubring (Germ (U : Filter I) K), ∀ a : I → K, ((a : Germ (U : Filter I) K) ∈ V' ↔ ∀ᶠ k in U, a k ∈ V) ∧
      (V'.valuation (a : Germ (U : Filter I) K) < 1 ↔ ∀ᶠ k in U, V.valuation (a k) < 1) := by
  let V' : ValuationSubring (Germ (U : Filter I) K) :=
    { carrier := {a | Germ.LiftPred (· ∈ V) a}
      mul_mem' := fun {a b} => Germ.inductionOn₂ a b fun f g hf hg => (Eventually.and hf hg).mono fun k h => V.mul_mem _ _ h.1 h.2
      add_mem' := fun {a b} => Germ.inductionOn₂ a b fun f g hf hg => (Eventually.and hf hg).mono fun k h => V.add_mem _ _ h.1 h.2
      one_mem' := Eventually.of_forall fun _ => V.one_mem
      zero_mem' := Eventually.of_forall fun _ => V.zero_mem
      neg_mem' := fun {a} => Germ.inductionOn a fun f hf => Eventually.mono hf fun k h => V.neg_mem _ h
      mem_or_inv_mem' := fun a => Germ.inductionOn a fun f =>
        Ultrafilter.eventually_or.1 (Eventually.of_forall fun k => V.mem_or_inv_mem (f k)) }
  refine ⟨V', fun a => ⟨Iff.rfl, ?_⟩⟩
  simp only [valuation_lt_one_iff_eq_zero_or_inv_not_mem, Ultrafilter.eventually_or, Ultrafilter.eventually_not]
  exact or_congr Germ.coe_eq Iff.rfl

theorem aeval_mul_of_homogeneous {ι R K : Type} [CommSemiring R] [CommSemiring K] [Algebra R K] {P : MvPolynomial ι R} {m : ℕ}
    (hP : P.IsHomogeneous m) (c : K) (y : ι → K) : aeval (fun i => c * y i) P = c ^ m * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hP (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum] at hw
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring
theorem mem_of_homogeneous_components_mem_1 {ι k : Type} [Field k] {I : Ideal (MvPolynomial ι k)} {P : MvPolynomial ι k}
    (h : ∀ m, homogeneousComponent m P ∈ I) : P ∈ I := by
  rw [← sum_homogeneousComponent P]
  exact I.sum_mem fun m _ => h m
theorem aeval_algebra_map_1 {ι k A B : Type} [CommSemiring k] [CommSemiring A] [CommSemiring B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (z : ι → A) (P : MvPolynomial ι k) :
    aeval (fun i => algebraMap A B (z i)) P = algebraMap A B (aeval z P) := aeval_algebraMap_apply B z P
theorem homogeneous_vanishing_of_transcendental_scale {ι k F Ω : Type} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower k F Ω] {c : Ω} (hc : Transcendental F c) (z : ι → F) {P : MvPolynomial ι k}
    (h : aeval (fun i => c * algebraMap F Ω (z i)) P = 0) (m : ℕ) : aeval z (homogeneousComponent m P) = 0 := by
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (aeval z (homogeneousComponent i P)) = 0 := by
    refine transcendental_iff.1 hc _ ?_
    rw [← h]
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_sum, Polynomial.aeval_monomial, aeval_mul_of_homogeneous (homogeneousComponent_isHomogeneous _ _),
      aeval_algebra_map_1, mul_comm]
  by_cases hm : m ∈ Finset.range (P.totalDegree + 1)
  · simpa [Polynomial.coeff_monomial, hm] using congrArg (Polynomial.coeff · m) this
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hm), map_zero]
theorem aeval_mem_subring_of_coeff_mem {ι k Ω : Type} [CommRing k] [CommRing Ω] [Algebra k Ω] (A : Subring Ω) {y : ι → Ω} (hy : ∀ i, y i ∈ A)
    {P : MvPolynomial ι k} (hP : ∀ α, algebraMap k Ω (P.coeff α) ∈ A) : aeval y P ∈ A := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun α _ => mul_mem (hP α) (prod_mem fun i _ => pow_mem (hy i) _)
theorem map_aeval_of_coeff_eq {ι k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (ρ : A →+* B)
    (y : ι → A) {P : MvPolynomial ι k} (hP : ∀ α, ρ (algebraMap k A (P.coeff α)) = algebraMap k B (P.coeff α)) :
    ρ (aeval y P) = aeval (ρ ∘ y) P := by
  simp only [aeval_def, eval₂_eq, map_sum, map_mul, map_prod, map_pow, hP, Function.comp_apply]
theorem annihilator_comp_embedding {ι k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (y : ι → K) :
    eval_eq_zero_of_mapped_theta_vanishing k (φ ∘ y) = eval_eq_zero_of_mapped_theta_vanishing k y := by
  ext P
  exact (Eq.congr_left (comp_aeval_apply y φ P).symm).trans (map_eq_zero φ)
theorem cardinal_le_trdeg_of_is_algebraic {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (E : IntermediateField k Ω) (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (h : ∀ i, IsAlgebraic E (x i)) : Cardinal.mk ι ≤ Algebra.trdeg k E := by
  have := C.trdeg_add_tower k E (algebraicClosure E Ω)
  rw [trdeg_eq_zero (R := E), add_zero] at this
  rw [this]
  exact AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => (⟨x i, mem_algebraicClosure_iff.2 (h i)⟩ : algebraicClosure E Ω))
    (AlgebraicIndependent.of_comp ((algebraicClosure E Ω).val.restrictScalars k) hx)
theorem valuation_rank_le_cardinal {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (s : Set Ω) : trdeg_of_independent_coordinate_polynomials k s ≤ Cardinal.mk s := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (adjoin k s)
  have h := (AlgebraicIndependent.matroid k Ω).cRk_le_cardinalMk s
  rw [← Matroid.cRk_closure] at h
  have h1 := hb.1.map' (f := (adjoin k s).val) Subtype.val_injective
  rw [trdeg_of_independent_coordinate_polynomials, ← hb.cardinalMk_eq_trdeg, ← Cardinal.mk_range_eq _ h1.injective]
  refine le_trans (Matroid.Indep.cardinalMk_le_cRk_of_subset (AlgebraicIndependent.matroid_indep_iff.2 h1.to_subtype_range) ?_) h
  rintro _ ⟨i, rfl⟩
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (i : adjoin k s))
theorem algebraic_of_trdeg_eq {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω} (h : E ≤ Φ) {t : ℕ}
    (h1 : Algebra.trdeg k E = t) (h2 : Algebra.trdeg k Φ = t) : ∀ a ∈ Φ, IsAlgebraic E a := C.algebraic_of_relative_trdeg_zero h (by
  have := C.period_uniformization_add h
  rw [h1, h2, add_comm] at this
  exact nonpos_iff_eq_zero.1 ((Cardinal.add_nat_le_add_nat_iff t).1 (by rw [zero_add, this])))
theorem algebraic_of_algebraic_tower {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E Φ : IntermediateField k Ω}
    (h : ∀ a ∈ Φ, IsAlgebraic E a) {a : Ω} (ha : IsAlgebraic Φ a) : IsAlgebraic E a := by
  have : IsAlgebraic (algebraicClosure E Ω) a := IsAlgebraic.tower_top_of_subalgebra_le (A := Φ.toSubalgebra)
    (B := ((algebraicClosure E Ω).restrictScalars k).toSubalgebra) (fun a h' => mem_algebraicClosure_iff.2 (h a h')) ha
  exact this.restrictScalars E
theorem operator_compatibility_shift_1 {s : Set ℕ} (h : operator_compatibility s) (b : ℤ) : operator_compatibility {k : ℕ | ((k : ℤ) + b).toNat ∈ s} := by
  obtain ⟨c, rfl | rfl⟩ := b.eq_nat_or_neg
  · exact (operator_compatibility_shift s c).2 h
  · refine (operator_compatibility_shift _ c).1 (h.mono fun k hk => ?_)
    simpa using hk
theorem eventually_ge_of_avoids_small_sets {W : Ultrafilter ℕ} (hW : ∀ s, operator_compatibility s → s ∉ W) (c : ℕ) : ∀ᶠ k in W, c ≤ k :=
  (Ultrafilter.eventually_not.2 (hW _ (operator_compatibility.operator_compatibility_of_finite (Set.finite_lt_nat c)))).mono fun _ h => not_lt.1 h

section
variable {k : Type} [Field k] (S : BigradedVariableIdeal k) {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
theorem iterate_commutes_with_embedding (ρ : K →+* L) (h : ∀ i α, ρ (algebraMap k K ((S.F i).coeff α)) = algebraMap k L ((S.F i).coeff α))
    (J : ℕ) (y : S.ι → K) : S.cont_diff_at_complex_linear_apply^[J] (ρ ∘ y) = ρ ∘ S.cont_diff_at_complex_linear_apply^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (map_aeval_of_coeff_eq ρ _ (h i)).symm
theorem iterate_comp_hom (φ : K →ₐ[k] L) (J : ℕ) (y : S.ι → K) : S.cont_diff_at_complex_linear_apply^[J] (φ ∘ y) = φ ∘ S.cont_diff_at_complex_linear_apply^[J] y :=
  iterate_commutes_with_embedding S φ.toRingHom (fun _ _ => φ.commutes _) J y
theorem iterate_backward_orbit_1 (w : ℕ → S.ι → K) (h : ∀ u, S.cont_diff_at_complex_linear_apply (w (u + 1)) = w u) (u J : ℕ) : S.cont_diff_at_complex_linear_apply^[J] (w (u + J)) = w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, h, ih]
theorem iterate_mem_subalgebra_1 (A : Subring K) (h : ∀ i α, algebraMap k K ((S.F i).coeff α) ∈ A) (J : ℕ) {y : S.ι → K}
    (hy : ∀ i, y i ∈ A) : ∀ i, S.cont_diff_at_complex_linear_apply^[J] y i ∈ A := by
  induction J with
  | zero => exact hy
  | succ J ih => rw [Function.iterate_succ_apply']; exact fun i => aeval_mem_subring_of_coeff_mem A ih (h i)
variable [IsAlgClosed k]
theorem evaluation_condition_iterate_3 {y : S.ι → K} (h : S.power_series_evaluation_condition y) (J : ℕ) : S.power_series_evaluation_condition (S.cont_diff_at_complex_linear_apply^[J] y) :=
  Function.Iterate.rec S.power_series_evaluation_condition h (fun _ h => h.cont_diff_at_complex_linear_apply) J
theorem trdeg_quotient_eq_dimension : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  obtain ⟨Ω, _, _, y, hy, -⟩ := S.exists_witt_coefficients_of_support_bound
  rw [← (S.general_position_iff hy.ge).1 hy, D.symplectic_transform_formula, show eval_eq_zero_of_mapped_theta_vanishing k y = S.I from hy]
theorem integral_of_iterate_integral (O : ValuationSubring K) (hO : Over k O) (J : ℕ) {y : S.ι → K} (h : S.power_series_evaluation_condition y)
    (hy : ∀ i, S.cont_diff_at_complex_linear_apply^[J] y i ∈ O) : ∀ i, y i ∈ O := by
  induction J generalizing y with
  | zero => exact hy
  | succ J ih =>
    refine fun i => (D.is_integral_iff_polynomial_expansion _ _).1 (S.coordinate_algebraic_over_generated_algebra h i) O fun a ha => ?_
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact aeval_mem_subring_of_coeff_mem O.toSubring (ih h.cont_diff_at_complex_linear_apply hy) fun _ => hO _
end

section
variable {σ : RationalUltrascale} {Ω : Type} [Field Ω] [Algebra base_field Ω]
theorem ultraproduct_aeval_zero_iff {τ : Type} (y : τ → σ.Q) (P : MvPolynomial τ base_field) :
    aeval y P = 0 ↔ ∀ᶠ i in σ.U, aeval (fun j => σ.rep (y j) i) P = 0 := by
  rw [← eventually_const (f := (σ.U : Filter σ.I)) (p := aeval y P = 0)]
  exact eventually_congr (((σ.representative_ring_identities (aeval y P) 0 0 0).and (σ.exists_submodule_model_bound y P)).mono fun i h => by
    rw [← h.2, h.1.2.2.2.2.2])
theorem iterate_coordinate_representative (S : DerivationEmbeddingInvariance base_field) (x) (n : σ.I → ℕ) : ∀ᶠ i in σ.U, (fun j => σ.rep (σ.mem_of_iterate_smul_relation S x n j) i) = S.cont_diff_at_complex_linear_apply^[n i] x :=
  (eventually_all.2 fun j => σ.eventually_rep_mk_eq fun i => S.cont_diff_at_complex_linear_apply^[n i] x j).mono fun _ h => funext h
theorem eval_zero_iff_eventually_eval_zero (S : DerivationEmbeddingInvariance base_field) (x) (n : σ.I → ℕ) (P : S.R) :
    aeval (σ.mem_of_iterate_smul_relation S x n) P = 0 ↔ ∀ᶠ i in σ.U, eval (S.cont_diff_at_complex_linear_apply^[n i] x) P = 0 :=
  (ultraproduct_aeval_zero_iff _ P).trans (eventually_congr ((iterate_coordinate_representative S x n).mono fun i h => by rw [h]; rfl))
theorem orbit_representative_congr (S : DerivationEmbeddingInvariance base_field) (x) {n n' : σ.I → ℕ} (h : ∀ᶠ i in σ.U, n i = n' i) : σ.mem_of_iterate_smul_relation S x n = σ.mem_of_iterate_smul_relation S x n' :=
  funext fun _ => Germ.coe_eq.2 (h.mono fun i h => by simp only [h])
theorem orbit_representative_ne_zero (S : DerivationEmbeddingInvariance base_field) {x} (hx : S.point_set_condition x) (n : σ.I → ℕ) : σ.mem_of_iterate_smul_relation S x n ≠ 0 := fun h => by
  obtain ⟨i, hi⟩ := (eventually_all.2 fun j => (eval_zero_iff_eventually_eval_zero S x n (X j)).1 (by simp [h])).exists
  exact S.dense_aeval_ne_zero hx (n i) (funext fun j => by simpa using hi j)
theorem eventually_le_vanishing_ideal {τ : Type} [Finite τ] {D : Ideal (MvPolynomial τ base_field)} {y : τ → σ.Q} (h : D ≤ eval_eq_zero_of_mapped_theta_vanishing base_field y) :
    ∀ᶠ i in σ.U, D ≤ eval_eq_zero_of_mapped_theta_vanishing base_field fun j => σ.rep (y j) i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian D
  exact ((eventually_all_finset s).2 fun P hP => (ultraproduct_aeval_zero_iff y P).1 (h (Submodule.subset_span hP))).mono fun i hi =>
    Submodule.span_le.2 hi
theorem coordinate_lift_zero (e : σ.WittCoordinateLift Ω) : e.val 0 = 0 := (e.val_eq_hom 0).trans (map_zero _)
theorem coordinate_lift_one (e : σ.WittCoordinateLift Ω) : e.val 1 = 1 := (e.val_eq_hom 1).trans (map_one _)
theorem vanishing_ideal_le_comp_embedding (e : σ.WittCoordinateLift Ω) {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) : eval_eq_zero_of_mapped_theta_vanishing base_field y ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (e.val ∘ y) :=
  fun P (h : aeval y P = 0) => ((e.place_aeval hy P).2.symm.trans (by rw [h, coordinate_lift_zero]) :)
theorem iterate_comp_embedding_3 (e : σ.WittCoordinateLift Ω) (S : DerivationEmbeddingInvariance base_field) {y : S.ι → Ω} (hy : ∀ i, y i ∈ e.O) (J : ℕ) :
    S.cont_diff_at_complex_linear_apply^[J] (e.val ∘ y) = e.val ∘ S.cont_diff_at_complex_linear_apply^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (e.place_aeval (iterate_mem_subalgebra_1 S.toBigradedVariableIdeal e.O.toSubring (fun _ _ => e.exists_level_compatible_map _) J hy) _).2.symm
end

end
end ValuedFieldExtensions_6
