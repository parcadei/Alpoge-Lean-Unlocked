import P.ExistsSubstHomPreservingConstant_M19671
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154

set_option autoImplicit false
namespace UniformPoints_1.ProjectiveRelations
section exists_map_of_projective_relations
open MvPolynomial IntermediateField Set Module
variable {k K ι τ ν : Type} [Field k] [Field K] [Algebra k K]

theorem exists_integer_basis_of_coeff_bound {x : ν → K} {y : ι → K} (definable_formula_forall_of_reindex : AlgebraicIndependent k y) (top : adjoin k (range x) = ⊤)
    (h : ∀ l, IsIntegral (Algebra.adjoin k (range y)) (x l)) : IsTranscendenceBasis k y := by
  rw [definable_formula_forall_of_reindex.isTranscendenceBasis_iff_isAlgebraic, ← isAlgebraic_adjoin_iff_top]
  have : adjoin k (range x) ≤ (algebraicClosure (adjoin k (range y)) K).restrictScalars k :=
    adjoin_le_iff.2 (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (h l).isAlgebraic))
  exact ⟨fun a => mem_algebraicClosure_iff.1 (this (top ▸ mem_top))⟩

theorem finrank_adjoin_image_le_pow_card {x : ν → K} {s : ℕ} (h : ∀ l, finrank k k⟮x l⟯ ≤ s) (T : Finset ν) : finrank k (adjoin k (x '' T)) ≤ s ^ T.card := by
  induction T using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, image_empty, adjoin_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | cons a T ha ih =>
    rw [Finset.coe_cons, image_insert_eq, insert_eq, adjoin_union, Finset.card_cons, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (h a) ih)

theorem finrank_le_generator_degree_pow_card [Fintype ν] {x : ν → K} {s : ℕ} (top : adjoin k (range x) = ⊤) (F : Type) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (h : ∀ l, finrank F F⟮x l⟯ ≤ s) : finrank F K ≤ s ^ Fintype.card ν := by
  have := finrank_adjoin_image_le_pow_card h Finset.univ
  have t : adjoin F (range x) = ⊤ := eq_top_iff.2 fun a _ =>
    (adjoin_le_iff (T := (adjoin F (range x)).restrictScalars k)).2 (subset_adjoin F _) (top ▸ mem_top)
  rwa [Finset.coe_univ, image_univ, t, finrank_top', Finset.card_univ] at this

theorem is_algebraic_of_polynomial_relation {F : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] {n : ℕ} {y : Fin n → F} (definable_formula_forall_of_reindex : AlgebraicIndependent k y)
    {a : K} {A : MvPolynomial (Fin (n + 1)) k} (exists_preimage_of_mem_degree_zero : A ≠ 0) (z : aeval (Fin.cons a (algebraMap F K ∘ y) : Fin (n + 1) → K) A = 0) :
    finrank F F⟮a⟯ ≤ A.totalDegree := by
  have e : ((Polynomial.aeval a : Polynomial F →ₐ[F] K).restrictScalars k).comp ((Polynomial.mapAlgHom (aeval y)).comp
      (MvPolynomial.finSuccEquiv k n : _ →ₐ[k] _)) = aeval (Fin.cons a (algebraMap F K ∘ y) : Fin (n + 1) → K) := algHom_ext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
  have symmetric_shear_conjugation : (MvPolynomial.finSuccEquiv k n A).map (aeval y : _ →ₐ[k] F).toRingHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff definable_formula_forall_of_reindex).2 ((map_ne_zero_iff _ (MvPolynomial.finSuccEquiv k n).injective).2 exists_preimage_of_mem_degree_zero)
  have exists_factorial_unit_threshold_of_std : Polynomial.aeval a ((MvPolynomial.finSuccEquiv k n A).map (aeval y : _ →ₐ[k] F).toRingHom) = 0 := (DFunLike.congr_fun e A).trans z
  rw [adjoin.finrank (IsAlgebraic.isIntegral ⟨_, symmetric_shear_conjugation, exists_factorial_unit_threshold_of_std⟩)]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ exists_factorial_unit_threshold_of_std) symmetric_shear_conjugation).trans (Polynomial.natDegree_map_le.trans
    ((natDegree_finSuccEquiv A).trans_le (degreeOf_le_totalDegree A 0)))

theorem exists_polynomial_relation_of_finrank_lt {n : ℕ} {y : Fin n → K} (tb : IsTranscendenceBasis k y) (z : Fin (n + 1) → K) : ¬ AlgebraicIndependent k z := fun h => by
  have := h.cardinalMk_le_trdeg
  rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self n)

theorem exists_scalar_mul_primitive {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {Q : MvPolynomial τ R} (h : Q ≠ 0) :
    ∃ c ≠ (0 : R), ∃ P : MvPolynomial τ R, (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ Q = C c * P := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  obtain ⟨P, hP⟩ : C (Q.support.gcd fun α => Q.coeff α) ∣ Q := (C_dvd_iff_dvd_coeff _ _).2 fun α => by
    by_cases m : α ∈ Q.support
    · exact Finset.gcd_dvd m
    · rw [notMem_support_iff.1 m]
      exact dvd_zero _
  have le : ∀ q, (∀ α, q ∣ Q.coeff α) → q ∣ Q.support.gcd fun α => Q.coeff α := fun q d => Finset.dvd_gcd fun α _ => d α
  generalize (Q.support.gcd fun α => Q.coeff α) = c at hP le
  have c0 : c ≠ 0 := fun z => h (by rw [hP, z, C_0, zero_mul])
  refine ⟨c, c0, P, fun q d => isUnit_of_dvd_one ((mul_dvd_mul_iff_left c0).1 ?_), hP⟩
  rw [mul_one]
  refine le _ fun α => ?_
  rw [hP, coeff_C_mul]
  exact mul_dvd_mul_left c (d α)

def has_normalized_inverse_data (d : ℕ) (Q : MvPolynomial τ (MvPolynomial ι k)) : Prop := ∀ α, (Q.coeff α).totalDegree ≤ d
theorem normalized_inverse_data_constant {d : ℕ} {c : MvPolynomial ι k} (h : c.totalDegree ≤ d) : has_normalized_inverse_data d (C c : MvPolynomial τ _) := fun α => by
  classical
  rw [coeff_C]
  split_ifs
  · exact h
  · simp
theorem normalized_inverse_data_variable (i : τ) : has_normalized_inverse_data 1 (X i : MvPolynomial τ (MvPolynomial ι k)) := fun α => by
  classical
  rw [X, coeff_monomial]
  split_ifs <;> simp
theorem normalized_inverse_data_mul_2 {d e : ℕ} {P Q : MvPolynomial τ (MvPolynomial ι k)} (p : has_normalized_inverse_data d P) (q : has_normalized_inverse_data e Q) : has_normalized_inverse_data (d + e) (P * Q) := fun α => by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans (add_le_add (p _) (q _))
theorem normalized_inverse_of_coeff_bound {f : ν → MvPolynomial τ (MvPolynomial ι k)} (h : ∀ i, has_normalized_inverse_data 1 (f i)) (N : MvPolynomial ν k) : has_normalized_inverse_data N.totalDegree (aeval f N) := by
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i m, has_normalized_inverse_data m (f i ^ m) := fun i m => by
    induction m with
    | zero => exact normalized_inverse_data_constant (c := 1) (by simp)
    | succ m ih => exact pow_succ (f i) m ▸ normalized_inverse_data_mul_2 ih (h i)
  have pr : ∀ (d : ν → ℕ) (T : Finset ν), has_normalized_inverse_data (∑ i ∈ T, d i) (∏ i ∈ T, f i ^ d i) := fun d T => by
    induction T using Finset.cons_induction with
    | empty => exact normalized_inverse_data_constant (c := 1) (by simp)
    | cons a T ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      exact normalized_inverse_data_mul_2 (exists_uniform_valuation_bound_of_is_algebraic _ _) ih
  intro α
  rw [aeval_def, eval₂_eq, coeff_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  have := normalized_inverse_data_mul_2 (normalized_inverse_data_constant (τ := τ) (c := C (N.coeff d)) (totalDegree_C _).le) (pr d d.support) α
  rw [zero_add] at this
  exact this.trans (le_totalDegree hd)

theorem exists_weighted_enumeration {α : Type} [Zero α] {S : Set α} {B : ℕ} (h : S.encard ≤ B) : ∃ b : Fin B → α, S ⊆ range b := by
  have := (finite_of_encard_le_coe h).fintype
  obtain ⟨e⟩ : Nonempty (S ↪ Fin B) := Function.Embedding.nonempty_of_card_le (by
    rw [← coe_fintypeCard] at h
    rw [Fintype.card_fin]
    exact_mod_cast h)
  exact ⟨Function.extend e Subtype.val 0, fun a ha => ⟨e ⟨a, ha⟩, e.injective.extend_apply _ _ _⟩⟩

theorem differential_membership_iff [Fintype ν] {x : ν → K} {s : ℕ} {u : K} (h : u ∈ Submodule.span k (range x) ^ s) :
    ∃ c : (Fin s → ν) → k, ∑ w, c w • ∏ a, x (w a) = u := by
  rw [Submodule.span_pow] at h
  refine (Submodule.mem_span_range_iff_exists_fun k).1 (Submodule.span_mono (fun a ha => ?_) h)
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 ha
  choose w hw using fun i => (f i).2
  exact ⟨w, by simp [List.prod_ofFn, hw]⟩

theorem sum_smul_extend_zero {M : Type} [AddCommGroup M] [Module k M] [Fintype ν] [Fintype ι] (e : ν ↪ ι) (μ : ν → M) (t : ι → k) :
    ∑ j, t j • Function.extend e μ 0 j = ∑ j, (t ∘ e) j • μ j :=
  (Fintype.sum_of_injective e e.injective _ _ (fun i hi => by rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, smul_zero])
    fun i => by rw [e.injective.extend_apply]; rfl).symm

theorem linear_map_eq_sum_matrix_units [Fintype ν] [Fintype ι] (z : ν → K) (c : ι → ν → k) :
    ∑ j : ν × ι, c j.2 j.1 • (C (z j.1) * X j.2 : MvPolynomial ι K) = ∑ l, C (∑ w, c l w • z w) * X l := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by rw [C_mul', C_mul', smul_assoc]

theorem coeff_linear_form [Fintype ι] (u : ι → K) (l : ι) : (∑ l, C (u l) * X l : MvPolynomial ι K).coeff (Finsupp.single l 1) = u l := by
  classical
  rw [coeff_sum, Finset.sum_eq_single l (fun a _ h => ?_) (by simp)]
  · simp
  · rw [coeff_C_mul, X, coeff_monomial, if_neg, mul_zero]
    exact fun e => h (Finsupp.single_left_injective one_ne_zero e)

end exists_map_of_projective_relations

open MvPolynomial IntermediateField Set
open UniformBounds_1 (ht)
open ValuedFieldExtensions_6 (sup_coordinate_valuation)
variable {k K ι τ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {O : ValuationSubring K}

theorem valuation_le_of_coeff_le {F : MvPolynomial τ K} {γ : O.ValueGroup} (h : ∀ α, O.valuation (F.coeff α) ≤ γ) : adjoin_image_eq_top_of_base_change O F ≤ γ := Finset.sup_le fun α _ => h α
theorem coeff_valuation_le_gauss_bound (F : MvPolynomial τ K) (α : τ →₀ ℕ) : O.valuation (F.coeff α) ≤ adjoin_image_eq_top_of_base_change O F := by
  by_cases m : α ∈ F.support
  · exact Finset.le_sup (f := fun α => O.valuation (F.coeff α)) m
  · rw [notMem_support_iff.1 m, map_zero]
    exact bot_le
theorem valuation_coeff_const_monomial_le (a : K) (β α : τ →₀ ℕ) : O.valuation ((C a * monomial β 1 : MvPolynomial τ K).coeff α) ≤ O.valuation a := by
  classical
  rw [coeff_C_mul, coeff_monomial]
  split_ifs <;> simp
theorem gauss_norm_linear (u : ι → K) : adjoin_image_eq_top_of_base_change O (∑ l, C (u l) * X l : MvPolynomial ι K) = sup_coordinate_valuation O u := by
  refine le_antisymm (valuation_le_of_coeff_le fun α => ?_) (Finset.sup_le fun l _ => coeff_linear_form u l ▸ coeff_valuation_le_gauss_bound _ _)
  rw [coeff_sum]
  exact O.valuation.map_sum_le fun l _ => (valuation_coeff_const_monomial_le _ _ _).trans (UniformBounds_1.valuation_le_sup_1 O u l)
theorem polynomial_norm_pow (g : UniformPoints_1.projective_box_power_comparison) (F : MvPolynomial τ K) (J : ℕ) : adjoin_image_eq_top_of_base_change O (F ^ J) = adjoin_image_eq_top_of_base_change O F ^ J := by
  induction J with
  | zero =>
    rw [pow_zero, pow_zero]
    refine le_antisymm (valuation_le_of_coeff_le fun α => ?_) ?_
    · simpa using valuation_coeff_const_monomial_le (O := O) 1 0 α
    · simpa using coeff_valuation_le_gauss_bound (O := O) (1 : MvPolynomial τ K) 0
  | succ J ih => rw [pow_succ, pow_succ, g, ih]

variable (k) in
def CanonicalAnticommutationRelations (y : ι → K) (F G : MvPolynomial τ K) : Prop := ∃ g, ∀ J, Le k y g (F ^ J) (G ^ J)
theorem CanonicalAnticommutationRelations.exists_root_reflection_matrix (y : ι → K) (F : MvPolynomial τ K) : CanonicalAnticommutationRelations k y F F := ⟨0, fun _ => ⟨1, one_ne_zero, fun _ _ => by simp⟩⟩
theorem CanonicalAnticommutationRelations.trans {y : ι → K} {F G H : MvPolynomial τ K} (a : CanonicalAnticommutationRelations k y F G) (b : CanonicalAnticommutationRelations k y G H) : CanonicalAnticommutationRelations k y F H := by
  obtain ⟨g, a⟩ := a
  obtain ⟨g', b⟩ := b
  refine ⟨g' + g, fun J => ?_⟩
  obtain ⟨φ, base_change_morphism, a⟩ := a J
  obtain ⟨ψ, psi_cast_add, b⟩ := b J
  refine ⟨ψ * φ, mul_ne_zero psi_cast_add base_change_morphism, fun O o => ?_⟩
  rw [map_mul, mul_assoc, pow_add, ← mul_assoc (adjoin_image_eq_top_of_base_change O _)]
  exact (mul_le_mul' le_rfl (a O o)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul' (b O o) le_rfl))
theorem projective_box_chart_symm {X : Set (τ → k)} {x x' : τ → k} (h : ProjectiveBoxChart X x x') : ProjectiveBoxChart X x' x := by
  obtain ⟨E, _, _, c, α, v, v', a, b, d⟩ := h
  exact ⟨E, _, _, c, α, v', v, b, a, d⟩

theorem finrank_adjoin_le_of_correspondence {M n s : ℕ} {x : Fin M → K} {y : Fin n → K} (tb : IsTranscendenceBasis k y) (top : adjoin k (range x) = ⊤)
    (distinguished_filtration : ∀ i, y i ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x) (hn : n ≤ M) (rel : Bou_100 k s x) : Module.finrank (adjoin k (range y)) K ≤ s ^ M := by
  obtain ⟨y', rfl⟩ : ∃ y' : Fin n → K, y' = y := ⟨y, rfl⟩
  have m : ∀ i, y' i ∈ adjoin k (range y') := fun i => subset_adjoin k _ ⟨i, rfl⟩
  generalize adjoin k (range y') = F at m
  refine (finrank_le_generator_degree_pow_card top F fun l => ?_).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨A, exists_preimage_of_mem_degree_zero, period_map_absolute_value_bound, h_loc_4988⟩ := rel (n + 1) (by rw [Fintype.card_fin]; omega) (Fin.cons (x l) y')
    (Fin.cases (Submodule.subset_span ⟨l, rfl⟩) distinguished_filtration) (exists_polynomial_relation_of_finrank_lt tb _)
  have e : algebraMap F K ∘ (fun i => (⟨y' i, m i⟩ : F)) = y' := rfl
  have definable_formula_forall_of_reindex : AlgebraicIndependent k fun i => (⟨y' i, m i⟩ : F) := AlgebraicIndependent.of_comp F.val tb.1
  exact (is_algebraic_of_polynomial_relation definable_formula_forall_of_reindex exists_preimage_of_mem_degree_zero (by rw [e]; exact h_loc_4988)).trans period_map_absolute_value_bound

theorem exists_bounded_integral_realization {ν : Type} [Fintype ν] {x : ν → K} {s : ℕ} {u : ι → K} (h : ∀ l, u l ∈ UniformBounds_1.map_aeval_eq_zero_of_ker_le k x ^ s) : ∃ t : (Fin s → ν) × ι → k,
    ∑ j, t j • (fun j : (Fin s → ν) × ι => (C (∏ a, x (j.1 a)) * X j.2 : MvPolynomial ι K)) j = ∑ l, C (u l) * X l := by
  choose c hc using fun l => differential_membership_iff (h l)
  exact ⟨fun j => c j.2 j.1, (linear_map_eq_sum_matrix_units (fun w : Fin s → ν => ∏ a, x (w a)) c).trans (by simp only [hc])⟩

theorem lattice_combination_ne_zero {u : ι → K} (h : u ≠ 0) : (∑ l, C (u l) * X l : MvPolynomial ι K) ≠ 0 := fun z =>
  h (_root_.funext fun l => by rw [← coeff_linear_form u l, z]; rfl)

section
variable {ν : Type} {y : ι → K} (definable_formula_forall_of_reindex : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y)) {N : MvPolynomial (τ ⊕ ι ⊕ ν) k}
include definable_formula_forall_of_reindex
omit [Fintype ι] in
theorem exists_primitive_residue_multiple {t : ν → k} {F : MvPolynomial τ K} (hN : sum_sq_norm_inner_matrix_mul_vec_eq k y F = specialize_coefficients (algebraMap K _ ∘ y) (exists_subst_hom_preserving_constant t N)) {δ : ℕ} (dg : ideal_tuple_condition k y δ F) :
    ∃ δ' ≤ N.totalDegree, ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), coefficient_degree_condition δ' P ∧ exists_subst_hom_preserving_constant t N = C c * P := by
  have is_compatible_lie_extension : exists_subst_hom_preserving_constant t N ≠ 0 := fun z => by
    obtain ⟨a, a0, P, pr, q⟩ := dg
    rw [hN, z, specialize_coefficients, map_zero, eq_comm, mul_eq_zero, C_eq_zero, specialize_coefficients, map_eq_zero_iff _ (map_injective _ definable_formula_forall_of_reindex)] at q
    exact not_isUnit_zero (pr.1 0 fun α => by simp [q.resolve_left a0])
  obtain ⟨a, a0, P, pr, q⟩ := exists_scalar_mul_primitive is_compatible_lie_extension
  refine ⟨_, Finset.sup_le fun α hα => ?_, a, a0, P, ⟨pr, rfl⟩, q⟩
  have : has_normalized_inverse_data N.totalDegree (exists_subst_hom_preserving_constant t N) := normalized_inverse_of_coeff_bound (by
    rintro (l | l | l)
    · exact normalized_inverse_data_variable l
    · exact normalized_inverse_data_constant (totalDegree_X l).le
    · exact normalized_inverse_data_constant ((totalDegree_C _).trans_le zero_le_one)) N
  have := this α
  rw [q, coeff_C_mul] at this
  exact (totalDegree_le_of_dvd_of_isDomain (dvd_mul_left _ _) (mul_ne_zero a0 (mem_support_iff.1 hα))).trans this

theorem matrix_relation_of_modular_compatibility [Fintype ν] {ν' : Type} [Fintype ν'] {μ : ν → MvPolynomial τ K} (hN : ∀ t, sum_sq_norm_inner_matrix_mul_vec_eq k y (∑ j, t j • μ j) = specialize_coefficients (algebraMap K _ ∘ y) (exists_subst_hom_preserving_constant t N))
    {e : ν ↪ ν'} {X : Set (ν' → k)} {δ : ℕ}
    (im : (· ∘ e) '' X ≤ {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), coefficient_degree_condition δ P ∧ exists_subst_hom_preserving_constant t N = C c * P})
    (has_deriv_at_analytic_curve : ∀ x x', (∀ t ∈ X, ideal_tuple_condition k y δ (∑ j, t j • Function.extend e μ 0 j)) → ProjectiveBoxChart X x x' →
      CanonicalAnticommutationRelations k y (∑ j, x' j • Function.extend e μ 0 j) (∑ j, x j • Function.extend e μ 0 j)) {z z' : ν' → k} (h : z = z' ∨ ProjectiveBoxChart X z z') :
    CanonicalAnticommutationRelations k y (∑ j, (z ∘ e) j • μ j) (∑ j, (z' ∘ e) j • μ j) ∧ CanonicalAnticommutationRelations k y (∑ j, (z' ∘ e) j • μ j) (∑ j, (z ∘ e) j • μ j) := by
  rcases h with rfl | h
  · exact ⟨CanonicalAnticommutationRelations.exists_root_reflection_matrix _ _, CanonicalAnticommutationRelations.exists_root_reflection_matrix _ _⟩
  have dg : ∀ t ∈ X, ideal_tuple_condition k y δ (∑ j, t j • Function.extend e μ 0 j) := fun t ht => by
    obtain ⟨c, c0, P, pr, q⟩ := im ⟨t, ht, rfl⟩
    refine ⟨aeval (algebraMap K _ ∘ y) c, (map_ne_zero_iff _ definable_formula_forall_of_reindex).2 c0, P, pr, ?_⟩
    rw [sum_smul_extend_zero e μ t, hN, show exists_subst_hom_preserving_constant (t ∘ e) N = C c * P from q, specialize_coefficients, map_mul, map_C]
    rfl
  rw [← sum_smul_extend_zero e μ z, ← sum_smul_extend_zero e μ z']
  exact ⟨has_deriv_at_analytic_curve _ _ dg (projective_box_chart_symm h), has_deriv_at_analytic_curve _ _ dg h⟩
end

theorem transcendence_under_algebraic_extension (exists_bounded_specializations : UniformPoints_1.projective_box_power_comparison) (ideal_tuple_iff : UniformPoints_1.coeff_mem_adjoin_and_nonzero_criterion) (arithmetic_analytic_parametrization_base_change : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) : UniformPoints_1.matrix_family_of_valuation_compatibility := by
  rintro exists_injective_aeval_in_adjoin etale_multiplicity_eq_mul ⟨c₁, k₁, linear_dependence_of_minpoly_degree_bound⟩ ⟨c₂, k₂, con⟩ has_deriv_at_analytic_curve lie
  obtain ⟨f, kf, hf⟩ : ∃ f : ℕ → ℕ, Computable f ∧ ∀ s, f s = s + s + (s + 2) * s ^ s :=
    ⟨_, ((arithmetic_analytic_parametrization_base_change _ _).2 ((arithmetic_analytic_parametrization_base_change _ _).2 Computable.id Computable.id).1 ((arithmetic_analytic_parametrization_base_change _ _).2 ((arithmetic_analytic_parametrization_base_change _ _).2 Computable.id (Computable.const 2)).1
      ((arithmetic_analytic_parametrization_base_change _ _).2 Computable.id Computable.id).2.2.1).2.1).1, fun _ => rfl⟩
  have a1 : Computable fun s => f s + 1 := ((arithmetic_analytic_parametrization_base_change f fun _ => 1).2 kf (Computable.const 1)).1
  have a2 : Computable fun s => c₂ (c₁ (f s)) := k₂.comp (k₁.comp kf)
  have a3 := ((arithmetic_analytic_parametrization_base_change _ _).2 a1 a2).2.1
  have le_one_sub_inv_mul := ((arithmetic_analytic_parametrization_base_change _ _).2 a3 (Computable.const 1)).1
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, le_one_sub_inv_mul, ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac M hM x x1 top rel U hU
  obtain ⟨n, hn, y, definable_formula_forall_of_reindex, distinguished_filtration, hh, int⟩ := exists_injective_aeval_in_adjoin k K (Fin M) x
  have tb := exists_integer_basis_of_coeff_bound definable_formula_forall_of_reindex top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (finrank_adjoin_le_of_correspondence tb top distinguished_filtration hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, Non_101, hN⟩ := etale_multiplicity_eq_mul k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => valuation_le_of_coeff_le fun α => (valuation_coeff_const_monomial_le _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => UniformBounds_1.log_height_le_of_comparison x O _).trans_eq (by simp)
  replace Non_101 : N.totalDegree ≤ f s := Non_101.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using linear_dependence_of_minpoly_degree_bound (f s) k _ _ _ N cd Non_101
  choose S Sc hS using fun δ => con (c₁ (f s)) k (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => exists_weighted_enumeration (Sc δ)
  have h_loc_19234 : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    definable_formula_forall_of_reindex.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), CanonicalAnticommutationRelations k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      CanonicalAnticommutationRelations k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, upper_half_plane_twist⟩ := exists_bounded_integral_realization (hU i).2
    rw [← hμ] at upper_half_plane_twist
    obtain ⟨δ, dg⟩ := (ideal_tuple_iff k K fg _ ac ne _ y tb _).2.1 (lattice_combination_ne_zero (hU i).1)
    rw [← upper_half_plane_twist] at dg ⊢
    obtain ⟨δ', le, h⟩ := exists_primitive_residue_multiple h_loc_19234 (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans Non_101)⟩, r), matrix_relation_of_modular_compatibility h_loc_19234 hN (im δ').le
      (fun x x' => has_deriv_at_analytic_curve k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, weighted_polynomial_degree, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, weighted_polynomial_degree, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact weighted_polynomial_degree.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, weighted_polynomial_degree, g, fun J => ?_⟩
  obtain ⟨φ, base_change_morphism, h⟩ := hg J
  refine ⟨φ, base_change_morphism, fun O b pd => ?_⟩
  have valuation_bound_of_total_degree := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O valuation_bound_of_total_degree
  rwa [polynomial_norm_pow exists_bounded_specializations, polynomial_norm_pow exists_bounded_specializations, gauss_norm_linear, gauss_norm_linear, ← hh O valuation_bound_of_total_degree.1] at this

end UniformPoints_1.ProjectiveRelations
