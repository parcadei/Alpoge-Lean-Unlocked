import P.DefinableCoordinateBounds_M63038
import P.ContDiffAtComplexLinearApply_M90400
import P.DegreeBoundOfAlgebraicIndependence_M71471
import P.ExistsExponentialCountingParameters_M60002
import P.ContDiffAtSmulFderivApply_M99259

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.IntermediateFieldGenerators_2.Y
open MvPolynomial Set IntermediateField
open DynamicalSetting_1 (base_field)
open IntegralPolynomialRelations_3 (ZeroFreePolydisc WeightedIrreducibilityBounds U)
open Fintype (card)
open UniformPoints_1.ValuedFieldExtensions_4.S (gen map_gen)
open UniformPoints_1.S (definable_coordinate_bounds definable_total_degree_le)
open UniformPoints_1.W (AdicFiberLiftingHypotheses has_normalized_inverse_data)

section fn
variable {L ω μ : Type} [Field L] [Algebra base_field L] {g j j' : ℕ} {f f' : (ω → L) → L}
def InseparableResidueComparison (g j : ℕ) (f : (ω → L) → L) : Prop := ∃ P, ZeroFreePolydisc (U j g) P ∧ ∀ z, aeval z P = f z
theorem InseparableResidueComparison.mono (h : InseparableResidueComparison g j f) (e : j ≤ j' := by omega) : InseparableResidueComparison g j' f := h.imp fun _ p => ⟨p.1.mono (IntegralPolynomialRelations_3.root_submonoid_le e le_rfl), p.2⟩
theorem InseparableResidueComparison.exists_complex_lattice_realization (h : 2 ≤ g) (i : ω) : InseparableResidueComparison g j fun z : ω → L => z i := ⟨X i, IntegralPolynomialRelations_3.zero_free_polydisc_variable (h.trans (IntegralPolynomialRelations_3.le_upper_bound _ _)) i, fun z => aeval_X z i⟩
theorem InseparableResidueComparison.cont_diff_at_smul_fderiv_apply (h : InseparableResidueComparison g j f) {z z' : ω → L} (s : WeightedIrreducibilityBounds (U j g) z z') : f z = 0 ↔ f z' = 0 := let ⟨P, a, b⟩ := h; b z ▸ b z' ▸ s P a
variable [Fintype ω] (cont_diff_and_polynomial_of_linear_generators : IntegralPolynomialRelations_3.field_valuation_hypothesis)
include cont_diff_and_polynomial_of_linear_generators
theorem InseparableResidueComparison.exi_138 [Fintype μ] (c : card ω + card μ ≤ g) {f : μ → (ω → L) → L} (h : ∀ l, InseparableResidueComparison g j (f l)) :
    InseparableResidueComparison g (j + 1) (fun z => ∑ l, f l z) ∧ InseparableResidueComparison g (j + 1) fun z => ∏ l, f l z := by
  choose P a b using h
  have := (cont_diff_and_polynomial_of_linear_generators L ω μ _ (c.trans (IntegralPolynomialRelations_3.le_upper_bound j g))).2.1 P a
  exact ⟨⟨_, this.1.mono (IntegralPolynomialRelations_3.period_block_projection le_rfl), fun z => by simp only [map_sum, b]⟩, _, this.2.mono (IntegralPolynomialRelations_3.period_block_projection le_rfl), fun z => by simp only [map_prod, b]⟩
theorem InseparableResidueComparison.mul (c : card ω + 2 ≤ g) (h : InseparableResidueComparison g j f) (h' : InseparableResidueComparison g j f') : InseparableResidueComparison g (j + 1) fun z => f z * f' z := by
  simpa using (InseparableResidueComparison.exi_138 (μ := Fin 2) cont_diff_and_polynomial_of_linear_generators (by simpa) (f := ![f, f']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).2
theorem InseparableResidueComparison.pow {n : ℕ} (c : card ω + n ≤ g) (h : InseparableResidueComparison g j f) : InseparableResidueComparison g (j + 1) fun z => f z ^ n := by
  simpa using (InseparableResidueComparison.exi_138 (μ := Fin n) cont_diff_and_polynomial_of_linear_generators (by simpa) (f := fun _ => f) fun _ => h).2
end fn

section chart_linear_comp_eq_transition
variable {K L ν : Type} [Field K] [Field L] [Algebra K L] (V : Finset (ν →₀ ℕ))
abbrev evaluate_at (ξ : ν → L) (l : V) : L := l.1.prod fun i e => ξ i ^ e
def chart_linear_comp_eq_transition (c : V → K) : MvPolynomial ν K := ∑ l : V, monomial l.1 (c l)
theorem evaluate_linear_combination (c : V → K) (ξ : ν → L) : aeval ξ (chart_linear_comp_eq_transition V c) = ∑ l, c l • evaluate_at V ξ l := by
  simp only [chart_linear_comp_eq_transition, map_sum, aeval_monomial, Algebra.smul_def]
theorem coeff_chart_polynomial (c : V → K) (l : V) : (chart_linear_comp_eq_transition V c).coeff l = c l := by
  classical
  simp [chart_linear_comp_eq_transition, coeff_monomial]
theorem coeff_chart_zero_of_not_mem (c : V → K) {α : ν →₀ ℕ} (h : α ∉ V) : (chart_linear_comp_eq_transition V c).coeff α = 0 := by
  classical
  rw [chart_linear_comp_eq_transition, coeff_sum]
  exact Finset.sum_eq_zero fun l _ => (coeff_monomial _ _ _).trans (ite_eq_right fun e : l.1 = α => h (e ▸ l.2))
theorem total_degree_chart_le [Fintype ν] (c : V → K) {n : ℕ} (h : ∀ l ∈ V, ∑ i, l i ≤ n) : (chart_linear_comp_eq_transition V c).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun l _ => (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le (h _ l.2))
theorem chart_polynomial_degree_of_le (c : V → K) {i : ν} {n : ℕ} (h : ∀ l ∈ V, l i ≤ n) : (chart_linear_comp_eq_transition V c).degreeOf i ≤ n :=
  degreeOf_le_iff.2 fun m a => h m (by_contra fun r => mem_support_iff.1 a (coeff_chart_zero_of_not_mem V c r))
theorem ana_100 [Fintype ν] {a : MvPolynomial ν K} {n : ℕ} (h : a.totalDegree ≤ n) : ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun γ m =>
  (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)

theorem fin [Fintype ν] {N d n : ℕ} (h : d ≤ N) (hV : ∀ l ∈ V, ∑ i, l i ≤ n) (ξ : ν → L) (c : Option (Option (Fin d)) → V → K) (b : ∑ l, c none l • evaluate_at V ξ l ≠ 0) {Φ : K → Prop}
    (z : Φ 0) (y : ∀ o l, Φ (c o l)) : ∃ a : Option (Fin (N + 1)) → MvPolynomial ν K, (∀ o, (a o).totalDegree ≤ n ∧ ∀ α, Φ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
      adjoin K (range (definable_coordinate_bounds (evaluate_at V ξ) c)) = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Fin d)) (β := Fin (N + 1)) (by simpa)
  refine ⟨fun o => chart_linear_comp_eq_transition V (c (o.map (Function.invFun e))), fun o => ⟨total_degree_chart_le V _ hV, fun α => ?_⟩, (evaluate_linear_combination V _ ξ).trans_ne b, congrArg _ ?_⟩
  · by_cases m : α ∈ V
    exacts [(congrArg Φ (coeff_chart_polynomial V _ ⟨α, m⟩)).mpr (y _ _), (congrArg Φ (coeff_chart_zero_of_not_mem V _ m)).mpr z]
  · simp only [evaluate_linear_combination]
    exact ((Function.invFun_surjective e.injective).range_comp _).symm

theorem matrix_minor_of_permutation_data [IsAlgClosed K] [Finite ν] {S : Set (ν → K)} {p : ν → K} (m : p ∈ S) : ∃ q ∈ (vanishingIdeal K S).minimalPrimes, p ∈ zeroLocus K q ∧ DynamicalSetting_1.Irred_1 univ (zeroLocus K q) := by
  obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := K) (singleton_subset_iff.2 m))
  have n : p ∈ zeroLocus K q := fun A r => b r p rfl
  have h := a.1.1
  exact ⟨q, a, n, ⟨q, Set.ext fun x => ⟨fun r => ⟨trivial, r⟩, fun r => r.2⟩⟩, ⟨p, n⟩, fun A A' r =>
    (h.mem_or_mem ((IsPrime.vanishingIdeal_zeroLocus (K := K) q).le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩

theorem dist_le_of_rare_residue_error [CharZero K] (sub : UniformBounds_1.parabolic_automorphism_condition) {μ : Type} {Γ : MvPolynomial ν K → Prop} {Ψ : (Option μ → MvPolynomial ν K) → Prop}
    (H : ∀ (L : Type) [Field L] [Algebra K L] (ξ : ν → L), (∀ P, aeval ξ P = 0 ↔ Γ P) → adjoin K (range ξ) = ⊤ → ∀ W : IntermediateField K L, GT.GeneralType_1 K W →
      ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)))
    (ξ : ν → L) (adjoin_image_eq_top_of_base_change : ∀ P, aeval ξ P = 0 ↔ Γ P) (W : IntermediateField K L) (le : W ≤ adjoin K (range ξ)) (gt : GT.GeneralType_1 K W) :
    ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  let η : ν → adjoin K (range ξ) := fun i => ⟨ξ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial ν K, (aeval η P).1 = aeval ξ P := fun P => comp_aeval_apply η (adjoin K (range ξ)).val P
  have j := restrictAlgEquiv le
  have t : adjoin K (range (j : W →ₐ[K] restrict le)) = ⊤ := (congrArg _ j.surjective.range_eq).trans (adjoin_univ _ _)
  obtain ⟨a, a1, a2, a3⟩ := H _ η (fun P => by rw [← adjoin_image_eq_top_of_base_change, ← e, ZeroMemClass.coe_eq_zero]) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)) (restrict le)
    (sub K K _ W j gt (by
      obtain ⟨s, hs⟩ := gt.1
      rw [UniformBounds_1.extension_valuation_condition, ← show (⊤ : IntermediateField K W).map (j : W →ₐ[K] restrict le) = ⊤ from top_le_iff.1 fun x _ => ⟨j.symm x, trivial, j.apply_symm_apply x⟩, ← hs, adjoin_map]
      exact fg_adjoin_of_finite (s.finite_toSet.image _)) ⟨fun x => isAlgebraic_algebraMap (⟨x, t.ge trivial⟩ : adjoin K _)⟩)
  refine ⟨a, a1, fun z => a2 (Subtype.ext ((e _).trans z)), ?_⟩
  rw [← lift_restrict le, a3, lift_adjoin, ← range_comp]
  exact congrArg _ (congrArg _ (funext fun i => by simp only [← e]; rfl))
theorem nz {σ : Type} {v : σ → L} {R : MvPolynomial σ K} (r : ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing K v = Ideal.span {R}) (n : ¬ AlgebraicIndependent K v) : R ≠ 0 ∧ aeval v R = 0 :=
  ⟨fun o => n ((RingHom.injective_iff_ker_eq_bot _).2 (r.trans (Ideal.span_singleton_eq_bot.2 o))), r.ge (Ideal.mem_span_singleton_self _)⟩
theorem localized_indicator_weight_sub_eq {w : Option ν → L} {R : MvPolynomial (Option ν) K} (i : AlgebraicIndependent K (w ∘ some)) (n : R ≠ 0) (z : aeval w R = 0) : 0 < R.degreeOf none := by
  refine Nat.pos_of_ne_zero fun e => ?_
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range R some (Option.some_injective _) (by
    rintro (_ | o) m
    exacts [(mem_vars_iff_degreeOf_ne_zero.1 m e).elim, ⟨o, rfl⟩])
  exact n (by rw [algebraicIndependent_iff.1 i Q ((aeval_rename _ _ _).symm.trans z), map_zero])
theorem algebraic_independent_of_adjoin_eq_top {d D e : ℕ} {w : Option (Fin d) → L} (partial_derivative_relations : ∀ m (f : Option (Fin m) → Option (Fin d)), AlgebraicIndependent K ((w ∘ f) ∘ some) → ¬ AlgebraicIndependent K (w ∘ f) →
      ∃ R, ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing K (w ∘ f) = Ideal.span {R} ∧ R.degreeOf none = definable_total_degree_le K (w ∘ f) ∧ R.totalDegree ≤ D) (e0 : 0 < e) (n : ¬ AlgebraicIndependent K w)
    (h : ∀ Q ≠ (0 : MvPolynomial _ K), Q.totalDegree ≤ D → aeval w Q = 0 → e ≤ Q.degreeOf none) : AlgebraicIndependent K (w ∘ some) ∧ e ≤ definable_total_degree_le K w := by
  classical
  have i : ∀ m (f : Fin m → Fin d), f.Injective → AlgebraicIndependent K (w ∘ some ∘ f) := by
    intro m
    induction m with
    | zero => exact fun _ _ => algebraicIndependent_empty_type
    | succ m ih =>
      intro f j
      by_contra c
      have j' := j.comp (_root_.finSuccEquiv m).symm.injective
      have j'' := (Option.some_injective _).comp j'
      have c' : ¬ AlgebraicIndependent K (w ∘ some ∘ f ∘ (_root_.finSuccEquiv m).symm) := fun a => c ((algebraicIndependent_equiv (_root_.finSuccEquiv m).symm).1 a)
      obtain ⟨R, r1, -, add_le_mul_add_div⟩ := partial_derivative_relations m (some ∘ f ∘ (_root_.finSuccEquiv m).symm) (ih ((f ∘ (_root_.finSuccEquiv m).symm) ∘ some) (j'.comp (Option.some_injective _))) c'
      refine (e0.trans_le (h _ ((map_ne_zero_iff _ (rename_injective _ j'')).2 (nz r1 c').1) ((totalDegree_rename_le _ _).trans add_le_mul_add_div)
        ((aeval_rename _ _ _).trans (nz r1 c').2))).not_ge (degreeOf_le_iff.2 fun γ a => ?_)
      rw [support_rename_of_injective j''] at a
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 a
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).le
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := partial_derivative_relations d id (i d id Function.injective_id) n
  exact ⟨i d id Function.injective_id, (h R (nz r1 n).1 add_le_mul_add_div (nz r1 n).2).trans r2.le⟩
end chart_linear_comp_eq_transition

variable {K L ι : Type} [Field K] [Field L] [Algebra base_field K] [Algebra K L] [Algebra base_field L] [IsScalarTower base_field K L]
theorem ev {ν : Type} (z : ι → K) (x : ν → L) (A : MvPolynomial (ι ⊕ ν) base_field) :
    aeval x (aeval (Sum.elim (C ∘ z) X : _ → MvPolynomial ν K) A) = aeval (Sum.elim (algebraMap K L ∘ z) x) A :=
  (comp_aeval_apply _ ((aeval x : _ →ₐ[K] L).restrictScalars base_field) A).trans (congrArg (aeval · A) (funext fun o => by cases o <;> simp))
theorem mat_100 {N s : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) base_field)} (hT : ∀ A ∈ T, ZeroFreePolydisc s A) (κ : ι → K) : UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 s {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0} := by
  refine ⟨aeval (Sum.elim (C ∘ κ) X) '' T, forall_mem_image.2 fun A m => le_trans ?_ (hT A m).1, Set.ext fun x =>
    ⟨fun h => forall_mem_image.2 fun A m => (ev κ x A).trans (h A m), fun h A m => (ev κ x A).symm.trans (h _ ⟨A, m, rfl⟩)⟩⟩
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m a => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (by cases i <;> simp))).trans (le_totalDegree a))

variable [IsAlgClosed K] [Fintype ι] {N g : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) base_field)} {κ : ι → K} {ξ : Fin N → L} (cont_diff_and_polynomial_of_linear_generators : IntegralPolynomialRelations_3.field_valuation_hypothesis) (finite_closure_of_mul_sub_mul : IntegralPolynomialRelations_3.automorphic_norm_condition) (hT : ∀ A ∈ T, ZeroFreePolydisc g A)
  (adjoin_image_eq_top_of_base_change : ∀ P : MvPolynomial (Fin N) K, aeval ξ P = 0 ↔ ∀ x ∈ {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}, eval x P = 0)
include finite_closure_of_mul_sub_mul hT adjoin_image_eq_top_of_base_change
theorem irreducibility_bounds_base_change {π : Type} [Fintype π] (c : card (ι ⊕ π) + card (Fin N) ≤ g) (o : 1 ≤ g) {p p' : π → K} (h : WeightedIrreducibilityBounds (U 9 g) (Sum.elim κ p) (Sum.elim κ p')) :
    WeightedIrreducibilityBounds g (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) := by
  have key : ∀ {p p' : π → K}, WeightedIrreducibilityBounds (U 9 g) (Sum.elim κ p) (Sum.elim κ p') → ∀ P, ZeroFreePolydisc g P → aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) P = 0 →
      aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) P = 0 := fun {p p'} h P a e => by
    obtain ⟨x, s⟩ := (finite_closure_of_mul_sub_mul K _ _ g c ‹_›).1 L (algebraMap K L ∘ Sum.elim κ p) _ ξ ((IntegralPolynomialRelations_3.WeightedIrreducibilityBounds.map (IsScalarTower.toAlgHom base_field K L) _).symm.trans h)
    refine (s P a).2 ((ev (Sum.elim κ p') x P).symm.trans ((adjoin_image_eq_top_of_base_change _).1 ((ev (Sum.elim κ p') ξ P).trans e) x fun A m => ?_))
    have := (s _ ((hT A m).exists_polynomial_lift_with_support o (f := Sum.map .inl id) (Sum.inl_injective.sumMap Function.injective_id))).1
    rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at this
    exact this ((ev κ ξ A).symm.trans ((adjoin_image_eq_top_of_base_change _).2 fun y r => (ev κ y A).trans (r A m)))
  exact fun P a => ⟨key h.symm P a, key h P a⟩

include cont_diff_and_polynomial_of_linear_generators
theorem trdeg_of_independent_coordinate_polynomials {σ : Type} [Fintype σ] (V : Finset (Fin N →₀ ℕ)) (τ : Finset (σ →₀ ℕ)) {D : ℕ} (hV : ∀ l ∈ V, ∑ i, l i ≤ D) (hτ : ∀ γ ∈ τ, ∑ i, γ i ≤ D)
    (c : card ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N) + (card V + card τ + card σ + card (Fin N) + D + 2) ≤ g) {p p' : (Option σ × V) ⊕ τ → K}
    (h : WeightedIrreducibilityBounds (U 18 g) (Sum.elim κ p) (Sum.elim κ p')) (b : ∑ l, p (.inl (none, l)) • evaluate_at V ξ l ≠ 0) (n : chart_linear_comp_eq_transition τ (p ∘ .inr) ≠ 0)
    (r : aeval (definable_coordinate_bounds (evaluate_at V ξ) fun o l => p (.inl (o, l))) (chart_linear_comp_eq_transition τ (p ∘ .inr)) = 0) :
    ∑ l, p' (.inl (none, l)) • evaluate_at V ξ l ≠ 0 ∧ chart_linear_comp_eq_transition τ (p' ∘ .inr) ≠ 0 ∧ aeval (definable_coordinate_bounds (evaluate_at V ξ) fun o l => p' (.inl (o, l))) (chart_linear_comp_eq_transition τ (p' ∘ .inr)) = 0 := by
  have u := IntegralPolynomialRelations_3.le_upper_bound 9 g
  have s := irreducibility_bounds_base_change finite_closure_of_mul_sub_mul (fun A m => (hT A m).mono u) adjoin_image_eq_top_of_base_change (by rw [← Fintype.card_sum]; omega) (by omega) (h.dist_le_of_approximates_linear (IntegralPolynomialRelations_3.period_block_projection le_rfl))
  have l1 : ∀ {ν : Type} [Fintype ν] {γ : ν →₀ ℕ}, ∑ i, γ i ≤ D → ∀ i, γ i ≤ D := fun h i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  obtain ⟨a, ha, complex_linear_part_basis⟩ : ∃ a : Option σ → ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N → L) → L, (∀ o, InseparableResidueComparison g 4 (a o)) ∧
      ∀ o (p : _ → K), a o (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) = ∑ l, p (.inl (o, l)) • evaluate_at V ξ l :=
    ⟨fun o z => ∑ l : V, z (.inl (.inr (.inl (o, l)))) * ∏ i, z (.inr i) ^ l.1 i, fun o => (InseparableResidueComparison.exi_138 cont_diff_and_polynomial_of_linear_generators (by omega) fun l => .mul cont_diff_and_polynomial_of_linear_generators (by omega) (.exists_complex_lattice_realization (by omega) _)
      (InseparableResidueComparison.exi_138 cont_diff_and_polynomial_of_linear_generators (by omega) fun i => .pow cont_diff_and_polynomial_of_linear_generators (by have := l1 (hV _ l.2) i; omega) (.exists_complex_lattice_realization (by omega) _)).2).1, fun o p => by simp [evaluate_at, Algebra.smul_def, Finsupp.prod_pow]⟩
  have hH : InseparableResidueComparison g 9 fun z => ∑ γ : τ, z (.inl (.inr (.inr γ))) * ((∏ o, a (some o) z ^ γ.1 o) * a none z ^ (D - ∑ o, γ.1 o)) :=
    (InseparableResidueComparison.exi_138 cont_diff_and_polynomial_of_linear_generators (by omega) fun γ => .mul cont_diff_and_polynomial_of_linear_generators (by omega) (.exists_complex_lattice_realization (by omega) _) (.mul cont_diff_and_polynomial_of_linear_generators (by omega)
      (InseparableResidueComparison.exi_138 cont_diff_and_polynomial_of_linear_generators (by omega) fun o => .pow cont_diff_and_polynomial_of_linear_generators (by have := l1 (hτ _ γ.2) o; omega) (ha _)).2 (.pow cont_diff_and_polynomial_of_linear_generators (by omega) (ha _).mono))).1
  have scaled_pairing_coeff_square_bound : ∀ p : (Option σ × V) ⊕ τ → K, ∑ l, p (.inl (none, l)) • evaluate_at V ξ l ≠ 0 → (∑ γ : τ, algebraMap K L (p (.inr γ)) * ((∏ o, (∑ l, p (.inl (some o, l)) • evaluate_at V ξ l) ^ γ.1 o) *
      (∑ l, p (.inl (none, l)) • evaluate_at V ξ l) ^ (D - ∑ o, γ.1 o)) = 0 ↔ aeval (definable_coordinate_bounds (evaluate_at V ξ) fun o l => p (.inl (o, l))) (chart_linear_comp_eq_transition τ (p ∘ .inr)) = 0) := fun p b => by
    rw [← mul_eq_zero_iff_left (pow_ne_zero D b) (b := aeval _ _), evaluate_linear_combination, Finset.mul_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Algebra.smul_def, evaluate_at, Finsupp.prod_pow]
    simp only [definable_coordinate_bounds, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Function.comp_apply, pow_sub₀ _ b (hτ _ γ.2)]
    ring
  have b' := ((ha none).mono.cont_diff_at_smul_fderiv_apply s).not
  have r' := hH.cont_diff_at_smul_fderiv_apply s
  simp only [complex_linear_part_basis] at b' r'
  refine ⟨b'.1 b, fun z => n (Finset.sum_eq_zero fun γ _ => monomial_eq_zero.2 ?_), (scaled_pairing_coeff_square_bound p' (b'.1 b)).1 (r'.1 ((scaled_pairing_coeff_square_bound p b).2 r))⟩
  exact ((InseparableResidueComparison.exists_complex_lattice_realization (by omega) (Sum.inr (Sum.inr γ))).cont_diff_at_smul_fderiv_apply h).2 ((coeff_chart_polynomial τ (p' ∘ .inr) γ).symm.trans (by rw [z]; rfl))

theorem exists_quartic_duplication_matrix (polynomial_condition_of_number_field : UniformPoints_1.S.principal_relation_ideal_degree_bound) (uniform_points_of_valuation_extension : UniformPoints_1.S.intermediate_polynomial_hypothesis_3) (va : UniformPoints_1.ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition) (c0 : card ι + N ≤ g) (top : adjoin K (range ξ) = ⊤) {W : IntermediateField K L} (gt : GT.GeneralType_1 K W) :
    ∃ d ≤ N, ∃ (V : Finset (Fin N →₀ ℕ)) (τ : Finset (Option (Fin d) →₀ ℕ)) (p₀ : (Option (Option (Fin d)) × V) ⊕ τ → K), card ι + card ((Option (Option (Fin d)) × V) ⊕ τ) ≤ AdicFiberLiftingHypotheses 7 12 g ∧
      (∀ l ∈ V, ∑ i, l i ≤ AdicFiberLiftingHypotheses 7 12 g) ∧ (∀ γ ∈ τ, ∑ i, γ i ≤ AdicFiberLiftingHypotheses 7 12 g) ∧ adjoin K (range (definable_coordinate_bounds (evaluate_at V ξ) fun o l => p₀ (.inl (o, l)))) = W ∧
      ∀ p, WeightedIrreducibilityBounds (U 27 (AdicFiberLiftingHypotheses 7 12 g)) (Sum.elim κ p₀) (Sum.elim κ p) → let w := definable_coordinate_bounds (evaluate_at V ξ) fun o l => p (.inl (o, l)); (∑ l, p (.inl (none, l)) • evaluate_at V ξ l ≠ 0 ∧ map (eval p) (gen K _ τ) ≠ 0 ∧
        AlgebraicIndependent K (w ∘ some) ∧ (gen K (Option (Option (Fin d)) × V) τ).degreeOf none ≤ definable_total_degree_le K w) ∧ aeval w (map (eval p) (gen K _ τ)) = 0 := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  obtain ⟨d, integral_exponent_matrix, w, tb, sum_vanishes_iff_on_uniqueness_sets, hw⟩ := uniform_points_of_valuation_extension va K L N g _ ξ (mat_100 hT κ) adjoin_image_eq_top_of_base_change top W gt ⟨W.val⟩
  obtain ⟨a, b, a1, evr_100, exi_122, e⟩ := hw W.val
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := UniformPoints_1.ValuedFieldExtensions_4.S.configuration_map_normalization tb sum_vanishes_iff_on_uniqueness_sets
  rw [show W.val ∘ w = _ from funext e] at f1 f2 map_ring_bifiltration_exp_mul_exp
  clear hw e tb sum_vanishes_iff_on_uniqueness_sets
  have c1 : has_normalized_inverse_data 7 4 g ((g + 2) ^ 2 ^ (N + 16)) := .pow (.resolution_step_of_smooth .measure_singleton_eq_zero) (.pow .exists_exponential_counting_parameters (.add .measure_singleton_eq_zero .exists_exponential_counting_parameters))
  have partial_derivative_relations := polynomial_condition_of_number_field K L N g _ ξ (mat_100 hT κ) adjoin_image_eq_top_of_base_change top _ (le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos (N + 16)).ne' (g + 2)))
  generalize (g + 2) ^ 2 ^ (N + 16) = c at a1 evr_100 c1 partial_derivative_relations
  have d1 : has_normalized_inverse_data 7 7 g ((N + 1) * (c + 2) ^ N) := .mul (.resolution_step_of_smooth .measure_singleton_eq_zero) (.pow (.resolution_step_of_smooth c1) .measure_singleton_eq_zero)
  generalize (N + 1) * (c + 2) ^ N = D at d1 partial_derivative_relations
  obtain ⟨V, v1, v2⟩ := UniformPoints_1.ValuedFieldExtensions_4.S.box (Fin N) c
  obtain ⟨B, u1, mem_subfield_of_algebraic_sequence⟩ := UniformPoints_1.ValuedFieldExtensions_4.S.box (Option (Fin d)) D
  simp only [Fintype.card_option, Fintype.card_fin] at mem_subfield_of_algebraic_sequence v2
  have v3 : has_normalized_inverse_data 7 9 g V.card := (v2.trans_le (Nat.choose_le_pow _ _)).trans (has_normalized_inverse_data.pow (.add c1.mono .measure_singleton_eq_zero) .measure_singleton_eq_zero)
  have triple_sub_one_mul_eq_zero : has_normalized_inverse_data 7 9 g B.card := (mem_subfield_of_algebraic_sequence.trans_le (Nat.choose_le_pow _ _)).trans (has_normalized_inverse_data.pow (.add d1 (.resolution_step_of_smooth .measure_singleton_eq_zero)) (.resolution_step_of_smooth .measure_singleton_eq_zero))
  have z : has_normalized_inverse_data 7 12 g ((d + 1 + 1) * V.card + 20 * AdicFiberLiftingHypotheses 7 9 g + 9) := .add (.add (.mul (.resolution_step_of_smooth (.resolution_step_of_smooth .measure_singleton_eq_zero)) v3) (.mul .exists_exponential_counting_parameters le_rfl)) .exists_exponential_counting_parameters
  have c2 : has_normalized_inverse_data 7 9 g c := c1.mono
  have d2 : has_normalized_inverse_data 7 9 g D := d1.mono
  have g2 : has_normalized_inverse_data 7 9 g g := .measure_singleton_eq_zero
  dsimp only [has_normalized_inverse_data] at v3 triple_sub_one_mul_eq_zero z c2 d2 g2
  generalize AdicFiberLiftingHypotheses 7 12 g = G at z ⊢
  generalize AdicFiberLiftingHypotheses 7 9 g = y at v3 triple_sub_one_mul_eq_zero z c2 d2 g2
  have k : ∀ Q : MvPolynomial (Option (Fin d)) K, Q.totalDegree ≤ D → card Q.support ≤ y := fun Q h =>
    (Fintype.card_coe _).trans_le ((Finset.card_le_card fun γ m => (u1 γ).2 (ana_100 h γ m)).trans triple_sub_one_mul_eq_zero)
  have t := fun Q (h : totalDegree Q ≤ D) => @trdeg_of_independent_coordinate_polynomials K L ι _ _ _ _ _ _ _ _ N G T κ ξ cont_diff_and_polynomial_of_linear_generators finite_closure_of_mul_sub_mul (fun A m => (hT A m).mono (by omega)) adjoin_image_eq_top_of_base_change _ _ V Q.support y (fun l m => ((v1 l).1 m).trans c2)
    (ana_100 (h.trans d2)) (by have := k Q h; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]; omega)
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := partial_derivative_relations _ a b a1 evr_100 f1 f2
  have norm_bound_operator_action : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [evr_100, a1 o]
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ R.support → K, (∀ o, ∑ l : V, p (.inl (o, l)) • evaluate_at V ξ l = aeval ξ (o.elim b a)) ∧ chart_linear_comp_eq_transition _ (p ∘ .inr) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => UniformPoints_1.ValuedFieldExtensions_4.S.sum_coeff_smul_monomial_eq_aeval V (R := o.elim b a) (fun γ m => (v1 γ).2 (ana_100 (norm_bound_operator_action o) γ m)) ξ,
      UniformPoints_1.ValuedFieldExtensions_4.S.rep _ subset_rfl⟩
  have q : definable_coordinate_bounds (evaluate_at V ξ) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b := funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  rw [← q] at f1 f2 map_ring_bifiltration_exp_mul_exp r1
  have k' : card (ι ⊕ (Option (Option (Fin d)) × V) ⊕ R.support) + y ≤ G := by
    have := k R add_le_mul_add_div
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]
    omega
  refine ⟨d, integral_exponent_matrix, V, _, p, Fintype.card_sum.ge.trans (le_self_add.trans k'), fun l m => ((v1 l).1 m).trans (by omega), ana_100 (add_le_mul_add_div.trans (by omega)), map_ring_bifiltration_exp_mul_exp, fun p' h => ?_⟩
  obtain ⟨n0, n1⟩ := nz r1 f2
  obtain ⟨b', n', r'⟩ := t R add_le_mul_add_div (h.dist_le_of_approximates_linear IntegralPolynomialRelations_3.root_submonoid_le) ((p1 none).trans_ne exi_122) (p2.trans_ne n0) (p2.symm ▸ n1)
  have := algebraic_independent_of_adjoin_eq_top (D := D) (fun m f => ?_) (localized_indicator_weight_sub_eq f1 n0 n1) (fun i => n' (algebraicIndependent_iff.1 i _ r')) fun Q n h' r => ?_
  · rw [map_gen]
    exact ⟨⟨b', n', this.1, (UniformPoints_1.ValuedFieldExtensions_4.S.total_degree_gen_le_two _ fun γ m => monomial_le_degreeOf none m).trans this.2⟩, r'⟩
  · have := partial_derivative_relations _ (fun o => chart_linear_comp_eq_transition V fun l => p' (.inl (some (f o), l))) (chart_linear_comp_eq_transition V fun l => p' (.inl (none, l))) (fun o => total_degree_chart_le V _ fun l => (v1 l).1) (total_degree_chart_le V _ fun l => (v1 l).1)
    simp only [evaluate_linear_combination] at this
    exact this
  obtain ⟨x, s⟩ := (finite_closure_of_mul_sub_mul K _ Q.support (U 18 G) ((Nat.add_le_add_left (k Q h') _).trans (k'.trans (IntegralPolynomialRelations_3.le_upper_bound _ _))) ‹_›).1 K _ _ (fun γ => Q.coeff γ) (h.symm.dist_le_of_approximates_linear (IntegralPolynomialRelations_3.period_block_projection le_rfl))
  have e := UniformPoints_1.ValuedFieldExtensions_4.S.rep (R := Q) _ subset_rfl
  obtain ⟨-, m, m'⟩ := t Q h' (p := Sum.elim (p' ∘ .inl) fun γ => Q.coeff γ) (p' := Sum.elim (p ∘ .inl) x) (fun P a => by
    have := s _ (a.exists_polynomial_lift_with_support (le_trans (by omega) (IntegralPolynomialRelations_3.le_upper_bound _ G)) (f := Sum.elim (.inl ∘ .inl) (Sum.elim (.inl ∘ .inr ∘ .inl) .inr)) (by rintro (_ | _ | _) (_ | _ | _) <;> simp))
    rwa [aeval_rename, aeval_rename, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim] at this) b' (e.trans_ne n) ((congrArg _ e).trans r)
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.1 (r1.le m')
  refine le_trans ?_ (chart_polynomial_degree_of_le _ (Sum.elim (p ∘ .inl) x ∘ .inr) fun γ a => monomial_le_degreeOf none a)
  rw [hH, degreeOf_mul_eq n0 (right_ne_zero_of_mul (hH ▸ m))]
  exact le_self_add
end UniformPoints_1.IntermediateFieldGenerators_2.Y
