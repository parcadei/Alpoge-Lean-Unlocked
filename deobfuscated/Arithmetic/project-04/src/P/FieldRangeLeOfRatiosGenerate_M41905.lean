import P.Core_M92971
import P.ContDiffAtSmulFderivApply_M99259
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 FieldCoordinates_2 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace IntegralPolynomialRelations_3.K
namespace ProductCoordinateModel

theorem exists_common_closed_embeddings (k L L' : Type) [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω), Nonempty (L →ₐ[k] Ω) ∧ Nonempty (L' →ₐ[k] Ω) := by
  have : Nontrivial (TensorProduct k L L') :=
    (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := L) (B := L') (algebraMap k L').injective).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct k L L')
  let _ : Field (TensorProduct k L L' ⧸ m) := Ideal.Quotient.field m
  let π := (IsScalarTower.toAlgHom k _ (AlgebraicClosure (TensorProduct k L L' ⧸ m))).comp (Ideal.Quotient.mkₐ k m)
  exact ⟨AlgebraicClosure (TensorProduct k L L' ⧸ m), inferInstance, inferInstance, inferInstance,
    ⟨π.comp Algebra.TensorProduct.includeLeft⟩, ⟨π.comp Algebra.TensorProduct.includeRight⟩⟩

theorem exi_138 (L L' : Type) [Field L] [Field L'] [Algebra base_field L] [Algebra base_field L'] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra base_field Ω)
    (_ : IsAlgClosed Ω), Uncountable Ω ∧ Nonempty (L →ₐ[base_field] Ω) ∧ Nonempty (L' →ₐ[base_field] Ω) := by
  let _ : Algebra base_field ℂ := (IsAlgClosed.lift : base_field →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  obtain ⟨F, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := exists_common_closed_embeddings base_field L L'
  obtain ⟨Ω, _, _, _, ⟨j⟩, ⟨j'⟩⟩ := exists_common_closed_embeddings base_field F ℂ
  exact ⟨Ω, inferInstance, inferInstance, inferInstance,
    (j'.toRingHom.injective.comp Complex.ofReal_injective).uncountable, ⟨j.comp f⟩, ⟨j.comp f'⟩⟩

theorem eval_norm_eq_fiber_product (a : base_field) : ∀ᶠ R in Filter.atTop, NormalizedWeightCoordinates R a := by
  obtain ⟨p, o, e⟩ : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ base_field).2 (Algebra.IsAlgebraic.isAlgebraic a)
  let H : MvPolynomial Unit ℤ := p.toMvPolynomial ()
  filter_upwards [Filter.eventually_ge_atTop H.totalDegree, Filter.eventually_ge_atTop (∑ m ∈ H.support, (H.coeff m).natAbs)] with R a b
  exact ⟨H, fun h => o (Polynomial.toMvPolynomial_injective () (h.trans (map_zero _).symm)), ⟨a, b.trans Nat.lt_two_pow_self.le⟩,
    (aeval_toMvPolynomial _ _ _).trans e⟩

variable {σ κ F Ω : Type} [Field F] [Algebra base_field F] [Field Ω] [Algebra base_field Ω] {g : ℕ}
theorem eventually_closed_projective_embedding (P : MvPolynomial σ base_field) : ∀ᶠ R in Filter.atTop, ZeroFreePolydisc R P := by
  filter_upwards [Filter.eventually_ge_atTop P.totalDegree, eval_norm_eq_fiber_product 0,
    (Filter.eventually_all_finset P.support).2 fun m _ => eval_norm_eq_fiber_product (P.coeff m)] with R a b c
  refine ⟨a, fun m => ?_⟩
  by_cases h : m ∈ P.support
  · exact c m h
  · rwa [notMem_support_iff.1 h]

def derivation_order_submodule (g : ℕ) (a : σ → Ω) (b : Ω) : Prop := ∃ P : MvPolynomial (σ ⊕ Unit) base_field, ZeroFreePolydisc g P ∧
  aeval (Sum.elim a fun _ => b) P = 0 ∧ ∃ t, aeval (Sum.elim a fun _ => t) P ≠ 0

theorem derivation_order_submodule.exists_preimage_of_polynomial_relation [IsAlgClosed F] (h : F →ₐ[base_field] Ω) {z : σ → F} {b : Ω} (r : derivation_order_submodule g (h ∘ z) b) : ∃ c, h c = b := by
  obtain ⟨P, -, e, t, n⟩ := r
  let s : MvPolynomial (σ ⊕ Unit) base_field →ₐ[base_field] Polynomial F := aeval (Sum.elim (Polynomial.C ∘ z) fun _ => Polynomial.X)
  have k : ∀ t, Polynomial.aevalTower h t (s P) = aeval (Sum.elim (h ∘ z) fun _ => t) P := fun t =>
    DFunLike.congr_fun (algHom_ext (f := (Polynomial.aevalTower h t).comp s) (by rintro (i | i) <;> simp [s])) P
  let _ := h.toRingHom.toAlgebra
  have i : IsAlgebraic F b := ⟨s P, fun o => n (by rw [← k, o, map_zero]), (k b).trans e⟩
  exact minpoly.mem_range_of_degree_eq_one F b (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible i.isIntegral))

theorem derivation_order_submodule.small (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (o : 1 ≤ g) {a : Empty → Ω} {b : Ω} (r : derivation_order_submodule g a b) : ∃ c, NormalizedWeightCoordinates (U 1 g) c ∧ algebraMap base_field Ω c = b := by
  obtain rfl : a = Algebra.ofId base_field Ω ∘ Empty.elim := funext (·.elim)
  obtain ⟨c, rfl⟩ := r.exists_preimage_of_polynomial_relation _
  obtain ⟨P, p, e, t, n⟩ := r
  have i : Function.Injective fun _ : Empty ⊕ Unit => () := by rintro (a | a) (b | b) _ <;> first | rfl | contradiction
  refine ⟨c, (cont_diff_and_polynomial_of_linear_generators base_field Unit Empty g (by simpa)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => n ?_, p.exists_polynomial_lift_with_support o i, ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, WeightedIrreducibilityBounds.map (Algebra.ofId base_field Ω) _ P p, ← e]
    congr 2
    funext l
    rcases l with l | l
    exacts [l.elim, rfl]

theorem fg_adjoin_and_is_transcendence_basis (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) [Fintype σ] (o : card σ + 2 ≤ g) {P Q : MvPolynomial σ base_field} (p : ZeroFreePolydisc g P) (q : ZeroFreePolydisc g Q) : ZeroFreePolydisc (U 2 g) (P - Q) := by
  have l := le_upper_bound 1 g
  have a := ((cont_diff_and_polynomial_of_linear_generators base_field σ (Fin 2) g (by simpa)).2.1 ![C ((-1 : ℤ) : base_field), Q]
    (Fin.forall_fin_two.2 ⟨zero_free_polydisc_const (by omega) (rational_weight_normalization (by simp; omega)), q⟩)).2
  have b := ((cont_diff_and_polynomial_of_linear_generators base_field σ (Fin 2) (U 1 g) (by simp; omega)).2.1 ![P, _] (Fin.forall_fin_two.2 ⟨p.mono l, a⟩)).1
  rw [growth_comp_add] at b
  simpa [sub_eq_add_neg] using b

variable [IsAlgClosed Ω] (exp_ad_of_small_fixed_vector : number_field_valuation_product_condition_1)
include exp_ad_of_small_fixed_vector
theorem up {P : MvPolynomial σ base_field} (p : ZeroFreePolydisc g P) : PolynomialMethods.ZeroFreePolydisc (U 1 g) (map (algebraMap base_field Ω) P) :=
  ⟨by simpa [totalDegree, support_map_of_injective _ (algebraMap base_field Ω).injective] using p.1.trans (le_upper_bound 1 g), fun m => by
    rw [coeff_map]; exact (exp_ad_of_small_fixed_vector Ω Empty Empty g (by simp) ‹_›).2.2.2.2.1 _ (p.2 m)⟩

theorem exists_prime_le_of_derivative_det_not_mem {P : MvPolynomial σ Ω} (p : PolynomialMethods.ZeroFreePolydisc g P) : ∃ Q, ZeroFreePolydisc (U 1 g) Q ∧ map (algebraMap base_field Ω) Q = P := by
  have i := (algebraMap base_field Ω).injective
  have l := add_le_succ_growth 0 g
  choose c n e using fun m => (exp_ad_of_small_fixed_vector Ω Empty Empty g (by simp) ‹_›).2.2.2.1 _ (p.2 m)
  obtain ⟨Q, rfl⟩ : ∃ Q, map (algebraMap base_field Ω) Q = P :=
    ⟨∑ m ∈ P.support, monomial m (c m), by simp only [map_sum, map_monomial, e, support_sum_monomial_coeff]⟩
  refine ⟨Q, ⟨?_, fun m => ?_⟩, rfl⟩
  · simpa [totalDegree, support_map_of_injective _ i] using p.1.trans (le_upper_bound 1 g)
  · rw [← i ((e m).trans (coeff_map _ _ _))]
    exact (n m).mono (by simp at l; omega)

section
variable {T : PolynomialMethods.EvenAutomorphicFunctionConditions Ω} {α : Type} [PolynomialMethods.WeightedAutomorphyFactor Ω α] {w w' : T.W} {a a' : α}
omit exp_ad_of_small_fixed_vector [IsAlgClosed Ω] in
theorem eval_frobenius_scaling (a : α) (P) : PolynomialMethods.ev a (map (algebraMap base_field Ω) P) = aeval (PolynomialMethods.WeightedAutomorphyFactor.e (K := Ω) a) P := eval_map _ _ _

theorem eval_relation_of_equiv (h : PolynomialMethods.Eqv T (U 1 g) w a w' a') (P Q) (p : ZeroFreePolydisc g P) (q : ZeroFreePolydisc g Q) :
    T.r w (aeval (PolynomialMethods.WeightedAutomorphyFactor.e a) P) (aeval (PolynomialMethods.WeightedAutomorphyFactor.e a) Q) ↔ T.r w' (aeval (PolynomialMethods.WeightedAutomorphyFactor.e a') P) (aeval (PolynomialMethods.WeightedAutomorphyFactor.e a') Q) := by
  simpa only [eval_frobenius_scaling] using h _ _ (up exp_ad_of_small_fixed_vector p) (up exp_ad_of_small_fixed_vector q)

theorem common_placement_uniqueness (h : ∀ P Q, ZeroFreePolydisc (U 1 g) P → ZeroFreePolydisc (U 1 g) Q → (T.r w (aeval (PolynomialMethods.WeightedAutomorphyFactor.e a) P) (aeval (PolynomialMethods.WeightedAutomorphyFactor.e a) Q) ↔
    T.r w' (aeval (PolynomialMethods.WeightedAutomorphyFactor.e a') P) (aeval (PolynomialMethods.WeightedAutomorphyFactor.e a') Q))) : PolynomialMethods.Eqv T g w a w' a' := fun P Q p q => by
  obtain ⟨P', p', rfl⟩ := exists_prime_le_of_derivative_det_not_mem exp_ad_of_small_fixed_vector p
  obtain ⟨Q', q', rfl⟩ := exists_prime_le_of_derivative_det_not_mem exp_ad_of_small_fixed_vector q
  simpa only [eval_frobenius_scaling] using h P' Q' p' q'

theorem weighted_irreducibility_of_equiv {w w'} (h : PolynomialMethods.Eqv (automorphic_norm_identity_1 Ω) (U 2 g) w a w' a') : WeightedIrreducibilityBounds g (PolynomialMethods.WeightedAutomorphyFactor.e (K := Ω) a) (PolynomialMethods.WeightedAutomorphyFactor.e (K := Ω) a') := fun P p => by
  have l := add_le_succ_growth 0 g
  have := eval_relation_of_equiv exp_ad_of_small_fixed_vector (g := U 1 g) (by rwa [growth_comp_add]) P 0 (p.mono (le_upper_bound 1 g)) (lattice_sum_last_coordinate (by simp at l; omega))
  rw [map_zero, map_zero] at this
  exact this
end

def complex_coordinate_condition (Ω σ : Type) : Type := σ → Ω
instance [Fintype σ] : PolynomialMethods.WeightedAutomorphyFactor Ω (complex_coordinate_condition Ω σ) := ⟨σ, Equiv.refl _⟩

variable [Fintype σ] [Fintype κ] (c : card σ + card κ ≤ g)
include c
theorem valuation_tuple_equivalence_extension {O O' : ValuationSubring Ω} {z z' : σ → Ω} (w : κ → Ω) (o : O ≠ ⊤) (o' : O' ≠ ⊤) (h : valuation_tuple_equivalent (U 3 g) O z O' z') :
    ∃ w', valuation_tuple_equivalent g O (Sum.elim z w) O' (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 1 g := add_le_succ_growth 0 g
  obtain ⟨w', e⟩ := (exp_ad_of_small_fixed_vector Ω σ κ g c ‹_›).2.1 (complex_coordinate_condition Ω σ) (complex_coordinate_condition Ω κ) (U 1 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) ⟨O, o⟩ z ⟨O', o'⟩ z' (common_placement_uniqueness exp_ad_of_small_fixed_vector (h.dist_le_of_approximates_linear (period_block_projection (polynomial_method_bound le_rfl)))) w
  exact ⟨w', eval_relation_of_equiv exp_ad_of_small_fixed_vector e⟩

theorem weighted_irreducibility_bounds_extension (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) {z z' : σ → Ω} (w : κ → Ω) (h : WeightedIrreducibilityBounds (U 6 g) z z') : ∃ w' : κ → Ω, WeightedIrreducibilityBounds g (Sum.elim z w) (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 2 g := add_le_succ_growth 1 g
  have l' : g + 65536 ≤ U 4 g := add_le_succ_growth 3 g
  have m : U 1 (PolynomialMethods.A 1 (U 2 g)) ≤ U 4 g := period_block_projection (polynomial_method_bound le_rfl)
  obtain ⟨w', e⟩ := (exp_ad_of_small_fixed_vector Ω σ κ g c ‹_›).1 (complex_coordinate_condition Ω σ) (complex_coordinate_condition Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) () z () z' (common_placement_uniqueness exp_ad_of_small_fixed_vector fun P Q p q => by
      have := h (P - Q) ((fg_adjoin_and_is_transcendence_basis (σ := σ) cont_diff_and_polynomial_of_linear_generators (by omega) (p.mono m) (q.mono m)).mono (period_block_projection le_rfl))
      rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
      exact this) w
  exact ⟨w', weighted_irreducibility_of_equiv exp_ad_of_small_fixed_vector e⟩

theorem exists_bounded_degree_coefficients [Uncountable Ω] {S : Set (σ ⊕ κ → Ω)} (d : HasBoundedRelationComplexity g S) {a : σ → Ω} {b : κ → Ω} (h : Sum.elim a b ∈ S) :
    (∃ b', Sum.elim a b' ∈ S ∧ ∀ j, derivation_order_submodule (U 5 g) a (b' j)) ∧
      ({b' | Sum.elim a b' ∈ S}.Countable → (∀ j, derivation_order_submodule (U 5 g) a (b j)) ∧ {b' | Sum.elim a b' ∈ S}.ncard ≤ U 4 g) := by
  have l : g + 65536 ≤ U 2 g := add_le_succ_growth 1 g
  have r : ∀ b : κ → Ω, PolynomialMethods.ArithmeticProjectorData Ω (α := complex_coordinate_condition Ω σ) (β := complex_coordinate_condition Ω κ) (PolynomialMethods.A 2 (U 2 g)) a b → ∀ j, derivation_order_submodule (U 5 g) a (b j) := fun b t j => by
    obtain ⟨P, p, e, t, n⟩ := t j
    obtain ⟨Q, q, rfl⟩ := exists_prime_le_of_derivative_det_not_mem exp_ad_of_small_fixed_vector p
    rw [eval_frobenius_scaling] at e n
    exact ⟨Q, q.mono (period_block_projection (polynomial_method_bound le_rfl)), e, t, n⟩
  obtain ⟨⟨b', m, t⟩, u⟩ := (exp_ad_of_small_fixed_vector Ω σ κ g c ‹_›).2.2.1 ‹_› (complex_coordinate_condition Ω σ) (complex_coordinate_condition Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) (fun _ x => Sum.elim x.1 x.2 ∈ S) (fun _ x _ y e => d _ _ (weighted_irreducibility_of_equiv exp_ad_of_small_fixed_vector e)) () a b h
  exact ⟨⟨b', m, r b' t⟩, fun k => ⟨r b (u k).1, (u k).2.trans (polynomial_method_bound le_rfl)⟩⟩

omit c [IsAlgClosed Ω] exp_ad_of_small_fixed_vector [Fintype σ] in
theorem bounded_relation_sum_empty {S : Set (σ → Ω)} (d : HasBoundedRelationComplexity g S) : HasBoundedRelationComplexity (g + 1) {x : Empty ⊕ σ → Ω | x ∘ Sum.inr ∈ S} := fun x y e => d _ _ fun P p => by
  simpa only [aeval_rename] using e _ ((p.mono g.le_succ).exists_polynomial_lift_with_support (by omega) Sum.inr_injective)

omit c [IsAlgClosed Ω] in
theorem field_range_le_of_ratios_generate (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) (c : card σ ≤ g) (z : σ → Ω) : ∃ a : σ → base_field, (∀ i, NormalizedWeightCoordinates (U 7 g) (a i)) ∧ WeightedIrreducibilityBounds g z a := by
  obtain ⟨Ω', _, _, _, _, ⟨f⟩, -⟩ := exi_138 Ω Ω
  have l : g + 65536 ≤ U 1 g := add_le_succ_growth 0 g
  obtain ⟨b, m, r⟩ := (exists_bounded_degree_coefficients exp_ad_of_small_fixed_vector (σ := Empty) (κ := σ) (by simp; omega) (bounded_relation_sum_empty (S := {x : σ → Ω' | WeightedIrreducibilityBounds g z x}) fun _ _ e h => WeightedIrreducibilityBounds.trans h e)
    (a := Empty.elim) (b := f ∘ z) (WeightedIrreducibilityBounds.map f z)).1
  choose a n e using fun j => (r j).small cont_diff_and_polynomial_of_linear_generators ((Nat.le_add_left 1 g).trans (le_upper_bound _ _))
  obtain rfl : b = Algebra.ofId base_field Ω' ∘ a := (funext e).symm
  exact ⟨a, fun i => (n i).mono (period_block_projection (period_block_projection (b := 1) (c := 6) (by omega))), WeightedIrreducibilityBounds.trans m (WeightedIrreducibilityBounds.map _ a).symm⟩

end ProductCoordinateModel
open ProductCoordinateModel
theorem automorphic_norm_of_valuation (exp_ad_of_small_fixed_vector : number_field_valuation_product_condition_1) (cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis) : automorphic_norm_condition := fun F σ κ _ _ _ _ g c _ => by
  have l : g + 65536 ≤ U 1 g := add_le_succ_growth 0 g
  refine ⟨fun L _ _ z z' w h => ?_, fun z => (field_range_le_of_ratios_generate exp_ad_of_small_fixed_vector cont_diff_and_polynomial_of_linear_generators (by omega) z).imp fun _ p => ⟨fun i => (p.1 i).mono root_submonoid_le, p.2⟩,
    fun S d group_action_of_lie_data => ?_, fun O O' z z' w o o' h => valuation_tuple_equivalence_extension exp_ad_of_small_fixed_vector c w o o' (h.dist_le_of_approximates_linear root_submonoid_le)⟩
  · obtain ⟨Ω, _, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := exi_138 L F
    obtain ⟨b, e⟩ := weighted_irreducibility_bounds_extension exp_ad_of_small_fixed_vector c cont_diff_and_polynomial_of_linear_generators (f ∘ w) (((WeightedIrreducibilityBounds.map f z).symm.trans (h.dist_le_of_approximates_linear root_submonoid_le)).trans (WeightedIrreducibilityBounds.map f' z'))
    obtain ⟨b', m, r⟩ := (exists_bounded_degree_coefficients exp_ad_of_small_fixed_vector c (S := {x | WeightedIrreducibilityBounds g (Sum.elim (f ∘ z) (f ∘ w)) x}) (fun _ _ e h => WeightedIrreducibilityBounds.trans h e) e).1
    choose w' k using fun j => (r j).exists_preimage_of_polynomial_relation f'
    obtain rfl : b' = f' ∘ w' := (funext k).symm
    refine ⟨w', ((WeightedIrreducibilityBounds.map f _).trans ?_).trans (WeightedIrreducibilityBounds.map f' _).symm⟩
    rw [Sum.comp_elim, Sum.comp_elim]
    exact m
  · obtain ⟨Ω, _, _, _, _, -⟩ := exi_138 base_field base_field
    let j := Algebra.ofId base_field Ω
    have i : Function.Injective fun a : σ → base_field => j ∘ a := j.toRingHom.injective.comp_left
    have e : {b : σ → Ω | ∃ a ∈ S, WeightedIrreducibilityBounds g a b} = (fun a => j ∘ a) '' S := by
      refine Set.Subset.antisymm (fun b ⟨a, m, s⟩ => ?_) (by rintro _ ⟨a, m, rfl⟩; exact ⟨a, m, WeightedIrreducibilityBounds.map j a⟩)
      obtain ⟨R, r, t⟩ := ((Filter.eventually_ge_atTop g).and ((Filter.eventually_all_finite group_action_of_lie_data).2 fun a _ =>
        Filter.eventually_all.2 fun i => eventually_closed_projective_embedding (X i - C (a i)))).exists
      obtain ⟨a', -, s'⟩ := field_range_le_of_ratios_generate exp_ad_of_small_fixed_vector cont_diff_and_polynomial_of_linear_generators (g := R) (by omega) b
      have m' := d _ _ (s.trans (s'.dist_le_of_approximates_linear r)) m
      refine ⟨a', m', funext fun i => ?_⟩
      have := (s' _ (t a' m' i)).2 (by simp)
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
      exact this.symm
    have k := fun a (m : a ∈ S) => (exists_bounded_degree_coefficients exp_ad_of_small_fixed_vector (σ := Empty) (κ := σ) (by simp; omega) (bounded_relation_sum_empty (S := {b : σ → Ω | ∃ a ∈ S, WeightedIrreducibilityBounds g a b})
      fun _ _ e ⟨a, m, h⟩ => ⟨a, m, h.trans e⟩) (a := Empty.elim) (b := j ∘ a) ⟨a, m, WeightedIrreducibilityBounds.map j a⟩).2
        (show {b : σ → Ω | ∃ a ∈ S, WeightedIrreducibilityBounds g a b}.Countable from e ▸ (group_action_of_lie_data.image _).countable)
    refine ⟨?_, fun a m x => ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨a, m⟩
      · simp
      · rw [← Set.ncard_image_of_injective S i, ← e]
        exact (k a m).2.trans (period_block_projection (b := 1) (by omega))
    · obtain ⟨b, n, h⟩ := ((k a m).1 x).small cont_diff_and_polynomial_of_linear_generators ((Nat.le_add_left 1 g).trans (le_upper_bound _ _))
      rw [← j.toRingHom.injective h]
      exact n.mono (period_block_projection (period_block_projection (b := 1) (c := 6) (by omega)))

end IntegralPolynomialRelations_3.K
