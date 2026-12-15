import P.ExistsGeometricBoundOfGenerators_M74454
set_option autoImplicit false

namespace ValuedFieldExtensions_3.valuation_tuple_relation.ValuedSubspaces_1
open ValuedFieldExtensions_3.DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter IntermediateField Module
noncomputable section
variable {k K K' ι σ : Type} [Field k] [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}

theorem is_transcendence_basis_sum_elim [Algebra K K'] [LocalAutomorphismCompatibility W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (RationalSymplecticTransport W) (derivation_residue_set W' ∘ b)) {a : K'} (h : a ∈ W') :
    (∀ i, b.repr a i ∈ W) ∧ derivation_residue_set W' a = ∑ i, derivation_residue_set W (b.repr a i) • derivation_residue_set W' (b i) := by
  have c := exists_geometric_bound_of_generators b li Finset.univ (b.repr a) (by rwa [b.sum_repr])
  exact ⟨fun i => c i (Finset.mem_univ i), by rw [← residue_sum_smul_3 b li _ _ c, b.sum_repr]⟩
theorem trdeg_of_independent_coordinate_polynomials [Algebra K K'] [LocalAutomorphismCompatibility W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (RationalSymplecticTransport W) (derivation_residue_set W' ∘ b)) :
    finrank (RationalSymplecticTransport W) (RationalSymplecticTransport W') = finrank K K' ∧ ∀ a ∈ W', Algebra.trace K K' a ∈ W ∧
      Algebra.trace (RationalSymplecticTransport W) _ (derivation_residue_set W' a) = derivation_residue_set W (Algebra.trace K K' a) := by
  classical
  let b' : Basis ι (RationalSymplecticTransport W) (RationalSymplecticTransport W') := Basis.mk li fun x _ => by
    obtain ⟨a, h, rfl⟩ := exists_bounded_representative_2 x
    rw [(is_transcendence_basis_sum_elim b li h).2]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have e : ∀ i, b' i = derivation_residue_set W' (b i) := fun i => Basis.mk_apply _ _ i
  have r : ∀ a ∈ W', ∀ i, b'.repr (derivation_residue_set W' a) i = derivation_residue_set W (b.repr a i) := fun a h i => by
    rw [(is_transcendence_basis_sum_elim b li h).2]
    simp only [← e]
    rw [b'.repr_sum_self]
  refine ⟨by rw [finrank_eq_card_basis b, finrank_eq_card_basis b'], fun a h => ?_⟩
  have m := fun i => mul_mem h (generator_membership b li i)
  simp only [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  refine ⟨sum_mem fun i _ => (is_transcendence_basis_sum_elim b li (m i)).1 i, ?_⟩
  rw [residue_finset_sum_1 _ _ fun i _ => (is_transcendence_basis_sum_elim b li (m i)).1 i]
  exact Finset.sum_congr rfl fun i _ => by rw [e, ← derivation_residue_set_mul h (generator_membership b li i), r _ (m i)]

theorem valuation_comparison_of_linear_forms [Algebra k K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K)
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (V : ValuationSubring k) [LocalAutomorphismCompatibility V W] (U : ValuationSubring (adjoin k (Set.range z)))
    [LocalAutomorphismCompatibility U W] {n : ℕ} (b : Basis (Fin n) (adjoin k (Set.range z)) K) (li : LinearIndependent (RationalSymplecticTransport U) (derivation_residue_set W ∘ b))
    (definable_formula_forall_of_reindex : AlgebraicIndependent (RationalSymplecticTransport V) (derivation_residue_set W ∘ z)) (hD : ∀ i j, D i (b j) ∈ W) (hn : derivation_residue_set W (n.factorial : ℕ) ≠ 0) :
    ∃ D', DifferentialGeneratingSystem (k := RationalSymplecticTransport V) (derivation_residue_set W ∘ z) D' ∧ ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (derivation_residue_set W a) = derivation_residue_set W (D i a) := by
  have lb : ∀ i (x y : K), D i (x * y) = x * D i y + y * D i x := fun i x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  let S : Subsemiring K :=
    { carrier := {a | a ∈ W ∧ (∀ i, D i a ∈ W) ∧ derivation_residue_set W a ∈ adjoin (RationalSymplecticTransport V) (Set.range (derivation_residue_set W ∘ z))}
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun i => by rw [lb]; exact add_mem (mul_mem x.1 (y.2.1 i)) (mul_mem y.1 (x.2.1 i)),
        by rw [derivation_residue_set_mul x.1 y.1]; exact mul_mem x.2.2 y.2.2⟩
      one_mem' := ⟨one_mem W, fun i => by rw [Derivation.map_one_eq_zero]; exact zero_mem W, by rw [residue_action_one]; exact one_mem _⟩
      add_mem' := fun x y => ⟨add_mem x.1 y.1, fun i => by rw [map_add]; exact add_mem (x.2.1 i) (y.2.1 i),
        by rw [derivation_residue_set_add x.1 y.1]; exact add_mem x.2.2 y.2.2⟩
      zero_mem' := ⟨zero_mem W, fun i => by rw [map_zero]; exact zero_mem W, by rw [residue_eq_zero_iff_lt_one]; exact zero_mem _⟩ }
  have relation_scale : ∀ j, z j ∈ W := fun j => mem_of_residue_ne_zero (definable_formula_forall_of_reindex.linearIndependent.ne_zero j)
  have h_loc_25205 : ∀ j, z j ∈ S := fun j => ⟨relation_scale j, fun i => by rw [du]; split_ifs; exacts [one_mem W, zero_mem W], subset_adjoin _ _ ⟨j, rfl⟩⟩
  have cS : ∀ q ∈ V, algebraMap k K q ∈ S := fun q h => ⟨is_algebraic_of_mem_2.2 h, fun i => by rw [Derivation.map_algebraMap]; exact zero_mem W,
    by rw [← algebra_map_transport (W := V)]; exact IntermediateField.algebraMap_mem _ _⟩
  have coefficient_ring_hom_1 : ∀ u ∈ S, derivation_residue_set W u ≠ 0 → u⁻¹ ∈ S := fun u h r => ⟨inv_mem_of_residue_ne_zero_1 r, fun i => by
    rw [Derivation.leibniz_inv, smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (inv_mem_of_residue_ne_zero_1 r) 2)) (h.2.1 i), by rw [residue_inv_mul r]; exact inv_mem h.2.2⟩
  have lm : LinearIndependent (RationalSymplecticTransport V) (derivation_residue_set W ∘ fun m : σ →₀ ℕ => ∏ j, z j ^ m j) := by
    have := (MvPolynomial.basisMonomials σ (RationalSymplecticTransport V)).linearIndependent.map' (MvPolynomial.aeval (derivation_residue_set W ∘ z)).toLinearMap
      (LinearMap.ker_eq_bot.2 definable_formula_forall_of_reindex)
    convert this using 1
    funext m
    rw [Function.comp_apply, residue_prod _ _ fun j _ => pow_mem (relation_scale j) _]
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, residue_pow_1 (relation_scale _)]
  have chart_linear_comp_eq_transition : ∀ P : MvPolynomial σ k, ∃ q : k, ∃ u ∈ S, derivation_residue_set W u ≠ 0 ∧ MvPolynomial.aeval z P = algebraMap k K q * u := fun P => by
    obtain ⟨q, c, h, e, u⟩ := exists_primitive_residue_multiple _ lm P.support fun m => P.coeff m
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [Algebra.smul_def] at e u
    rcases u with rfl | u
    · exact ⟨0, 1, one_mem S, by rw [residue_action_one]; exact one_ne_zero, by rw [e, map_zero, zero_mul, zero_mul]⟩
    · exact ⟨q, _, sum_mem fun m x => mul_mem (cS _ (h m x).1) (prod_mem fun j _ => pow_mem (h_loc_25205 j) _), u, e⟩
  have fr : ∀ c : adjoin k (Set.range z), ∃ q : k, ∃ u ∈ S, derivation_residue_set W u ≠ 0 ∧ algebraMap _ K c = algebraMap k K q * u := fun c => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_range_iff k z c.1).1 c.2
    obtain ⟨q, u, h, r, x⟩ := chart_linear_comp_eq_transition P
    obtain ⟨q', u', h', r', x'⟩ := chart_linear_comp_eq_transition Q
    refine ⟨q / q', u * u'⁻¹, mul_mem h (coefficient_ring_hom_1 _ h' r'), ?_, e.trans ?_⟩
    · rw [derivation_residue_set_mul h.1 (inv_mem_of_residue_ne_zero_1 r'), residue_inv_mul r']; exact mul_ne_zero r (inv_ne_zero r')
    · rw [x, x', map_div₀, mul_div_mul_comm, div_eq_mul_inv u]
  have complexity_functional_splitting : ∀ c ∈ U, algebraMap _ K c ∈ S := fun c h => by
    obtain ⟨q, u, m, r, e⟩ := fr c
    have := mul_mem ((is_algebraic_of_mem_2 (W' := W)).2 h) (inv_mem_of_residue_ne_zero_1 r)
    rw [e, mul_inv_cancel_right₀ (ne_zero_of_residue_ne_zero r)] at this
    rw [e]
    exact mul_mem (cS q (is_algebraic_of_mem_2.1 this)) m
  have valuation_specialization_of_integral_generator : ∀ i, ∀ a ∈ W, D i a ∈ W := fun i a h => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun j _ => ?_
    have := complexity_functional_splitting _ ((is_transcendence_basis_sum_elim b li h).1 j)
    rw [Algebra.smul_def, lb]
    exact add_mem (mul_mem this.1 (hD i j)) (mul_mem (generator_membership b li j) (this.2.1 i))
  have lc : ∀ i (q : k) (x : K), D i (algebraMap k K q * x) = algebraMap k K q * D i x := fun i q x => by
    rw [lb, Derivation.map_algebraMap, mul_zero, add_zero]
  have cont_diff_at_smul_fderiv_apply : ∀ i, ∀ a ∈ W, derivation_residue_set W a = 0 → derivation_residue_set W (D i a) = 0 := fun i a h r => by
    obtain ⟨c, c', -, e, u⟩ := exists_primitive_residue_multiple b li Finset.univ (b.repr a)
    rw [b.sum_repr] at e
    rcases u with rfl | u
    · rw [e, map_zero, zero_mul, map_zero, residue_eq_zero_iff_lt_one]
    obtain ⟨q, u', m, r', e'⟩ := fr c
    rw [e', mul_assoc] at e
    rw [derivation_residue_eq_zero_iff_valuation_lt_one h, e, map_mul, map_mul, valuation_eq_one u, valuation_eq_one r', mul_one, mul_one] at r
    rw [derivation_residue_eq_zero_iff_valuation_lt_one (valuation_specialization_of_integral_generator i a h), e, lc, map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (valuation_specialization_of_integral_generator i _ (mul_mem m.1 (mem_of_residue_ne_zero u))))).trans_lt r
  have ex : ∀ i, ∃ D' : Derivation (RationalSymplecticTransport V) (RationalSymplecticTransport W) (RationalSymplecticTransport W), ∀ a ∈ W, D' (derivation_residue_set W a) = derivation_residue_set W (D i a) := fun i => by
    obtain ⟨T, t⟩ := bounded_generated_family_transfer (W := W) (W' := W) (D i).toLinearMap.toAddMonoidHom (valuation_specialization_of_integral_generator i) (cont_diff_at_smul_fderiv_apply i)
    replace t : ∀ a ∈ W, T (derivation_residue_set W a) = derivation_residue_set W (D i a) := t
    have t1 : ∀ (c : RationalSymplecticTransport V) x, T (c • x) = c • T x := fun c x => by
      obtain ⟨c, hc, rfl⟩ := exists_bounded_representative_2 c
      obtain ⟨x, hx, rfl⟩ := exists_bounded_representative_2 x
      rw [← residue_smul_2 hc hx, t _ (smul_mem' hc hx), t _ hx, ← residue_smul_2 hc (valuation_specialization_of_integral_generator i x hx), Derivation.map_smul]
    have t2 : ∀ x y, T (x * y) = x • T y + y • T x := fun x y => by
      obtain ⟨x, hx, rfl⟩ := exists_bounded_representative_2 x
      obtain ⟨y, hy, rfl⟩ := exists_bounded_representative_2 y
      rw [← derivation_residue_set_mul hx hy, t _ (mul_mem hx hy), t _ hx, t _ hy, lb, derivation_residue_set_add (mul_mem hx (valuation_specialization_of_integral_generator i y hy)) (mul_mem hy (valuation_specialization_of_integral_generator i x hx)),
        derivation_residue_set_mul hx (valuation_specialization_of_integral_generator i y hy), derivation_residue_set_mul hy (valuation_specialization_of_integral_generator i x hx), smul_eq_mul, smul_eq_mul]
    exact ⟨Derivation.mk' ⟨⟨T, map_add T⟩, t1⟩ t2, t⟩
  choose D' d using ex
  have sp : Submodule.span (adjoin (RationalSymplecticTransport V) (Set.range (derivation_residue_set W ∘ z))) (Set.range (derivation_residue_set W ∘ b)) = ⊤ := top_unique fun x _ => by
    obtain ⟨a, h, rfl⟩ := exists_bounded_representative_2 x
    rw [(is_transcendence_basis_sum_elim b li h).2]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, algebra_map_transport]
    exact Submodule.smul_mem _ (⟨_, (complexity_functional_splitting _ ((is_transcendence_basis_sum_elim b li h).1 j)).2.2⟩ : adjoin (RationalSymplecticTransport V) (Set.range (derivation_residue_set W ∘ z)))
      (Submodule.subset_span ⟨j, rfl⟩)
  have fd : FiniteDimensional (adjoin (RationalSymplecticTransport V) (Set.range (derivation_residue_set W ∘ z))) (RationalSymplecticTransport W) :=
    ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, sp⟩⟩
  refine ⟨D', ⟨fun i j => ?_, definable_formula_forall_of_reindex, fd, by_contra fun x => hn ?_⟩, fun i a h => ⟨valuation_specialization_of_integral_generator i a h, d i a h⟩⟩
  · rw [Function.comp_apply, d i _ (relation_scale j), du]
    split_ifs
    exacts [residue_action_one, residue_eq_zero_iff_lt_one]
  · have e := Algebra.trace_algebraMap (S := RationalSymplecticTransport W) (1 : adjoin (RationalSymplecticTransport V) (Set.range (derivation_residue_set W ∘ z)))
    rw [Algebra.trace_eq_zero_of_not_isSeparable x, LinearMap.zero_apply, nsmul_one] at e
    have e' := congrArg (algebraMap _ (RationalSymplecticTransport W)) e
    rw [map_zero, map_natCast] at e'
    obtain ⟨j, y⟩ := Nat.dvd_factorial finrank_pos ((finrank_le_of_span_eq_top sp).trans_eq (Fintype.card_fin n))
    rw [derivation_residue_nat, y, Nat.cast_mul, ← e', zero_mul]

theorem bounded_product_ring_adjoin [Algebra 𝕜 K] [BoundedProductRing 𝕜 K] [Finite σ] (z : σ → K) : BoundedProductRing 𝕜 (adjoin 𝕜 (Set.range z)) where
  toCharZero := charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  reg a x := by
    obtain ⟨q, e⟩ := mem_bot.1 (BoundedProductRing.reg _ (x.algHom (adjoin 𝕜 (Set.range z)).val))
    exact mem_bot.2 ⟨q, Subtype.ext e⟩
  fg := by
    suffices h : adjoin 𝕜 (Set.range fun j => (⟨z j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin 𝕜 (Set.range z))) = ⊤ from
      h ▸ fg_adjoin_of_finite (Set.finite_range _)
    refine top_unique ?_
    rintro ⟨a, h⟩ -
    induction h using adjoin_induction with
    | mem x m => obtain ⟨j, rfl⟩ := m; exact subset_adjoin _ _ ⟨j, rfl⟩
    | algebraMap q => exact IntermediateField.algebraMap_mem _ q
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy

end
end ValuedFieldExtensions_3.valuation_tuple_relation.ValuedSubspaces_1
namespace ValuedFieldExtensions_3.valuation_tuple_relation
open ValuedFieldExtensions_3.DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open ValuedSubspaces_1 Filter IntermediateField
theorem valuation_lifting_condition_holds_1 : valuation_lifting_condition_15 𝕜 := fun W r K K' _ _ _ _ _ _ _ _ => by
  refine ⟨fun _ => (r.ind K K' _ _ (Module.finBasis K K').linearIndependent).mono fun p h _ => trdeg_of_independent_coordinate_polynomials _ h, fun σ _ _ z D f => ?_⟩
  haveI := bounded_product_ring_adjoin (𝕜 := 𝕜) z
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  haveI := f.fin
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K
  filter_upwards [r.ind _ K _ _ b.linearIndependent, r.exists_bounded_specializations K σ z f.ind, r.map _ K (IsScalarTower.toAlgHom 𝕜 (adjoin 𝕜 (Set.range z)) K),
    eventually_all.2 fun i => eventually_all.2 fun j => r.mem K (D i (b j)),
    eventually_residue_ne_zero_1 (K := K) r (Nat.cast_ne_zero.2 (Module.finrank (adjoin 𝕜 (Set.range z)) K).factorial_ne_zero)] with p h1 h2 h3 h4 h5 _
  obtain ⟨β, e⟩ := exists_compatible_residue_map (algebraMap (adjoin 𝕜 (Set.range z)) K) h3
  letI : LocalAutomorphismCompatibility (W _ p) (W K p) := ⟨β, e⟩
  exact valuation_comparison_of_linear_forms z D f.dual _ _ b h1 h2 h4 h5
end ValuedFieldExtensions_3.valuation_tuple_relation
