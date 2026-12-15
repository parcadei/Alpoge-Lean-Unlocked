import P.ThetaValueCompatibility_M07739
import P.NormShiftedThetaTermLe_M98535
import P.IsIntegralIffMemAddClosure_M15424

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (GradedCoefficientSystem f)} {φ : GradedCoefficientSystem f →+* base_field}

theorem mem_of_mem_sup_adjoin {K : faltings_data} {z w : base_field} (S : Subalgebra ℚ base_field) (hK : ∀ a ∈ K,
    a ∈ S) (hz : z ∈ S)
    (hw : w ∈ K ⊔ IntermediateField.adjoin ℚ {z}) : w ∈ S := by
  have alg : S.IsAlgebraic := fun a _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a
  have le : K ⊔ IntermediateField.adjoin ℚ {z} ≤ alg.toIntermediateField :=
    sup_le (fun a ha => hK a ha) (IntermediateField.adjoin_simple_le_iff.2 hz)
  exact le hw

theorem mem_of_field_generators {K : faltings_data} (β : Module.Basis (Fin n) ℚ K) (S : Subalgebra ℚ base_field)
    (hβ : ∀ i, (β i : base_field) ∈ S)
    (a : base_field) (ha : a ∈ K) : a ∈ S := by
  have e := congrArg K.val (β.sum_repr ⟨a, ha⟩)
  rw [map_sum] at e
  refine (show _ = a from e) ▸ S.sum_mem fun i _ => ?_
  rw [map_rat_smul]
  exact S.smul_mem (hβ i) _

theorem padic_norm_le_one_of_integral {p : ℕ} [Fact p.Prime] (ι : base_field →+* PadicAlgCl p) {a : base_field}
    (ha : IsIntegral ℤ a) : ‖ι a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral
    ((ha.map ι.toIntAlgHom).tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem GaloisRestrictionWitness.galois_restriction_integrality (h : GaloisRestrictionWitness Z φ) {p : ℕ} [Fact p.Prime]
    (ι : base_field →+* PadicAlgCl p)
    (γ : RingAut base_field) {t : GradedCoefficientSystem f} (ht : IsIntegral ℤ (φ t)) (hm : 1 ≤ ‖ι (γ (φ t) - φ t)‖) :
    ∃ v, 1 ≤ ‖ι (γ (φ (graded_coefficient_basis Z v)) - φ (graded_coefficient_basis Z v))‖ := by
  by_contra! c
  refine absurd hm (not_le.2 ?_)
  clear hm
  have ht' := h.is_integral_iff_mem_add_closure.1 ht
  clear ht
  induction ht' using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨v, rfl⟩ := m
    exact c v
  | zero => simp
  | add a b _ _ u v =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u v)
  | neg a _ u => rwa [map_neg, map_neg, ← neg_sub', map_neg, norm_neg]

theorem GaloisRestrictionWitness.integral_embedding_prime_criterion (h : GaloisRestrictionWitness Z φ) {K : faltings_data} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → GradedCoefficientSystem f} (hκ : ∀ i, φ (κ i) = β i) {δ x y : GradedCoefficientSystem f} (δ₀ : δ ≠ 0)
      (int : IsIntegral ℤ (φ δ)) :
    graded_coefficient_relation Z κ δ x y ↔ equivariant_coordinate_condition K (φ δ) (φ x / φ y) := by
  have hw : Function.Injective fun v : Fin (s + 1) → Fin (exists_denominator_of_polynomial_relation f + 1) =>
      (finFunctionFinEquiv v : ℕ) := Fin.val_injective.comp finFunctionFinEquiv.injective
  have key : ∀ (γ : RingAut base_field) (r : GradedCoefficientSystem f), (∀ a, γ (φ a) = φ (equivariant_period_action r a)) →
      (equivariant_period_action r x * y = x * equivariant_period_action r y ↔ γ (φ x / φ y) = φ x / φ y) := by
    intro γ r e
    rw [← h.injective.eq_iff, map_mul, map_mul, ← e, ← e, map_div₀]
    by_cases y₀ : φ y = 0
    · simp [y₀]
    · exact (div_eq_div_iff ((map_ne_zero γ).2 y₀) y₀).symm
  refine ⟨fun H p _ ι γ unit fr => ?_, fun H r hr fix => ?_⟩
  · obtain ⟨r, hr, e⟩ := h.restrict γ.1
    rcases H r hr (fun i => h.injective (by rw [← e, hκ]; exact γ.2 _ (β i).2)) with u | u
    · exact (key γ.1 r e).1 u
    · obtain ⟨_, ⟨v, rfl⟩, -, le⟩ := (h.orbit_condition_iff_mapped_orbit hw δ₀ int).1 u p ι unit
      have := fr _ (padic_norm_le_one_of_integral ι
        (h.is_integral_iff_mem_add_closure.2 (AddSubgroup.subset_closure ⟨v, rfl⟩)))
      beta_reduce at le
      rw [map_one, map_one, norm_one, map_sub, ← e] at le
      rw [pow_one] at this
      exact absurd le (not_le.2 this)
  obtain ⟨γ, e⟩ := (h.extend r hr).2
  by_cases ne : γ (φ x / φ y) = φ x / φ y
  · exact .inl ((key γ r e).2 ne)
  refine .inr ((h.orbit_condition_iff_mapped_orbit hw δ₀ int).2 fun p _ ι unit => ?_)
  let E : RingAut base_field → Subalgebra ℚ base_field := fun σ =>
    AlgHom.equalizer (σ : base_field →+* base_field).toRatAlgHom (AlgHom.id ℚ base_field)
  have hγ : γ ∈ faltings_field_data K := mem_of_field_generators β (E γ) fun i => show γ (β i : base_field) = β i by
    rw [← hκ, e, fix]
  have alg : IsIntegral ℚ (φ x / φ y) := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).isIntegral
  have := IntermediateField.adjoin.finiteDimensional alg
  let L : faltings_data := K ⊔ IntermediateField.adjoin ℚ {φ x / φ y}
  have : NumberField L := NumberField.mk
  obtain ⟨i, hi⟩ := exists_basis_element_moved_by_one (K := K) (L := L) (ι := ι) le_sup_left
    (fun σ fr _ hz => mem_of_mem_sup_adjoin (E σ.1) σ.2 (H p ι σ unit fr) hz)
    (NumberField.RingOfIntegers.basis L) (γ := ⟨γ, hγ⟩)
    ((le_sup_right : _ ≤ L) (IntermediateField.mem_adjoin_simple_self ℚ _)) ne
  have ratio : φ x / φ y ∈ φ.toRatAlgHom.range := by
    rw [div_eq_mul_inv]
    exact mul_mem ⟨x, rfl⟩ (φ.toRatAlgHom.range.inv_mem_of_algebraic (x := ⟨φ y, y, rfl⟩)
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _))
  obtain ⟨t, ht⟩ := mem_of_mem_sup_adjoin φ.toRatAlgHom.range
    (mem_of_field_generators β _ fun i => ⟨κ i, hκ i⟩) ratio (NumberField.RingOfIntegers.basis L i : L).2
  replace ht : φ t = _ := ht
  obtain ⟨v, wed_100⟩ := h.galois_restriction_integrality ι γ (t := t)
    (ht ▸ (NumberField.RingOfIntegers.basis L i).isIntegral_coe.map L.val.toRingHom.toIntAlgHom)
      (ht ▸ hi)
  rw [e, ← map_sub] at wed_100
  refine ⟨_, ⟨v, rfl⟩, fun z₀ => ?_, by simpa only [map_one, norm_one] using wed_100⟩
  beta_reduce at z₀
  rw [z₀, map_zero, norm_zero] at wed_100
  exact absurd wed_100 (by norm_num)

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
