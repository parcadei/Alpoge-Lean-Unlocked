import P.NumberFieldCoordinateConditions_M25323
set_option autoImplicit false

namespace ValuedFieldExtensions_3.valuation_tuple_relation
open ValuedFieldExtensions_3.DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open IntermediateField Filter Submodule IsLocalRing
noncomputable section
namespace intermediate_field_analyticity_2
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}
def exists_residue_hom (W : ValuationSubring K) : W →+* RationalSymplecticTransport W := residue W
theorem linear_map_eq_on_root_span (h : a ∈ W) : derivation_residue_set W a = exists_residue_hom W ⟨a, h⟩ := dif_pos h
theorem derivation_residue_eq_residue (a : W) : derivation_residue_set W a = exists_residue_hom W a := dif_pos a.2
theorem residue_eq_zero_of_not_mem_3 (h : a ∉ W) : derivation_residue_set W a = 0 := dif_neg h
theorem residue_eq_zero_iff_lt_one : derivation_residue_set W 0 = 0 := (derivation_residue_eq_residue 0).trans (map_zero _)
theorem residue_action_one : derivation_residue_set W 1 = 1 := (derivation_residue_eq_residue 1).trans (map_one _)
theorem derivation_residue_set_add (h : a ∈ W) (k : b ∈ W) : derivation_residue_set W (a + b) = derivation_residue_set W a + derivation_residue_set W b :=
  (derivation_residue_eq_residue ((⟨a, h⟩ : W) + ⟨b, k⟩)).trans (by rw [map_add, linear_map_eq_on_root_span h, linear_map_eq_on_root_span k])
theorem residue_sub (h : a ∈ W) (k : b ∈ W) : derivation_residue_set W (a - b) = derivation_residue_set W a - derivation_residue_set W b :=
  (derivation_residue_eq_residue ((⟨a, h⟩ : W) - ⟨b, k⟩)).trans (by rw [map_sub, linear_map_eq_on_root_span h, linear_map_eq_on_root_span k])
theorem derivation_residue_set_mul (h : a ∈ W) (k : b ∈ W) : derivation_residue_set W (a * b) = derivation_residue_set W a * derivation_residue_set W b :=
  (derivation_residue_eq_residue ((⟨a, h⟩ : W) * ⟨b, k⟩)).trans (by rw [map_mul, linear_map_eq_on_root_span h, linear_map_eq_on_root_span k])
theorem residue_pow_1 (h : a ∈ W) (n : ℕ) : derivation_residue_set W (a ^ n) = derivation_residue_set W a ^ n := (derivation_residue_eq_residue ((⟨a, h⟩ : W) ^ n)).trans (by rw [map_pow, linear_map_eq_on_root_span h])
theorem residue_finset_sum_1 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : derivation_residue_set W (∑ i ∈ s, f i) = ∑ i ∈ s, derivation_residue_set W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact residue_eq_zero_iff_lt_one
  | insert a s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, derivation_residue_set_add (h a) (sum_mem fun i _ => h i), ih]
theorem residue_prod {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : derivation_residue_set W (∏ i ∈ s, f i) = ∏ i ∈ s, derivation_residue_set W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact residue_action_one
  | insert a s n ih => rw [Finset.prod_insert n, Finset.prod_insert n, derivation_residue_set_mul (h a) (prod_mem fun i _ => h i), ih]
theorem exists_bounded_representative_2 (x : RationalSymplecticTransport W) : ∃ a ∈ W, derivation_residue_set W a = x := let ⟨a, e⟩ := residue_surjective (R := W) x; ⟨a, a.2, (derivation_residue_eq_residue a).trans e⟩
theorem residue_eq_zero_iff_valuation_lt_one_3 (h : a ∈ W) : derivation_residue_set W a = 0 ↔ W.valuation a < 1 := by
  rw [linear_map_eq_on_root_span h]; exact (residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem mem_residue_set_iff_conjugate (h : a ∈ W) : derivation_residue_set W a = 0 ↔ a = 0 ∨ a⁻¹ ∉ W := (residue_eq_zero_iff_valuation_lt_one_3 h).trans (W.mem_nonunits_iff.symm.trans W.mem_nonunits_iff_or)
theorem residue_inv_mul (a : K) : derivation_residue_set W a⁻¹ = (derivation_residue_set W a)⁻¹ := by
  by_cases z : a = 0
  · simp [z, residue_eq_zero_iff_lt_one]
  by_cases h : a ∈ W <;> by_cases k : a⁻¹ ∈ W
  · exact eq_inv_of_mul_eq_one_left (by rw [← derivation_residue_set_mul k h, inv_mul_cancel₀ z, residue_action_one])
  · rw [residue_eq_zero_of_not_mem_3 k, (mem_residue_set_iff_conjugate h).2 (.inr k), inv_zero]
  · rw [residue_eq_zero_of_not_mem_3 h, (mem_residue_set_iff_conjugate k).2 (.inr (by rwa [inv_inv])), inv_zero]
  · exact ((W.mem_or_inv_mem a).elim h k).elim
theorem eq_zero_of_orthogonal_brackets {W : ValuationSubring 𝕜} {p : ℕ} [hp : Fact p.Prime] [CharP (RationalSymplecticTransport W) p] : PerfectField (RationalSymplecticTransport W) := by
  let := ZMod.algebra (RationalSymplecticTransport W) p
  have : Algebra.IsAlgebraic (ZMod p) (RationalSymplecticTransport W) := ⟨fun x => by
    obtain ⟨a, h, rfl⟩ := exists_bounded_representative_2 x
    obtain ⟨f, n, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ 𝕜).2 (Algebra.IsAlgebraic.isAlgebraic a)
    refine ⟨f.primPart.map (Int.castRingHom _), fun z => (Nat.prime_iff_prime_int.1 hp.1).not_unit (f.isPrimitive_primPart _
      ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        (by simpa using congrArg (·.coeff i) z))), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, linear_map_eq_on_root_span h, RingHom.ext_int (RingHom.comp _ _) ((exists_residue_hom W).comp (Int.castRingHom W)),
      ← Polynomial.hom_eval₂, W.subtype_injective (a₂ := 0) ((Polynomial.hom_eval₂ _ _ W.subtype _).trans (by
        rw [RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ 𝕜)]; exact Polynomial.aeval_primPart_eq_zero n e)), map_zero]⟩
  exact Algebra.IsAlgebraic.perfectField (ZMod p)
theorem exists_pair_matrix_of_comap {α : K →+* K'} (e : W'.comap α = W) : ∃ β, pair_indexed_matrix W W' α β := by
  subst e
  refine ⟨Ideal.Quotient.lift _ ((exists_residue_hom W').comp ((α.comp (W'.comap α).subtype).codRestrict W' fun a => a.2)) fun a h =>
    (linear_map_eq_on_root_span (W := W') (a := α a) a.2).symm.trans ((mem_residue_set_iff_conjugate (W := W') (a := α a) a.2).2 (((mem_residue_set_iff_conjugate a.2).1 ((derivation_residue_eq_residue a).trans ((residue_eq_zero_iff a).2 h))).imp
      (fun z => by rw [z, map_zero]) fun z t => z (show α _ ∈ W' by rwa [map_inv₀]))), rfl, fun a => ?_⟩
  by_cases h : a ∈ W'.comap α
  · rw [linear_map_eq_on_root_span h, linear_map_eq_on_root_span (show α a ∈ W' from h)]; rfl
  · rw [residue_eq_zero_of_not_mem_3 h, residue_eq_zero_of_not_mem_3 (show α a ∉ W' from h)]; exact RingHom.map_zero _
variable [Algebra K K'] [o : LocalAutomorphismCompatibility W W'] {g : K'} {U : Submodule K K'}
theorem algebra_map_mem_valuation_iff : algebraMap K K' a ∈ W' ↔ a ∈ W := by rw [← o.bounded_rename_monomial_mul_var.1]; rfl
theorem derivation_residue_set_algebra_map (a : K) : derivation_residue_set W' (algebraMap K K' a) = algebraMap (RationalSymplecticTransport W) (RationalSymplecticTransport W') (derivation_residue_set W a) := (o.bounded_rename_monomial_mul_var.2 a).symm
theorem smul_mem_subring_matrix (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := (Algebra.smul_def a g).symm ▸ mul_mem (algebra_map_mem_valuation_iff.2 h) k
theorem residue_smul_2 (h : a ∈ W) (k : g ∈ W') : derivation_residue_set W' (a • g) = derivation_residue_set W a • derivation_residue_set W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, derivation_residue_set_mul (algebra_map_mem_valuation_iff.2 h) k, derivation_residue_set_algebra_map (W := W)]
theorem mem_residue_image_iff_2 {x : RationalSymplecticTransport W'} : x ∈ disjoint_average_norm_dist_bounds W W' U ↔ ∃ g ∈ U, g ∈ W' ∧ derivation_residue_set W' g = x := by
  refine ⟨fun h => ?_, fun ⟨g, a, _, e⟩ => subset_span ⟨g, a, e⟩⟩
  induction h using span_induction with
  | mem x h =>
    obtain ⟨g, a, rfl⟩ := h
    by_cases k : g ∈ W'
    exacts [⟨g, a, k, rfl⟩, ⟨0, zero_mem _, zero_mem _, residue_eq_zero_iff_lt_one.trans (residue_eq_zero_of_not_mem_3 k).symm⟩]
  | zero => exact ⟨0, zero_mem _, zero_mem _, residue_eq_zero_iff_lt_one⟩
  | add x y _ _ a b =>
    obtain ⟨g, a, c, rfl⟩ := a
    obtain ⟨g', b, d, rfl⟩ := b
    exact ⟨_, add_mem a b, add_mem c d, derivation_residue_set_add c d⟩
  | smul c x _ a =>
    obtain ⟨g, a, b, rfl⟩ := a
    obtain ⟨t, d, rfl⟩ := exists_bounded_representative_2 c
    exact ⟨_, U.smul_mem t a, smul_mem_subring_matrix d b, residue_smul_2 d b⟩
variable {ι : Type} {f : ι → K'}
theorem residue_sum_smul (s : Finset ι) (h : ∀ i, f i ∈ W') {c : ι → K} (k : ∀ i, c i ∈ W) :
    ∑ i ∈ s, c i • f i ∈ W' ∧ derivation_residue_set W' (∑ i ∈ s, c i • f i) = ∑ i ∈ s, derivation_residue_set W (c i) • derivation_residue_set W' (f i) :=
  ⟨sum_mem fun i _ => smul_mem_subring_matrix (k i) (h i), (residue_finset_sum_1 s fun i => smul_mem_subring_matrix (k i) (h i)).trans
    (Finset.sum_congr rfl fun i _ => residue_smul_2 (k i) (h i))⟩
theorem exists_extension_matrix_data [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (RationalSymplecticTransport W) (derivation_residue_set W' ∘ f)) (c : ι → K) (z : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ (∀ i, (c j)⁻¹ * c i ∈ W) ∧ derivation_residue_set W' (∑ i, ((c j)⁻¹ * c i) • f i) ≠ 0 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 z
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, m⟩ := Finite.exists_max fun i => W.valuation (c i)
  have eventually_eq_of_equal_invariants : c j ≠ 0 := fun e => n (by simpa [e] using m i)
  have k : ∀ i, (c j)⁻¹ * c i ∈ W := fun i => (W.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (m i) zero_le)
  refine ⟨j, eventually_eq_of_equal_invariants, k, fun e => ?_⟩
  have := Fintype.linearIndependent_iff.1 l _ ((residue_sum_smul _ h k).2.symm.trans e) j
  rw [inv_mul_cancel₀ eventually_eq_of_equal_invariants, residue_action_one] at this
  exact one_ne_zero this
theorem co [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (RationalSymplecticTransport W) (derivation_residue_set W' ∘ f)) {c : ι → K} (k : ∑ i, c i • f i ∈ W') :
    (∀ i, c i ∈ W) ∧ (derivation_residue_set W' (∑ i, c i • f i) = 0 → ∀ i, derivation_residue_set W (c i) = 0) := by
  suffices t : ∀ i, c i ∈ W from ⟨t, fun e => Fintype.linearIndependent_iff.1 l _ ((residue_sum_smul _ h t).2.symm.trans e)⟩
  by_cases z : c = 0
  · simp [z]
  obtain ⟨j, eventually_eq_of_equal_invariants, a, b⟩ := exists_extension_matrix_data h l c z
  have : c j ∈ W := by_contra fun n => b (by
    simp only [mul_smul, ← Finset.smul_sum]
    rw [residue_smul_2 ((W.mem_or_inv_mem _).resolve_left n) k, residue_inv_mul, residue_eq_zero_of_not_mem_3 n, inv_zero, zero_smul])
  exact fun i => mul_inv_cancel_left₀ eventually_eq_of_equal_invariants (c i) ▸ mul_mem this (a i)
theorem residue_span_le_span_image [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (RationalSymplecticTransport W) (derivation_residue_set W' ∘ f)) :
    disjoint_average_norm_dist_bounds W W' (span K (Set.range f)) ≤ span _ (Set.range (derivation_residue_set W' ∘ f)) := fun x k => by
  obtain ⟨g, a, b, rfl⟩ := mem_residue_image_iff_2.1 k
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 a
  rw [(residue_sum_smul _ h (co h l b).1).2]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
theorem exists_bounded_specializations (h : ∀ i, f i ∈ W') (l : AlgebraicIndependent (RationalSymplecticTransport W) (derivation_residue_set W' ∘ f)) (k : g ∈ adjoin K (Set.range f)) :
    derivation_residue_set W' g ∈ adjoin (RationalSymplecticTransport W) (Set.range (derivation_residue_set W' ∘ f)) := by
  have m : ∀ μ : ι →₀ ℕ, (μ.prod fun i n => f i ^ n) ∈ W' ∧ derivation_residue_set W' (μ.prod fun i n => f i ^ n) = μ.prod fun i n => derivation_residue_set W' (f i) ^ n := fun μ =>
    ⟨prod_mem fun i _ => pow_mem (h i) _, (residue_prod _ fun i => pow_mem (h i) _).trans (Finset.prod_congr rfl fun i _ => residue_pow_1 (h i) _)⟩
  have t : ∀ P : MvPolynomial ι K, ∃ c : K, ∃ u ∈ W', derivation_residue_set W' u ≠ 0 ∧ derivation_residue_set W' u ∈ adjoin (RationalSymplecticTransport W) (Set.range (derivation_residue_set W' ∘ f)) ∧
      MvPolynomial.aeval f P = algebraMap K K' c * u := fun P => by
    by_cases z : P = 0
    · exact ⟨0, 1, one_mem _, residue_action_one (W := W') ▸ one_ne_zero, residue_action_one (W := W') ▸ one_mem _, by simp [z]⟩
    obtain ⟨μ, n⟩ := MvPolynomial.support_nonempty.2 z
    obtain ⟨j, eventually_eq_of_equal_invariants, a, b⟩ := exists_extension_matrix_data (W := W) (fun μ : P.support => (m μ.1).1) (by
      convert ((MvPolynomial.basisMonomials ι (RationalSymplecticTransport W)).linearIndependent.map' (MvPolynomial.aeval (derivation_residue_set W' ∘ f)).toLinearMap
        (LinearMap.ker_eq_bot.2 l)).comp _ (Subtype.val_injective (p := (· ∈ P.support))) using 1
      exact funext fun μ => by simp [(m μ.1).2, MvPolynomial.aeval_monomial]) (fun μ => P.coeff μ.1)
      (Function.ne_iff.2 ⟨⟨μ, n⟩, MvPolynomial.mem_support_iff.1 n⟩)
    have := residue_sum_smul Finset.univ (fun μ : P.support => (m μ.1).1) a
    refine ⟨P.coeff j.1, _, this.1, b, this.2 ▸ sum_mem fun μ _ => IntermediateField.smul_mem _ ((m μ.1).2 ▸ prod_mem fun i _ =>
      pow_mem (subset_adjoin _ _ (Set.mem_range_self i)) _), ?_⟩
    rw [← Algebra.smul_def, Finset.smul_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun μ _ => by rw [smul_smul, mul_inv_cancel_left₀ eventually_eq_of_equal_invariants, Algebra.smul_def]; rfl
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K f g).1 k
  obtain ⟨c, u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, e⟩ := t P
  obtain ⟨d, v, v1, v2, v3, e'⟩ := t Q
  have i := fun {u} (a : u ∈ W') (b : derivation_residue_set W' u ≠ 0) => not_or.1 (mt (mem_residue_set_iff_conjugate a).2 b)
  rw [e, e', ← div_mul_div_comm, ← map_div₀, div_eq_mul_inv u]
  by_cases n : algebraMap K K' (c / d) ∈ W'
  · rw [derivation_residue_set_mul n (mul_mem u1 (not_not.1 (i v1 v2).2)), derivation_residue_set_mul u1 (not_not.1 (i v1 v2).2), residue_inv_mul, derivation_residue_set_algebra_map (W := W)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mul_mem triple_sub_one_mul_eq_zero (inv_mem v3))
  · rw [residue_eq_zero_of_not_mem_3 fun z => n (by
      have := (i u1 mem_subfield_of_algebraic_sequence).1
      have := (i v1 v2).1
      convert mul_mem (mul_mem z v1) (not_not.1 (i u1 mem_subfield_of_algebraic_sequence).2) using 1
      field_simp)]
    exact zero_mem _
omit o in
theorem pro_100 (h : U.FG) : ∃ (n : ℕ) (f : Fin n → K'), LinearIndependent K f ∧ span K (Set.range f) = U :=
  have := Module.Finite.iff_fg.2 h
  ⟨_, U.subtype ∘ Module.finBasis K U, (Module.finBasis K U).linearIndependent.map' _ U.ker_subtype, by
    rw [Set.range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]⟩
end
instance bounded_product_ring_rat : BoundedProductRing 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem bounded_product_ring_of_fg {K : Type} [Field K] [Algebra 𝕜 K] [BoundedProductRing 𝕜 K] {E : IntermediateField 𝕜 K} (h : E.FG) : BoundedProductRing 𝕜 E :=
  have := algebraRat.charZero 𝕜
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap 𝕜 E).injective
  ⟨fg_top_iff.2 (essFiniteType_iff.2 h), fun a k => let ⟨q, e⟩ := IntermediateField.mem_bot.1 (BoundedProductRing.reg a.1 (k.algHom E.val))
    IntermediateField.mem_bot.2 ⟨q, Subtype.ext e⟩⟩
theorem exists_integer_basis_of_coeff_bound (K : Type) [Field K] [Algebra 𝕜 K] [BoundedProductRing 𝕜 K] : ∃ (ι : Type) (_ : Finite ι) (z : ι → K), AlgebraicIndependent 𝕜 z ∧
    FiniteDimensional (adjoin 𝕜 (Set.range z)) K := by
  obtain ⟨s, e⟩ := BoundedProductRing.fg (k := 𝕜) (K := K)
  have : Algebra.IsAlgebraic (Algebra.adjoin 𝕜 (s : Set K)) K := isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, e.ge trivial⟩ : adjoin 𝕜 (s : Set K))⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := 𝕜) (s : Set K)
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType 𝕜 K := fg_top_iff.1 BoundedProductRing.fg
  have := Algebra.EssFiniteType.of_comp 𝕜 (adjoin 𝕜 (Set.range ((↑) : t → K))) K
  exact ⟨t, s.finite_toSet.subset a, _, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem pol_102 : ∀ᶠ p in InseparableResidueComparison, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
variable {W : CompatibleLieCongruences 𝕜} (r : CompatibleValuationFamily W) {K K' : Type} [Field K] [Field K'] [Algebra 𝕜 K] [BoundedProductRing 𝕜 K] [Algebra 𝕜 K'] [BoundedProductRing 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
include r
variable (K K') in
theorem exists_invariant_of_bounded_degree : ∀ᶠ p in InseparableResidueComparison, Nonempty (LocalAutomorphismCompatibility (W K p) (W K' p)) :=
  (r.map K K' (IsScalarTower.toAlgHom 𝕜 K K')).mono fun _ e => let ⟨β, h⟩ := exists_pair_matrix_of_comap e; ⟨β, h⟩
theorem eventually_forall_mem_valuation_ring {ι : Type} [Finite ι] (f : ι → K') : ∀ᶠ p in InseparableResidueComparison, ∀ i, f i ∈ W K' p := eventually_all.2 fun i => r.mem K' (f i)
theorem exists_galois_equivariant_injection : ∀ᶠ p in InseparableResidueComparison, CharP (RationalSymplecticTransport (W K p)) p ∧ PerfectField (RationalSymplecticTransport (W 𝕜 p)) := by
  filter_upwards [pol_102, r.exists_galois_equivariant_injection, exists_invariant_of_bounded_degree r 𝕜 K] with p hp l ⟨o⟩
  have e : (p : RationalSymplecticTransport (W 𝕜 p)) = 0 := (map_natCast (exists_residue_hom _) p).symm.trans ((derivation_residue_eq_residue _).symm.trans ((residue_eq_zero_iff_valuation_lt_one_3 (natCast_mem _ p)).2 l))
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 e
  exact ⟨(CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast o.β, e, map_zero]), eq_zero_of_orthogonal_brackets (p := p)⟩
theorem eventually_residue_span {s : Set K'} (h : s.Finite) :
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], disjoint_average_norm_dist_bounds (W K p) (W K' p) (span K s) = span _ (derivation_residue_set _ '' s) := by
  obtain ⟨b, a, e, l⟩ := exists_linearIndependent K s
  have := (h.subset a).fintype
  filter_upwards [eventually_forall_mem_valuation_ring r ((↑) : b → K'), r.ind K K' b _ l] with p m i o
  refine le_antisymm (.trans (by rw [Subtype.range_coe, e]) ((residue_span_le_span_image m i).trans (span_mono ?_))) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨x, rfl⟩
  exact ⟨x, a x.2, rfl⟩
theorem exists_spanning_families_of_power_bound {s : Set K'} {a : K'} (h : a ∈ adjoin K s) :
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], derivation_residue_set (W K' p) a ∈ adjoin (RationalSymplecticTransport (W K p)) (derivation_residue_set (W K' p) '' s) := by
  induction h using adjoin_induction with
  | mem x h => exact .of_forall fun p o => subset_adjoin _ _ ⟨x, h, rfl⟩
  | algebraMap x => exact .of_forall fun p o => (derivation_residue_set_algebra_map (W := W K p) (W' := W K' p) x).symm ▸ IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [derivation_residue_set_add c d]; exact add_mem a b
  | inv x _ a =>
    filter_upwards [a] with p a o
    rw [residue_inv_mul]; exact inv_mem a
  | mul x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [derivation_residue_set_mul c d]; exact mul_mem a b
variable (K') in
theorem gen : ∃ (ι : Type) (_ : Finite ι) (f : ι → K'), ∀ᶠ p in InseparableResidueComparison, ∀ F : Subfield (RationalSymplecticTransport (W K' p)), (∀ i, derivation_residue_set _ (f i) ∈ F) →
    (∀ c, derivation_residue_set _ (algebraMap 𝕜 K' c) ∈ F) → ∀ x, x ∈ F := by
  obtain ⟨ι, _, z, a, _⟩ := exists_integer_basis_of_coeff_bound (𝕜 := 𝕜) K'
  have := bounded_product_ring_of_fg (fg_adjoin_of_finite (F := 𝕜) (Set.finite_range z))
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K'
  refine ⟨_, inferInstance, Sum.elim z b, ?_⟩
  filter_upwards [exists_invariant_of_bounded_degree r 𝕜 K', exists_invariant_of_bounded_degree r (adjoin 𝕜 (Set.range z)) K', eventually_forall_mem_valuation_ring r z, eventually_forall_mem_valuation_ring r b, r.exists_bounded_specializations K' ι z a, r.ind _ K' _ b b.linearIndependent]
    with p ⟨o⟩ ⟨o'⟩ m m' g i F h h' x
  obtain ⟨x, k, rfl⟩ := exists_bounded_representative_2 x
  rw [← b.sum_repr x] at k ⊢
  rw [(residue_sum_smul _ m' (co m' i k).1).2]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def, ← derivation_residue_set_algebra_map]
  refine mul_mem ((adjoin_le_iff (S := Set.range (derivation_residue_set (W K' p) ∘ z)) (T := F.toIntermediateField fun c : RationalSymplecticTransport (W 𝕜 p) => ?_)).2
    (Set.range_subset_iff.2 fun i => h (.inl i)) (exists_bounded_specializations m g (b.repr x j).2)) (h (.inr j))
  obtain ⟨c, -, rfl⟩ := exists_bounded_representative_2 c
  exact (o.bounded_rename_monomial_mul_var.2 c).symm ▸ h' c
theorem polynomial_expression_bound_map_of_monomials {U : Submodule K K'} (h : U.FG) (T : K' →ₗ[K] K') : ∀ᶠ p in InseparableResidueComparison, ∀ g ∈ U, g ∈ W K' p → (T g ∈ W K' p ∧
    (derivation_residue_set (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ derivation_residue_set (W K' p) g' = derivation_residue_set _ g)) ∧ (derivation_residue_set (W K' p) g = 0 → derivation_residue_set (W K' p) (T g) = 0) := by
  obtain ⟨_, b, l', e'⟩ := pro_100 (h.map T)
  choose c c1 c2 using fun i => e'.le (subset_span ⟨i, rfl⟩)
  obtain ⟨_, a, l, e⟩ := pro_100 h
  filter_upwards [exists_invariant_of_bounded_degree r K K', eventually_forall_mem_valuation_ring r a, eventually_forall_mem_valuation_ring r (T ∘ a), eventually_forall_mem_valuation_ring r b, eventually_forall_mem_valuation_ring r c, r.ind K K' _ a l, r.ind K K' _ b l']
    with p ⟨o⟩ m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 i i' g u v
  obtain ⟨x, q⟩ := (mem_span_range_iff_exists_fun K).1 (e.ge u)
  obtain ⟨y, q'⟩ := (mem_span_range_iff_exists_fun K).1 (e'.ge ⟨g, u, rfl⟩)
  have t := co m1 i (q ▸ v)
  have t' := residue_sum_smul Finset.univ dot_product_singleton_words t.1
  rw [show ∑ i, x i • (T ∘ a) i = T g by simp [← q]] at t'
  refine ⟨⟨t'.1, fun z => ?_⟩, fun z => by simp [t'.2, t.2 (q ▸ z)]⟩
  have s := co ad_cube_apply_eq_ad_apply i' (q' ▸ t'.1)
  have s' := residue_sum_smul Finset.univ number_field_polynomial_data_2 s.1
  exact ⟨g - ∑ i, y i • c i, sub_mem u (sum_mem fun i _ => U.smul_mem _ (c1 i)), by simp [c2, q'], by
    simp [residue_sub v s'.1, s'.2, s.2 (q' ▸ z)]⟩
theorem eventually_reflects_inclusion_of_fg {U U' : Submodule K K'} (h : U'.FG) :
    ∀ᶠ p in InseparableResidueComparison, ∀ [LocalAutomorphismCompatibility (W K p) (W K' p)], disjoint_average_norm_dist_bounds (W K p) (W K' p) U ≤ disjoint_average_norm_dist_bounds _ _ U' → U ≤ U' := by
  by_cases n : U ≤ U'
  · exact .of_forall fun _ _ _ => n
  obtain ⟨g, u, v⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨_, a, l, rfl⟩ := pro_100 h
  filter_upwards [eventually_forall_mem_valuation_ring r a, r.ind K K' _ (fun i => Option.elim i g a) (linearIndependent_option.2 ⟨l, v⟩)] with p m i o t
  have := linearIndependent_option.1 i
  exact (this.2 (residue_span_le_span_image m this.1 (t (subset_span ⟨g, u, rfl⟩)))).elim
end intermediate_field_analyticity_2
open intermediate_field_analyticity_2

theorem exists_map_of_projective_relations : prime_power_window_extension_condition 𝕜 := by
  intro W r K K' _ _ _ _ _ _ _ _
  refine ⟨(exists_invariant_of_bounded_degree r K K').and (exists_galois_equivariant_injection r), fun _ _ _ _ => mem_residue_image_iff_2, fun s h => ?_, fun U U' h h' => ⟨?_, fun T =>
    (polynomial_expression_bound_map_of_monomials r h T).mono fun _ k g a b => (k g a b).1⟩⟩
  · by_cases e : adjoin K s = ⊤
    · obtain ⟨ι, _, f, k⟩ := gen r K'
      filter_upwards [eventually_residue_span (K := K) r h, k, eventually_all.2 fun i => exists_spanning_families_of_power_bound r (e.ge (mem_top (x := f i)))] with p a b c o
      exact ⟨a, fun _ => eq_top_iff.2 fun x _ => b (adjoin (RationalSymplecticTransport (W K p)) (derivation_residue_set (W K' p) '' s)).toSubfield (fun i => c i) (fun c => by
        rw [IsScalarTower.algebraMap_apply 𝕜 K K', ← o.bounded_rename_monomial_mul_var.2]; exact IntermediateField.algebraMap_mem _ _) x⟩
    · filter_upwards [eventually_residue_span (K := K) r h] with p a o
      exact ⟨a, fun z => (e z).elim⟩
  have k := eventually_reflects_inclusion_of_fg r (U := U) h'
  obtain ⟨s, a, rfl⟩ := Submodule.fg_def.1 h
  obtain ⟨t, b, rfl⟩ := Submodule.fg_def.1 h'
  have := a.to_subtype
  have := b.to_subtype
  filter_upwards [k, eventually_residue_span (K := K) r a, eventually_residue_span (K := K) r b, eventually_residue_span (K := K) r (a.mul b), eventually_residue_span (K := K) r (a.union b),
    eventually_forall_mem_valuation_ring r ((↑) : s → K'), eventually_forall_mem_valuation_ring r ((↑) : t → K')] with p k e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff m m' o
  refine ⟨?_, by rw [← span_union, finite_prime_condition_of_max_valuation_diff, e1, e2, Set.image_union, span_union], k⟩
  rw [span_mul_span, spe_100, e1, e2, span_mul_span, ← Set.image2_mul, ← Set.image2_mul, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right, Set.image2_congr fun x u y v => derivation_residue_set_mul (m ⟨x, u⟩) (m' ⟨y, v⟩)]
theorem mat_100 : polynomial_degree_condition_11 𝕜 := by
  intro W r L σ _ _ _ _ _ z D s G I H _ _ _ _ M Ω _ _ _ _ _ U m u a b
  obtain ⟨τ, e⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨t, f, q⟩ := Submodule.fg_def.1 m
  have l : ∀ g ∈ M, g ∈ span Ω t := fun g h => span_subset_span 𝕜 Ω t (q.ge h)
  filter_upwards [a, b, polynomial_expression_bound_map_of_monomials r ((fg_span f).sup u) (τ ∘ₗ U.mkQ), polynomial_expression_bound_map_of_monomials r m ((τ ∘ₗ U.mkQ).restrictScalars 𝕜)]
    with p a b c d o C k j n i v g h
  obtain ⟨x, x1, deformed_anticommutator⟩ := a C k j n i v g h
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := b C k j n i v g h
  by_cases z : C g = 0
  · exact ⟨0, ⟨zero_mem M, zero_mem U⟩, residue_eq_zero_iff_lt_one.trans z.symm⟩
  have cubic_parameter_bound : x ∈ W L p := by_contra fun w => z (deformed_anticommutator.symm.trans (residue_eq_zero_of_not_mem_3 w))
  have h_le_4472 : y ∈ W L p := by_contra fun w => z (y2.symm.trans (residue_eq_zero_of_not_mem_3 w))
  have := (c _ (sub_mem (mem_sup_left (l x x1)) (mem_sup_right mixed_anticommutator_eq_scaled_delta)) (sub_mem cubic_parameter_bound h_le_4472)).2 (by rw [residue_sub cubic_parameter_bound h_le_4472, deformed_anticommutator, y2, sub_self])
  rw [map_sub, show (τ ∘ₗ U.mkQ) y = 0 from (congrArg τ ((Quotient.mk_eq_zero U).2 mixed_anticommutator_eq_scaled_delta)).trans (map_zero τ), sub_zero] at this
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := (d x x1 cubic_parameter_bound).1.2 this
  exact ⟨w, ⟨tez_100, (Quotient.mk_eq_zero U).1 ((LinearMap.congr_fun e _).symm.trans ((congrArg U.mkQ twm_100).trans (map_zero _)))⟩, analytic_tensor_entry.trans deformed_anticommutator⟩

end
end ValuedFieldExtensions_3.valuation_tuple_relation
