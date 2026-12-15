import P.NumberFieldCoordinateConditions_M25323
set_option autoImplicit false

namespace ValuedFieldExtensions_3.valuation_tuple_relation.ValuedSubspaces_1
open ValuedFieldExtensions_3.DifferentialGeneratingSystem hiding BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily uniform_valuative_condition holds_in_bounded_towers prime_power_window_extension_condition valuation_lifting_condition_15 local_coordinate_bound_of_large_subset Num_100 Isr_100 bounded_product_principle period_tuple_condition prime_field_principle polynomial_degree_condition_11 projection_growth_bound valuation_controlled_spanning_set valuation_subextension_condition valuation_tower_condition_2
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter
noncomputable section
variable {K K' ι : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}

def ρ (W : ValuationSubring K) : W →+* RationalSymplecticTransport W := IsLocalRing.residue W
theorem uniform_points_of_chart_data (h : a ∈ W) : derivation_residue_set W a = ρ W ⟨a, h⟩ := dif_pos h
theorem residue_eq_zero_of_not_mem_1 (h : a ∉ W) : derivation_residue_set W a = 0 := dif_neg h
theorem residue_eq_zero_iff_lt_one : derivation_residue_set W 0 = 0 := (uniform_points_of_chart_data (zero_mem W)).trans (map_zero (ρ W))
theorem residue_action_one : derivation_residue_set W 1 = 1 := (uniform_points_of_chart_data (one_mem W)).trans (map_one (ρ W))
theorem derivation_residue_set_add (ha : a ∈ W) (hb : b ∈ W) : derivation_residue_set W (a + b) = derivation_residue_set W a + derivation_residue_set W b := by
  rw [uniform_points_of_chart_data ha, uniform_points_of_chart_data hb, uniform_points_of_chart_data (add_mem ha hb), ← map_add]; rfl
theorem residue_sub (ha : a ∈ W) (hb : b ∈ W) : derivation_residue_set W (a - b) = derivation_residue_set W a - derivation_residue_set W b := by
  rw [uniform_points_of_chart_data ha, uniform_points_of_chart_data hb, uniform_points_of_chart_data (sub_mem ha hb), ← map_sub]; rfl
theorem derivation_residue_set_mul (ha : a ∈ W) (hb : b ∈ W) : derivation_residue_set W (a * b) = derivation_residue_set W a * derivation_residue_set W b := by
  rw [uniform_points_of_chart_data ha, uniform_points_of_chart_data hb, uniform_points_of_chart_data (mul_mem ha hb), ← map_mul]; rfl
theorem residue_pow_1 (ha : a ∈ W) (n : ℕ) : derivation_residue_set W (a ^ n) = derivation_residue_set W a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, residue_action_one]
  | succ n ih => rw [pow_succ, pow_succ, derivation_residue_set_mul (pow_mem ha n) ha, ih]
theorem derivation_residue_nat (n : ℕ) : derivation_residue_set W n = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, residue_eq_zero_iff_lt_one]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, derivation_residue_set_add (natCast_mem W n) (one_mem W), ih, residue_action_one]
theorem residue_finset_sum_1 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : derivation_residue_set W (∑ i ∈ s, f i) = ∑ i ∈ s, derivation_residue_set W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact residue_eq_zero_iff_lt_one
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.sum_cons, Finset.sum_cons, derivation_residue_set_add (h i (Finset.mem_cons_self _ _)) (sum_mem k), ih k]
theorem residue_prod (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : derivation_residue_set W (∏ i ∈ s, f i) = ∏ i ∈ s, derivation_residue_set W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact residue_action_one
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.prod_cons, Finset.prod_cons, derivation_residue_set_mul (h i (Finset.mem_cons_self _ _)) (prod_mem k), ih k]
theorem exists_bounded_representative_2 (x : RationalSymplecticTransport W) : ∃ a ∈ W, derivation_residue_set W a = x :=
  let ⟨y, e⟩ := IsLocalRing.residue_surjective (R := W) x; ⟨y, y.2, (uniform_points_of_chart_data y.2).trans e⟩
theorem derivation_residue_eq_zero_iff_valuation_lt_one (h : a ∈ W) : derivation_residue_set W a = 0 ↔ W.valuation a < 1 := by
  rw [uniform_points_of_chart_data h]; exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem mem_of_residue_ne_zero (h : derivation_residue_set W a ≠ 0) : a ∈ W := by_contra fun n => h (residue_eq_zero_of_not_mem_1 n)
theorem valuation_eq_one (h : derivation_residue_set W a ≠ 0) : W.valuation a = 1 :=
  ((W.valuation_le_one_iff a).2 (mem_of_residue_ne_zero h)).eq_of_not_lt (mt (derivation_residue_eq_zero_iff_valuation_lt_one (mem_of_residue_ne_zero h)).2 h)
theorem ne_zero_of_residue_ne_zero (h : derivation_residue_set W a ≠ 0) : a ≠ 0 := fun z => h (z ▸ residue_eq_zero_iff_lt_one)
theorem inv_mem_of_residue_ne_zero_1 (h : derivation_residue_set W a ≠ 0) : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, valuation_eq_one h, inv_one])
theorem exists_adjoin_coeffs_of_valuation_cover (z : a ≠ 0) (h : a ∈ W) (i : a⁻¹ ∈ W) : derivation_residue_set W a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := derivation_residue_set W a⁻¹) (by rw [← derivation_residue_set_mul h i, mul_inv_cancel₀ z, residue_action_one])
theorem residue_inv_mul (h : derivation_residue_set W a ≠ 0) : derivation_residue_set W a⁻¹ = (derivation_residue_set W a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← derivation_residue_set_mul (mem_of_residue_ne_zero h) (inv_mem_of_residue_ne_zero_1 h), mul_inv_cancel₀ (ne_zero_of_residue_ne_zero h), residue_action_one])
theorem residue_det [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (h : ∀ i j, M i j ∈ W) : derivation_residue_set W M.det = (M.map (derivation_residue_set W)).det := by
  let M' : Matrix ι ι W := Matrix.of fun i j => ⟨_, h i j⟩
  have e : M.det = (M'.det : K) := (W.subtype.map_det M').symm
  rw [e, uniform_points_of_chart_data M'.det.2]
  exact ((ρ W).map_det M').trans (congrArg Matrix.det (Matrix.ext fun i j => (uniform_points_of_chart_data (h i j)).symm))
theorem bounded_generated_family_transfer (T : K →+ K') (h : ∀ a ∈ W, T a ∈ W') (z : ∀ a ∈ W, derivation_residue_set W a = 0 → derivation_residue_set W' (T a) = 0) :
    ∃ T' : RationalSymplecticTransport W →+ RationalSymplecticTransport W', ∀ a ∈ W, T' (derivation_residue_set W a) = derivation_residue_set W' (T a) := by
  choose s s1 s2 using exists_bounded_representative_2 (W := W)
  have k : ∀ a ∈ W, derivation_residue_set W' (T (s (derivation_residue_set W a))) = derivation_residue_set W' (T a) := fun a m => by
    rw [← sub_eq_zero, ← residue_sub (h _ (s1 _)) (h a m), ← map_sub]
    exact z _ (sub_mem (s1 _) m) (by rw [residue_sub (s1 _) m, s2, sub_self])
  refine ⟨AddMonoidHom.mk' (fun x => derivation_residue_set W' (T (s x))) fun x y => ?_, k⟩
  have := k _ (add_mem (s1 x) (s1 y))
  rwa [derivation_residue_set_add (s1 x) (s1 y), s2, s2, map_add, derivation_residue_set_add (h _ (s1 x)) (h _ (s1 y))] at this
theorem exists_compatible_residue_map (α : K →+* K') (h : W'.comap α = W) : ∃ β, pair_indexed_matrix W W' α β := by
  have m : ∀ a, α a ∈ W' ↔ a ∈ W := fun a => SetLike.ext_iff.1 h a
  obtain ⟨T, k⟩ := bounded_generated_family_transfer (W := W) (W' := W') α.toAddMonoidHom (fun a => (m a).2) fun a ha z => by_contra fun n =>
    exists_adjoin_coeffs_of_valuation_cover (fun y => ne_zero_of_residue_ne_zero n (by rw [y]; exact map_zero α)) ha ((m _).1 (by rw [map_inv₀]; exact inv_mem_of_residue_ne_zero_1 n)) z
  replace k : ∀ a ∈ W, T (derivation_residue_set W a) = derivation_residue_set W' (α a) := k
  have shifted_commutator_sandwich_eq_zero : T 1 = 1 := by rw [← residue_action_one, k _ (one_mem W), map_one, residue_action_one]
  have mul_106 : ∀ x y, T (x * y) = T x * T y := fun x y => by
    obtain ⟨x, hx, rfl⟩ := exists_bounded_representative_2 x
    obtain ⟨y, hy, rfl⟩ := exists_bounded_representative_2 y
    rw [← derivation_residue_set_mul hx hy, k _ (mul_mem hx hy), k _ hx, k _ hy, map_mul, derivation_residue_set_mul ((m _).2 hx) ((m _).2 hy)]
  refine ⟨⟨⟨⟨T, shifted_commutator_sandwich_eq_zero⟩, mul_106⟩, map_zero T, map_add T⟩, h, fun a => ?_⟩
  by_cases ha : a ∈ W
  · exact k a ha
  · rw [residue_eq_zero_of_not_mem_1 ha, residue_eq_zero_of_not_mem_1 (mt (m a).1 ha), map_zero]

section
variable [Algebra K K'] [o : LocalAutomorphismCompatibility W W'] {g : K'}
theorem algebra_map_transport (a : K) : algebraMap (RationalSymplecticTransport W) (RationalSymplecticTransport W') (derivation_residue_set W a) = derivation_residue_set W' (algebraMap K K' a) := o.bounded_rename_monomial_mul_var.2 a
theorem is_algebraic_of_mem_2 : algebraMap K K' a ∈ W' ↔ a ∈ W := SetLike.ext_iff.1 o.bounded_rename_monomial_mul_var.1 a
theorem smul_mem' (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := by rw [Algebra.smul_def]; exact mul_mem (is_algebraic_of_mem_2.2 h) k
theorem residue_smul_2 (h : a ∈ W) (k : g ∈ W') : derivation_residue_set W' (a • g) = derivation_residue_set W a • derivation_residue_set W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, algebra_map_transport, derivation_residue_set_mul (is_algebraic_of_mem_2.2 h) k]
theorem derivation_residue_mem {U : Submodule K K'} (h : g ∈ U) : derivation_residue_set W' g ∈ disjoint_average_norm_dist_bounds W W' U := Submodule.subset_span ⟨g, h, rfl⟩
theorem average_norm_bound_mono {U U' : Submodule K K'} (h : U ≤ U') : disjoint_average_norm_dist_bounds W W' U ≤ disjoint_average_norm_dist_bounds W W' U' := Submodule.span_mono (Set.image_mono h)
theorem image_top_eq_power : disjoint_average_norm_dist_bounds W W' ⊤ = ⊤ := top_unique fun x _ => let ⟨_, _, e⟩ := exists_bounded_representative_2 x; e ▸ derivation_residue_mem trivial
variable (g : ι → K') (li : LinearIndependent (RationalSymplecticTransport W) (derivation_residue_set W' ∘ g)) (s : Finset ι) (c : ι → K)
include li
theorem generator_membership (i : ι) : g i ∈ W' := mem_of_residue_ne_zero (li.ne_zero i)
theorem residue_sum_smul_3 (h : ∀ i ∈ s, c i ∈ W) : derivation_residue_set W' (∑ i ∈ s, c i • g i) = ∑ i ∈ s, derivation_residue_set W (c i) • derivation_residue_set W' (g i) := by
  rw [residue_finset_sum_1 _ _ fun i m => smul_mem' (h i m) (generator_membership g li i)]
  exact Finset.sum_congr rfl fun i m => residue_smul_2 (h i m) (generator_membership g li i)
theorem exists_primitive_residue_multiple : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧
    ∑ i ∈ s, c i • g i = algebraMap K K' q * ∑ i ∈ s, c' i • g i ∧ (q = 0 ∨ derivation_residue_set W' (∑ i ∈ s, c' i • g i) ≠ 0) := by
  suffices H : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧ (q = 0 ∨ derivation_residue_set W' (∑ i ∈ s, c' i • g i) ≠ 0) by
    obtain ⟨q, c', h, k⟩ := H
    refine ⟨q, c', h, ?_, k⟩
    rw [← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i m => by rw [(h i m).2, mul_smul]
  by_cases h : ∀ i ∈ s, c i = 0
  · exact ⟨0, 0, fun i m => ⟨zero_mem W, by rw [h i m, zero_mul]⟩, .inl rfl⟩
  obtain ⟨i₀, h⟩ := not_forall.1 h
  obtain ⟨m₀, h⟩ := Classical.not_imp.1 h
  obtain ⟨j, m, k⟩ := s.exists_max_image (fun i => W.valuation (c i)) ⟨i₀, m₀⟩
  have z : c j ≠ 0 := fun z => h (by simpa [z] using k i₀ m₀)
  have l : ∀ i ∈ s, c i / c j ∈ W := fun i x => (W.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (k i x) zero_le)
  refine ⟨c j, fun i => c i / c j, fun i x => ⟨l i x, (mul_div_cancel₀ _ z).symm⟩, .inr fun e => ?_⟩
  rw [residue_sum_smul_3 g li s _ l] at e
  have := linearIndependent_iff'.1 li s (fun i => derivation_residue_set W (c i / c j)) e j m
  rw [div_self z, residue_action_one] at this
  exact one_ne_zero this
theorem exists_geometric_bound_of_generators (h : ∑ i ∈ s, c i • g i ∈ W') : ∀ i ∈ s, c i ∈ W := fun i m => by
  obtain ⟨q, c', k, e, u⟩ := exists_primitive_residue_multiple g li s c
  rw [(k i m).2]
  refine mul_mem ?_ (k i m).1
  rcases u with rfl | u
  · exact zero_mem W
  · have := mul_mem h (inv_mem_of_residue_ne_zero_1 u)
    rw [e, mul_inv_cancel_right₀ (ne_zero_of_residue_ne_zero u)] at this
    exact is_algebraic_of_mem_2.1 this
end
theorem tower_1 {K'' : Type} [Field K''] {W'' : ValuationSubring K''} [Algebra K K'] [Algebra K' K''] [Algebra K K''] [LocalAutomorphismCompatibility W W'] [LocalAutomorphismCompatibility W' W'']
    [LocalAutomorphismCompatibility W W''] (h : IsScalarTower K K' K'') : IsScalarTower (RationalSymplecticTransport W) (RationalSymplecticTransport W') (RationalSymplecticTransport W'') := IsScalarTower.of_algebraMap_eq fun x => by
  obtain ⟨a, -, rfl⟩ := exists_bounded_representative_2 x
  rw [algebra_map_transport, algebra_map_transport, algebra_map_transport, ← IsScalarTower.algebraMap_apply]
theorem eventually_residue_ne_zero_1 {𝒲 : CompatibleLieCongruences 𝕜} (r : CompatibleValuationFamily 𝒲) [Algebra 𝕜 K] [BoundedProductRing 𝕜 K] (z : a ≠ 0) : ∀ᶠ p in InseparableResidueComparison, derivation_residue_set (𝒲 K p) a ≠ 0 :=
  ((r.mem K a).and (r.mem K a⁻¹)).mono fun _ h => exists_adjoin_coeffs_of_valuation_cover z h.1 h.2
theorem bounded_product_ring_rat : BoundedProductRing 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩

end
end ValuedFieldExtensions_3.valuation_tuple_relation.ValuedSubspaces_1
