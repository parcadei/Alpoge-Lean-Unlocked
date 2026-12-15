import P.NumberFieldCoordinateConditions_M62711
import P.PolynomialExpressionBoundMapOfMonomial_M61471
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace CanonicalHeights_1.P.dist_le_of_observable_family_close
variable {ι κ D : Type} [Fintype ι] [Fintype κ] [AddCommGroup D] {k : LevelFieldConditions} {R : ℕ} {ξ : D → ι → Q}

theorem fg_adjoin_and_is_transcendence_basis (hk : siegel_uniformization_of_galois_compatibility) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem exists_complementary_rank_minor (hk : siegel_uniformization_of_galois_compatibility) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (tendsto_of_flat_valuation_transfer (G i)) ≤ B) : ht (tendsto_of_flat_valuation_transfer fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (tendsto_of_flat_valuation_transfer fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (fg_adjoin_and_is_transcendence_basis hk (x := compare_compatible_matrix_images 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [tendsto_of_flat_valuation_transfer, compare_compatible_matrix_images])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (fg_adjoin_and_is_transcendence_basis hk (x := tendsto_of_flat_valuation_transfer (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [tendsto_of_flat_valuation_transfer, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [tendsto_of_flat_valuation_transfer, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

omit [Fintype ι] in
theorem map_polynomial_smul (e : ℕ) (c : Q) (x : ι → Q) : compare_compatible_matrix_images e (c • x) = c ^ e • compare_compatible_matrix_images e x := funext fun w => by simp [compare_compatible_matrix_images, Finset.prod_mul_distrib]

theorem exists_independent_descent (t : Gal_100 k R ξ) (s : Q ≃ₐ[k] Q) (a b : D) : ∃ a' b', (∀ i, s (ξ a i) = ξ a' i) ∧ (∀ i, s (ξ b i) = ξ b' i) ∧ (∀ i, s (ξ (a + b) i) = ξ (a' + b') i) ∧
    (∀ i, s (ξ (a - b) i) = ξ (a' - b') i) ∧ ∀ i, s (ξ 0 i) = ξ 0 i := by
  obtain ⟨U, h⟩ := t.exists_independent_descent s a b
  exact ⟨U a, U b, fun i => by simpa using congrFun (h 1 0) i, fun i => by simpa using congrFun (h 0 1) i, fun i => by simpa using congrFun (h 1 1) i,
    fun i => by simpa [sub_eq_add_neg] using congrFun (h 1 (-1)) i, fun i => by simpa using congrFun (h 0 0) i⟩

theorem exists_bounded_local_ideal_expansion (t : Gal_100 k R ξ) : GeneratedFunctionAlgebra k (ξ 0) := fun i => by
  obtain ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (ξ 0 i)).2 fun s => (exists_independent_descent t s 0 0).elim fun _ h => h.elim fun _ h => h.2.2.2.2 i
  exact e ▸ c.2

theorem exists_bounded_block_normal_form (hk : siegel_uniformization_of_galois_compatibility) (lin : intermediate_field_elimination_condition_1) (t : Gal_100 k R ξ) {o : ι} (z : ξ 0 o ≠ 0) : ∃ L : AdicLiftingConditions ι, (∀ i, GeneratedFunctionAlgebra k (L i)) ∧ BlockNormalForm ξ ((ξ 0 o * ξ 0 o)⁻¹ • L) ∧
    ∀ H, GradedVanishingFiltration ξ H → ∀ i, ht (tendsto_of_flat_valuation_transfer (L i)) ≤ (card ι ^ 4 + 1 : ℕ) * (4 * H + (card ι ^ 4 + 1 : ℕ)) := by
  obtain ⟨L₀, e₀⟩ := t.exact
  have : ∀ i : ι × ι, ∃ l : (Fin 2 → ι) × (Fin 2 → ι) → Q, GeneratedFunctionAlgebra k l ∧ (∀ a b, l ⬝ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 (ξ a)) (compare_compatible_matrix_images 2 (ξ b)) = ξ 0 o * ξ 0 o * exists_ring_model_of_product_independence (ξ (a + b)) (ξ (a - b)) i) ∧
      ∀ H, GradedVanishingFiltration ξ H → ht (tendsto_of_flat_valuation_transfer l) ≤ (card ι ^ 4 + 1 : ℕ) * (4 * H + (card ι ^ 4 + 1 : ℕ)) := fun i => by
    obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := lin (D × D) (Option _) k (fun p w => w.elim (-(ξ 0 o * ξ 0 o * exists_ring_model_of_product_independence (ξ (p.1 + p.2)) (ξ (p.1 - p.2)) i)) (exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 (ξ p.1)) (compare_compatible_matrix_images 2 (ξ p.2)))) fun s p => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := exists_independent_descent t s p.1 p.2
      exact ⟨(a, b), 1, one_ne_zero, funext fun w => by cases w <;> simp [exists_ring_model_of_product_independence, compare_compatible_matrix_images, h1, h2, h3, h4, h5]⟩
    obtain ⟨j, n⟩ : ∃ j, G j none ≠ 0 := by
      by_contra! n
      obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((g2 (tendsto_of_flat_valuation_transfer ((ξ 0 o * ξ 0 o) • L₀ i))).1 fun p => by
        rw [dotProduct, Fintype.sum_option, ← e₀]
        exact (congrArg₂ (· + ·) (one_mul _) (smul_dotProduct _ _ _)).trans (neg_add_cancel _))
      simpa [n, tendsto_of_flat_valuation_transfer] using congrFun e none
    refine ⟨(G j none)⁻¹ • G j ∘ some, fun w => mul_mem (inv_mem (g1 j none)) (g1 j (some w)), fun a b => ?_, fun H h => ?_⟩
    · have := (g2 _).2 (Submodule.subset_span ⟨j, rfl⟩) (a, b)
      rw [dotProduct, Fintype.sum_option] at this
      rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ n]
      exact (eq_neg_of_add_eq_zero_right this).trans ((neg_mul_eq_mul_neg _ _).trans (congrArg _ (neg_neg _)))
    · rw [← (hk _ Unit (G j) 1).2.1 _ ⟨_, n, funext fun w => by cases w <;> simp [tendsto_of_flat_valuation_transfer, n]⟩]
      refine (fg_adjoin_and_is_transcendence_basis hk (x := tendsto_of_flat_valuation_transfer (G j)) fun w => ⟨some w, .inl rfl⟩).trans ((lift_compatibility_of_intertwining (4 * H) (mul_nonneg (by norm_num) ((hk _ Unit _ 1).1.trans (h 0 Fin.elim0))) (fun p => ?_) j).trans_eq ?_)
      · refine (fg_adjoin_and_is_transcendence_basis hk (x := compare_compatible_matrix_images 4 fun q : Fin 5 × ι => ξ (![p.1, p.2, p.1 + p.2, p.1 - p.2, 0] q.1) q.2) ?_).trans
          (((hk _ Unit _ 1).2.2.2.2.1 4).trans_le (mul_le_mul_of_nonneg_left (h 5 _) (Nat.cast_nonneg 4)))
        rintro (_ | ⟨u, w⟩)
        · exact ⟨![(4, o), (4, o), (2, i.1), (3, i.2)], .inr (by simp [exists_ring_model_of_product_independence, compare_compatible_matrix_images, Fin.prod_univ_four, mul_assoc])⟩
        · exact ⟨![(0, u 0), (0, u 1), (1, w 0), (1, w 1)], .inl (by simp [exists_ring_model_of_product_independence, compare_compatible_matrix_images, Fin.prod_univ_four, mul_assoc])⟩
      · rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
  choose L l1 exists_square_decomposition_of_quartic exi_119 using this
  exact ⟨L, l1, fun a b => funext fun i => by
    show ((ξ 0 o * ξ 0 o)⁻¹ • L i) ⬝ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 (ξ a)) (compare_compatible_matrix_images 2 (ξ b)) = _
    rw [smul_dotProduct, exists_square_decomposition_of_quartic, smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero z z)], fun H h i => exi_119 i H h⟩

theorem exists_quartic_duplication_matrix (integer_matrix_certificate_spec : uniform_height_difference_bound) (hk : siegel_uniformization_of_galois_compatibility) (lin : intermediate_field_elimination_condition_1) {T : Type} [AddCommGroup T] {β : ℕ} {x : T → ι → Q} {τ : D →+ T} (m : LevelEliminationConditions k R β x ξ τ) {o : ι} (z : ξ 0 o ≠ 0) :
    ∃ (L : AdicLiftingConditions ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q), (∀ i, GeneratedFunctionAlgebra k (L i)) ∧ (∀ i, GeneratedFunctionAlgebra k (G i)) ∧ BlockNormalForm ξ ((ξ 0 o * ξ 0 o)⁻¹ • L) ∧ (∀ y ≠ 0, G *ᵥ compare_compatible_matrix_images β y = 0 ↔ ∃ a, HomogeneousEliminationData y (x a)) ∧
      LocalAutomorphismCompatibility k (x 0) ∧ ∀ H, GradedVanishingFiltration ξ H → ht (co L G) ≤ exists_ring_maps_with_nilpotent_images 1 R * (H + 1) := by
  obtain ⟨L, l1, exists_square_decomposition_of_quartic, exi_119⟩ := exists_bounded_block_normal_form hk lin m.tor z
  obtain ⟨G, g1, g2, lift_compatibility_of_intertwining⟩ := lin D _ k (fun a => compare_compatible_matrix_images β (ξ a)) fun s a => by
    obtain ⟨a', -, h, -⟩ := exists_independent_descent m.tor s a a
    exact ⟨a', 1, one_ne_zero, funext fun w => by simp [compare_compatible_matrix_images, h]⟩
  have e : ∀ {p y y'}, HomogeneousEliminationData y y' → (p ⬝ᵥ compare_compatible_matrix_images β y = 0 ↔ p ⬝ᵥ compare_compatible_matrix_images β (y' : ι → Q) = 0) := by
    rintro p _ y ⟨c, c0, rfl⟩
    rw [map_polynomial_smul, dotProduct_smul, smul_eq_zero_iff_right (pow_ne_zero _ c0)]
  refine ⟨L, G, l1, g1, exists_square_decomposition_of_quartic, fun y frame_residual => ⟨fun h => m.cut y frame_residual fun p k => ?_, fun ⟨a, h⟩ => funext fun i => (e h).2 (m.dense a β (G i) (Set.forall_mem_range.2 fun b =>
    (e (m.par b)).1 ((g2 _).2 (Submodule.subset_span ⟨i, rfl⟩) b)))⟩, ⟨_, exists_bounded_local_ideal_expansion m.tor, ?_⟩, fun H h => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((g2 p).1 fun a => (e (m.par a)).2 (k _))
    rw [sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ (congrFun h i))
  · obtain ⟨c, c0, u⟩ := m.par 0
    exact ⟨c⁻¹, inv_ne_zero c0, by rw [u, inv_smul_smul₀ c0, map_zero]⟩
  have H0 : 0 ≤ H := (hk _ Unit _ 1).1.trans (h 0 Fin.elim0)
  have h1 := exists_complementary_rank_minor hk L (exi_119 H h)
  have h2 := exists_complementary_rank_minor hk G (lift_compatibility_of_intertwining (β * H) (by positivity) fun a => ((hk _ Unit _ 1).2.2.2.2.1 β).trans_le
    (mul_le_mul_of_nonneg_left ((fg_adjoin_and_is_transcendence_basis hk fun i => ⟨(0, i), .inl rfl⟩).trans (h 1 fun _ => a)) β.cast_nonneg))
  have h3 := (Nat.cast_le (α := ℝ)).2 ((exists_exponential_counting_parameters (N := card ι) (β := β) (Nat.le_add_left _ R) (by have := m.le.1; omega)).trans (integer_matrix_certificate_spec.2.2.1 0 R _ (integer_matrix_certificate_spec.2.1 0 R)))
  rw [Fintype.card_prod] at h1
  rw [Fintype.card_fun, Fintype.card_fin] at h2
  exact (hk _ _ _ _).2.2.2.2.2.2.1.trans ((add_le_add h1 h2).trans ((dist_le_of_observable_family_close.polynomial_expression_bound_map_of_monomials H0).trans (mul_le_mul_of_nonneg_right h3 (by positivity))))

end CanonicalHeights_1.P.dist_le_of_observable_family_close
open CanonicalHeights_1 CanonicalHeights_1.P.dist_le_of_observable_family_close

theorem CanonicalHeights_1.P.is_integral_quotient_of_prime_tests (integer_matrix_certificate_spec : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (lin : CanonicalHeights_1.intermediate_field_elimination_condition_1) : CanonicalHeights_1.uniform_valuative_condition := by
  intro ι T D _ _ _ k R β x ξ τ m
  obtain ⟨L₀, e₀⟩ := m.tor.exact
  obtain ⟨o, z⟩ : ∃ o, ξ 0 o ≠ 0 := Function.ne_iff.1 (by
    obtain ⟨c, c0, u⟩ := m.par 0
    rw [u]
    exact smul_ne_zero c0 ((m.ext L₀ e₀).ne _))
  obtain ⟨L, G, l1, g1, exists_square_decomposition_of_quartic, c, exists_invariant_of_bounded_degree, h⟩ := exists_quartic_duplication_matrix integer_matrix_certificate_spec hk lin m z
  refine ⟨L, G, ⟨l1, g1, ⟨_, inv_mem (mul_mem (exists_bounded_local_ideal_expansion m.tor o) (exists_bounded_local_ideal_expansion m.tor o)), exists_square_decomposition_of_quartic⟩, ⟨(m.ext _ exists_square_decomposition_of_quartic).ne, fun a b => ?_⟩, c⟩, exists_invariant_of_bounded_degree, h⟩
  obtain ⟨c, c0, u⟩ := (m.ext _ exists_square_decomposition_of_quartic).add a b
  rw [exists_computable_theta_level, smul_mulVec, inv_smul_eq_iff₀ (mul_ne_zero z z), smul_smul] at u
  exact ⟨_, mul_ne_zero (mul_ne_zero z z) c0, u⟩
