import P.WeightedIrreducibilityBounds_M10298
import P.FinrankAdjoinLeCardOfGaloisLabels_M14815
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.AutomorphyMetricCompatibility
open Module Matrix Set
variable {ι T D Y : Type} {u v w : ι → Q}

theorem homogeneous_elimination_symm_1 (h : HomogeneousEliminationData u v) : HomogeneousEliminationData v u := h.elim fun c p => ⟨c⁻¹, inv_ne_zero p.1, by rw [p.2, inv_smul_smul₀ p.1]⟩
theorem valuation_polynomial_transfer (h : HomogeneousEliminationData u v) (h' : HomogeneousEliminationData v w) : HomogeneousEliminationData u w := by
  obtain ⟨c, p, rfl⟩ := h
  obtain ⟨c', q, rfl⟩ := h'
  exact ⟨c * c', mul_ne_zero p q, smul_smul _ _ _⟩
theorem homogeneous_elimination_comp_1 (s : Q ≃+* Q) (h : HomogeneousEliminationData u v) : HomogeneousEliminationData (s ∘ u) (s ∘ v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨s c, (map_ne_zero s).2 p, funext fun i => map_mul s c (v i)⟩
theorem graded_fraction_relation_of_inequalities (h : HomogeneousEliminationData u v) : HomogeneousEliminationData (exists_ring_model_of_product_independence w u) (exists_ring_model_of_product_independence w v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨c, p, funext fun i => mul_left_comm (w i.1) c (v i.2)⟩
theorem map_ratio_eq_of_homogeneous_elimination {s s' : Q ≃+* Q} (h : HomogeneousEliminationData (s ∘ u) (s' ∘ u)) (i o : ι) : s (u i / u o) = s' (u i / u o) := by
  obtain ⟨c, p, e⟩ := h
  have e' : ∀ j, s (u j) = c * s' (u j) := congrFun e
  rw [map_div₀, map_div₀, e', e', mul_div_mul_left _ _ p]
variable [Fintype ι]
theorem dot_product_zero_iff_of_compatible_images (h : HomogeneousEliminationData u v) (n : ℕ) (p : OrthogonalTripotentDecomposition n ι) : p ⬝ᵥ compare_compatible_matrix_images n u = 0 ↔ p ⬝ᵥ compare_compatible_matrix_images n v = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  have e : compare_compatible_matrix_images n (c • v) = c ^ n • compare_compatible_matrix_images n v := funext fun j => by
    simp only [compare_compatible_matrix_images, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, dotProduct_smul, smul_eq_zero, or_iff_right (pow_ne_zero n c0)]
theorem valuation_criterion_of_auxiliary_bounds {y y' : Y → ι → Q} (φ : Y → Y) (h : ∀ z, HomogeneousEliminationData (y' z) (y (φ z))) (n : ℕ) (A : Set Y) : bounded_degree_locus n y' A = φ ⁻¹' bounded_degree_locus n y (φ '' A) :=
  Set.ext fun z => forall_congr' fun p => imp_congr ((forall₂_congr fun a _ => dot_product_zero_iff_of_compatible_images (h a) n p).trans
    (forall_mem_image (p := fun a => p ⬝ᵥ compare_compatible_matrix_images n (y a) = 0)).symm) (dot_product_zero_iff_of_compatible_images (h z) n p)
theorem valuation_bound_of_derivation_stability (s : Q ≃+* Q) (w : ι → Q) (n : ℕ) (p : OrthogonalTripotentDecomposition n (ι × ι)) : ∃ p' : OrthogonalTripotentDecomposition n ι, ∀ u, p ⬝ᵥ compare_compatible_matrix_images n (exists_ring_model_of_product_independence w (s ∘ u)) = s (p' ⬝ᵥ compare_compatible_matrix_images n u) := by
  classical
  refine ⟨∑ j, Pi.single (Prod.snd ∘ j) (s.symm (p j * compare_compatible_matrix_images n w (Prod.fst ∘ j))), fun u => ?_⟩
  rw [sum_dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_dotProduct, map_mul, s.apply_symm_apply]
  simp only [compare_compatible_matrix_images, exists_ring_model_of_product_independence, map_prod, Finset.prod_mul_distrib, Function.comp_apply, mul_assoc]

variable [AddCommGroup T] [AddCommGroup D] {k : LevelFieldConditions} {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T}

theorem tendsto_of_flat_valuation_transfer (canonical_height_matrix_bound : prime_density_condition_1) (exists_independent_descent : number_field_prime_condition_16) (M : LevelEliminationConditions k R β x ξ τ) (x0 : ∀ a, x a ≠ 0) {s : Q ≃+* Q} {Z l : ℕ} {S : Set T} {t U : ℝ} (group_action_of_lie_data : coordinate_expansion_condition x R)
    (int_109 : finrank ℚ k + 1 ≤ Z) (cont_diff_at_smul_fderiv_apply : WeightedIrreducibilityBounds k x S t U) (exists_invariant_of_bounded_degree : ∀ a ∈ AddSubgroup.closure S, LocalAutomorphismCompatibility k (x a)) (exists_rational_intertwiner_of_weight_vanishing : EvenAutomorphicFunctionConditions k s (U / Z)) (pl : l.Prime) {b : T} (hb : l • b = 0)
    (hU : ((Z * l ^ (R + 1) : ℕ) : ℝ) ^ exists_ring_maps_with_nilpotent_images 4 R * (t + 1) ≤ U) (h : ∀ n ≤ (Z * l ^ (R + 1)) ^ exists_ring_maps_with_nilpotent_images 3 R,
      bounded_degree_locus n (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) b) = bounded_degree_locus n (indexed_univariate_polynomial x s) (coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) 0)) : b = 0 := by
  classical
  have := M.fd
  have : NeZero l := ⟨pl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Q l
  obtain ⟨P, hP, H⟩ := exists_rational_intertwiner_of_weight_vanishing
  choose! a σ h1 h2 h3 using H
  choose ρ hρ using exists_independent_descent ι T D k R β x ξ τ M
  obtain ⟨C, c1, c2⟩ : ∃ C : Finset (T × Q), C.card ≤ l ^ (R + 1) ∧ ∀ (c : T) (γ : Q ≃+* Q), l • c = 0 → (c, γ ζ) ∈ C := by
    have e := group_action_of_lie_data.2 l pl.pos
    have f := finite_of_encard_le_coe e
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at e
    refine ⟨f.toFinset ×ˢ (Polynomial.nthRoots l (1 : Q)).toFinset, ?_, fun c γ z => Finset.mem_product.2 ⟨f.mem_toFinset.2 z,
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots pl.pos).2 (by rw [← map_pow, hζ.pow_eq_one, map_one]))⟩⟩
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul e ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots l 1))
  have ex : ∀ p, ∃ r : T ≃+ T, p ∈ P → ∀ c, HomogeneousEliminationData (σ p ∘ x c) (s ∘ x (r c)) := fun p => by
    by_cases m : p ∈ P
    · refine ⟨ρ ((σ p).trans s.symm) fun z e => by rw [RingEquiv.trans_apply, h3 p m z e, s.symm_apply_apply], fun _ c => homogeneous_elimination_symm_1 (valuation_polynomial_transfer (homogeneous_elimination_comp_1 s (hρ _ _ c)) ?_)⟩
      exact ⟨1, one_ne_zero, funext fun i => (s.apply_symm_apply _).trans (one_mul _).symm⟩
    · exact ⟨.refl T, fun m' => (m m').elim⟩
  choose r hr using ex
  have ScaledDerivationConditions : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
  obtain ⟨q, hq, P', tez_100, twm_100⟩ := exists_fiber_sum_ge_div P C (fun p => ((r p).symm b, σ p ζ)) (fun p => Real.log p) (fun p _ => c2 _ _ (by rw [← map_nsmul, hb, map_zero]))
    (div_pos (one_pos.trans_le cont_diff_at_smul_fderiv_apply.2.1) ScaledDerivationConditions) c1 hP
  obtain ⟨c, rfl⟩ := (r q).surjective b
  have hc : l • c = 0 := (r q).injective (by rw [map_nsmul, hb, map_zero])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (x0 c)
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison⟩ := exists_bounded_conjugate_fields (k := k) ((finite_range fun i => x c i / x c o).insert ζ) C (fun γ e => (ρ γ e c, γ ζ))
    (fun γ e => c2 _ _ (by rw [← map_nsmul, hc, map_zero])) fun γ e γ' e' z => forall_mem_insert.2 ⟨congrArg Prod.snd z, forall_mem_range.2 fun i =>
      map_ratio_eq_of_homogeneous_elimination (valuation_polynomial_transfer (homogeneous_elimination_symm_1 (hρ γ e c)) (by rw [show ρ γ e c = ρ γ' e' c from congrArg Prod.fst z]; exact hρ γ' e' c)) i o⟩
  have fx : ∀ g ∈ AddSubgroup.closure S, r q g = g := fun g m => by
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_invariant_of_bounded_degree g m
    have e : σ q ∘ y = s ∘ y := funext fun i => h3 q hq _ (mixed_anticommutator_eq_scaled_delta i)
    have e1 := homogeneous_elimination_comp_1 s.symm (valuation_polynomial_transfer (homogeneous_elimination_symm_1 (hr q hq g)) (valuation_polynomial_transfer (e ▸ homogeneous_elimination_comp_1 (σ q) y2) (homogeneous_elimination_symm_1 (homogeneous_elimination_comp_1 s y2))))
    have e2 : ∀ z : ι → Q, s.symm ∘ s ∘ z = z := fun z => funext fun i => s.symm_apply_apply _
    rw [e2, e2] at e1
    exact M.inj _ _ e1
  have im : ∀ g, (fun z : T × T => (z.1, r q z.2)) '' coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) g = coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) (r q g) := fun g =>
    (image_image _ _ _).trans (image_congr fun z m => by rw [map_add, fx z m])
  have l1 : l ≤ l ^ (R + 1) := Nat.le_self_pow (Nat.succ_ne_zero R) l
  rw [canonical_height_matrix_bound ι T D k R β x ξ τ M k' (σ q) l (Z * l ^ (R + 1)) c ζ S t U shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    ((add_le_add (scaled_product_le_scaled_sq.trans (Nat.mul_le_mul_left _ c1)) l1).trans ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ int_109)))
    ⟨cont_diff_at_smul_fderiv_apply.1, cont_diff_at_smul_fderiv_apply.2.1, fun g m => ⟨(cont_diff_at_smul_fderiv_apply.2.2.1 g m).1.imp fun y e => ⟨fun i => shifted_commutator_sandwich_eq_zero (e.1 i), e.2⟩, (cont_diff_at_smul_fderiv_apply.2.2.1 g m).2⟩, cont_diff_at_smul_fderiv_apply.2.2.2⟩ hU
    ⟨P', by rw [Nat.cast_mul, ← div_div]; exact tez_100, fun p m => ⟨a p (twm_100 p m).1, σ p, h1 p (twm_100 p m).1, h2 p (twm_100 p m).1, connected_invariant_open_comparison _ _
      (fun z e => (h3 p (twm_100 p m).1 z e).trans (h3 q hq z e).symm) (forall_mem_insert.2 ⟨congrArg Prod.snd (twm_100 p m).2, forall_mem_range.2 fun i =>
        map_ratio_eq_of_homogeneous_elimination (valuation_polynomial_transfer (hr p (twm_100 p m).1 c) ?_) i o⟩)⟩⟩ pl hc hζ (mul_106 (mem_insert _ _))
    ⟨fun i => x c i / x c o, fun i => mul_106 (mem_insert_of_mem _ ⟨i, rfl⟩), x c o, ho, funext fun i => (mul_div_cancel₀ _ ho).symm⟩ fun n e => ?_, map_zero]
  · have e : (r p).symm (r q c) = (r q).symm (r q c) := congrArg Prod.fst (twm_100 p m).2
    rw [(r q).symm_apply_apply, (r p).symm_apply_eq] at e
    rw [← e]
    exact homogeneous_elimination_symm_1 (hr q hq c)
  · have f := valuation_criterion_of_auxiliary_bounds (y := indexed_univariate_polynomial x s) (y' := indexed_univariate_polynomial x (σ q)) (fun z => (z.1, r q z.2)) (fun z => graded_fraction_relation_of_inequalities (hr q hq z.2)) n
    rw [f, f, im, im, map_zero, h n e]

end CanonicalHeights_1.P.AutomorphyMetricCompatibility

open CanonicalHeights_1 CanonicalHeights_1.P.AutomorphyMetricCompatibility Set in
theorem CanonicalHeights_1.P.local_bound_matrix_image (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (mod : CanonicalHeights_1.uniform_valuative_condition) (vanishing_of_monomial_relations : CanonicalHeights_1.irreducibility_polynomial_measure_condition) (canonical_height_matrix_bound : CanonicalHeights_1.prime_density_condition_1) (first_factor_relation_of_product : CanonicalHeights_1.prime_arithmetic_condition) (iterated_ratio_analytic_criterion : CanonicalHeights_1.stabilizer_index_and_conjugate_bounds) (pow_mem_span_of_homogeneous : CanonicalHeights_1.prime_field_condition_10) (exists_independent_descent : CanonicalHeights_1.number_field_prime_condition_16) : CanonicalHeights_1.field_integral_degree_bound_condition := by
  intro ι T D _ _ _ k R β x ξ τ M s Z S t U group_action_of_lie_data int_109 cont_diff_at_smul_fderiv_apply hU exists_rational_intertwiner_of_weight_vanishing b hb _
  have := M.fd
  obtain ⟨L, G, E, zero_dependent_over_transport, -⟩ := mod ι T D k R β x ξ τ M
  have exists_uniform_valuation_constant_1 := (vanishing_of_monomial_relations ι T x L E.mem_of_coordinate_extension).2 k E.generated_algebra_1
  have exists_invariant_of_bounded_degree : ∀ a ∈ AddSubgroup.closure S, LocalAutomorphismCompatibility k (x a) := fun a m => by
    induction m using AddSubgroup.closure_induction with
    | mem a m => exact (cont_diff_at_smul_fderiv_apply.2.2.1 a m).1
    | zero => exact zero_dependent_over_transport
    | add a c _ _ p q => exact (exists_uniform_valuation_constant_1 a c p q).1
    | neg a _ p => rw [← zero_sub]; exact (exists_uniform_valuation_constant_1 0 a zero_dependent_over_transport p).2
  obtain ⟨L', eventually_one_le_weighted_norm_sq⟩ := (first_factor_relation_of_product ι T x L s E.mem_of_coordinate_extension).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (T × T), (Δ : Set (T × T)) = coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) 0 :=
    ⟨(AddSubgroup.closure S).map ((AddMonoidHom.id T).prod (.id T)), image_congr fun a _ => Prod.ext rfl (add_zero a).symm⟩
  choose H h1 h2 h3 using fun e => iterated_ratio_analytic_criterion (ι × ι) (T × T) (indexed_univariate_polynomial x s) L' Δ e eventually_one_le_weighted_norm_sq
  have m0 : ∀ e, (0, b) ∈ H e := fun e => h2 e fun p z => hb _ p fun a m => z a (h1 e (hΔ.ge m))
  have polynomial_identity_property_1 : 2 ≤ Z := (Nat.succ_le_succ Module.finrank_pos).trans int_109
  have key : ∀ l c, l.Prime → l ≤ (4 * (Z * 2 ^ (R + 1)) ^ exists_ring_maps_with_nilpotent_images 3 R + β + 2) ^ 2 ^ Fintype.card ι → l • c = 0 → (0, c) ∈ H ((Z * l ^ (R + 1)) ^ exists_ring_maps_with_nilpotent_images 3 R) → c = 0 :=
    fun l c pl le z m => by
      have a1 := canonical_height_bound.2.1 4 R
      have a2 := canonical_height_bound.1 4 5 R R (Nat.le_succ 4) le_rfl
      have a3 := canonical_height_bound.1 3 4 R R (Nat.le_succ 3) le_rfl
      have le_one_sub_inv_mul : 2 ≤ exists_ring_maps_with_nilpotent_images 4 R := ((by decide : 2 ≤ 65536).trans (Nat.le_add_left _ R)).trans a1
      have iterate_two_pow_le_ack : 2 ^ R ≤ exists_ring_maps_with_nilpotent_images 5 R := ((Nat.pow_le_pow_left le_one_sub_inv_mul R).trans (Nat.pow_le_pow_right (two_pos.trans_le le_one_sub_inv_mul) ((Nat.le_add_right R _).trans a1))).trans
        (up le_one_sub_inv_mul (canonical_height_bound.2.2.1 4 R _ le_rfl))
      have iterate_ack_le_higher_ack := exists_exponential_counting_parameters polynomial_identity_property_1 M.le.1 (((Nat.add_le_add_left (by decide : 9 ≤ 65536) R).trans a1).trans a2) (a3.trans a2) a2 iterate_two_pow_le_ack
        (up (le_one_sub_inv_mul.trans a2) (canonical_height_bound.2.2.1 5 R _ le_rfl)) le
      refine AutomorphyMetricCompatibility.tendsto_of_flat_valuation_transfer canonical_height_matrix_bound exists_independent_descent M E.mem_of_coordinate_extension.ne group_action_of_lie_data int_109 cont_diff_at_smul_fderiv_apply exists_invariant_of_bounded_degree exists_rational_intertwiner_of_weight_vanishing pl z (le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg cont_diff_at_smul_fderiv_apply.1 zero_le_one)) hU) fun n e => ?_
      · rw [← Nat.cast_pow, ← Nat.cast_pow]
        exact Nat.cast_le.2 iterate_ack_le_higher_ack
      · have f := h3 _ _ m n e
        rw [hΔ, show (· + ((0 : T), c)) '' coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) 0 = coefficient_bound_of_algebraic_independence (AddSubgroup.closure S) c from
          (image_image _ _ _).trans (image_congr fun a _ => Prod.ext (add_zero a) (congrArg (· + c) (add_zero a)))] at f
        exact f
  have hk : ∀ A : AddSubgroup (T × T), ∃ K : AddSubgroup T, ∀ c, c ∈ K ↔ (0, c) ∈ A := fun A => ⟨A.comap (AddMonoidHom.inr T T), fun _ => Iff.rfl⟩
  generalize exists_ring_maps_with_nilpotent_images 3 R = matrix_submodule_bound_combined at key
  obtain ⟨K, hK⟩ := hk (H ((Z * 2 ^ (R + 1)) ^ matrix_submodule_bound_combined))
  have submodule_size_bound : bounded_degree_locus (4 * (Z * 2 ^ (R + 1)) ^ matrix_submodule_bound_combined) x K ⊆ K := fun c m => (hK c).2 (h2 _ fun p z => by
    obtain ⟨p', e⟩ := valuation_bound_of_derivation_stability s (x 0) _ p
    exact (e (x c)).trans ((map_eq_zero s).2 (m p' fun a u => (map_eq_zero s).1 ((e (x a)).symm.trans (z (0, a) ((hK a).1 u))))))
  have complex_function_space := group_action_of_lie_data.1 K (fun c m => submodule_size_bound (m _)) fun c m z => key 2 c Nat.prime_two
    ((Nat.le_add_left 2 _).trans (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) _)) z ((hK c).1 m)
  by_contra exi_122
  obtain ⟨l, n, pl, le, z, nz⟩ := linear_dependence_of_minpoly_degree_bound (pow_mem_span_of_homogeneous ι T x β _ K E.mem_of_coordinate_extension.ne M.inj M.cut submodule_size_bound complex_function_space) ((hK b).2 (m0 _)) exi_122
  refine nz (key l _ pl le z ?_)
  have := nsmul_mem (m0 ((Z * l ^ (R + 1)) ^ matrix_submodule_bound_combined)) n
  rwa [Prod.smul_mk, smul_zero] at this
