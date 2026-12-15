import P.BlockMatrixCommutatorEq_M17472
import P.ExistsSymplecticCentralizer_M10041

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.MatrixSums
open finite_scale_index Matrix PolynomialMethods.AckermannBounds_1 finite_scale_index.L finite_scale_index.Top.U
open finite_scale_index.LT.M (NormalLevelSubgroup SubmoduleLimitModel paired_block_subspace determinant_product_equations real_embedding_sign_approximation exists_symplectic_centralizer exists_real_subfield period_matrix_positive_and_eigen galois_action_sum_smul map_binary_specialization ad_single_mul_vec_single_apply block_commutator_eq_sum block_diag_mem_symplectic_lie)
open finite_scale_index.Lie (complex_matrix_function_condition)
open finite_scale_index.Top (BoundedLieFiltration)
open PolynomialMethods.K.box_parametrization_principle (weighted_vanishing_transfer)
variable {F G : Sc} {R n : ℕ} {σ τ ι K : Type} [Fintype ι] [DecidableEq ι] {E : BoundedLieFiltration} {L : IntegralLieBracket n}

theorem dependent_stabilizer_apply (s : InvariantTensorStabilizer) {x : ℂ} (h : is_dependent_over_set R x) : is_dependent_over_set R (s x) := dependent_map s.toRingHom h
theorem weighted_bounds_from_blocks [CommRing K] {a : Matrix σ σ K} {b : Matrix σ τ K} {c : Matrix τ σ K} {d : Matrix τ τ K} (p : WeightedIrreducibilityBounds R a) (q : WeightedIrreducibilityBounds R b)
    (r : WeightedIrreducibilityBounds R c) (s : WeightedIrreducibilityBounds R d) : WeightedIrreducibilityBounds R (fromBlocks a b c d) := by
  rintro (i | i) (j | j)
  exacts [p i j, q i j, r i j, s i j]
omit [Fintype ι] in
theorem weighted_bounds_diagonal [CommRing K] (b : ContainsSpecialLinear_1 R) {d : ι → K} (h : valuation_tuple_equivalent R d) : WeightedIrreducibilityBounds R (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_is_dependent (blm_100 b)]
section
variable (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R)
include g b
theorem dependent_real_part {z : ℂ} (h : is_dependent_over_set R z) : is_dependent_over_set (F R) z.re := is_dependent_over_set_mono_1 ((weighted_vanishing_transfer.2.2 R z b).1 h (0 : Fin 2)) (graded_fraction_bound_1 g R)
theorem dependent_imaginary_part {z : ℂ} (h : is_dependent_over_set R z) : is_dependent_over_set (F R) z.im := is_dependent_over_set_mono_1 ((weighted_vanishing_transfer.2.2 R z b).1 h (1 : Fin 2)) (graded_fraction_bound_1 g R)
theorem weighted_bound_inv [Field K] (c : Fintype.card ι ≤ R) {M : Matrix ι ι K} (h : WeightedIrreducibilityBounds R M) : WeightedIrreducibilityBounds (F (F R)) M⁻¹ := fun i j => by
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  exact is_dependent_over_set_mul (F := F) g (definable_vector_combination (F := F) g b) (dependent_inv (det_complexity_bound (F := F) g b c h)) (det_complexity_bound (F := F) g b c fun p q => by
    rw [updateRow_apply]; split_ifs; exacts [valuation_tuple_single b _ _, h p q])
theorem ideal_bound_of_symplectic_product {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ} (h : WeightedIrreducibilityBounds R (J ι ℝ * X.map (Rat.cast : ℚ → ℝ))) : IteratedIdealBounds (F R) X := by
  have e : ∀ (Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) i j, (J ι ℝ * Y) (.inr i) j = Y (.inl i) j ∧ -(J ι ℝ * Y) (.inl i) j = Y (.inr i) j :=
    fun Y i j => by simp [J, mul_apply, one_apply]
  rintro (i | i) j <;> refine dependent_of_injective_map (Rat.castHom ℝ) Rat.cast_injective ?_
  · have := is_dependent_over_set_mono_1 (h (.inr i) j) (diagonal_exponent_le_add_one (F := F) g R)
    rwa [(e _ i j).1] at this
  · have := dependent_neg (F := F) g b (h (.inl i) j)
    rwa [(e _ i j).2] at this
theorem ideal_bound_of_determinant_equations (K : NormalLevelSubgroup E) (k : K.d ≤ R) (c : Fintype.card ι ≤ R) {m : ℕ} {β : Matrix ι (Fin m ⊕ Fin m) ℂ} {d N X} (p : WeightedIrreducibilityBounds R β)
    (q : valuation_tuple_equivalent R d) (r : WeightedIrreducibilityBounds R N) (e : determinant_product_equations K β d N X) : IteratedIdealBounds (F^[6] R) X := by
  refine ideal_bound_of_symplectic_product (F := F) g (contains_special_linear_iterate g b 5) ?_
  rw [e]
  exact fun i j => dependent_real_part (F := F) g (contains_special_linear_iterate g b 4) (weighted_bound_sum (F := F) g (contains_special_linear_iterate g b 3) (((Finset.card_fin _).trans_le k).trans (up g R 0 3)) (fun t _ =>
    weighted_bounds_mul (F := F) g (contains_special_linear_iterate g b 2) (c.trans (up g R 0 2)) (weighted_bounds_mul (F := F) g (contains_special_linear_iterate g b 1) (c.trans (up g R 0 1))
      (fun i j => is_dependent_over_set_mono_1 (dependent_map (starRingEnd ℂ) (dependent_stabilizer_apply (K.s t) (p j i))) (up g R 0 1))
      (weighted_bounds_mul (F := F) g b c (weighted_bounds_diagonal b fun i => dependent_stabilizer_apply (K.s t) (q i)) fun i j => dependent_stabilizer_apply (K.s t) (r i j)))
      fun i j => is_dependent_over_set_mono_1 (dependent_stabilizer_apply (K.s t) (p i j)) (up g R 0 2)) i j)
theorem valuation_tuple_comparison [Nonempty ι] {J : complex_coordinate_condition n ℝ} (Q : SubmoduleLimitModel L J E ι) (cm : complex_matrix_function_condition E) {E' : BoundedLieFiltration} (hF : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) (K : NormalLevelSubgroup E')
    (shifted_commutator_sandwich_eq_zero : K.d ≤ R) (mul_106 : valuation_tuple_equivalent R K.a) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : valuation_tuple_equivalent R K.b) {δ : ℂ} (d1 : δ ∈ E) (d2 : star δ = -δ) (d3 : δ ≠ 0) (analytic_complexity_bound : is_dependent_over_set R δ)
    (sg : ∀ w : Fin K.d → ℝ, (∀ t, ∀ x ∈ E', (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E', is_dependent_over_set R x ∧ ∀ t, 0 < w t * (K.s t x).re)
    (hn : n ≤ R) (blo_104 : valuation_tuple_equivalent R J) (s : BasePointFreeForms R Q) : ∃ g ≤ F^[9] R, ∃ m ≤ F^[9] R, ∃ c : Sym_100.SeparatingFormFamily L J g m,
      (∀ i, IteratedIdealBounds (F^[9] R) (c.ρ i)) ∧ (∀ i, IteratedIdealBounds (F^[9] R) (c.z i)) ∧ valuation_tuple_equivalent (F^[9] R) c.t := by
  obtain ⟨m, ρ, z, t, ⟨hm, γ, h_mem_1711, β, h_le_6287, h_le_977, h_le_4920, u, w, tez_100, twm_100, analytic_tensor_entry⟩, a, b', c, d, e⟩ := real_embedding_sign_approximation K hF cm.2.2
    (B := fun k => Q.ρ (Pi.single k 1)) (y := J) d1 d2 d3 sg Q.exists_uniform_residue_bound
    (fun p => (hF _).2 (Q.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using Q.ad_kernel_stable (Pi.single k 1)) fun σ => by
      simpa only [map_binary_specialization Q.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, block_mem_lie_algebra_iff] using Q.con_105 σ
  obtain ⟨τ, p, q⟩ := period_matrix_positive_and_eigen (e _ rfl).1 (e _ rfl).2
  have sd : valuation_tuple_equivalent (F^[2] R) fun p => δ * γ * Q.h p := fun p => is_dependent_over_set_mul (F := F) g (definable_vector_combination (F := F) g b) (is_dependent_over_set_mul (F := F) g b analytic_complexity_bound h_mem_1711) (is_dependent_over_set_mono_1 (s.2.1 p) (diagonal_exponent_le_add_one (F := F) g R))
  have sβ : WeightedIrreducibilityBounds (F^[3] R) β := fun p j => by
    rcases h_le_6287 p j with x | ⟨k, x⟩ | ⟨k, q, x⟩ <;> rw [x]
    · exact zero_is_dependent (blm_100 (contains_special_linear_iterate g b 3))
    · exact is_dependent_over_set_mono_1 (mul_106 k) (up g R 0 3)
    · rw [div_eq_mul_inv]
      exact is_dependent_over_set_mul (F := F) g (contains_special_linear_iterate g b 2) (is_dependent_over_set_mono_1 (dependent_neg (F := F) g b (ad_mul_vec_eq_inclusion_mul_ad_mul_projection k)) (up g R 1 2)) (dependent_inv (sd q))
  have sz := fun N X (r : WeightedIrreducibilityBounds (F^[1] R) N) => ideal_bound_of_determinant_equations g (contains_special_linear_iterate g b 3) K (shifted_commutator_sandwich_eq_zero.trans (up g R 0 3)) (s.1.trans (up g R 0 3)) (N := N) (X := X) sβ
    (sd.mono (up g R 2 3)) (r.mono (up g R 1 3))
  refine ⟨m, ?_, _, shifted_commutator_sandwich_eq_zero.trans (up g R 0 9), ⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u =>
    congrFun (Q.eq_zero_of_representation_eq_zero_1 ((galois_action_sum_smul _ _).trans ((a c).1 u))), fun i j => (a _).2 i j (by
      rw [← Q.lie, galois_action_sum_smul]; simp only [ad_single_mul_vec_single_apply, Rat.cast_intCast]), b', c, d, p, q⟩, fun i => sz _ _ ((s.2.2 i).mono (diagonal_exponent_le_add_one (F := F) g R)) (h_le_977 i),
    fun i => sz _ _ (weighted_bounds_diagonal (definable_vector_combination (F := F) g b) fun _ => is_dependent_over_set_mul (F := F) g b analytic_complexity_bound (mul_106 i)) (h_le_4920 i), fun k => ?_⟩
  · rw [hm, Fintype.card_prod, Fintype.card_fin]
    exact ((Nat.mul_le_mul s.1 shifted_commutator_sandwich_eq_zero).trans (show _ ≤ exists_uniform_valuation_bound_of_is_algebraic R by nlinarith [reduced_gram_coordinate_bound R])).trans ((graded_fraction_bound_2 g b (k := 1)).trans (up g R 1 9))
  have exists_injective_matrix_extension : valuation_tuple_equivalent (F^[4] R) u := fun v => by
    obtain ⟨ε, x, y⟩ := twm_100 v (Classical.arbitrary ι)
    have y' := congrArg Complex.im y
    have l : is_dependent_over_set (F^[2] R) (((2 : ℂ) • ∑ k, (J k : ℂ) • (Q.ρ (Pi.single k 1)).map (K.s v)) (Classical.arbitrary ι) (Classical.arbitrary ι)) := by
      rw [Matrix.smul_apply, Matrix.sum_apply, two_smul]
      have := dependent_sum_mul_1 (F := F) g b (s := Finset.univ) ((Finset.card_fin n).trans_le hn) (fun k => dependent_map Complex.ofRealHom (blo_104 k))
        fun k => dependent_stabilizer_apply (K.s v) (s.2.2 k (Classical.arbitrary ι) (Classical.arbitrary ι))
      exact dependent_add (F := F) g (definable_vector_combination (F := F) g b) this this
    have o : is_dependent_over_set (F^[3] R) ε := by
      rcases x with rfl | rfl
      exacts [eq_one_iff_eventually_eq_one (contains_special_linear_iterate g b 3), dependent_neg (F := F) g (contains_special_linear_iterate g b 2) (eq_one_iff_eventually_eq_one (contains_special_linear_iterate g b 2))]
    have := dependence_sub (F := F) g (contains_special_linear_iterate g b 3) (dependent_imaginary_part (F := F) g (contains_special_linear_iterate g b 2) l) o
    rw [y'] at this
    simpa using this
  have ope_100 : valuation_tuple_equivalent (F R) w := fun v => by
    have := dependent_imaginary_part (F := F) g b (dependent_stabilizer_apply (K.s v) analytic_complexity_bound)
    rw [tez_100] at this
    simpa using this
  show is_dependent_over_set _ (t k)
  rw [analytic_tensor_entry]
  exact is_dependent_over_set_mono_1 (dependent_real_part (F := F) g (contains_special_linear_iterate g b 7) (dependent_sum_mul_1 (F := F) g (contains_special_linear_iterate g b 6) (((Finset.card_fin _).trans_le shifted_commutator_sandwich_eq_zero).trans (up g R 0 6))
    (fun v => is_dependent_over_set_mono_1 (dependent_stabilizer_apply (K.s v) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection k)) (up g R 0 6)) fun v => dependent_map Complex.ofRealHom (x := -u v / w v) (div_eq_mul_inv (-u v) (w v) ▸
      is_dependent_over_set_mul (F := F) g (contains_special_linear_iterate g b 5) (dependent_neg (F := F) g (contains_special_linear_iterate g b 4) (exists_injective_matrix_extension v)) (dependent_inv (is_dependent_over_set_mono_1 (ope_100 v) (up g R 1 5)))))) (up g R 8 9)
omit b
theorem exists_finite_valuation_cover_2 (l : EvenHeightInequalities R L) (h : 0 ∈ homogeneous_system_of_integral_extension L) : ∃ c : Sym_100.SeparatingFormFamily L 0 n 1,
    (∀ i, IteratedIdealBounds (F^[7] R) (c.ρ i)) ∧ (∀ i, IteratedIdealBounds (F^[7] R) (c.z i)) ∧ valuation_tuple_equivalent (F^[7] R) c.t := by
  obtain ⟨z, T, e, a, b, c, d⟩ := exists_symplectic_centralizer (Q := -scaled_mul_mem_filtration L ℚ) (by
    have := h.2
    rw [ad_zero_2, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [scaled_mul_mem_filtration])
  have s : ∀ x : complex_coordinate_condition n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [ad_sum_1, ad_smul_of_comm_ring]
  have o : WeightedIrreducibilityBounds (F^[7] R) (0 : transform_compatible n ℚ) := fun _ _ => zero_is_dependent (blm_100 (contains_special_linear_iterate g l.1 7))
  have k : WeightedIrreducibilityBounds (F^[4] R) (-scaled_mul_mem_filtration L ℚ) := fun i j => dependent_neg (F := F) g (contains_special_linear_iterate g l.1 3) (weighted_irreducibility_form g l i j)
  refine ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (eq_zero_of_ad_eq_zero h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => block_commutator_eq_sum (by rw [← ad_mul_vec_eq_commutator, s]; simp only [ad_single_mul_vec_single_apply]), fun i => block_diag_mem_symplectic_lie _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, ad_skew_adjoint_1, neg_zero]), fun _ => rfl⟩, c, by simpa [SiegelGeometry.is_compatible_complex_structure_1] using d⟩, fun i =>
    weighted_bounds_from_blocks ((weighted_irreducibility_of_even_height (F := F) g l (valuation_tuple_single l.1 i)).mono (up g R 1 7)) o o fun p q =>
      is_dependent_over_set_mono_1 (dependent_neg (F := F) g (definable_vector_combination (F := F) g l.1) (weighted_irreducibility_of_even_height (F := F) g l (valuation_tuple_single l.1 i) q p)) (up g R 2 7), fun _ => ?_, fun _ => eq_one_iff_eventually_eq_one (contains_special_linear_iterate g l.1 7)⟩
  · simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)
  · show WeightedIrreducibilityBounds _ z
    rw [e]
    exact weighted_bounds_from_blocks o (fun p q => dependent_neg (F := F) g (contains_special_linear_iterate g l.1 6) (weighted_bound_inv (F := F) g (contains_special_linear_iterate g l.1 4) (((Fintype.card_fin n).trans_le l.2.1).trans (up g R 0 4)) k p q))
      (k.mono (up g R 4 7)) o
end

theorem local_orbit_comparison (h : domain_vector_condition F G) (exists_map_of_projective_relations : prime_power_window_extension_condition F) (exists_finite_level_representatives : intermediate_field_polynomial_condition_22 F) : matrix_growth_condition_1 G := fun D E r A P R sd cm sp o => by
  have g := h.1
  have b := sd.1
  obtain ⟨l, y⟩ := height_growth_bounds_iff.1 sd
  rcases o with o | o
  · have m : D.y₀ ∈ homogeneous_system_of_integral_extension D.L := D.mem
    generalize D.y₀ = J at o m
    subst o
    obtain ⟨c, p, q, s⟩ := exists_finite_valuation_cover_2 g l m
    exact ⟨_, l.2.1.trans (h.valuation_le_aeval_pow R 0), _, (blm_100 b).trans (h.valuation_le_aeval_pow R 0), c, fun i => WeightedIrreducibilityBounds.mono (h.valuation_le_aeval_pow R 7) (p i), fun i => WeightedIrreducibilityBounds.mono (h.valuation_le_aeval_pow R 7) (q i),
      s.mono (h.valuation_le_aeval_pow R 7)⟩
  obtain ⟨s, ne, Q, q⟩ := exists_finite_level_representatives D E r A P R sd cm sp o
  have := ne.to_subtype
  have := cm.1
  obtain ⟨E', -, hF⟩ := exists_real_subfield E
  obtain ⟨sF, ⟨α, h_loc_8021, h_loc_8104, h_arg_8779, h_arg_7486⟩, -⟩ := (exists_map_of_projective_relations R E b sp.1).2.2.2.2 cm
  obtain ⟨-, -, ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, sg, -⟩ := exists_map_of_projective_relations (F R) E' (definable_vector_combination (F := F) g b) (sF E' hF)
  have u := up g R 1 2
  obtain ⟨m, m1, k, dot_product_singleton_words, c, p1, p2, projection_eq_of_bracket_eq_zero⟩ := valuation_tuple_comparison g (contains_special_linear_iterate g b 2) Q cm hF K shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection h_loc_8021 h_arg_8779 (fun z => by
    obtain ⟨a, a1, a2⟩ := cm.2.1
    exact a2 (Complex.conj_eq_iff_im.1 (h_arg_7486 starRingAut (RingEquiv.refl ℂ) (by rw [z, map_zero, map_zero]) a a1))) (is_dependent_over_set_mono_1 h_loc_8104 u) (sg K)
    (l.2.1.trans (up g R 0 2)) (y.mono (up g R 0 2)) ⟨q.1.trans u, q.2.1.mono u, fun k => (q.2.2 k).mono u⟩
  have v : F^[9] (F^[2] R) ≤ G R := h.valuation_le_aeval_pow R 11
  exact ⟨m, m1.trans v, k, dot_product_singleton_words.trans v, c, fun i => WeightedIrreducibilityBounds.mono v (p1 i), fun i => WeightedIrreducibilityBounds.mono v (p2 i), projection_eq_of_bracket_eq_zero.mono v⟩
end PolynomialMethods.prime_finset_condition_6.MatrixSums
