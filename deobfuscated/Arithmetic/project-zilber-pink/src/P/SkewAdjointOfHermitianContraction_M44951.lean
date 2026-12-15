import P.BlockMatrixCommutatorEq_M17472
import P.FiniteMatrixBound_M82571
import P.ExistsAdjoinCoeffsOfValuationCover_M63792

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.PolynomialMatrixSubspaces
open finite_scale_index Matrix finite_scale_index.LT finite_scale_index.LT.A finite_scale_index.L Complex Submodule finite_scale_index.integral_matrix_polynomial_bound.AbsoluteValueExtension finite_scale_index.ValuationLinearAlgebra.MinimalPolynomialReduction
variable {F G : Sc} {R : ℕ} {D : IsHypersurfacePresentation} {c : complex_coordinate_condition D.n ℝ} {𝔱 U : RootCorootAxioms D.n}

theorem centralizer_eq_self (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) : D.exists_common_valuation_denominator 𝔱 = 𝔱 := Submodule.ext fun x => by
  rw [a x, IsHypersurfacePresentation.exists_common_valuation_denominator]
  simp only [mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]

theorem ad_eigenvector_blocks : intermediate_field_of_polynomial_hypotheses (0 : complex_coordinate_condition D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem skew_adjoint_of_hermitian_contraction (x y : complex_coordinate_condition D.n ℚ) : intermediate_field_of_polynomial_hypotheses (x + y) = intermediate_field_of_polynomial_hypotheses x + intermediate_field_of_polynomial_hypotheses y := funext fun _ => Rat.cast_add _ _
theorem quadratic_sub_and_cross_le (t : ℚ) (x : complex_coordinate_condition D.n ℚ) : intermediate_field_of_polynomial_hypotheses (t • x) = (t : ℂ) • intermediate_field_of_polynomial_hypotheses x := funext fun _ => Rat.cast_mul _ _
theorem le_span_valuation_tuples (h : InvariantLieSubalgebra R U) : exists_uniform_bound_of_small_sq_integral U ≤ span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | valuation_tuple_equivalent R x} := linear_map_mem_of_span.2 fun u m => by
  replace m := h m
  induction m using span_induction with
  | mem x p => exact subset_span ⟨mem_image_subspace_iff.2 p.1, fun i => dependent_map (Rat.castHom ℂ) (p.2 i)⟩
  | zero => rw [ad_eigenvector_blocks]; exact zero_mem _
  | add x y _ _ p q => rw [skew_adjoint_of_hermitian_contraction]; exact add_mem p q
  | smul t x _ p => rw [quadratic_sub_and_cross_le]; exact smul_mem _ _ p

theorem bounded_projection_data_mono {V : RootCorootAxioms D.n} (h : U ≤ V) : exists_uniform_bound_of_small_sq_integral U ≤ exists_uniform_bound_of_small_sq_integral V := linear_map_mem_of_span.2 fun _ m => mem_image_subspace_iff.2 (h m)

theorem exists_branched_fibers_and_pullback (r : finite_matrix_family_condition_1 F) (sl : EvenHeightInequalities R D.L) (b : integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D c 𝔱) (is_semisimple_ad_of_commuting : InvariantLieSubalgebra R 𝔱) {x : complex_coordinate_condition D.n ℂ} (n : x ∉ exists_uniform_bound_of_small_sq_integral 𝔱)
    (e : ∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ x = l • x) : ∃ s : ℂ, s ≠ 0 ∧ valuation_tuple_equivalent (F R) (s • x) := by
  choose! l hl using e
  exact (r D R 𝔱 c (fun t => l (intermediate_field_of_polynomial_hypotheses t)) x ⊤ sl b.1 (centralizer_eq_self b.2.1) is_semisimple_ad_of_commuting n fun t m =>
    ⟨hl _ (mem_image_subspace_iff.2 m), IntermediateField.mem_top⟩).2.imp fun s p => ⟨p.1, p.2.1⟩

theorem complex_matrix_reduction_consequences (g : domain_vector_condition F G) (r : finite_matrix_family_condition_1 F) (is_semisimple_ad_of_commuting : rel_101 F) (b : root_coordinate_condition_1 R D c 𝔱) :
    (∀ U, integral_matrix_polynomial_bound.root_coroot_compatibility c 𝔱 U → InvariantLieSubalgebra (G R) U) ∧ {U | integral_matrix_polynomial_bound.root_coroot_compatibility c 𝔱 U}.encard ≤ G R := by
  classical
  obtain ⟨sd, b, st, -⟩ := b
  have sl : EvenHeightInequalities R D.L := ⟨sd.1, sd.2.1⟩
  have h := b.1
  have a := b.2.1
  obtain ⟨I, _, β, χ, e, s⟩ := exists_diagonalizing_matrix h a
  have y := root_coordinate_mem.2 h.2.2
  have exists_integral_regular_representation : ∀ U, integral_matrix_polynomial_bound.root_coroot_compatibility c 𝔱 U → ∀ y ∈ exists_uniform_bound_of_small_sq_integral U, ∀ j, β.repr y j ≠ 0 → β j ∉ exists_uniform_bound_of_small_sq_integral 𝔱 → β j ∈ exists_uniform_bound_of_small_sq_integral U := fun U u y m j d n =>
    exists_independent_subfamily_span_eq β (fun k f => ((s j).resolve_left n k f).elim fun t g => ⟨_, _, e t, g, fun _ => commutator_mem_scalar_extension
      (fun r r' w w' => bilinear_form_transform (L := D.L) r w ▸ mem_image_subspace_iff.2 (u.2.1 r r' w w')) t.2⟩) m d
  refine ⟨fun U u => ?_, ?_⟩
  · obtain ⟨V, v0, v1⟩ : ∃ V : RootCorootAxioms D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ V) ∧
        ∀ W : RootCorootAxioms D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W) → V ≤ W :=
      ⟨sInf {W | ∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W}, fun t p x q => mem_sInf.2 fun W w => w t p x q, fun W w => sInf_le w⟩
    have exists_injective_matrix_extension := u.1.1.2.1
    have valuation_eq_one_iff_mem_and_inv := v1 U u.2.1
    have v2 : ∀ {t x}, t ∈ exists_uniform_bound_of_small_sq_integral 𝔱 → x ∈ exists_uniform_bound_of_small_sq_integral U → B D.L t x ∈ exists_uniform_bound_of_small_sq_integral V :=
      commutator_mem_scalar_extension fun r r' w w' => bilinear_form_transform (L := D.L) r w ▸ mem_image_subspace_iff.2 (v0 r r' w w')
    have definable_coordinate_bounds : ∀ y ∈ exists_uniform_bound_of_small_sq_integral U, ∀ j, β.repr y j ≠ 0 → β j ∉ exists_uniform_bound_of_small_sq_integral 𝔱 → β j ∈ exists_uniform_bound_of_small_sq_integral V := fun y m j d n => by
      by_contra z
      refine n (mem_span_of_orthogonality a fun t p => ?_)
      have k := v2 (mem_image_subspace_iff.2 p) (exists_integral_regular_representation U u y m j d n)
      have k' := e ⟨_, mem_image_subspace_iff.2 p⟩ j
      rw [k'] at k ⊢
      rw [of_not_not fun o => z ((smul_mem_iff _ o).1 k), zero_smul]
    have s1 : InvariantLieSubalgebra (F (F R)) V := (is_semisimple_ad_of_commuting D _ V V (sl.mono (diagonal_exponent_le_add_one g.1 R))).1 (linear_map_mem_of_span.2 (v1
      { carrier := {x | intermediate_field_of_polynomial_hypotheses x ∈ span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral V | valuation_tuple_equivalent (F R) x}}
        zero_mem' := by rw [Set.mem_setOf_eq, ad_eigenvector_blocks]; exact zero_mem _
        add_mem' := fun p q => by rw [Set.mem_setOf_eq, skew_adjoint_of_hermitian_contraction]; exact add_mem p q
        smul_mem' := fun t _ p => by rw [Set.mem_setOf_eq, quadratic_sub_and_cross_le]; exact smul_mem _ _ p }
      fun t p x q => show intermediate_field_of_polynomial_hypotheses (ad D.L ℚ t *ᵥ x) ∈ span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral V | valuation_tuple_equivalent (F R) x} from normalized_relation_descent β fun j d => by
        have n : β j ∉ exists_uniform_bound_of_small_sq_integral 𝔱 := fun z => d (by
          rw [bilinear_form_transform, co β (e ⟨_, mem_image_subspace_iff.2 p⟩), (smul_eq_zero.1 ((e ⟨_, mem_image_subspace_iff.2 p⟩ j).symm.trans
            (bilinear_form_eq_zero_on_subspace a (mem_image_subspace_iff.2 p) z))).resolve_right (β.ne_zero j), zero_mul])
        obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero⟩ := exists_branched_fibers_and_pullback r sl b st n fun t m => ⟨_, e ⟨t, m⟩ j⟩
        exact (smul_mem_iff _ com_109).1 (subset_span ⟨smul_mem _ _ (definable_coordinate_bounds _ (mem_image_subspace_iff.2 (u.2.1 t p x q)) j d n), shifted_commutator_sandwich_eq_zero⟩)))
    have s2 := ((is_semisimple_ad_of_commuting D _ V V (sl.mono (up g.1 R 0 2))).2.2.2 s1).2.2.1
    have du : D.aev_100 V ≤ U := span_le.2 (by rintro _ ⟨x, p, x', q, rfl⟩; exact exists_injective_matrix_extension x (valuation_eq_one_iff_mem_and_inv p) x' (valuation_eq_one_iff_mem_and_inv q))
    have ist_101 : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V ⊔ D.aev_100 V := fun x p v q => by
      obtain ⟨w, w', t, t', rfl⟩ := mem_sup.1 ((mem_image_subspace_iff (U := V ⊔ 𝔱)).1 (normalized_relation_descent β fun j d => (em (β j ∈ exists_uniform_bound_of_small_sq_integral 𝔱)).elim
        (bounded_projection_data_mono le_sup_right ·) fun n => bounded_projection_data_mono le_sup_left (definable_coordinate_bounds _ (mem_image_subspace_iff.2 p) j d n)))
      rw [ad_add_3, add_mulVec]
      exact add_mem (mem_sup_right (subset_span ⟨w, w', v, q, rfl⟩)) (mem_sup_left (v0 t t' v (valuation_eq_one_iff_mem_and_inv q)))
    have ite_101 : U ≤ V ⊔ D.aev_100 V := u.1.2 _ (fun x p => sup_le (c := (V ⊔ D.aev_100 V).comap (ad D.L ℚ x).mulVecLin)
      (ist_101 x (sup_le valuation_eq_one_iff_mem_and_inv du p)) (span_le.2 (by
        rintro _ ⟨v, q, w, q', rfl⟩
        show ad D.L ℚ x *ᵥ ad D.L ℚ v *ᵥ w ∈ V ⊔ D.aev_100 V
        rw [exists_section_derivative_matrix, ad_mul_vec_eq_neg_swap v]
        exact add_mem (ist_101 _ (exists_injective_matrix_extension x (sup_le valuation_eq_one_iff_mem_and_inv du p) v (valuation_eq_one_iff_mem_and_inv q)) w q') (neg_mem (ist_101 _ (exists_injective_matrix_extension x (sup_le valuation_eq_one_iff_mem_and_inv du p) w (valuation_eq_one_iff_mem_and_inv q')) v q)))))
      fun w p => by
        rw [← neg_mem_iff, ← ad_sq_eq_neg h.1 p.2, ← root_coordinate_mem, coordinates_ad_mul_vec]
        exact bounded_projection_data_mono le_sup_left (v2 y (root_coordinate_mem.2 (ad_mem_of_mem_derivation_residue u.1.1.2.2 w p.1)))
    exact ite_101.trans (sup_le (le_trans s1 (span_mono fun x p => ⟨valuation_eq_one_iff_mem_and_inv p.1, p.2.mono (g.valuation_le_aeval_pow R 2)⟩))
      (le_trans s2 (span_mono fun x p => ⟨du p.1, p.2.mono (g.valuation_le_aeval_pow R 3)⟩)))
  · have k : ∀ U U', integral_matrix_polynomial_bound.root_coroot_compatibility c 𝔱 U → integral_matrix_polynomial_bound.root_coroot_compatibility c 𝔱 U' → {j | β j ∈ exists_uniform_bound_of_small_sq_integral U} = {j | β j ∈ exists_uniform_bound_of_small_sq_integral U'} → U ≤ U' :=
      fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => by
        rw [← neg_mem_iff, ← ad_sq_eq_neg h.1 b.2, ← root_coordinate_mem, coordinates_ad_mul_vec]
        refine mem_comap.1 (normalized_relation_descent β fun j d => mem_comap.2 ((em (β j ∈ exists_uniform_bound_of_small_sq_integral 𝔱)).elim (fun z => bilinear_form_eq_zero_on_subspace a y z ▸ zero_mem _) fun z => ?_))
        exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (exists_integral_regular_representation U u _ (root_coordinate_mem.2 (ad_mem_of_mem_derivation_residue u.1.1.2.2 w b.1)) j d z))
    refine (Set.encard_le_encard_of_injOn (f := fun U => {j | β j ∈ exists_uniform_bound_of_small_sq_integral U}) (Set.mapsTo_univ _ _) fun U u U' u' q =>
      (k U U' u u' q).antisymm (k U' U u' u q.symm)).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_set, ← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
    exact Nat.cast_le.2 ((AckermannBounds_1.pow_le_span_bounded_monomials (Nat.le_add_left _ _) (sl.2.1.trans (Nat.le_add_right _ _))).trans
      ((graded_fraction_bound_2 (k := 1) g.1 sl.1).trans (g.valuation_le_aeval_pow R 1)))

theorem integral_polynomial_of_relations (g : domain_vector_condition F G) (r : finite_matrix_family_condition_1 F) (is_semisimple_ad_of_commuting : rel_101 F) : root_coroot_compatible_card_bound G := by
  refine ⟨fun D c 𝔱 R b => ⟨(complex_matrix_reduction_consequences g r is_semisimple_ad_of_commuting b).1, ENat.toNat_le_of_le_coe (complex_matrix_reduction_consequences g r is_semisimple_ad_of_commuting b).2, ?_⟩,
    fun D c 𝔱 R b => (complex_matrix_reduction_consequences g r is_semisimple_ad_of_commuting b).2⟩
  obtain ⟨sd, b, st, -⟩ := b
  obtain ⟨-, -, β, -, e⟩ := partial_derivative_relations D c 𝔱 b
  obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_fun_fin_finrank_span_eq ℂ {z : complex_coordinate_condition D.n ℂ | valuation_tuple_equivalent (G R) z ∧
    (∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : transform_compatible D.n ℂ, SurjectiveParabolicLieEndomorphism D.L g → (∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : complex_coordinate_condition D.n ℂ | _} = H at f f1 f2 map_ring_bifiltration_exp_mul_exp
  have t : ⊤ ≤ span ℂ H := fun y _ => normalized_relation_descent β fun j _ => (em (β j ∈ exists_uniform_bound_of_small_sq_integral 𝔱)).elim (fun z => span_mono (fun x p => hG.le
    ⟨p.2.mono (g.valuation_le_aeval_pow R 0), fun t m => ⟨0, (bilinear_form_eq_zero_on_subspace b.2.1 m p.1).trans (zero_smul _ _).symm⟩,
      fun g _ m => ⟨1, (m _ p.1).trans (one_smul _ _).symm⟩⟩) (le_span_valuation_tuples st z)) fun z => by
    obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero⟩ := exists_branched_fibers_and_pullback r ⟨sd.1, sd.2.1⟩ b st z (e j).1
    exact (smul_mem_iff _ com_109).1 (subset_span (hG.le ⟨shifted_commutator_sandwich_eq_zero.mono (g.valuation_le_aeval_pow R 1), fun t m => ((e j).1 t m).imp fun l o => by
      rw [mulVec_smul, o, smul_comm], fun g g1 g2 => ((e j).2 g g1 g2).imp fun l o => by rw [mulVec_smul, o, smul_comm]⟩))
  subst hG
  refine ⟨(Module.Basis.mk map_ring_bifiltration_exp_mul_exp (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]
end PolynomialMethods.prime_finset_condition_6.PolynomialMatrixSubspaces
