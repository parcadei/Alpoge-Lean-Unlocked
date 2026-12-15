import P.BlockMatrixCommutatorEq_M17472
import P.ScalarTowerPolynomialComparison_M63434
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.IntegralPolynomialExtensions_1
open finite_scale_index Matrix PolynomialMethods.AckermannBounds_1 Submodule
open finite_scale_index.Top (BoundedLieFiltration)
open finite_scale_index.LT.M (SubmoduleLimitModel NormalLevelSubgroup exists_injective_matrix_extension projective_family_weight_2 projective_weight_rat_cast lie_basis_structure_constants galois_action_sum_smul)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F G : Sc} {R n r : ℕ} {L : IntegralLieBracket n} {ι σ τ : Type} [Fintype ι] [DecidableEq ι] {E : BoundedLieFiltration} {h : ι → ℂ} {J : complex_coordinate_condition n ℝ}

theorem mem_span_bounded_kernel_vectors [Fintype σ] [DecidableEq σ] (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (c : Fintype.card σ ≤ R) (ψ : τ → (σ → ℚ) →+ ℂ)
    (m : ∀ t s, is_dependent_over_set R (ψ t (Pi.single s 1))) {x : σ → ℚ} (e : ∀ t, ψ t x = 0) :
    x ∈ span ℚ {y | (∀ t, ψ t y = 0) ∧ valuation_tuple_equivalent (F R) y} := by
  have z := (K.box_parametrization_principle.number_field_valuation_property_holds σ R (Set.range fun t s => ψ t (Pi.single s 1)) b c (by rintro _ ⟨t, rfl⟩ k; exact m t k.1)).1
  have U : ∀ y : σ → ℚ, (∀ l ∈ Set.range fun t s => ψ t (Pi.single s 1), l ⬝ᵥ (fun i => (y i : ℂ)) = 0) ↔ ∀ t, ψ t y = 0 :=
    fun y => Set.forall_mem_range.trans (forall_congr' fun t => Eq.congr_left (by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_rat_smul, Rat.smul_def, dotProduct, mul_comm]))
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {y | (∀ t, ψ t y = 0) ∧ valuation_tuple_equivalent (F R) y}).toAddSubgroup).2
    (fun y a => subset_span (s := {y | (∀ t, ψ t y = 0) ∧ valuation_tuple_equivalent (F R) y}) ⟨(U y).1 a.1, fun i => ?_⟩)
    (z _ ((U _).2 fun t => by rw [map_rat_smul, e, smul_zero]) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact exists_int_eq_coordinate (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (graded_fraction_bound_1 (F := F) g R (k := 1)))) (blm_100 (definable_vector_combination (F := F) g b))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem exists_common_denominator (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) {q : ℚ} (h : is_dependent_over_set R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q ∧ |z| ≤ F R := by
  have w := (K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (dependent_map (Rat.castHom ℂ) h)).2.2.2.2.2.2 _ rfl
  obtain ⟨t, e⟩ := Nat.dvd_factorial q.den_pos w.1
  refine ⟨t * q.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring, ?_⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ e.symm))) w.2 (abs_nonneg _)
    (Int.natCast_nonneg _)).trans (by exact_mod_cast (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero (j := 0) b le_rfl) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)).trans (graded_fraction_bound_1 (F := F) g R))
theorem valuation_tuple_equivalent_of_bounds (ln : intermediate_field_elimination_condition_1 F) (b : ContainsSpecialLinear_1 R) (c : n ≤ R) (e : exists_injective_matrix_extension E h ≃ₗ[ℚ] complex_coordinate_condition n ℚ) (s : ∀ k, WeightedIrreducibilityBounds R (e.symm (Pi.single k 1)).1) (N : exists_injective_matrix_extension E h)
    (m : WeightedIrreducibilityBounds R N.1) : valuation_tuple_equivalent (F R) (e N) := by
  let Θ := of fun (t : ι × ι) k => (e.symm (Pi.single k 1)).1 t.1 t.2
  have M : ∀ y : complex_coordinate_condition n ℚ, Θ *ᵥ (fun j => (y j : ℂ)) = fun t => (e.symm y).1 t.1 t.2 := fun y => funext fun t => by
    rw [← projective_weight_rat_cast e y]; simp [Θ, projective_family_weight_2, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v⟩ := (ln R _ _ Θ (fun t => N.1 t.1 t.2) ⊤ b ((Fintype.card_fin n).trans_le c) (fun t k => s k t.1 t.2)
    fun t => m t.1 t.2).2 (e N) ((M _).trans (by rw [e.symm_apply_apply]))
  rwa [← e.symm_apply_eq.1 (Subtype.ext (Matrix.ext fun p q => congrFun ((M y).symm.trans u) (p, q)) : e.symm y = N)]
theorem tuple_bound_of_tensor_stabilizers (ln : intermediate_field_elimination_condition_1 F) (b : ContainsSpecialLinear_1 R) (c : n ≤ R) (Q : SubmoduleLimitModel L J E ι) (s : ∀ k, WeightedIrreducibilityBounds R (Q.ρ (Pi.single k 1))) {x : complex_coordinate_condition n ℂ}
    (m : ∀ σ : InvariantTensorStabilizer, WeightedIrreducibilityBounds R (Q.ρ (σ ∘ x))) : valuation_tuple_equivalent (F R) x := by
  let Θ := of fun (t : InvariantTensorStabilizer × ι × ι) k => t.1 (Q.ρ (Pi.single k 1) t.2.1 t.2.2)
  have M : ∀ y, Θ *ᵥ y = fun t => t.1 (Q.ρ (t.1.symm ∘ y) t.2.1 t.2.2) := fun y => funext fun t => by
    rw [galois_action_sum_smul Q.ρ (_ ∘ y)]; simp [Θ, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v, -⟩ := ((ln R _ _ Θ (fun t => t.1 (Q.ρ (t.1.symm ∘ x) t.2.1 t.2.2)) ⊤ b ((Fintype.card_fin n).trans_le c)
    (fun t k => dependent_map t.1.toRingHom (s k _ _)) fun t => dependent_map t.1.toRingHom (m t.1.symm _ _)).1
      fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x (M x)
  have : y - x = 0 := Q.inj _ fun σ => Matrix.ext fun p q => by
    have := congrFun (M (y - x)) (σ.symm, p, q)
    rw [mulVec_sub, u, M, sub_self] at this
    exact (map_eq_zero σ.symm).1 this.symm
  rwa [← sub_eq_zero.1 this]
theorem paired_coordinate_bound (g : GradedFractionGenerators F) (paired_splitting_comparison : intermediate_field_continuity_condition_3 F) (s : EvenHeightInequalities R L) {A : FiniteReductionBounds r} {U} (P : finite_scale_index.Lie.ComplexVectorPairData L J E A U) (i) (h : valuation_tuple_equivalent R (P.e i)) :
    valuation_tuple_equivalent (F^[5] R) (P.f i) := fun k => by
  have t := LT.A.exi_200 P
  have exists_subst_hom_preserving_constant : valuation_tuple_equivalent R (star (P.e i)) := fun k => dependent_map (starRingEnd ℂ) (h k)
  have e : ad L ℂ (ad L ℂ (P.e i) *ᵥ star (P.e i)) *ᵥ P.e i = (P.c i * 2) • P.e i := by
    rw [(P.mem i).2.2, mulVec_smul, finite_scale_index.L.ad_smul_of_comm_ring, smul_mulVec, mul_smul]; exact congrArg _ (t.adjoint_intertwining i)
  have a := (paired_splitting_comparison _ _ (contains_special_linear_iterate g s.1 3) ((Fintype.card_fin n).trans_le (s.2.1.trans (up g R 0 3)))).2 _ _ _
    (weighted_irreducibility_of_even_height (F := F) g (s.mono (up g R 0 2)) (valuation_tuple_ad_mul_vec (F := F) g s h exists_subst_hom_preserving_constant)) (t.e0 i) e
  have : P.f i k = (P.c i * 2)⁻¹ * (star (P.e i) k + star (P.e i) k) := by
    rw [(P.mem i).2.2, Pi.smul_apply, smul_eq_mul, ← mul_two, mul_right_comm, inv_mul_cancel_left₀ (mul_ne_zero (t.annihilate_creation_prod_of_vanish i) two_ne_zero)]
  exact this ▸ is_dependent_over_set_mul (F := F) g (contains_special_linear_iterate g s.1 4) (dependent_inv a) (is_dependent_over_set_mono_1 (dependent_add (F := F) g s.1 (exists_subst_hom_preserving_constant k) (exists_subst_hom_preserving_constant k)) (up g R 1 4))
section
variable [FiniteDimensional ℚ E] (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (c : Fintype.card ι ≤ R) (sh : valuation_tuple_equivalent R h) (κ : NormalLevelSubgroup E) (d : κ.d ≤ R) (a : valuation_tuple_equivalent R κ.a)
include g b c sh d a
theorem finrank_bound_and_spanning : Module.finrank ℚ (exists_injective_matrix_extension E h) ≤ F R ∧ ⊤ ≤ span ℚ {N : exists_injective_matrix_extension E h | WeightedIrreducibilityBounds (F^[5] R) N.1} := by
  let Φ : ((ι × ι) × Fin κ.d → ℚ) →+ Matrix ι ι ℂ := .mk' (fun y => of fun p q => ∑ k, (y ((p, q), k) : ℂ) * κ.a k)
    fun x y => Matrix.ext fun p q => by simp [add_mul, Finset.sum_add_distrib]
  have h_loc_9510 : ∀ j y, valuation_tuple_equivalent (F^[j] R) y → WeightedIrreducibilityBounds (F (F^[j] R)) (Φ y) := fun j y s p q => dependent_sum_mul_1 (F := F) g (contains_special_linear_iterate g b j)
    ((Finset.card_fin _).trans_le (d.trans (up g R 0 j))) (fun k => dependent_map (Rat.castHom ℂ) (s ((p, q), k))) (a.mono (up g R 0 j))
  have on : ∀ N : exists_injective_matrix_extension E h, ∃ x, Φ x = N.1 := fun N => by
    choose q _ e using fun p p' => κ.exp (N.2.1 p p')
    exact ⟨fun s => q s.1.1 s.1.2 s.2, Matrix.ext e⟩
  have cs : Fintype.card ((ι × ι) × Fin κ.d) ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter b (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) b c c) (NumberFieldPolynomials_5.polynomial_sum_range_bound d)).trans (graded_fraction_bound_1 (F := F) g R)
  let T : Option (ι × ι) → Matrix ι ι ℂ →+ ℂ := fun t => t.elim (traceAddMonoidHom ι ℂ) fun p =>
    .mk' (fun N => (Nᴴ * diagonal h + diagonal h * N) p.1 p.2) fun M N => by
      rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm]; rfl
  refine ⟨(Submodule.finrank_mono (s := (exists_injective_matrix_extension E h).toSubmodule) (t := LinearMap.range Φ.toRatLinearMap) fun N m => on ⟨N, m⟩).trans
    ((LinearMap.finrank_range_le _).trans ((Module.finrank_fintype_fun_eq_card ℚ).trans_le cs)), fun N _ => ?_⟩
  obtain ⟨x, e⟩ := on N
  have l := mem_span_bounded_kernel_vectors g (contains_special_linear_iterate g b 3) (cs.trans (up g R 1 3)) (fun t => (T t).comp Φ) (fun t s => by
    have u := h_loc_9510 0 _ (valuation_tuple_single b s)
    have v := sh.mono (diagonal_exponent_le_add_one (F := F) g R)
    rcases t with _ | p
    · exact is_dependent_over_set_mono_1 (dependent_finset_sum (F := F) g (definable_vector_combination (F := F) g b) (c.trans (diagonal_exponent_le_add_one (F := F) g R)) fun i _ => u i i) (up g R 2 3)
    · show is_dependent_over_set _ (((Φ (Pi.single s 1))ᴴ * diagonal h) p.1 p.2 + (diagonal h * Φ (Pi.single s 1)) p.1 p.2)
      rw [mul_diagonal, diagonal_mul]
      exact dependent_add (F := F) g (contains_special_linear_iterate g b 2) (is_dependent_over_set_mul (F := F) g (definable_vector_combination (F := F) g b) (dependent_map (starRingEnd ℂ) (u _ _)) (v _)) (is_dependent_over_set_mul (F := F) g (definable_vector_combination (F := F) g b) (v _) (u _ _)))
    (x := x) fun t => by
      rw [AddMonoidHom.comp_apply, e]
      rcases t with _ | p
      exacts [N.2.2.1, congrFun₂ N.2.2.2 p.1 p.2]
  obtain ⟨N', m, e'⟩ := (span_le (p := ((span ℚ {N : exists_injective_matrix_extension E h | WeightedIrreducibilityBounds (F^[5] R) N.1}).map (exists_injective_matrix_extension E h).toSubmodule.subtype).comap
    Φ.toRatLinearMap)).2 (fun y u => ⟨⟨Φ y, fun p q => show ∑ k, (y ((p, q), k) : ℂ) * κ.a k ∈ E from
      sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (κ.mem k).1,
      u.1 none, Matrix.ext fun p q => u.1 (some (p, q))⟩, subset_span (h_loc_9510 4 y u.2), rfl⟩) l
  exact (Subtype.ext (e'.trans e) : N' = N) ▸ m
theorem exists_bounded_integral_lie_bracket (ln : intermediate_field_elimination_condition_1 F) : ∃ (n : ℕ) (L : IntegralLieBracket n) (e : exists_injective_matrix_extension E h ≃ₗ[ℚ] complex_coordinate_condition n ℚ), (∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) ∧
    EvenHeightInequalities (F^[10] R) L ∧ ∀ k, WeightedIrreducibilityBounds (F^[10] R) (e.symm (Pi.single k 1)).1 := by
  obtain ⟨f, sp⟩ := finrank_bound_and_spanning g b c sh κ d a
  obtain ⟨β, s⟩ : ∃ β : Module.Basis (Fin (Module.finrank ℚ (exists_injective_matrix_extension E h))) ℚ (exists_injective_matrix_extension E h), ∀ k, WeightedIrreducibilityBounds (F^[5] R) (β k).1 :=
    ⟨(Module.Basis.ofSpan sp).reindex ((Module.Basis.ofSpan sp).indexEquiv (Module.finBasis ℚ _)), fun k => by
      rw [Module.Basis.reindex_apply]; exact Module.Basis.ofSpan_subset sp ⟨_, rfl⟩⟩
  have e1 : ∀ k, β.equivFun.symm (Pi.single k 1) = β k := fun k => by simp [Pi.single_apply]
  have m := fun i j => weighted_bounds_mul (F := F) g (contains_special_linear_iterate g b 5) (c.trans (up g R 0 5)) (s i) (s j)
  choose t t1 t2 using fun p : _ × _ × _ => exists_common_denominator (F := F) g (contains_special_linear_iterate g b 8) (valuation_tuple_equivalent_of_bounds (F := F) ln (contains_special_linear_iterate g b 7) (f.trans (up g R 1 7)) β.equivFun
    (fun k => (e1 k).symm ▸ (s k).mono (up g R 5 7)) ⁅β p.1, β p.2.2⁆ (fun i j => dependence_sub (F := F) g (contains_special_linear_iterate g b 6) (m _ _ i j) (m _ _ i j)) p.2.1)
  obtain ⟨L, e, he, cl, antilinear_part_eq⟩ := lie_basis_structure_constants (LinearMap.mk₂ ℚ (fun x y : exists_injective_matrix_extension E h => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
    (fun x y => (lie_skew x y).symm) (fun x y z => (lie_lie x y z).symm) β (Nat.cast_ne_zero.2 (F^[8] R).factorial_ne_zero) t t1
  refine ⟨_, L, e, he, ⟨contains_special_linear_iterate g b 10, f.trans (up g R 1 10), fun i k j => cl i k j ▸ (t2 _).trans (Int.ofNat_le.2 (up g R 9 10))⟩,
    fun k p q => ?_⟩
  rw [antilinear_part_eq]
  show is_dependent_over_set _ (((F^[8] R).factorial : ℚ) • (β k).1 p q)
  rw [Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
  exact is_dependent_over_set_mul (F := F) g (contains_special_linear_iterate g b 9) (exists_int_eq_coordinate ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero (j := 0) (contains_special_linear_iterate g b 8) le_rfl).trans (graded_fraction_bound_1 (F := F) g _))))
    (blm_100 (contains_special_linear_iterate g b 9))) (is_dependent_over_set_mono_1 (s k p q) (up g R 5 9))
end
theorem matrix_condition_of_field_data (h : domain_vector_condition F G) (ln : intermediate_field_elimination_condition_1 F) (paired_splitting_comparison : intermediate_field_continuity_condition_3 F) (kt : prime_power_window_extension_condition F) (exists_finite_level_representatives : intermediate_field_polynomial_condition_22 F) : integral_polynomial_presentation G := fun D E r A P R s cm sp z norm_bound_operator_action => by
  have g := h.1
  obtain ⟨t, ne, Q, c, sh, h_loc_11158⟩ := exists_finite_level_representatives D E r A P R s cm sp norm_bound_operator_action
  obtain ⟨_, -, ⟨κ, d, a, -⟩, -⟩ := kt R E s.1 sp.1
  have p := ne.card_pos
  obtain ⟨Q', e1, e2⟩ := Q.exists_reindexed_block_limit_model (Fintype.equivFinOfCardEq (α := t × Fin 3) (n := t.card * 3 - 1 + 1) (by simp; omega)).symm
  have b := contains_special_linear_iterate g s.1
  have c' : Fintype.card (Fin (t.card * 3 - 1 + 1)) ≤ F^[2] R := by
    rw [Fintype.card_fin, Nat.sub_add_cancel (by omega)]
    exact (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) (b 1) ((Fintype.card_coe t).ge.trans c) (blm_100 (b 1))).trans (graded_fraction_bound_1 (F := F) g _)
  have h' : valuation_tuple_equivalent (F R) Q'.h := e1 ▸ fun j => sh _
  have ρ' : ∀ k, WeightedIrreducibilityBounds (F R) (Q'.ρ (Pi.single k 1)) := fun k p q => by
    rw [e2, submatrix_apply, blockDiagonal_apply]; split_ifs; exacts [h_loc_11158 k _ _, zero_is_dependent (blm_100 (b 1))]
  obtain ⟨n, L, e, he, sl, matrix_transform_bound_mono_1⟩ := exists_bounded_integral_lie_bracket g (b 2) c' (h'.mono (diagonal_exponent_le_add_one (F := F) g _)) κ (d.trans (diagonal_exponent_le_add_one (F := F) g _)) (a.mono (diagonal_exponent_le_add_one (F := F) g _)) ln
  rw [← Function.iterate_add_apply] at sl matrix_transform_bound_mono_1
  obtain ⟨α, pt, affine_lie_morphism_of_torsion_fixed, P', ⟨transform_polynomial_pair, mu⟩, Q'', h2, rho_eq_of_mem_level_two, k, v⟩ := Q'.exists_matrix_of_lie_embedding cm (by omega) z e he
  have derivation_residue_set := fun x m => (tuple_bound_of_tensor_stabilizers (F := F) ln (b 12) sl.2.1 Q'' (x := x) (fun k => by
    rw [rho_eq_of_mem_level_two, projective_family_weight_2, Fintype.linearCombination_apply_single, one_smul]; exact matrix_transform_bound_mono_1 k) m).mono (Function.iterate_succ_apply' F 12 R).ge
  have sα : WeightedIrreducibilityBounds (F^[13] R) α := fun i l => dependent_of_injective_map (Rat.castHom ℂ) Rat.cast_injective (derivation_residue_set (fun i => (α i l : ℂ)) (fun σ => by
    rw [show σ ∘ (fun i => (α i l : ℂ)) = Top.U.minpoly_eq_of_monic_irreducible ℂ α *ᵥ Pi.single l 1 from
      (funext fun _ => map_ratCast σ _).trans (mulVec_single_one (Top.U.minpoly_eq_of_monic_irreducible ℂ α) l).symm, k]
    exact (ρ' l).mono (up g R 1 12)) i)
  have affine_product_remainder_le : ∀ i, valuation_tuple_equivalent (F^[13] R) (P'.e i) := fun i => derivation_residue_set _ fun σ p q => by
    have o : ∀ p q, is_dependent_over_set (F R) (Q''.ρ (P'.e i) p q) := fun p q => by
      rw [(v i).1, single_apply]; split_ifs; exacts [eq_one_iff_eventually_eq_one (b 1), zero_is_dependent (blm_100 (b 1))]
    rcases SubmoduleLimitModel.embedding_trichotomy σ cm (v i).2 (fun k => ((P'.mem i).2.1 k).1) with u | u | u <;> rw [u]
    · exact is_dependent_over_set_mono_1 (o p q) (up g R 1 12)
    · rw [(eq_inv_mul_iff_mul_eq₀ (Q''.lie_residual_commutes p)).2 (Q''.is_term_fintype_sum _ p q), h2]
      exact is_dependent_over_set_mono_1 (is_dependent_over_set_mul (F := F) g (b 3) (dependent_inv (is_dependent_over_set_mono_1 (h' p) (up g R 1 3))) (is_dependent_over_set_mul (F := F) g (b 2)
        (dependent_neg (F := F) g (b 1) (dependent_map (starRingEnd ℂ) (o q p))) (is_dependent_over_set_mono_1 (h' q) (up g R 1 2)))) (up g R 4 12)
    · exact zero_is_dependent (blm_100 (b 12))
  exact ⟨⟨n, L, _, pt⟩, α, affine_lie_morphism_of_torsion_fixed, sα.mono (h.valuation_le_aeval_pow R 13), height_growth_bounds_iff.2 ⟨sl.mono (h.valuation_le_aeval_pow R 12), (valuation_tuple_equivalent_mul_vec (F := F) g (b 13) ((Fintype.card_fin _).trans_le
    (s.2.1.1.trans (up g R 0 13))) (sα.map (Rat.castHom ℝ)) ((height_growth_bounds_iff.1 s).2.mono (up g R 0 13))).mono
      ((Function.iterate_succ_apply' F 13 R).ge.trans (h.valuation_le_aeval_pow R 14))⟩, _, by omega, P', transform_polynomial_pair, mu, sp.1.mono (h.valuation_le_aeval_pow R 0), fun i =>
    ⟨(affine_product_remainder_le i).mono (h.valuation_le_aeval_pow R 13), (paired_coordinate_bound g paired_splitting_comparison (sl.mono (up g R 12 13)) P' i (affine_product_remainder_le i)).mono
      ((Function.iterate_add_apply F 5 13 R).ge.trans (h.valuation_le_aeval_pow R 18))⟩⟩

end PolynomialMethods.prime_finset_condition_6.IntegralPolynomialExtensions_1
