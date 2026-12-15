import P.WeightedIrreducibilityBounds_M97843
import P.LeExpandedBoundOfLevelLe_M09462
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.TangentMinorCrossIdentity_M02029
import P.IsolateWeightComponent_M46480

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.LieSubmodules
open finite_scale_index Matrix Complex finite_scale_index.L finite_scale_index.Lie finite_scale_index.LT.A PolynomialMethods.AckermannBounds_1 Submodule
variable {F G : Sc} {R R' k n r : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} {E : Top.BoundedLieFiltration} {M : FiniteReductionBounds r} {U : RootCorootAxioms n} {x y : complex_coordinate_condition n ℂ} {z : ℂ}

theorem blm_100 (b : ContainsSpecialLinear_1 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem estimate_of_bounded_index (g : GradedFractionGenerators F) (R : ℕ) : A 1 R ≤ F R := (valuation_bound_mono_3 (by omega) R).trans (g.le R)
theorem diagonal_exponent_le_add_one (g : GradedFractionGenerators F) (R : ℕ) : R ≤ F R := (le_expanded_bound_of_level_le 1 R).trans (estimate_of_bounded_index g R)
theorem graded_generator_bound (g : GradedFractionGenerators F) (b : ContainsSpecialLinear_1 R) (k : ℕ) (h : k ≤ 16384 := by omega) : exists_uniform_valuation_bound_of_is_algebraic^[k] R ≤ F R := (special_linear_small_rank b h).trans (estimate_of_bounded_index g R)
theorem up (g : GradedFractionGenerators F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (diagonal_exponent_le_add_one g) h R
theorem tuple_condition_mono {σ K : Type} [CommRing K] {x : σ → K} (h : valuation_tuple_equivalent R x) (l : R ≤ R') : valuation_tuple_equivalent R' x := fun i => is_dependent_over_set_mono_1 (h i) l
theorem even_height_inequalities_mono_1 (h : EvenHeightInequalities R L) (l : R ≤ R') : EvenHeightInequalities R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem dependent_map_iff {K : Type} [CommRing K] (f : K →+* ℂ) (i : Function.Injective f) {x : K} : is_dependent_over_set R (f x) ↔ is_dependent_over_set R x :=
  exists_congr fun P => by rw [show Polynomial.aeval (f x) P = f _ from Polynomial.aeval_algHom_apply f.toIntAlgHom x P, map_eq_zero_iff f i]
theorem transport_matrix_bound (σ : InvariantTensorStabilizer) (h : is_dependent_over_set R z) : is_dependent_over_set R (σ z) := (dependent_map_iff σ.toRingHom σ.injective).2 h
open Polynomial in
theorem definable_forall_of_hypersurface_presentations (l : 2 ≤ R) : is_dependent_over_set R I := by
  refine ⟨.X ^ 2 + .C 1, (monic_X_pow_add_C (1 : ℤ) two_ne_zero).ne_zero, by rwa [natDegree_X_pow_add_C], fun i => ?_, by simp⟩
  rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
  split_ifs <;> omega
theorem dot_singleton_coordinate {u v : Fin n → ℂ} (l : 2 ≤ R) (c : n ≤ R) (h : valuation_tuple_equivalent R u) (h' : valuation_tuple_equivalent R v) : is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[8] R) (∑ a, u a * v a) :=
  dependent_sum_of_card_le_1 (R := exists_uniform_valuation_bound_of_is_algebraic^[4] R) (((Finset.card_fin n).trans_le c).trans (le_iterate_bounded_step 4 R)) fun a _ => dependent_mul (h a) (h' a) l
theorem intertwine_adjoint_embedding (s : EvenHeightInequalities R L) (h : valuation_tuple_equivalent R x) : WeightedIrreducibilityBounds (exists_uniform_valuation_bound_of_is_algebraic^[8] R) (ad L ℂ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact dot_singleton_coordinate (blm_100 s.1) s.2.1 h fun a => exists_int_eq_coordinate (s.2.2 a i j) (blm_100 s.1)
theorem central_component_lie_bracket (s : EvenHeightInequalities R L) (h : valuation_tuple_equivalent R x) (h' : valuation_tuple_equivalent R y) : valuation_tuple_equivalent (exists_uniform_valuation_bound_of_is_algebraic^[16] R) (B L x y) := fun i =>
  dot_singleton_coordinate (R := exists_uniform_valuation_bound_of_is_algebraic^[8] R) ((blm_100 s.1).trans (le_iterate_bounded_step 8 R)) (s.2.1.trans (le_iterate_bounded_step 8 R)) (intertwine_adjoint_embedding s h i) (tuple_condition_mono h' (le_iterate_bounded_step 8 R))
theorem frobenius_semilinear_generation (s : EvenHeightInequalities R L) {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (w : Lie.Sub L W) : ∃ k ≤ n, Lie.Sub L (span ℂ {x ∈ W | valuation_tuple_equivalent (exists_uniform_valuation_bound_of_is_algebraic^[16 * k] R) x}) := by
  by_contra! c
  have : ∀ k ≤ n + 1, k ≤ Module.finrank ℂ (span ℂ {x ∈ W | valuation_tuple_equivalent (exists_uniform_valuation_bound_of_is_algebraic^[16 * k] R) x}) := fun k => by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      refine fun l => (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (lt_of_le_of_ne (span_mono fun x a =>
        ⟨a.1, tuple_condition_mono a.2 (iterate_le_iterate_of_le (by omega) R)⟩) fun e => c k (by omega) fun x a y b => e.ge ?_))
      refine (span_le (p := comap ((B L).flip y) (span ℂ {x ∈ W | valuation_tuple_equivalent (exists_uniform_valuation_bound_of_is_algebraic^[16 * (k + 1)] R) x}))).2 (fun x a => ?_) a
      refine (span_le (p := comap (B L x) (span ℂ {x ∈ W | valuation_tuple_equivalent (exists_uniform_valuation_bound_of_is_algebraic^[16 * (k + 1)] R) x}))).2
        (fun y b => subset_span ⟨w x a.1 y b.1, ?_⟩) b
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
      exact central_component_lie_bracket (even_height_inequalities_mono_1 s (le_iterate_bounded_step _ R)) a.2 b.2
  exact absurd (((this _ le_rfl).trans (finrank_le _)).trans_eq (Module.finrank_fin_fun ℂ)) (by omega)
theorem evaluated_matrix_inverse (c : PairedAnticommutationRelations M) : M.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := c.pos
  obtain ⟨v, a, e⟩ := exists_vecMul_eq_zero_iff.2 z
  exact (p.dotProduct_mulVec_pos a).ne' (by rw [star_trivial, dotProduct_mulVec, ← vecMul_vecMul, e, zero_vecMul, zero_dotProduct])
variable (P : ComplexVectorPairData L J E M U)
include P
theorem compare_matrix_subspace_sequences : r ≤ n := by
  have t := exi_200 P
  have li : LinearIndependent ℂ fun j => B L (P.e j) (P.f j) := Fintype.linearIndependent_iff.2 fun c z => congrFun
    (eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℂ).mapMatrix M)
      (by rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 (evaluated_matrix_inverse P.operator_relations_of_anticommutation.1)) (funext fun i => by
        have := congrArg (B L · (P.e i)) z
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, t.he, smul_smul, ← Finset.sum_smul, map_zero,
          LinearMap.zero_apply] at this
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans ((smul_eq_zero.1 this).resolve_right (t.e0 i))))
  simpa using li.fintype_card_le_finrank
theorem ad_annihilates_of_nilpotent_projection (h : J ∈ homogeneous_system_of_integral_extension L) (a : x ∈ exists_uniform_bound_of_small_sq_integral U) (b : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 := by
  have s : Lie.Sub L (exists_uniform_bound_of_small_sq_integral U) := P.gen.1.1
  have mul_idempotent_both := fun σ i => stabilizer_maps_root_space σ _ (wronskian_index_le_integral_bound P (basis_vector_mem i))
  refine faithful_killing_representation h (stabilizer_maps_root_space exists_alg_equiv_of_fixed_values) (fun w a => (gen P (aev_100 s s (block_mem_lie_algebra_iff J)) (fun σ i => ⟨mul_idempotent_both σ i,
    mem_comap.2 (by rw [con_105]; exact smul_mem _ _ (mul_idempotent_both σ i))⟩) a).2) x a fun u c => ?_
  have k : ∀ u ∈ exists_uniform_bound_of_small_sq_integral U, ∀ y, toBilin' (scaled_mul_mem_filtration L ℂ) x (B L u y) = 0 := fun u c y => by
    rw [toBilin'_apply', bracket_eq_ad_mul_vec_1, ← neg_eq_zero, ← ad_skew_adjoint, ← bracket_eq_ad_mul_vec_1, prod_linear_combinations_eq_det_smul,
      show B L x u = 0 from (gen P (aev_100 s bracket_mem_bot_right x) (fun σ i => ⟨mul_idempotent_both σ i, b σ i⟩) c).2, neg_zero, zero_dotProduct]
  refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := exists_uniform_bound_of_small_sq_integral U ⊓ LinearMap.ker (toBilin' (scaled_mul_mem_filtration L ℂ) x))
    (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨mul_idempotent_both σ i, ?_⟩) c).2
  have := k _ (stabilizer_maps_root_space σ _ (wronskian_index_le_integral_bound P (bracket_mem (basis_vector_mem i) (coordinate_mem_generated_set i)))) (S σ (P.e i))
  rw [← action_map_binary_operation, (exi_200 P).adjoint_intertwining, map_smul_semilinear, map_smul, map_ofNat] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem abs_stabilizer_coordinate_le_one (h : J ∈ homogeneous_system_of_integral_extension L) (σ : InvariantTensorStabilizer) (i : Fin r) : |P.μ σ i| ≤ 1 := by
  obtain ⟨m, a, b⟩ := LT.isolate_weight_component h (stabilizer_map_ne_zero ((exi_200 P).e0 i)) (con_105 P σ i)
  rwa [Int.cast_injective (mul_left_cancel₀ I_ne_zero b)]
theorem paired_vector_valuation_bound (s : EvenHeightInequalities R L) {i : Fin r} (h : valuation_tuple_equivalent R (P.e i)) : valuation_tuple_equivalent (exists_uniform_valuation_bound_of_is_algebraic^[40] R) (P.f i) := fun k => by
  have t := exi_200 P
  have l : ∀ j, 2 ≤ exists_uniform_valuation_bound_of_is_algebraic^[j] R := fun j => (blm_100 s.1).trans (le_iterate_bounded_step j R)
  have c : valuation_tuple_equivalent R (S exists_alg_equiv_of_fixed_values (P.e i)) := fun k => transport_matrix_bound exists_alg_equiv_of_fixed_values (h k)
  obtain ⟨j, a⟩ := Function.ne_iff.1 (t.e0 i)
  have := dependent_mul (dependent_mul (is_dependent_over_set_mono_1 (dependent_add_1 (h j) (h j) (l 0)) (iterate_le_iterate_of_le (l := 32) (by omega) R))
    (dependent_inv (central_component_lie_bracket (even_height_inequalities_mono_1 s (le_iterate_bounded_step 16 R)) (central_component_lie_bracket s h c) (tuple_condition_mono h (le_iterate_bounded_step 16 R)) j)) (l 32)) (is_dependent_over_set_mono_1 (c k) (le_iterate_bounded_step 36 R)) (l 36)
  rw [t.matrix_transform_bound_mono_1, map_smul, map_smul, LinearMap.smul_apply, t.adjoint_intertwining] at this
  have e : P.f i k = (P.e i j + P.e i j) * (P.c i * (2 * P.e i j))⁻¹ * (P.c i * P.f i k) := by
    have := t.annihilate_creation_prod_of_vanish i
    replace a : P.e i j ≠ 0 := a
    field_simp <;> ring
  exact (congrArg (is_dependent_over_set _) e).mpr this
omit P

theorem admissible_sequence_of_generator_bounds (g : GradedFractionGenerators F) (h : ∀ R, mem_succ_of_bounded_iteration F R ≤ G R) (lin : intermediate_field_elimination_condition_1 F) (is_semisimple_ad_of_commuting : rel_101 F) : is_admissible_sequence G := fun D R J E r M U P s blo_104 _ p => by
  have t := exi_200 P
  have hp : J ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ blo_104
  have length_sq_le : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => even_height_inequalities_mono_1 s (up g R 0 k)
  have matrix_transform_bound_mono_1 : ∀ σ i, valuation_tuple_equivalent R (S σ (P.e i)) := fun σ i k => transport_matrix_bound σ ((p.2 i).1 k)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := frobenius_semilinear_generation s (W := exists_uniform_bound_of_small_sq_integral U) P.gen.1.1
  have exists_square_decomposition_of_quartic : exists_uniform_valuation_bound_of_is_algebraic^[16 * k] R ≤ F^[2] R := ((transform_le_transform_iff.iterate _ (diagonal_exponent_le_add_one g R)).trans (iterate_le_growth_bound_1 (((mul_assoc 4 16 k).ge.trans
    (mat_101 (blm_100 s.1) (shifted_commutator_sandwich_eq_zero.trans s.2.1))).trans (graded_generator_bound g s.1 1)))).trans (estimate_of_bounded_index g _)
  have sp : exists_uniform_bound_of_small_sq_integral U ≤ span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | valuation_tuple_equivalent (F^[2] R) x} := (gen P mul_106 fun σ i => subset_span
    ⟨stabilizer_maps_root_space σ _ (wronskian_index_le_integral_bound P (basis_vector_mem i)), tuple_condition_mono (matrix_transform_bound_mono_1 σ i) (le_iterate_bounded_step _ R)⟩).trans (span_mono fun _ a => ⟨a.1, tuple_condition_mono a.2 exists_square_decomposition_of_quartic⟩)
  refine ⟨compare_matrix_subspace_sequences P, fun i => ?_, le_trans ((is_semisimple_ad_of_commuting D _ U U (sl 2)).1 sp) (span_mono fun _ a => ⟨a.1, tuple_condition_mono a.2 (length_sq_le 3 (by omega))⟩), fun hj => ?_⟩
  · obtain ⟨k, a⟩ := Function.ne_iff.1 (t.pair_eq_code_of_equality i)
    rw [(eq_mul_inv_iff_mul_eq₀ a).2 (congrFun (t.matrix_transform_bound_mono_1 i) k).symm]
    exact is_dependent_over_set_mono_1 (dependent_mul (matrix_transform_bound_mono_1 exists_alg_equiv_of_fixed_values i k) (dependent_inv ((p.2 i).2 k)) (blm_100 s.1)) ((graded_generator_bound g s.1 4).trans (length_sq_le 1 (by omega)))
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, -⟩ := exists_fun_fin_finrank_span_eq ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | valuation_tuple_equivalent (F^[2] R) x}
  have c := ((finrank_le (span ℂ {x ∈ exists_uniform_bound_of_small_sq_integral U | valuation_tuple_equivalent (F^[2] R) x})).trans_eq (Module.finrank_fin_fun ℂ)).trans s.2.1
  obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun ℂ).1 (mem_subfield_of_algebraic_sequence.ge (sp (root_coordinate_mem.2 hj)))
  have mv : ∀ w (q : InvariantTensorStabilizer × Fin r × Fin D.n), (of (fun (q : InvariantTensorStabilizer × Fin r × Fin D.n) a => B D.L (u a) (S q.1 (P.e q.2.1)) q.2.2) *ᵥ w) q =
      B D.L (∑ a, w a • u a) (S q.1 (P.e q.2.1)) q.2.2 := fun w q => by
    simp only [mulVec, dotProduct, of_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨v, v1, v2, -⟩ := ((lin (F^[3] R) _ _ _ (fun q : InvariantTensorStabilizer × Fin r × Fin D.n => B D.L (block_mem_lie_algebra_iff J) (S q.1 (P.e q.2.1)) q.2.2) ⊤ (sl 3).1
    (((Fintype.card_fin _).trans_le c).trans (up g R 0 3))
    (fun q a => is_dependent_over_set_mono_1 (central_component_lie_bracket (sl 2) (u1 a).2 (tuple_condition_mono (matrix_transform_bound_mono_1 _ _) (up g R 0 2)) q.2.2) (graded_generator_bound g (sl 2).1 16)) fun q => by
      beta_reduce
      rw [con_105 P]
      exact is_dependent_over_set_mono_1 (dependent_mul (dependent_mul (definable_forall_of_hypersurface_presentations (blm_100 s.1)) (exists_int_eq_coordinate ((abs_stabilizer_coordinate_le_one P hp _ _).trans (Int.ofNat_le.2 (blm_100 s.1 (k := 1)))) (blm_100 s.1)) (blm_100 s.1))
        (is_dependent_over_set_mono_1 (matrix_transform_bound_mono_1 _ _ _) (le_iterate_bounded_step 4 R)) ((blm_100 s.1).trans (le_iterate_bounded_step 4 R))) ((graded_generator_bound g s.1 8).trans (up g R 1 3))).1
    fun _ => ⟨trivial, fun _ => trivial⟩).2 w (funext fun q => (mv w q).trans (by rw [hw]))
  have e := sub_eq_zero.1 (ad_annihilates_of_nilpotent_projection P hp (sub_mem (root_coordinate_mem.2 hj) (sum_mem fun a (_ : a ∈ Finset.univ) => smul_mem _ (v a) (u1 a).1)) fun σ i => by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact funext fun l => ((mv v (σ, i, l)).symm.trans (congrFun v1 _)).symm)
  refine fun l => (dependent_map_iff ofRealHom ofReal_injective).1 ?_
  rw [show ofRealHom (J l) = ∑ a, v a * u a l from (congrFun e l).trans (Finset.sum_apply _ _ _)]
  exact is_dependent_over_set_mono_1 (dot_singleton_coordinate (blm_100 (sl 4).1) (c.trans (up g R 0 4)) v2 fun a => is_dependent_over_set_mono_1 ((u1 a).2 l) (up g R 2 4))
    ((graded_generator_bound g (sl 4).1 8).trans (length_sq_le 5 (by omega)))

theorem exists_field_of_contains_special_linear (b : ContainsSpecialLinear_1 R) : ∃ E, complex_matrix_function_condition E ∧ lowering_eq_inv_smul_raising R E ∧ ∀ l, is_dependent_over_set R l → (∀ σ : InvariantTensorStabilizer, star (σ l) = -σ l) → l ∈ E := by
  have m : ∀ l, is_dependent_over_set R l → (∀ σ : InvariantTensorStabilizer, star (σ l) = -σ l) → l ∈ IntermediateField.adjoin ℚ {l : ℂ | is_dependent_over_set R l ∧ ∀ σ : InvariantTensorStabilizer, star (σ l) = -σ l} :=
    fun l a c => IntermediateField.subset_adjoin ℚ _ (by exact ⟨a, c⟩)
  have : Finite {l : ℂ | is_dependent_over_set R l ∧ ∀ σ : InvariantTensorStabilizer, star (σ l) = -σ l} := (K.box_parametrization_principle.exists_bounded_conjugate_fields R _ b fun _ a => a.1).1
  refine ⟨IntermediateField.adjoin ℚ {l : ℂ | is_dependent_over_set R l ∧ ∀ σ : InvariantTensorStabilizer, star (σ l) = -σ l}, ⟨IntermediateField.finiteDimensional_adjoin fun l ⟨⟨P, k⟩, _⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
    ⟨P, k.1, k.2.2.2⟩).isIntegral, ⟨I, m I (definable_forall_of_hypersurface_presentations (blm_100 b)) fun σ => ?_, by simp⟩, fun σ a k => ?_⟩,
    IntermediateField.adjoin.mono _ _ _ fun l a => ⟨m l a.1 a.2, a.1⟩, m⟩
  · obtain e | e := sq_eq_sq_iff_eq_or_eq_neg.1 (show σ I ^ 2 = I ^ 2 by rw [← map_pow, I_sq, map_neg, map_one]) <;> simp [e]
  induction k using IntermediateField.adjoin_induction with
  | mem a k => exact ⟨m _ (transport_matrix_bound σ k.1) fun τ => k.2 (σ.trans τ), by rw [k.2 σ, show star a = -a from k.2 (.refl ℂ), map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
end PolynomialMethods.prime_finset_condition_6.LieSubmodules

namespace PolynomialMethods.prime_finset_condition_6.LieSubmodules
open finite_scale_index Matrix Complex finite_scale_index.L finite_scale_index.Lie finite_scale_index.LT PolynomialMethods.AckermannBounds_1 Module
variable {F G : Sc} {R n : ℕ} {L : IntegralLieBracket n} {y : complex_coordinate_condition n ℝ} {E : Top.BoundedLieFiltration}
def sc_parameter_condition (F : Sc) : Prop := ∀ R n (M : transform_compatible n ℂ) (l : ℂ) x, ContainsSpecialLinear_1 R → n ≤ R → WeightedIrreducibilityBounds R M → x ≠ 0 → M *ᵥ x = l • x → is_dependent_over_set (F R) l
variable (L y E) in
def relation_witness_compatible (H : Submodule ℂ (complex_coordinate_condition n ℂ)) (Q : complex_coordinate_condition n ℂ → Prop) : Prop := block_mem_lie_algebra_iff y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
  (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
  ∀ (β : complex_coordinate_condition n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : complex_coordinate_condition n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧ Q w ∧
    ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w
theorem exists_raising_lowering_pair (g : GradedFractionGenerators F) (ln : intermediate_field_elimination_condition_1 F) (ev : sc_parameter_condition F) (s : EvenHeightInequalities R L) (h : y ∈ homogeneous_system_of_integral_extension L) {a : RootCorootAxioms n} (a0 : InvariantLieSubalgebra R a) (a1 : y ∈ derivation_residue_set a)
    (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) : ∃ H E, complex_matrix_function_condition E ∧ lowering_eq_inv_smul_raising (F^[2] R) E ∧ relation_witness_compatible L y E H (valuation_tuple_equivalent (F^[4] R)) := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (rational_to_complex_linear n '' a) ↔ ∀ t ∈ a, ad L ℂ (rational_to_complex_linear n t) *ᵥ x = 0 := fun x =>
    (mem_rat_span_iff_forall_linear (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((ad_complexification_1 t ▸ linear_map_mul_vec φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← linear_map_mul_vec, ← ad_complexification_1, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (T : Set (complex_coordinate_condition n ℚ)) (β : complex_coordinate_condition n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ T, ad L ℂ (rational_to_complex_linear n t) *ᵥ z = β (rational_to_complex_linear n t) • z) →
      ∀ x ∈ Submodule.span ℂ (rational_to_complex_linear n '' T), ad L ℂ x *ᵥ z = β x • z := fun T β z k x u => (ad_mul_vec_eq_neg_swap x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (ad_mul_vec_eq_neg_swap _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (cartier_operator_of_perfect_field t) *ᵥ y = 0 := fun t u => ad_mem_of_mem_derivation_residue (W := ⊥) (fun x v => by
    rw [real_ad_rat, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => ad_kernel_stable (x := x) (l := l) h ((ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← rational_coordinate_eq_block] at sk
  have sl := fun k => even_height_inequalities_mono_1 s (up g R 0 k)
  obtain ⟨E, cm, sf, m⟩ := exists_field_of_contains_special_linear (sl 2).1
  refine ⟨_, E, cm, sf, (hc _).2 fun t u => by rw [rational_coordinate_eq_block, ad_complexification, ← complexify_mul_vec_1, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← automorphism_fixes_rational_coordinates σ, ← comp_ad_mul_vec, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin _ 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  have uniform_bound_self_adjoint_integral_matrix : ∀ t, valuation_tuple_equivalent R t → WeightedIrreducibilityBounds (F R) (ad L ℂ (rational_to_complex_linear n t)) := fun t u i =>
    tuple_condition_mono (intertwine_adjoint_embedding s (fun j => (dependent_map_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).2 (u j)) i) (graded_generator_bound g s.1 8)
  have exists_subst_hom_preserving_constant : ∀ t ∈ a, valuation_tuple_equivalent R t → is_dependent_over_set (F^[2] R) (β (rational_to_complex_linear n t)) := fun t u v => ev _ _ _ _ _ (sl 1).1 (sl 1).2.1 (uniform_bound_self_adjoint_integral_matrix t v) d (k t u)
  have e : ∀ t w, (ad L ℂ (rational_to_complex_linear n t) + diagonal fun _ => -β (rational_to_complex_linear n t)) *ᵥ w = 0 ↔ ad L ℂ (rational_to_complex_linear n t) *ᵥ w = β (rational_to_complex_linear n t) • w := fun t w => by
    rw [add_mulVec, diagonal_const_mulVec, neg_smul, add_neg_eq_zero]
  let N : Matrix ({t // t ∈ a ∧ valuation_tuple_equivalent R t} × Fin n) (Fin n) ℂ := of fun q j => ad L ℂ (rational_to_complex_linear n q.1) q.2 j + diagonal (fun _ => -β (rational_to_complex_linear n q.1)) q.2 j
  have mv : ∀ w, N *ᵥ w = 0 ↔ ∀ t ∈ {t | t ∈ a ∧ valuation_tuple_equivalent R t}, ad L ℂ (rational_to_complex_linear n t) *ᵥ w = β (rational_to_complex_linear n t) • w := fun w =>
    ⟨fun o t v => (e t w).1 (funext fun i => by exact congrFun o (⟨t, v⟩, i)),
      fun o => funext fun q => by exact congrFun ((e _ w).2 (o _ q.1.2)) q.2⟩
  have n1 : WeightedIrreducibilityBounds (F^[3] R) N := fun q j => by
    refine is_dependent_over_set_mono_1 (dependent_add_1 (R := F^[2] R) (is_dependent_over_set_mono_1 (uniform_bound_self_adjoint_integral_matrix _ q.1.2.2 q.2 j) (up g R 1 2)) ?_ (blm_100 (sl 2).1)) (graded_generator_bound g (sl 2).1 4)
    rw [diagonal_apply]
    split_ifs
    · rw [← (sk _ q.1.2.1 z _).1 d (k _ q.1.2.1)]
      exact transport_matrix_bound starRingAut (exists_subst_hom_preserving_constant _ q.1.2.1 q.1.2.2)
    · exact zero_is_dependent (blm_100 (sl 2).1)
  have power_growth_estimate_of_le_pow : ∀ q j, N q j ∈ E := fun q j => by
    refine add_mem (ad_entry_mem_1 (fun _ => E.algebraMap_mem _) _ j) ?_
    rw [diagonal_apply]
    split_ifs
    · refine neg_mem (m _ (exists_subst_hom_preserving_constant _ q.1.2.1 q.1.2.2) fun σ => (sk _ q.1.2.1 _ _).1 (theta_data_injective σ d) (map_ad_eigenvector σ ?_))
      rw [automorphism_fixes_rational_coordinates]
      exact k _ q.1.2.1
    · exact zero_mem E
  have sp := ((ln (F^[3] R) (Fin n) _ N 0 E (sl 3).1 ((Fintype.card_fin n).trans_le (sl 3).2.1) n1 fun _ => zero_is_dependent (blm_100 (sl 3).1)).1
    fun q => ⟨zero_mem E, power_growth_estimate_of_le_pow q⟩).1 z ((mv z).2 fun t v => k t v.1)
  obtain ⟨w, wei_121⟩ := not_forall.1 (mt Submodule.span_eq_bot.2 fun q => d (q.le sp))
  obtain ⟨⟨wei_121, invariant_period_coefficient, twm_100⟩, tez_100⟩ := Classical.not_imp.1 wei_121
  have analytic_tensor_entry : ∀ t ∈ a, ad L ℂ (rational_to_complex_linear n t) *ᵥ w = β (rational_to_complex_linear n t) • w := fun t u => lin _ β w ((mv w).1 wei_121) _ ((Submodule.span_le
    (p := ((Submodule.span ℂ (rational_to_complex_linear n '' {t | t ∈ a ∧ valuation_tuple_equivalent R t})).restrictScalars ℚ).comap (rational_to_complex_linear n))).2
    (fun t v => Submodule.subset_span ⟨t, v, rfl⟩) (a0 u))
  exact ⟨w, tez_100, twm_100, invariant_period_coefficient, fun x u => ⟨lin _ β w analytic_tensor_entry x u, lin _ (-β) _ (fun t v => (map_ad_eigenvector starRingAut ((automorphism_fixes_rational_coordinates _ t).symm ▸ analytic_tensor_entry t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 tez_100 (analytic_tensor_entry t v)))) x u⟩⟩

theorem exists_complex_vector_pair_data (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (p : y ∈ homogeneous_system_of_integral_extension L) (congruent_up_to_unit_transfer : Isn_100 L) (cm : complex_matrix_function_condition E) {H Q} (t : relation_witness_compatible L y E H Q) :
    ∃ r A, ∃ P : ComplexVectorPairData L y E (r := r) A ⊤, (∀ σ, integer_weight_condition A (P.μ σ)) ∧ ∀ i, Q (P.e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := t
  obtain ⟨r, A, e, f, α, S, operator_relations_of_anticommutation, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → complex_coordinate_condition n ℂ)
      (α : Fin r → complex_coordinate_condition n ℂ →ₗ[ℂ] ℂ) (s : Set (complex_coordinate_condition n ℂ)), (PairedAnticommutationRelations A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, LocalPeriodChart A v → ∃ y : complex_coordinate_condition n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := mul_mem_both L ℂ; letI := la L ℂ
    have := integral_system_member_spec L ℂ p
    have := Fin.pos_iff_nonempty.1 congruent_up_to_unit_transfer.1
    exact exists_anticommuting_representation (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w tez_100 twm_100 invariant_period_coefficient analytic_tensor_entry using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (analytic_tensor_entry i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (analytic_tensor_entry i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ tez_100 i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (tez_100 i))
  have evr_100 : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have blm_100 : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [evr_100, div_self (s0 i), one_smul]
  have def_100 : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have par_102 : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have exists_ring_maps_with_nilpotent_images := fun (σ : ℂ ≃+* ℂ) i => map_ad_eigenvector σ (analytic_tensor_entry i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => isolate_weight_component p (theta_data_injective σ (tez_100 i)) (exists_ring_maps_with_nilpotent_images σ i)
  have exists_subst_hom_preserving_constant : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => level_subgroup_of_matrix_and_polynomial W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨r, A, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, operator_relations_of_anticommutation, fun i => ⟨tez_100 i, fun k => ⟨twm_100 i k, ?_⟩, par_102 i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (blm_100 j)).trans (def_100 i j), fun d => (evr_100 i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ exists_ring_maps_with_nilpotent_images σ i, fun σ i j => h3 _ (h2 σ _ ((blm_100 i).symm ▸ (g1 i).2.2.1 :)) _ ((blm_100 j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => mem_rat_span_iff_forall_linear.2 fun _ => trivial, fun _ _ => mem_rat_span_iff_forall_linear.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_, invariant_period_coefficient⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (twm_100 i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (tez_100 i)
    have := div_mem (ad_mul_vec_mem_subfield (L := L) (ad_mul_vec_mem_subfield (L := L) (twm_100 i) st) (twm_100 i) j) (add_mem (twm_100 i j) (twm_100 i j))
    rw [par_102, mulVec_smul, blm_100, ad_smul_of_comm_ring, smul_mulVec, def_100, operator_relations_of_anticommutation.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [par_102, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ exists_subst_hom_preserving_constant ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => combine_theta_smul σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (comp_ad_mul_vec σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (par_102 i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := exists_nondegenerate_fractional_functional aut (tez_100 ⟨0, operator_relations_of_anticommutation.2⟩) (twm_100 _) (W := V) fun σ => by
      rw [← hs, combine_theta_smul]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((congruent_up_to_unit_transfer.2 ((V.restrictScalars ℚ).comap (rational_to_complex_linear n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change rational_to_complex_linear n (ad L ℚ x *ᵥ z) ∈ V
    rw [complexify_ad_mul_vec_2]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (rational_to_complex_linear n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, lift_compatibility_of_intertwining (rational_to_complex_linear n x) v k, by rw [comp_ad_mul_vec, automorphism_fixes_rational_coordinates]; rfl⟩
  · rw [exists_integral_commutator_expansion, ← hs j, mulVec_smul]
    exact W.smul_mem _ (exists_subst_hom_preserving_constant W u v (lift_compatibility_of_intertwining _ _ (g1 j).2.1))
  · obtain ⟨z, z0, map_zeta_ratio_inv_action⟩ := polynomial_bound_of_joint_filtration v k
    obtain ⟨m, m1, dot_product_singleton_words⟩ := isolate_weight_component p (theta_data_injective σ z0) (map_ad_eigenvector σ (map_zeta_ratio_inv_action _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at dot_product_singleton_words
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast dot_product_singleton_words) ▸ m1

theorem intermediate_field_matrix_bound (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (g : GradedFractionGenerators F) (h : ∀ R, mem_succ_of_bounded_iteration F R ≤ G R) (ln : intermediate_field_elimination_condition_1 F) (ev : sc_parameter_condition F) (tor : rational_box_arithmetic_condition F) : matrix_extension_condition_4 G := fun D R s congruent_up_to_unit_transfer => by
  have length_sq_le : ∀ k, k ≤ 99 → F^[k] R ≤ G R := fun k l => (up g R k 99).trans (h R)
  have sl := fun k => even_height_inequalities_mono_1 (L := D.L) ⟨s.1, s.2.1⟩ (up g R 0 k)
  obtain ⟨y, -, a, mixed_anticommutator_eq_scaled_delta, a2, a0, y2⟩ := tor D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial)
    ⟨D.y₀, trivial, mem_connectedComponentIn D.4⟩
  have p : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ mixed_anticommutator_eq_scaled_delta.1
  obtain ⟨H, E, cm, sf, t⟩ := exists_raising_lowering_pair g ln ev (sl 1) p a0 mixed_anticommutator_eq_scaled_delta.2.2 fun z => (SetLike.ext_iff.1 a2 z).symm.trans mem_matrix_centralizer_iff
  obtain ⟨r, M, P, m, q⟩ := exists_complex_vector_pair_data aut p congruent_up_to_unit_transfer cm t
  exact ⟨y, mixed_anticommutator_eq_scaled_delta.1, E, r, M, cm, P, m, ⟨le_trans sf (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, is_dependent_over_set_mono_1 a.2 (length_sq_le 3 (by omega))⟩),
    fun i => ⟨tuple_condition_mono (q i) (length_sq_le 5 (by omega)), tuple_condition_mono (paired_vector_valuation_bound P (sl 5) (q i)) ((graded_generator_bound g (sl 5).1 40).trans (length_sq_le 6 (by omega)))⟩⟩, tuple_condition_mono y2 (length_sq_le 1 (by omega))⟩
end PolynomialMethods.prime_finset_condition_6.LieSubmodules
