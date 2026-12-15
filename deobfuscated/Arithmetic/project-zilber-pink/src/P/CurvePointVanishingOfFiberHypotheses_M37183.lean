import P.ExistsCompatibleLevelOperators_M83538
import P.MemOfCoordinateExtension_M07361
import P.MonomialPhaseOperator_M98622
import P.IsolateWeightComponent_M46480
import P.PadicComplexValuation_M83859
import P.LocalComponentLifting_M38144
import P.DiagonalVanishingSet_M68532

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.M
open Matrix finite_scale_index.L finite_scale_index.Lie finite_scale_index.LT finite_scale_index.LT.A Complex
variable {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℂ}

theorem curve_point_vanishing_of_fiber_hypotheses (y : complex_coordinate_condition D.n ℂ) : B D.L (block_mem_lie_algebra_iff D.y₀) (B D.L (block_mem_lie_algebra_iff D.y₀) (B D.L (block_mem_lie_algebra_iff D.y₀) y)) = -B D.L (block_mem_lie_algebra_iff D.y₀) y := by
  simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, bracket_eq_ad_mul_vec_1] using congrArg (· *ᵥ y) (ad_cube_eq_neg D.mem)
theorem simple_pole_generator_criterion (s : Top.is_admissible_form D) {W : Submodule ℂ (complex_coordinate_condition D.n ℂ)} (w : Lie.Sub D.L W) (g : ∀ σ, ∀ x ∈ W, S σ x ∈ W)
    (p : ∀ y, B D.L (block_mem_lie_algebra_iff D.y₀) y ∈ W) (x : complex_coordinate_condition D.n ℂ) : x ∈ W := by
  obtain ⟨E, q, -⟩ := s
  obtain ⟨N, s, p', le⟩ : ∃ N : Submodule ℂ (complex_coordinate_condition D.n ℂ), Lie.Sub D.L N ∧ (∀ y, B D.L (block_mem_lie_algebra_iff D.y₀) y ∈ N) ∧
      ∀ W, Lie.Sub D.L W → (∀ y, B D.L (block_mem_lie_algebra_iff D.y₀) y ∈ W) → N ≤ W :=
    ⟨sInf {W | Lie.Sub D.L W ∧ ∀ y, B D.L (block_mem_lie_algebra_iff D.y₀) y ∈ W}, fun x a y b => Submodule.mem_sInf.2 fun W h =>
      h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h), fun y => Submodule.mem_sInf.2 fun W h => h.2 y,
      fun W a b => sInf_le ⟨a, b⟩⟩
  have i : ∀ y ∈ N, ∀ x, B D.L y x ∈ N := fun y m x => by
    have k : B D.L (x + B D.L (block_mem_lie_algebra_iff D.y₀) (B D.L (block_mem_lie_algebra_iff D.y₀) x)) y ∈ N := (le _ (aev_100 s s _) (fun y => ⟨p' y,
      show B D.L _ (B D.L (block_mem_lie_algebra_iff D.y₀) y) ∈ N by
        rw [eval_complexity_bound, prod_linear_combinations_eq_det_smul _ (block_mem_lie_algebra_iff D.y₀), map_add (B D.L (block_mem_lie_algebra_iff D.y₀)) x, curve_point_vanishing_of_fiber_hypotheses, add_neg_cancel, neg_zero, map_zero, LinearMap.zero_apply, zero_add]
        exact p' _⟩) m).2
    rw [map_add, LinearMap.add_apply] at k
    rw [prod_linear_combinations_eq_det_smul]
    exact neg_mem ((add_mem_cancel_right (s _ (p' _) y m)).1 k)
  have u : ⨆ j, q.U j ≤ (W.restrictScalars ℚ).comap (rational_to_complex_linear D.n) := iSup_le fun j t m => by
    obtain ⟨-, auxiliary_polynomial_substitution_1, -, σ, a⟩ := q.prime_power_move_estimate j
    obtain ⟨l, a⟩ := Function.ne_iff.1 a
    have all := (q.P j).operator_relations_of_anticommutation.1.con {i | S σ ((q.P j).e i) ∈ N} ⟨l, (N.smul_mem_iff (mul_ne_zero I_ne_zero
      (Int.cast_ne_zero.2 a))).1 ((congrArg (· ∈ N) ((q.P j).con_105 σ l)).mp (p' _))⟩ fun l a k z => by
        have e : B D.L (B D.L ((q.P j).e l) ((q.P j).f l)) ((q.P j).e k) = _ := ((q.P j).rel k l).1
        have := i _ (i _ a (S σ ((q.P j).f l))) (S σ ((q.P j).e k))
        rw [← action_map_binary_operation, ← action_map_binary_operation, e, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at this
        exact (N.smul_mem_iff (Int.cast_ne_zero.2 fun e => z ((congrFun₂ auxiliary_polynomial_substitution_1 l k).symm.trans e))).1 this
    refine (q.P j).gen.2 ⟨w, fun τ l => ?_⟩ (Submodule.subset_span ⟨t, m, rfl⟩)
    have := g τ _ (g σ.symm _ (le W w p (all.ge trivial : l ∈ _)))
    rwa [symm_action_action] at this
  refine Submodule.span_le.2 ?_ ((mem_rat_span_iff_forall_linear (U := ⊤) (y := x)).2 fun _ => trivial)
  rintro _ ⟨t, -, rfl⟩
  exact u (q.sum.1.ge (trivial : t ∈ ⊤))
theorem lie_subalgebra_kernel (x : complex_coordinate_condition D.n ℂ) : Lie.Sub D.L (LinearMap.ker (B D.L x)) := fun y a z b => show B D.L x (B D.L y z) = 0 by
  rw [eval_complexity_bound, a, b, map_zero, map_zero, LinearMap.zero_apply, add_zero]
theorem not_countable_image_ball (s : Top.is_admissible_form D) : E.UnitRatioConditions D := fun a h => by
  have r : ad D.L ℝ (cartier_operator_of_perfect_field a) * ad D.L ℝ D.y₀ = 0 := exists_endomorphism_of_transcendence_basis fun u v => by
    have := analytic_on_complex_ball.G.has_deriv_at_matrix_exp_pairing (ad D.L ℝ v) (u ᵥ* ad D.L ℝ (cartier_operator_of_perfect_field a)) D.y₀ 0
    have := this.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => by
      change _ ⬝ᵥ _ = (0 : ℝ)
      rw [← dotProduct_mulVec, ad_mul_vec_eq_neg_swap, ← ad_smul_of_comm_ring, h _ (exp_ad_mem (s • v) (mem_connectedComponentIn D.mem)), neg_zero,
        dotProduct_zero]))
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap D.y₀, mulVec_neg, dotProduct_neg, this, neg_zero, zero_mulVec, dotProduct_zero]
  have := eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun x => (simple_pole_generator_criterion s (lie_subalgebra_kernel (rational_to_complex_linear _ a)) (fun σ x m => ?_) (fun y => ?_) x).trans
    (zero_mulVec x).symm)
  · exact funext fun i => (algebraMap ℚ ℂ).injective ((congrFun this i).trans (map_zero _).symm)
  · change B D.L _ _ = 0
    rw [← show S σ (rational_to_complex_linear _ a) = _ from automorphism_fixes_rational_coordinates σ a, ← action_map_binary_operation, m, map_zero]
  · change ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ y = 0
    rw [rational_coordinate_eq_block, ad_complexification, ad_complexification, mulVec_mulVec, ← show _ = (ad D.L ℝ (cartier_operator_of_perfect_field a)).map ofReal * (ad D.L ℝ D.y₀).map ofReal from
      Matrix.map_mul (f := ofRealHom), r, Matrix.map_zero _ (map_zero _), zero_mulVec]

theorem linear_map_comp_mul_vec {n : ℕ} (φ : ℂ →ₗ[ℚ] ℚ) (A : transform_compatible n ℚ) (y : complex_coordinate_condition n ℂ) : φ ∘ (A.map (algebraMap ℚ ℂ) *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem ex_mem_closed_unit_ball {t : complex_coordinate_condition D.n ℚ} (m : t ∈ 𝔱) : rational_to_complex_linear _ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := Submodule.subset_span ⟨t, m, (rational_coordinate_eq_block t).symm⟩
theorem linear_map_mem_of_span {W : Submodule ℂ (complex_coordinate_condition D.n ℂ)} (h : ∀ t ∈ 𝔱, rational_to_complex_linear _ t ∈ W) : exists_uniform_bound_of_small_sq_integral 𝔱 ≤ W :=
  Submodule.span_le.2 fun _ ⟨t, m, e⟩ => ((rational_coordinate_eq_block t).trans e : rational_to_complex_linear _ t = _) ▸ h t m
theorem block_mem_of_residue {y : complex_coordinate_condition D.n ℝ} (m : y ∈ derivation_residue_set 𝔱) : block_mem_lie_algebra_iff y ∈ exists_uniform_bound_of_small_sq_integral 𝔱 :=
  mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
theorem scalar_extension_image_eq_map : Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set 𝔱 : Set (complex_coordinate_condition D.n ℝ))) = exists_uniform_bound_of_small_sq_integral 𝔱 :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, m, e⟩ => e ▸ block_mem_of_residue m) (Submodule.span_mono fun _ ⟨_, m, e⟩ => ⟨_, rational_cast_mem_real_span m, e⟩)
theorem series_sum_mem (σ : InvariantTensorStabilizer) (m : x ∈ exists_uniform_bound_of_small_sq_integral 𝔱) : S σ x ∈ exists_uniform_bound_of_small_sq_integral 𝔱 :=
  mem_cell_iff_scaled_bounds.2 fun φ => mem_cell_iff_scaled_bounds.1 m (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
section
variable (b : integral_matrix_polynomial_bound.ContainsSpecialLinear_1 D D.y₀ 𝔱)
include b
theorem bilinear_form_eq_zero_on_subspace : ∀ x ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∀ y ∈ exists_uniform_bound_of_small_sq_integral 𝔱, B D.L x y = 0 := fun _ a y m => linear_map_mem_of_span (W := LinearMap.ker ((B D.L).flip y))
  (fun t k => linear_map_mem_of_span (W := LinearMap.ker (B D.L (rational_to_complex_linear _ t))) (fun u l => (complexify_ad_mul_vec_2 t u).symm.trans (by
    rw [(b.2.1 t).1 k u l, map_zero])) m) a
theorem mem_span_of_orthogonality (h : ∀ t ∈ 𝔱, B D.L (rational_to_complex_linear _ t) (B D.L (rational_to_complex_linear _ t) x) = 0) : x ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := mem_cell_iff_scaled_bounds.2 fun φ => (b.2.1 _).2 fun t m => by
  have := (ad_kernel_stable (x := x) (l := 0) D.mem (t := cartier_operator_of_perfect_field t) (block_map_injective ((coordinates_ad_mul_vec _ _).trans
    ((bilinear_form_eq_zero_on_subspace b _ (block_mem_of_residue b.1.2.2) _ (block_mem_of_residue (rational_cast_mem_real_span m))).trans (funext fun _ => ofReal_zero.symm))))).2 (rational_coordinate_eq_block t ▸ h t m :)
  rw [← rational_coordinate_eq_block, ad_complexification_1] at this
  rw [ad_mul_vec_eq_neg_swap, ← linear_map_comp_mul_vec, this]
  exact funext fun _ => neg_eq_zero.2 (map_zero φ)
theorem triple_bracket_eq_zero (s : Top.is_admissible_form D) (w : ∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∃ c : ℂ, B D.L h x = c • x) (n : x ∉ exists_uniform_bound_of_small_sq_integral 𝔱) (z : complex_coordinate_condition D.n ℂ) :
    B D.L x (B D.L x (B D.L x z)) = 0 := by
  by_cases h : ∀ y σ, B D.L (S σ x) (B D.L (block_mem_lie_algebra_iff D.y₀) y) = 0
  · have m : ∀ {y}, y ∈ ⨅ σ, LinearMap.ker (B D.L (S σ x)) ↔ ∀ σ, B D.L (S σ x) y = 0 := Submodule.mem_iInf _
    exact m.1 (simple_pole_generator_criterion s (fun y u z v => m.2 fun σ => lie_subalgebra_kernel _ y (m.1 u σ) z (m.1 v σ)) (fun σ y u => m.2 fun τ => by
      rw [← action_symm_cancel σ (S τ x), ← action_map_binary_operation, reindex_reindex_1, m.1 u, map_zero]) (fun y => m.2 (h y)) _) (.refl ℂ)
  obtain ⟨y, σ, d⟩ : ∃ y σ, B D.L (S σ x) (B D.L (block_mem_lie_algebra_iff D.y₀) y) ≠ 0 := by simpa only [not_forall] using h
  refine by_contra fun k => stabilizer_map_ne_zero (σ := σ) k ?_
  rw [action_map_binary_operation, action_map_binary_operation, action_map_binary_operation]
  let := mul_mem_both D.L ℂ; let := la D.L ℂ
  have := integral_system_member_spec D.L ℂ D.mem
  let H : LieSubalgebra ℂ (complex_coordinate_condition D.n ℂ) := ⟨exists_uniform_bound_of_small_sq_integral 𝔱, fun {x y} u v => (congrArg (· ∈ exists_uniform_bound_of_small_sq_integral 𝔱) (bilinear_form_eq_zero_on_subspace b x u y v)).mpr (zero_mem _)⟩
  have := is_cartan_of_double_bracket (H := H) (bilinear_form_eq_zero_on_subspace b) fun y k => mem_span_of_orthogonality b fun t m => k _ (ex_mem_closed_unit_ball m)
  refine mem_of_coordinate_extension (H := H) (fun h m => ?_) (fun m => n (symm_action_action σ x ▸ series_sum_mem σ.symm m)) (block_mem_of_residue b.1.2.2) curve_point_vanishing_of_fiber_hypotheses d _
  obtain ⟨c, e⟩ := w _ (series_sum_mem σ.symm m)
  exact ⟨σ c, show B D.L h _ = _ by rw [← map_smul_semilinear, ← e, action_map_binary_operation, action_symm_cancel]⟩
theorem is_transcendence_basis_sum_elim : ∃ (v : Fin D.n → complex_coordinate_condition D.n ℂ) (c : Fin D.n → transform_compatible D.n ℤ) (T : Set (Fin D.n)), IsUnit (of v)ᵀ ∧
    (∀ i j, IsAlgebraic ℚ (v i j)) ∧ (∀ i j, B D.L (v i) (v j) = ∑ k, (c i k j : ℂ) • v k) ∧
    (∀ i ∈ T, v i ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ∧ (c i).IsDiag) ∧ ∀ j, j ∈ T ↔ ∀ i ∈ T, c i j j = 0 := by
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106⟩ : ∃ K : IntermediateField ℚ ℂ, IsAlgClosed K ∧ ∀ a ∈ K, IsAlgebraic ℚ a :=
    ⟨_, (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed, fun _ => mem_algebraicClosure_iff.1⟩
  let ι : complex_coordinate_condition D.n K →ₗ[K] complex_coordinate_condition D.n ℂ := (Algebra.linearMap K ℂ).compLeft _
  have ist_101 : ∀ x y, ι (ad D.L K x *ᵥ y) = B D.L (ι x) (ι y) := fun x y =>
    ((congrArg (· *ᵥ ι y) (ad_algebra_map (L := D.L) (R := ℂ) x)).trans (funext fun i => ((algebraMap K ℂ).map_mulVec _ y i).symm)).symm
  have ite_101 : ∀ x, ι x = 0 → x = 0 := fun x e => funext fun i => Subtype.ext (congrFun e i)
  have ite_102 : ∀ t : complex_coordinate_condition D.n ℚ, ι (fun i => (t i : K)) = rational_to_complex_linear _ t := fun t => funext fun i => map_ratCast (algebraMap K ℂ) (t i)
  let := mul_mem_both D.L K; let := la D.L K
  have := integral_system_member_spec D.L K D.mem
  let H : LieSubalgebra K (complex_coordinate_condition D.n K) := ⟨((exists_uniform_bound_of_small_sq_integral 𝔱).restrictScalars K).comap ι, fun {x y} u v =>
    show ι (ad D.L K x *ᵥ y) ∈ exists_uniform_bound_of_small_sq_integral 𝔱 by rw [ist_101, bilinear_form_eq_zero_on_subspace b _ u _ v]; exact zero_mem _⟩
  obtain ⟨v, c, T, e, t1, t2⟩ := exists_integral_structure_constants (H := H) (fun x u y v => ite_101 _ ((ist_101 x y).trans (bilinear_form_eq_zero_on_subspace b _ u _ v)))
    (fun y k => mem_span_of_orthogonality b fun t m => by
      rw [← ite_102, ← ist_101, ← ist_101, show ad D.L K _ *ᵥ ad D.L K _ *ᵥ y = 0 from k _ (show ι _ ∈ exists_uniform_bound_of_small_sq_integral 𝔱 from ite_102 t ▸ ex_mem_closed_unit_ball m), map_zero])
    (Module.finrank_fin_fun K)
  refine ⟨fun i => ι (v i), c, T, (algebraMap K ℂ).mapMatrix.isUnit_map (a := (of v)ᵀ) (mulVec_surjective_iff_isUnit.1 fun y =>
    ⟨v.repr y, by rw [mulVec_transpose, vecMul_eq_sum]; exact v.sum_repr y⟩), fun i j => mul_106 _ (v i j).2, fun i j => ?_, t1, t2⟩
  rw [← ist_101, show ad D.L K (v i) *ᵥ v j = _ from e i j]
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]
end

section
variable {n : ℕ} {L L₀ : IntegralLieBracket n} {P : transform_compatible n ℂ} (u : IsUnit P)
theorem inj_on_zpow_of_order_bound : Function.Injective (Int.castRingHom ℂ).mapMatrix (α := transform_compatible n ℤ) := Matrix.map_injective Int.cast_injective
theorem ad_single_eq_structure_matrix_1 (R : Type) [CommRing R] (i : Fin n) : ad L R (Pi.single i 1) = (Int.castRingHom R).mapMatrix (L.c i) :=
  (Fintype.linearCombination_apply_single R _ i 1).trans (one_smul _ _)
include u
theorem exists_integral_bracket_intertwining {c : Fin n → transform_compatible n ℤ} (h : ∀ i, P * (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (Pᵀ i) * P) :
    ∃ L₀ : IntegralLieBracket n, L₀.c = c ∧ ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P := by
  have l : ∀ x : complex_coordinate_condition n ℂ, P * ∑ i, x i • (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (P *ᵥ x) * P := fun x => by
    rw [show P *ᵥ x = ∑ i, x i • Pᵀ i by rw [← vecMul_transpose, vecMul_eq_sum], ad_sum_1, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, h, ad_smul_of_comm_ring, smul_mul_assoc]
  have k : ∀ i j, P *ᵥ (fun k => (c i k j : ℂ)) = ad L ℂ (Pᵀ i) *ᵥ Pᵀ j := fun i j => funext fun k => congrFun₂ (h i) k j
  refine ⟨⟨c, fun i j k' => Int.cast_injective (α := ℂ) ?_, fun i j => inj_on_zpow_of_order_bound (u.mul_left_cancel ?_)⟩, rfl, l⟩
  · have := mulVec_injective_iff_isUnit.2 u ((k i j).trans ((ad_mul_vec_eq_neg_swap _ _).trans
      ((congrArg (-·) (k j i).symm).trans (mulVec_neg _ _).symm)))
    exact (congrFun this k').trans (Int.cast_neg _).symm
  · have := l fun k => c i k j
    simp only [Int.cast_smul_eq_zsmul] at this
    simp only [map_sum, map_zsmul, this, k, ad_mul_vec_eq_commutator, map_sub, map_mul, mul_sub, sub_mul, ← mul_assoc, h]
    simp only [mul_assoc, h]
theorem killing_matrix_change_basis (h : ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P) : scaled_mul_mem_filtration L₀ ℂ = Pᵀ * scaled_mul_mem_filtration L ℂ * P := exists_endomorphism_of_transcendence_basis fun x y => by
  obtain ⟨Q, e⟩ := u.exists_right_inv
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ← mul_one (ad L ℂ _ * _), ← e,
    ← mul_assoc, mul_assoc _ _ P, ← h, ← mul_assoc, ← h, trace_mul_comm _ Q, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end

theorem exists_generators_and_derivations : exists_compatible_level_operators := fun D 𝔱 s b => ⟨not_countable_image_ball s, by
  obtain ⟨v, c, T, u, al, e, t1, t2⟩ := is_transcendence_basis_sum_elim b
  have p : ∀ x, (of v)ᵀ *ᵥ x = ∑ j, x j • v j := fun x => by rw [mulVec_transpose, vecMul_eq_sum]; rfl
  obtain ⟨L₀, rfl, l⟩ := exists_integral_bracket_intertwining (L := D.L) u (c := c) fun i => Matrix.ext fun k j => congrFun ((p _).trans (e i j).symm) k
  have p1 : ∀ i, (of v)ᵀ *ᵥ Pi.single i 1 = v i := fun i => mulVec_single_one _ i
  replace al : ∀ i j, IsAlgebraic ℚ ((of v)ᵀ i j) := fun i j => al j i
  generalize (of v)ᵀ = P at u p l p1 al
  have exists_integral_commutator_expansion : ∀ x y, P *ᵥ ad L₀ ℂ x *ᵥ y = B D.L (P *ᵥ x) (P *ᵥ y) := fun x y => by rw [bracket_eq_ad_mul_vec_1, mulVec_mulVec, mulVec_mulVec, l]
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => mulVec_injective_iff_isUnit.2 u (z.trans (mulVec_zero P).symm)
  have ev : ∀ i ∈ T, ∀ j, B D.L (v i) (v j) = (L₀.c i j j : ℂ) • v j := fun i m j => (e i j).trans
    (Finset.sum_eq_single j (fun k _ d => by rw [(t1 i m).2 d, Int.cast_zero, zero_smul]) fun d => (d (Finset.mem_univ j)).elim)
  have sup : ∀ x, P *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral 𝔱 → ∀ j ∉ T, x j = 0 := fun x m j n => by_contra fun d => n ((t2 j).2 fun i k => by
    have := congrFun (inj (fun j => x j * L₀.c i j j) (by
      rw [← bilinear_form_eq_zero_on_subspace b _ (t1 i k).1 _ m, p, p, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ev i k, mul_smul])) j
    exact Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_left d))
  obtain ⟨r, H, rfl, st⟩ := growth_subalgebra.valuation_polynomial_condition_17 _ L₀ ⟨T, fun i m => (t1 i m).2, t2⟩ (fun z => by
    have d := ((isUnit_iff_isUnit_det P).1 u).ne_zero
    have := (algebraMap ℚ ℂ).map_det (scaled_mul_mem_filtration L₀ ℚ)
    rw [z, map_zero, show (algebraMap ℚ ℂ).mapMatrix (scaled_mul_mem_filtration L₀ ℚ) = scaled_mul_mem_filtration L₀ ℂ from Matrix.ext fun _ _ => map_intCast (algebraMap ℚ ℂ) _,
      killing_matrix_change_basis u l, det_mul, det_mul, det_transpose] at this
    exact mul_ne_zero (mul_ne_zero d (killing_det_ne_zero D.mem)) d this.symm) fun j => (em (j ∈ T)).imp (fun m => (t1 j m).2) fun n =>
      inj_on_zpow_of_order_bound (ext_iff_mulVec.2 fun z => by
        rw [map_pow, map_zero, zero_mulVec, ← ad_single_eq_structure_matrix_1, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        refine inj _ ?_
        rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, exists_integral_commutator_expansion, p1]
        refine triple_bracket_eq_zero b s (fun h m => ?_) (fun m => by simpa using sup (Pi.single j 1) (p1 j ▸ m) j n) _
        obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u h
        refine ⟨∑ i, x i * L₀.c i j j, ?_⟩
        rw [p, map_sum, LinearMap.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, mul_smul]
        exact (em (i ∈ T)).elim (fun k => by rw [ev i k]) fun k => by rw [sup x m i k, zero_smul, zero_smul])
  refine ⟨r, H, P, st, u, al, l, fun x m => ?_⟩
  rw [scalar_extension_image_eq_map, p]
  refine sum_mem fun j _ => (eq_or_ne (H.wt j) 0).elim (fun z => Submodule.smul_mem _ _ (t1 j ((t2 j).2 fun i _ => ?_)).1)
    fun n => by rw [m j n, zero_smul]; exact zero_mem _
  have a := H.L.alt i j j
  obtain rfl | d := eq_or_ne j i
  · omega
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 (H.is_cartan_of_double_bracket j i z)
  have := congrFun e j
  rw [ad_single_eq_structure_matrix_1, mulVec_single_one, Pi.smul_apply, Pi.single_eq_of_ne d, smul_zero] at this
  exact a.trans (neg_eq_zero.2 this.symm)⟩

end finite_scale_index.RankedValueSpace.M
