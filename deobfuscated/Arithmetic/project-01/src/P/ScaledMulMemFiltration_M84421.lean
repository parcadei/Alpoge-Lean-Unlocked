import P.CompatibleLevelOperators_M65533
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.MatrixNorms
open Matrix Complex Filter Topology finite_scale_index.L
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation} {e : transform_compatible D.n ℝ} {u v : complex_coordinate_condition D.n ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem derivation_eq_on_transcendence_basis {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ δ) 0 :=
  (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const δ 0)).congr_deriv (by simp)
open scoped Matrix.Norms.Operator in
theorem has_deriv_at_linear_exp_action {n : ℕ} (A : transform_compatible n ℝ) (x : complex_coordinate_condition n ℝ) (l : complex_coordinate_condition n ℝ →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => l (exp (t • A) *ᵥ x)) (l (A *ᵥ x)) 0 := derivation_eq_on_transcendence_basis A (l ∘ₗ toLin'.toLinearMap.flip x)
end

variable (D) in
abbrev exists_generic_point_of_prime : Submodule ℝ (complex_coordinate_condition D.n ℝ) := Submodule.span ℝ D.X
variable (D) in
def FiniteReductionBounds (v : complex_coordinate_condition D.n ℝ) : Prop := ∀ y ∈ D.X, ad D.L ℝ y *ᵥ v = 0
theorem base_point_mem_1 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem completion_limit_of_lie_relations {g g' : transform_compatible D.n ℝ} (a : SurjectiveParabolicLieEndomorphism D.L g) (i : g * g' = 1) (h : u ∈ D.X) (k : g *ᵥ u ∈ D.X) (wed_100 : v ∈ D.X) : g *ᵥ v ∈ D.X :=
  (orbit_eq_of_mem k).le ((isPreconnected_connectedComponentIn.image (g *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn ⟨u, h, rfl⟩
      (by rintro _ ⟨w, m, rfl⟩; exact a.homogeneous_system_of_integral_extension i (mem_homogeneous_system_1 m)) ⟨v, wed_100, rfl⟩)
theorem valuation_approximation_of_dedekind (Z : complex_coordinate_condition D.n ℝ) (h : v ∈ exists_generic_point_of_prime D) : ad D.L ℝ Z *ᵥ v ∈ exists_generic_point_of_prime D :=
  (Submodule.span_le (p := (exists_generic_point_of_prime D).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y hy =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (exists_generic_point_of_prime D) _).1 fun l hl => (has_deriv_at_linear_exp_action _ y l).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun t => (Submodule.mem_dualAnnihilator l).1 hl _
        (Submodule.subset_span (by rw [← ad_smul_of_comm_ring]; exact exp_ad_mem _ hy))))) h
theorem adjoint_action_mem (Z : complex_coordinate_condition D.n ℝ) (h : v ∈ exists_generic_point_of_prime D) : ad D.L ℝ v *ᵥ Z ∈ exists_generic_point_of_prime D := by rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (valuation_approximation_of_dedekind Z h)
theorem FiniteReductionBounds.exists_generic_point_of_prime (h : FiniteReductionBounds D v) (hu : u ∈ exists_generic_point_of_prime D) : ad D.L ℝ v *ᵥ u = 0 :=
  (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ v).mulVecLin)).2
    (fun y hy => show ad D.L ℝ v *ᵥ y = 0 by rw [ad_mul_vec_eq_neg_swap, h y hy, neg_zero]) hu
theorem FiniteReductionBounds.exists_integral_commutator_expansion (h : FiniteReductionBounds D v) (Z : complex_coordinate_condition D.n ℝ) : FiniteReductionBounds D (ad D.L ℝ Z *ᵥ v) := fun y hy => by
  rw [exists_section_derivative_matrix, h y hy, mulVec_zero, add_zero, ad_mul_vec_eq_neg_swap, h.exists_generic_point_of_prime (adjoint_action_mem Z (Submodule.subset_span hy)), neg_zero]
theorem FiniteReductionBounds.exists_bounded_local_ideal_expansion (h : FiniteReductionBounds D v) (k : v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v = 0) : v = 0 := by_contra fun z =>
  ((fiber_matrix_pos_def D.mem).dotProduct_mulVec_pos z).ne' (by
    rw [finite_type_of_open_fiber_point, neg_mulVec, ← mulVec_mulVec, affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h _ base_point_mem_1,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, k, neg_zero])
theorem geometric_reduction_of_scalar_tower (h : FiniteReductionBounds D v) (k : v ∈ exists_generic_point_of_prime D) : v = 0 := h.exists_bounded_local_ideal_expansion (by
  rw [dot_killing_mul_vec_eq_trace_2, show ad D.L ℝ v * ad D.L ℝ v = 0 from mulVec_injective (funext fun z => by
    rw [← mulVec_mulVec, h.exists_generic_point_of_prime (adjoint_action_mem z k), zero_mulVec]), trace_zero])
theorem ex (D : IsHypersurfacePresentation) : ∃ e, admissible_transform D e := by
  have o : ∀ w ∈ (toBilin' (scaled_mul_mem_filtration D.L ℝ)).orthogonal (exists_generic_point_of_prime D), FiniteReductionBounds D w := fun w h y hy =>
    eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero_iff.1 fun z => by
      rw [dotProduct_comm, ← neg_eq_zero, ← ad_skew_adjoint, ← toBilin'_apply']
      exact h _ (adjoint_action_mem z (Submodule.subset_span hy)))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (scaled_mul_mem_filtration D.L ℝ)) (W := exists_generic_point_of_prime D) fun a b h => by
    rwa [toBilin'_apply', scaled_pairing_comm, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => geometric_reduction_of_scalar_tower (o v b) a)
  refine ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c (exists_generic_point_of_prime D).subtype 0), fun y hy => (LinearMap.toMatrix'_mulVec _ _).trans
    (LinearMap.ofIsCompl_apply_left c ⟨y, Submodule.subset_span hy⟩), fun v => ?_⟩
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  rw [LinearMap.toMatrix'_mulVec, map_add, LinearMap.ofIsCompl_apply_left c ⟨a, p⟩, LinearMap.ofIsCompl_apply_right c ⟨b, q⟩]
  simpa using ⟨p, o b q⟩

section
variable {R : Type} [Field R] [CharZero R] {S T : transform_compatible D.n R}
variable (D) in
def ind_102 (T : transform_compatible D.n R) : Prop := ∀ x, ad D.L R x * T = T * ad D.L R x
theorem ind_102.ad (b : ind_102 D T) (x : complex_coordinate_condition D.n R) : ad D.L R (T *ᵥ x) = T * ad D.L R x := mulVec_injective (funext fun z => by
  rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, b, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap z, mulVec_neg, neg_neg, mulVec_mulVec])
theorem ind_102.commute_local_parameter_pow (a : ind_102 D S) (b : ind_102 D T) : S * T = T * S := mulVec_injective (funext fun x => ad_injective_1 D.mem (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, a.ad (T *ᵥ x), b.ad (S *ᵥ x), a.ad, ← a (T *ᵥ x), b.ad, mul_assoc, a]))
theorem ind_102.scaled_mul_mem_filtration (b : ind_102 D T) : Tᵀ * scaled_mul_mem_filtration D.L R = scaled_mul_mem_filtration D.L R * T := exists_endomorphism_of_transcendence_basis fun p q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, b.ad, b.ad, ← mul_assoc, b]
theorem ind_102.map (b : ind_102 D T) {R' : Type} [Field R'] (φ : R →+* R') : ind_102 D (T.map φ) := fun x => by
  have c : ∀ i, (D.L.c i).map (Int.cast : ℤ → R') * T.map φ = T.map φ * (D.L.c i).map (Int.cast : ℤ → R') := fun i => by
    have k : (D.L.c i).map (Int.cast : ℤ → R') = (finite_scale_index.ad D.L R (Pi.single i 1)).map φ := by
      ext p q; simp [finite_scale_index.ad, Pi.single_apply]
    rw [k, ← Matrix.map_mul, b, Matrix.map_mul]
  simp only [finite_scale_index.ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, c]
end

theorem transfer_lie_bounds {n : ℕ} {Q m m' : transform_compatible n ℝ} (h : Q.PosDef) (s : mᵀ * Q = Q * m') (t : (m * m').trace = 0) : m = 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := exists_quadratic_lie_separator h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have it : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have k : (P' * m * P)ᴴ = P' * m' * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * mᵀ * P'ᵀ * i' + it * P' * m' * P
  have z : P' * m * P = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [k, show P' * m * P * (P' * m' * P) = P' * (m * m') * P by
      linear_combination (norm := noncomm_ring) P' * m * i * m' * P, trace_mul_cycle, i, one_mul, t])
  linear_combination (norm := noncomm_ring) P * z * P' - i * m * P * P' - m * i

variable (h : admissible_transform D e)
include h
theorem val (a : u ∈ exists_generic_point_of_prime D) (b : FiniteReductionBounds D (v - u)) : e *ᵥ v = u := sub_eq_zero.1 (geometric_reduction_of_scalar_tower (fun y hy => by
  rw [show e *ᵥ v - u = v - u - (v - e *ᵥ v) by abel, mulVec_sub, b y hy, (h.2 v).2 y hy, sub_zero]) (sub_mem (h.2 v).1 a))
theorem commute_local_parameter_pow {T : transform_compatible D.n ℝ} (a : ∀ u ∈ exists_generic_point_of_prime D, T *ᵥ u ∈ exists_generic_point_of_prime D) (b : ∀ v, FiniteReductionBounds D v → FiniteReductionBounds D (T *ᵥ v)) : T * e = e * T :=
  mulVec_injective (funext fun v => (mulVec_mulVec _ _ _).symm.trans ((val h (a _ (h.2 v).1) (by
    rw [← mulVec_sub]; exact b _ (h.2 v).2)).symm.trans (mulVec_mulVec v e T)))
theorem conjugate_commutation_criterion : ind_102 D e := fun Z => commute_local_parameter_pow h (fun _ => valuation_approximation_of_dedekind Z) fun _ k => k.exists_integral_commutator_expansion Z
theorem sq_le_sum_norm_pow_sq : e * e = e := mulVec_injective (funext fun v => (mulVec_mulVec v e e).symm.trans
  (val h (h.2 v).1 fun y _ => by rw [sub_self, mulVec_zero]))
theorem hypersurface_bound_of_jacobian (h_arg_3015 : local_fiber_equivalence_mod_three) (i j : Fin D.n) : IsAlgebraic ℚ (e i j) := by
  have t : Tendsto (fun σ : ℂ ≃+* ℂ => e.map (σ.toRingHom.comp ofRealHom)) galois_valuation_estimate (𝓝 (e.map ofRealHom)) :=
    tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => tendsto_inf_right (tendsto_iInf' (e p q : ℂ) tendsto_comap)
  refine (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 (h_arg_3015 _ (((((continuous_const (y := 1)).sub
    ((continuous_id.sub (continuous_const (y := e.map ofRealHom))).pow 2)).matrix_det.tendsto _).comp t).eventually_ne
      (show _ ≠ (0 : ℂ) by simp) |>.mono fun σ d => ?_))
  have s : ∀ φ : ℝ →+* ℂ, e.map φ * e.map φ = e.map φ := fun φ => by rw [← Matrix.map_mul, sq_le_sum_norm_pow_sq h]
  have c := ((conjugate_commutation_criterion h).map (σ.toRingHom.comp ofRealHom)).commute_local_parameter_pow ((conjugate_commutation_criterion h).map ofRealHom)
  have hA := s (σ.toRingHom.comp ofRealHom)
  have hE := s ofRealHom
  refine congrFun (congrFun (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit d)).mul_right_eq_zero.1
    (show (1 - (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) ^ 2) *
      (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) = 0 from ?_))) i) j
  generalize e.map (σ.toRingHom.comp ofRealHom) = A at c hA ⊢
  generalize e.map ofRealHom = E at c hE ⊢
  linear_combination (norm := noncomm_ring) c - hA * A - hA + hA * E + hA * E - A * c - A * hE + E * hA - hE * A - hE * A -
    E * c + hE * E + hE
theorem bounded_relation_complexity_of_section_coordinate {g : transform_compatible D.n ℝ} (a : analytic_on_complex_ball.differential_height_family_condition D g) : g * e = e * g := by
  have i := mul_nonsing_inv g a.1.1
  refine commute_local_parameter_pow h (fun u k => (Submodule.span_le (p := (exists_generic_point_of_prime D).comap g.mulVecLin)).2
    (fun y hy => Submodule.subset_span (a.2 y hy)) k) fun v k y hy => ?_
  have := SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion a.1.2 (g⁻¹ *ᵥ y) v
  rwa [k _ (completion_limit_of_lie_relations (SurjectiveParabolicLieEndomorphism.exi_104 a.1.2 i) (mul_eq_one_comm.1 i) (a.2 _ hy) (by
    rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]) hy), mulVec_zero, mulVec_mulVec y, i, one_mulVec, eq_comm] at this
theorem eq_zero_of_mem_kernel {U : RootCorootAxioms D.n} (t : D.ultrafilter_bounded U D.y₀) {x : complex_coordinate_condition D.n ℚ} (m : x ∈ U) (z : e *ᵥ cartier_operator_of_perfect_field x = 0) : x = 0 := by
  have k : ∀ c, scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field c = cartier_operator_of_perfect_field (scaled_mul_mem_filtration D.L ℚ *ᵥ c) := fun c => funext fun i => by simp [cartier_operator_of_perfect_field, scaled_mul_mem_filtration, mulVec, dotProduct]
  have complex_of_rooted_direction_system : FiniteReductionBounds D (cartier_operator_of_perfect_field x) := fun y hy => by simpa only [z, sub_zero] using (h.2 (cartier_operator_of_perfect_field x)).2 y hy
  let V : RootCorootAxioms D.n :=
    { carrier := {a | ∀ c, FiniteReductionBounds D (cartier_operator_of_perfect_field c) → a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ c = 0}
      add_mem' := fun a b c p => by rw [add_dotProduct, a c p, b c p, add_zero]
      zero_mem' := fun c _ => zero_dotProduct _
      smul_mem' := fun r a b c p => by rw [smul_dotProduct, b c p, smul_zero] }
  have := t.2 V (fun a _ b q c p => by rw [ad_skew_adjoint, q _ (by rw [← real_ad_rat]; exact p.exists_integral_commutator_expansion _), neg_zero]) (by
    rintro _ ⟨-, w, rfl⟩
    refine mem_real_span_of_rational_duals.2 fun φ c p => ?_
    have := congrArg φ (ad_skew_adjoint (L := D.L) D.y₀ w (cartier_operator_of_perfect_field c))
    rw [p _ base_point_mem_1, mulVec_zero, dotProduct_zero, neg_zero, map_zero, k, dotProduct, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by
      rw [cartier_operator_of_perfect_field, mul_comm _ (_ : ℝ), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]; rfl).trans this) m x complex_of_rooted_direction_system
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (complex_of_rooted_direction_system.exists_bounded_local_ideal_expansion (by
    rw [k]; simpa [cartier_operator_of_perfect_field, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) this)) i)
theorem faithful_killing_representation {a : transform_compatible D.n ℝ} (m : a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X))
    (t : ∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) : e * a = 0 := by
  obtain ⟨b, p, q⟩ : ∃ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), aᵀ * finite_type_of_open_fiber_point D.L D.y₀ = finite_type_of_open_fiber_point D.L D.y₀ * b := by
    clear t
    induction m using Algebra.adjoin_induction with
    | mem _ m =>
      obtain ⟨y, hy, rfl⟩ := m
      refine ⟨-ad D.L ℝ (affine_map_intertwines D.L D.y₀ *ᵥ y), neg_mem ((Submodule.span_le (p := (Subalgebra.toSubmodule
        (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (matrix_to_derivation_polynomial D.L ℝ))).2 (fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩) ?_), ?_⟩
      · rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem (Submodule.subset_span hy) (Submodule.smul_mem _ _ (adjoint_action_mem _ (Submodule.subset_span base_point_mem_1)))
      · rw [finite_type_of_open_fiber_point, neg_mul_neg, mul_assoc, parabolic_lie_automorphism_affine D.mem.1, hom_200 D.mem, mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, neg_neg, mul_assoc]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨b + c, add_mem p.1 q.1, by
        rw [transpose_add, add_mul, mul_add, p.2, q.2]⟩
    | mul _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨c * b, mul_mem q.1 p.1, by
        rw [transpose_mul, mul_assoc, p.2, ← mul_assoc, q.2, mul_assoc]⟩
  refine transfer_lie_bounds (m' := b * e) (fiber_matrix_pos_def D.mem) ?_ ?_
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ b, ← q, mul_assoc, finite_type_of_open_fiber_point, mul_neg, ← mul_assoc eᵀ, (conjugate_commutation_criterion h).scaled_mul_mem_filtration, neg_mul, mul_assoc,
      mul_assoc, affine_map_intertwines, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, (Commute.pow_left (conjugate_commutation_criterion h _) 2).eq]
  · rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, sq_le_sum_norm_pow_sq h, t b p]
omit h
theorem f670928 (h_arg_3015 : local_fiber_equivalence_mod_three) : idempotent_component_hom := fun D => (ex D).imp fun _ h =>
  ⟨h, hypersurface_bound_of_jacobian h h_arg_3015, fun _ => bounded_relation_complexity_of_section_coordinate h, fun _ t _ => ⟨fun _ => eq_zero_of_mem_kernel h t, fun _ => faithful_killing_representation h⟩⟩

end finite_scale_index.analytic_matrix_data.MatrixNorms
