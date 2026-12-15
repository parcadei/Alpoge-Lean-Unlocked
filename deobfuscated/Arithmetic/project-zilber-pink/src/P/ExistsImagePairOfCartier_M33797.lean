import P.ScaledBallMeanLeIntegral_M10075
import P.PolynomialSubmoduleCriterion_M09907
import P.DistLeOfRareResidueError_M06471
import P.TendstoOfFlatValuationTransfer_M84176

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PeriodUniformization
open Matrix finite_scale_index.L finite_scale_index.LT.A.K finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
open Algebra (adjoin)
open W (level_lattice_pair exists_subst_hom_preserving_constant G)
open indexed_polynomial_row.R (linear_map_mem_of_span ex_mem_closed_unit_ball commutator_mem_of_ad_mem)

section
variable {n : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {S H Z : WeightedIrreducibilityBounds n ℂ} {a b z : complex_coordinate_condition n ℂ}
include blo_104
theorem snd (s : level_lattice_pair L S) : ∀ x ∈ S, (∀ y ∈ S, coordinate_bilinear_form L x y = 0) → x = 0 := fun x m h =>
  have := s.scaled_mul_mem_filtration
  congrArg Subtype.val (faithful_killing_representation (F := ℂ) (L := exists_subst_hom_preserving_constant s.1) (M := G L ℂ) (x := ⟨x, m⟩)
    (fun _ k => Subtype.ext (eq_zero_of_ad_eq_zero blo_104 (mulVec_injective (funext fun v => (k v).trans (zero_mulVec v).symm)))) fun y =>
    (LieModule.traceForm_apply_apply ..).trans ((congrArg (LinearMap.trace ℂ (complex_coordinate_condition n ℂ)) (LinearMap.ext fun v =>
      mulVec_mulVec v (ad L ℂ x) (ad L ℂ y.1))).trans ((trace_toLin'_eq _).trans ((dot_killing_mul_vec_eq_trace_2 x y.1).symm.trans (h _ y.2)))))
variable (d : ideal_tuple_condition (ad L ℂ a)) (map_tensor_action_1 : a ∈ H) (homogeneous_relation_matrix : ∀ b ∈ H, (spectrum ℂ (ad L ℂ b)).ncard ≤ (spectrum ℂ (ad L ℂ a)).ncard)
include d map_tensor_action_1 homogeneous_relation_matrix
theorem exists_image_pair_of_cartier (s : level_lattice_pair L S) (l : S ≤ H) (h : Lie.Sub L H) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : b ∈ S) (k : ad L ℂ a *ᵥ b = 0) :
    ad L ℂ b ∈ adjoin ℂ {ad L ℂ a} := by
  obtain ⟨t, ⟨-, t1⟩, t2, matrix_submodule_bound_combined⟩ := exists_orthogonal_remainder blo_104 (I := ⊤) (fun _ _ _ => trivial) d le_top map_tensor_action_1 homogeneous_relation_matrix (h a map_tensor_action_1) b (Submodule.mem_sup_left (l m)) k
  replace t1 : ad L ℂ t ∈ adjoin ℂ {ad L ℂ a} := t1
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_approx_of_decomposition_invariant (z := b - t) s.1 (snd blo_104 s) fun w q => by
    rw [ad_sub_1, sub_mulVec]; exact sub_mem (s.1 b m w q) (trace_span_of_paired_scalars t1 N w q)
  obtain rfl := snd blo_104 s u u1 fun w q => by
    have := (mem_subfield_of_algebraic_sequence w q).1
    rwa [map_sub, LinearMap.sub_apply, coordinate_bilinear_form_comm, matrix_submodule_bound_combined w (Submodule.mem_sup_left (l q)), zero_sub, neg_eq_zero] at this
  rw [sub_zero] at mem_subfield_of_algebraic_sequence
  rwa [sub_eq_zero.1 (eq_zero_of_all_row_pairings_zero blo_104 (x := b - t) fun y => ?_)]
  obtain ⟨v, v1, v2⟩ := s.exists_invariant_representative_mod_subspace (P := ⊤) (Q := LinearMap.ker (coordinate_bilinear_form L (b - t))) le_top (fun x q w _ => neg_eq_zero.1 (by
    rw [← weighted_pullback_transpose, ad_mul_vec_eq_zero_symm (mem_subfield_of_algebraic_sequence x q).2, map_zero, LinearMap.zero_apply])) (m := y) trivial
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at v2
  refine v2.trans (pairing_vanishes_of_centralizer (W := PeriodGrowthBounds L S) d (fun y q => mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.2 fun x r => ?_) (by
    rw [mulVec_sub, k, ad_mul_vec_eq_zero_symm (adjoint_kernel_of_mem_adjoin blo_104 t1 (ad_mul_vec_self_1 a)), sub_self]) (fun y q r => (coordinate_bilinear_form_comm _ _).trans (bilinear_form_eq_zero_of_commuting_nilpotent (ad_mul_vec_eq_zero_symm (by
      rw [ad_sub_1, sub_mulVec, mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 q b m, adjoint_kernel_of_mem_adjoin blo_104 t1 r, sub_self])) t2)) v (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.2 v1))
  have := mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 q _ (N x r)
  rwa [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 q x r, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec] at this
theorem local_parameter (c : ∀ x ∈ Z, ad L ℂ a *ᵥ x = 0 ∧ ∀ y ∈ Z, ad L ℂ x *ᵥ y = 0) (m : z ∈ Z) (derivation_eq_on_transcendence_basis : ideal_tuple_condition (ad L ℂ z))
    (h : ∀ (w w' : complex_coordinate_condition n ℂ) (ω ω' : complex_coordinate_condition n ℂ →ₗ[ℂ] ℂ), w ≠ 0 → w' ≠ 0 → (∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w) →
      (∀ x ∈ Z, ad L ℂ x *ᵥ w' = ω' x • w') → (∀ x ∈ Z ⊓ H, ω x = ω' x) → ω z = ω' z) : ad L ℂ z ∈ adjoin ℂ {ad L ℂ a} := by
  have t : ∀ (μ ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ∃ w, ∃ ω : complex_coordinate_condition n ℂ →ₗ[ℂ] ℂ, w ≠ 0 ∧
      ad L ℂ a *ᵥ w = μ • w ∧ ω z = ν ∧ ∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w := fun μ ν v o p q => by
    obtain ⟨w, ⟨tez_100, twm_100⟩, wei_121, analytic_tensor_entry⟩ := continuous_at_eval_of_continuous_coeff (𝒜 := ad L ℂ '' Z) (by rintro _ ⟨x, r, rfl⟩ _ ⟨y, s, rfl⟩; exact ad_commute_of_bracket_eq_zero ((c x r).2 y s))
      ((ad L ℂ a).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ μ) ⊓ (ad L ℂ z).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ ν))
      ((Submodule.ne_bot_iff _).2 ⟨v, ⟨p, q⟩, o⟩) (by
        rintro _ ⟨x, r, rfl⟩ y ⟨s, s'⟩
        exact ⟨(valuation_comap_is_equiv (ad_commute_of_bracket_eq_zero (c x r).1) y).trans ((congrArg _ s).trans (mulVec_smul ..)),
          (valuation_comap_is_equiv (ad_commute_of_bracket_eq_zero ((c z m).2 x r)) y).trans ((congrArg _ s').trans (mulVec_smul ..))⟩)
    obtain ⟨i, invariant_period_coefficient⟩ := Function.ne_iff.1 wei_121
    have e : ∀ x (μ : ℂ), ad L ℂ x *ᵥ w = μ • w → ((w i)⁻¹ • LinearMap.proj i ∘ₗ (matrix_reindex_condition L).flip w) x = μ := fun x μ r =>
      (congrArg ((w i)⁻¹ * · i) r).trans ((congrArg ((w i)⁻¹ * ·) (mul_comm μ (w i))).trans (inv_mul_cancel_left₀ invariant_period_coefficient μ))
    exact ⟨w, _, wei_121, tez_100, e z ν twm_100, fun x r => (analytic_tensor_entry _ ⟨x, r, rfl⟩).elim fun μ s => (e x μ s).symm ▸ s⟩
  have : ∀ μ : ℂ, ∃ ν' : ℂ, ∀ (ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ν = ν' := fun μ => by
    by_cases k : ∃ (ν : ℂ) (v : _), v ≠ 0 ∧ ad L ℂ a *ᵥ v = μ • v ∧ ad L ℂ z *ᵥ v = ν • v
    swap
    · exact ⟨0, fun ν v o p q => (k ⟨ν, v, o, p, q⟩).elim⟩
    obtain ⟨ν', v', o', p', q'⟩ := k
    refine ⟨ν', fun ν v o p q => ?_⟩
    obtain ⟨w, ω, wei_121, tez_100, rfl, twm_100⟩ := t μ ν v o p q
    obtain ⟨w', ω', h_le_5032, h_loc_14471, rfl, h_le_6198⟩ := t μ ν' v' o' p' q'
    refine h w w' ω ω' wei_121 h_le_5032 twm_100 h_le_6198 fun x r => ?_
    obtain ⟨s, ⟨-, s1⟩, s2⟩ := exists_quartic_duplication_matrix blo_104 (I := ⊤) (fun _ _ _ => trivial) d le_top map_tensor_action_1 homogeneous_relation_matrix r.2 (c x r.1).1
    obtain ⟨ψ, f⟩ := exists_bifiltration_of_mem_adjoin (show ad L ℂ s ∈ adjoin ℂ {ad L ℂ a} from s1)
    have e : ∀ w (ν : ℂ), w ≠ 0 → ad L ℂ a *ᵥ w = μ • w → ad L ℂ x *ᵥ w = ν • w → ν = ψ μ := fun w ν o p q => by
      have : ad L ℂ (x - s) *ᵥ w = (ν - ψ μ) • w := by rw [ad_sub_1, sub_mulVec, q, f μ w p, sub_smul]
      exact sub_eq_zero.1 ((smul_eq_zero.1 (this.symm.trans (nilpotent_mul_vec_eq_zero_of_eigenvector s2 this))).resolve_right o)
    exact (e w _ wei_121 tez_100 (twm_100 x r.1)).trans (e w' _ h_le_5032 h_loc_14471 (h_le_6198 x r.1)).symm
  choose ψ f using this
  obtain ⟨M, p, q⟩ := exists_bifiltration_of_centralizes (ad L ℂ a) ψ
  rwa [sub_eq_zero.1 (matrix_eq_zero_of_commute (M := ad L ℂ z - M) d derivation_eq_on_transcendence_basis (ad_commute_of_bracket_eq_zero (c z m).1).symm fun μ ν v r s => ?_)]
  obtain rfl | o := eq_or_ne v 0
  · exact mulVec_zero _
  · rw [sub_mulVec, s, q μ v r, f μ ν v o r s, sub_self]
end
theorem spectral_subspace_inclusion {D : IsHypersurfacePresentation} {y} {V 𝔰 : WeightedIrreducibilityBounds D.n ℂ} {a c} (hu : weighted_coordinate_condition y V) (exists_subst_hom_preserving_constant : Lie.Sub D.L V) (e : 𝔰 = exists_uniform_bound_of_small_sq_integral (D.aev_100 (D.subobject_of_weighted_submodule y)) ⊓ (V ⊔ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y)))
    (k : satisfies_spectral_condition D.L 𝔰) (l : 𝔰 ≤ V) (m : D.subobject_of_weighted_submodule y = adjoint_conjugate_bracket_coordinates y ⊔ D.aev_100 (D.subobject_of_weighted_submodule y)) (z : exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ≤ Submodule.span ℂ {z ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) | IntegralMatrixRealization c (ad D.L ℂ z)})
    (map_tensor_action_1 : a ∈ V) (d : ideal_tuple_condition (ad D.L ℂ a)) (homogeneous_relation_matrix : ∀ b ∈ V, (spectrum ℂ (ad D.L ℂ b)).ncard ≤ (spectrum ℂ (ad D.L ℂ a)).ncard) :
    ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, com_120 D.L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y), ad D.L ℂ s ∈ adjoin ℂ {ad D.L ℂ a} := by
  have c : ∀ x ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y), ∀ w ∈ exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y), ad D.L ℂ x *ᵥ w = 0 := fun x p w q => (linear_map_mem_of_span (S := ⊥)).2
    (fun _ r => (congrArg _ ((Submodule.mem_bot ℚ).1 r)).trans (map_zero _)) (commutator_mem_of_ad_mem (V := D.subobject_of_weighted_submodule y) (W := adjoint_conjugate_bracket_coordinates y) (W' := ⊥) (fun x p w q => mem_matrix_centralizer_iff.1 q.2 x p) x p w q)
  have homogeneous_frobenius_lift : exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ≤ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y) := linear_map_mem_of_span.2 fun _ r => ex_mem_closed_unit_ball r.1
  obtain ⟨w, tez_100, s, s1, rfl⟩ := Submodule.mem_sup.1 ((linear_map_mem_of_span (S := exists_uniform_bound_of_small_sq_integral (adjoint_conjugate_bracket_coordinates y) ⊔ exists_uniform_bound_of_small_sq_integral (D.aev_100 (D.subobject_of_weighted_submodule y)))).2 (fun x p => by
    obtain ⟨w, tez_100, s, s1, rfl⟩ := Submodule.mem_sup.1 (m.le p)
    exact map_add (LT.rational_to_complex_linear D.n) w s ▸ Submodule.add_mem_sup (ex_mem_closed_unit_ball tez_100) (ex_mem_closed_unit_ball s1)) (hu.1 map_tensor_action_1))
  have s2 : s ∈ 𝔰 := e.ge ⟨s1, add_sub_cancel_left w s ▸ sub_mem (Submodule.mem_sup_left map_tensor_action_1) (Submodule.mem_sup_right tez_100)⟩
  have r : ∀ x ∈ 𝔰, ad D.L ℂ (w + s) *ᵥ x = ad D.L ℂ s *ᵥ x := fun x p => by
    rw [ad_add_3, add_mulVec, ad_mul_vec_eq_zero_symm (c x (hu.1 (l p)) w tez_100), zero_add]
  refine ⟨𝔰 ⊓ LinearMap.ker (ad D.L ℂ (w + s)).mulVecLin, inf_le_left, fun x p q => ⟨p, (r x p).trans (ad_mul_vec_eq_zero_symm (q s ⟨s2,
    (r s s2).trans (ad_mul_vec_self_1 s)⟩))⟩, fun _ p => sup_le (c := (adjoin ℂ {ad D.L ℂ (w + s)}).toSubmodule.comap (matrix_to_derivation_polynomial D.L ℂ)) (fun b p =>
      exists_image_pair_of_cartier D.mem d map_tensor_action_1 homogeneous_relation_matrix (W.level_lattice_pair_of_spectral_condition k) l exists_subst_hom_preserving_constant (fun x q => (r x q).symm ▸ k.1 s s2 x q) p.1 p.2) (z.trans (Submodule.span_le.2 fun b p =>
        local_parameter D.mem d map_tensor_action_1 homogeneous_relation_matrix (fun x q => ⟨c _ (hu.1 map_tensor_action_1) x q, c x (homogeneous_frobenius_lift q)⟩) p.1 (ideal_tuple_of_separable_minpoly (localization_specialization_agreement p.2)) fun v v' ω ω' o o' f f' g => ?_)) p⟩
  have := hu.2 2 ![1, -1] ![v, v'] ![ω, ω'] (Fin.forall_fin_two.2 ⟨⟨o, f⟩, o', f'⟩) (fun x q => by
    obtain ⟨u, u1, t, t1, rfl⟩ := Submodule.mem_sup.1 q.2
    simp [-map_add, g _ ⟨q.1, add_mem u1 (l (e.ge ⟨t1, add_sub_cancel_left u t ▸ sub_mem (Submodule.mem_sup_right q.1)
      (Submodule.mem_sup_left u1)⟩))⟩]) b p.1
  simpa [add_neg_eq_zero] using this

end finite_scale_index.BinaryPolynomial_1.PeriodUniformization
