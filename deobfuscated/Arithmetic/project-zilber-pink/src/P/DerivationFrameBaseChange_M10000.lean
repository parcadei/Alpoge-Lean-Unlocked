import P.IsTranscendenceBasisSumElim_M13032

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A.K
open Matrix finite_scale_index.L Module Polynomial
open finite_scale_index.indexed_polynomial_row (polynomial_base wt projection_sum_smul_eq_self exists_spanning_field_generators is_lie_invariant exists_maximal_ideal_of_valuation LieWeightReduction minimal_polynomial_prime_condition_1 minpoly_prime_condition_1)
open Algebra (adjoin)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {A M N : transform_compatible n K} {V W I h_arg_3013 : polynomial_base n K} {a b c s h u v w x y z : complex_coordinate_condition n K}
  {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L)
variable (L I) in
def OrthogonalIdempotentDecomposition : Prop := ∀ x, ∀ y ∈ I, ad L K x *ᵥ y ∈ I
omit [CharZero K] in
theorem mem_normalizer_iff_1 : x ∈ exists_spanning_field_generators L V ↔ ∀ y ∈ V, ad L K x *ᵥ y ∈ V := by
  simp only [exists_spanning_field_generators, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_eq_neg_swap x, neg_mem_iff]
omit [CharZero K] in
theorem span_eq_top_iff_idempotent_decomposition : exists_spanning_field_generators L I = ⊤ ↔ OrthogonalIdempotentDecomposition L I := Submodule.eq_top_iff'.trans (forall_congr' fun _ => mem_normalizer_iff_1)
omit [CharZero K] in
theorem OrthogonalIdempotentDecomposition.r (i : OrthogonalIdempotentDecomposition L I) (m : x ∈ I) (y : complex_coordinate_condition n K) : ad L K x *ᵥ y ∈ I := by rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (i y x m)
omit [CharZero K] in
theorem exists_approx_of_decomposition_invariant (s : Lie.Sub L V) (nd : ∀ x ∈ V, (∀ y ∈ V, coordinate_bilinear_form L x y = 0) → x = 0) (e : ∀ w ∈ V, ad L K z *ᵥ w ∈ V) :
    ∃ u ∈ V, ∀ w ∈ V, coordinate_bilinear_form L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 := by
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_orthogonal_projection_1 V nd z
  refine ⟨u, u1, fun w d => ⟨mem_subfield_of_algebraic_sequence w d, nd _ (by rw [ad_sub_1, sub_mulVec]; exact sub_mem (e w d) (s u u1 w d)) fun x f => ?_⟩⟩
  rw [ad_mul_vec_eq_neg_swap, map_neg, LinearMap.neg_apply, weighted_pullback_transpose, neg_neg]
  exact mem_subfield_of_algebraic_sequence _ (s w d x f)
variable (L I a) in
def relation_witness_compatible : polynomial_base n K := I ⊓ (adjoin K {ad L K a}).toSubmodule.comap (matrix_to_derivation_polynomial L K)
include blo_104
theorem exists_ad_of_derivation (d : ideal_tuple_condition A) (e : ∀ μ ν u v, A *ᵥ u = (μ : K) • u → A *ᵥ v = (ν : K) • v →
    M *ᵥ ad L K u *ᵥ v = ad L K (M *ᵥ u) *ᵥ v + ad L K u *ᵥ M *ᵥ v) : ∃ s, M = ad L K s :=
  exists_ad_eq_of_derivation blo_104 (d (LinearMap.eqLocus (matrix_to_derivation_polynomial L K ∘ₗ M.mulVecLin) ((LinearMap.mulLeft K M - LinearMap.mulRight K M) ∘ₗ matrix_to_derivation_polynomial L K))
    fun μ u f => d.ext (M := ad L K (M *ᵥ u)) (N := M * ad L K u - ad L K u * M) fun ν v g => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e μ ν u v f g, add_sub_cancel_right])
theorem rep (d : ideal_tuple_condition (ad L K s)) (f : K →+ K) : ∃ t, MultiplicativeBifiltration (ad L K s) (ad L K t) f := by
  obtain ⟨M, -, k⟩ := exists_bifiltration_of_centralizes (ad L K s) f
  obtain ⟨t, rfl⟩ := exists_ad_of_derivation blo_104 d (M := M) fun μ ν u v g g' => by
    rw [k (μ + ν) _ (by rw [exists_section_derivative_matrix, g, g', ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, add_smul]), k μ u g, k ν v g', ad_smul_of_comm_ring, smul_mulVec,
      mulVec_smul, map_add, add_smul]
  exact ⟨t, k⟩
theorem exists_scaled_bifiltration (d : ideal_tuple_condition (ad L K s)) (φ : K →ₗ[ℚ] ℚ) :
    ∃ (k : ℤ) (t : complex_coordinate_condition n K), k ≠ 0 ∧ projection_sum_smul_eq_self L t = ⊤ ∧ MultiplicativeBifiltration (ad L K s) (ad L K t) fun μ => k * φ μ := by
  have := (ad L K s).finite_spectrum.to_subtype
  obtain ⟨⟨k, com_109⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun μ : spectrum K (ad L K s) => φ μ
  obtain ⟨t, f⟩ := rep blo_104 d (.mk' (fun μ => k * φ μ) fun _ _ => by rw [map_add, Rat.cast_add, mul_add])
  refine ⟨k, t, nonZeroDivisors.ne_zero com_109, Submodule.eq_top_iff'.2 (d _ fun μ v g => ?_), f⟩
  obtain rfl | v0 := eq_or_ne v 0
  · exact zero_mem _
  obtain ⟨i, e⟩ := e ⟨μ, mem_spec_iff.2 ⟨v, v0, g⟩⟩
  replace e : (i : ℚ) = k * φ μ := e.trans (zsmul_eq_mul _ _)
  exact sub_mem_of_ad_mem.2 (mem_weight_space_of_eigenvector (i := i) trivial ((f μ v g).trans (congrArg (· • v) (show (k : K) * φ μ = i by exact_mod_cast e.symm))))
theorem eq_of_ad_eq_on_basis {m : ℕ} (e : Basis (Fin m) K (complex_coordinate_condition n K)) (k : ∀ i, ad L K x *ᵥ e i = ad L K y *ᵥ e i) : x = y :=
  ad_injective_1 blo_104 (ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := matrix_reindex_condition L x) (f₂ := matrix_reindex_condition L y) k)))
theorem quadratic_product_identity_1 (d : ideal_tuple_condition (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → coordinate_bilinear_form L s t = 0) : s = 0 := by
  obtain ⟨m, e, t, f⟩ := d.is_transcendence_basis_sum_elim
  refine eq_of_ad_eq_on_basis blo_104 e fun i => ?_
  rw [f, (forall_dual_apply_eq_zero_iff ℚ (t i)).1 fun φ => ?_, ad_zero_2, zero_smul, zero_mulVec]
  obtain ⟨u, g⟩ := rep blo_104 d (.mk' (fun μ => φ μ) fun _ _ => by rw [map_add, Rat.cast_add])
  have := congrArg φ ((trace_eq_sum_of_eigenbasis e (t := fun i => φ (t i) • t i) fun i => by
    rw [← mulVec_mulVec, g _ _ (f i), mulVec_smul, f, smul_smul, Rat.smul_def]; rfl).symm.trans ((dot_killing_mul_vec_eq_trace_2 s u).symm.trans (k u (d.pow_mul_mem_of_span_mul_le g))))
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 this i (Finset.mem_univ i))
theorem mem_subspace_of_adjoin_adjoint (d : ideal_tuple_condition (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → projection_sum_smul_eq_self L t = ⊤ → t ∈ W) : s ∈ W := by
  obtain ⟨m, e, t, f⟩ := d.is_transcendence_basis_sum_elim
  let P : Submodule K (Fin m → K) := (W.map (LinearMap.pi fun i => (matrix_reindex_condition L).flip (e i))).comap
    (LinearMap.pi fun i => (LinearMap.proj i : (Fin m → K) →ₗ[K] K).smulRight (e i))
  obtain ⟨u, g, g'⟩ : t ∈ P := Submodule.span_le.2 (by rintro _ ⟨x, g, rfl⟩; exact g) ((mem_rat_span_iff_forall_linear
    (U := (P.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 fun φ => by
      obtain ⟨l, u, analytic_at_of_local_condition, g, g'⟩ := exists_scaled_bifiltration blo_104 d φ
      exact ⟨(l : K)⁻¹ • u, W.smul_mem _ (k u (d.pow_mul_mem_of_span_mul_le g') g), funext fun i => show ad L K _ *ᵥ e i = (φ (t i) : K) • e i by
        rw [ad_smul_of_comm_ring, smul_mulVec, g' _ _ (f i), smul_smul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 analytic_at_of_local_condition)]⟩)
  rwa [eq_of_ad_eq_on_basis blo_104 e fun i => (f i).trans (congrFun g' i).symm]
theorem derivation_frame_base_change (d : ideal_tuple_condition (ad L K s)) : ∃ t, ad L K t ∈ adjoin K {ad L K s} ∧ projection_sum_smul_eq_self L t = ⊤ ∧ ∀ v, ad L K t *ᵥ v = 0 → ad L K s *ᵥ v = 0 := by
  have := ((ad L K s).finite_spectrum.diff (t := {0})).to_subtype
  obtain ⟨φ, e⟩ := exists_dual_forall_apply_ne_zero (K := ℚ) (fun μ : ↥(spectrum K (ad L K s) \ {0}) => μ.1) fun μ => μ.2.2
  obtain ⟨k, t, com_109, f, g⟩ := exists_scaled_bifiltration blo_104 d φ
  obtain ⟨M, -, l⟩ := exists_bifiltration_of_centralizes (ad L K s) fun μ => μ / (k * φ μ)
  refine ⟨t, d.pow_mul_mem_of_span_mul_le g, f, fun v o => ?_⟩
  rw [d.ext (M := ad L K s) (N := M * ad L K t) fun μ v o => ?_, ← mulVec_mulVec, o, mulVec_zero]
  rw [← mulVec_mulVec, g μ v o, mulVec_smul, l μ v o, o, smul_smul]
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  obtain rfl | m0 := eq_or_ne μ 0
  · simp
  rw [mul_div_cancel₀ _ (mul_ne_zero (Int.cast_ne_zero.2 com_109) (Rat.cast_ne_zero.2 (e ⟨μ, mem_spec_iff.2 ⟨v, v0, o⟩, m0⟩)))]
theorem exists_ad_jordan_decomposition_1 [IsAlgClosed K] (b : complex_coordinate_condition n K) : ∃ s, ad L K s ∈ adjoin K {ad L K b} ∧ ideal_tuple_condition (ad L K s) ∧ IsNilpotent (ad L K (b - s)) := by
  obtain ⟨S, s1, s2, l, mul_vec_eq_zero_of_det_ne_zero⟩ : ∃ S ∈ adjoin K {ad L K b}, ideal_tuple_condition S ∧ IsNilpotent (ad L K b - S) := by
    obtain ⟨u, -, t, t1, u1, t2, e⟩ := End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K b))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at t1
    obtain ⟨f, rfl⟩ := t1
    have k := aeval_algHom_apply toLinAlgEquiv' (ad L K b) f
    exact ⟨_, aeval_mem_adjoin_singleton K _, determinant_prime_free_part (k ▸ t2), (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 (by
      rw [map_sub, ← k]; exact (sub_eq_of_eq_add e).symm ▸ u1)⟩
  obtain ⟨N, e⟩ : ∃ N, ad L K b = N + S := ⟨_, (sub_add_cancel _ S).symm⟩
  have c : Commute N S := by
    rw [eq_sub_of_add_eq e.symm]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute s1 (.refl _)).sub_left (.refl S)
  rw [e, add_sub_cancel_right] at mul_vec_eq_zero_of_det_ne_zero
  have exists_bezout_on_zero_locus : ∀ (μ : K) v, S *ᵥ v = μ • v → S *ᵥ N *ᵥ v = μ • N *ᵥ v := fun μ v f => by
    rw [mulVec_mulVec, ← c.eq, ← mulVec_mulVec, f, mulVec_smul]
  have k : ∀ (μ ν : K) (i j : ℕ) u v, S *ᵥ u = μ • u → S *ᵥ v = ν • v → N ^ i *ᵥ u = 0 → N ^ j *ᵥ v = 0 →
      (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v = 0 := fun μ ν i => by
    obtain ⟨M, m1, dot_product_singleton_words⟩ := s2.exi_104 (μ + ν)
    have un := mulVec_injective_iff_isUnit.2 ((Algebra.commute_of_mem_adjoin_singleton_of_commute m1 c).symm.isNilpotent_mul_left
      ⟨l, mul_vec_eq_zero_of_det_ne_zero⟩).isUnit_one_add
    have first_factor_relation_of_product := (c.sub_right ((Commute.one_right N).smul_right (μ + ν))).eq
    induction i with
    | zero => exact fun j u v _ _ f _ => by rw [← one_mulVec u, ← pow_zero N, f, ad_zero_2, zero_mulVec, mulVec_zero]
    | succ i ih =>
      intro j u
      induction j with
      | zero => exact fun v _ _ _ f => by rw [← one_mulVec v, ← pow_zero N, f, mulVec_zero, mulVec_zero]
      | succ j ih' =>
        intro v f g f' g'
        have t := exists_section_derivative_matrix (L := L) b u v
        rw [e, add_mulVec, add_mulVec, add_mulVec, f, g, ad_add_3, ad_smul_of_comm_ring, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul] at t
        have t' : (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v + N *ᵥ ad L K u *ᵥ v = ad L K (N *ᵥ u) *ᵥ v + ad L K u *ᵥ N *ᵥ v := by
          rw [sub_mulVec, smul_mulVec, one_mulVec]; linear_combination (norm := module) t
        refine un ?_
        rw [add_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec _ N, first_factor_relation_of_product, ← mulVec_mulVec, ← dot_product_singleton_words, ← mulVec_add, ← mulVec_add, t',
          mulVec_add, ih _ _ v (exists_bezout_on_zero_locus μ u f) g (by rwa [mulVec_mulVec, ← pow_succ]) g',
          ih' _ f (exists_bezout_on_zero_locus ν v g) f' (by rwa [mulVec_mulVec, ← pow_succ]), add_zero, mulVec_zero, mulVec_zero]
  obtain ⟨s, rfl⟩ := exists_ad_of_derivation blo_104 s2 (M := S) fun μ ν u v f g => by
    have := k μ ν l l u v f g (by rw [mul_vec_eq_zero_of_det_ne_zero, zero_mulVec]) (by rw [mul_vec_eq_zero_of_det_ne_zero, zero_mulVec])
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    rw [this, f, g, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, add_smul]
  exact ⟨s, s1, s2, l, by rw [ad_sub_1, e, add_sub_cancel_right, mul_vec_eq_zero_of_det_ne_zero]⟩

variable (i : OrthogonalIdempotentDecomposition L I)
include i
theorem eq_zero_of_ad_annihilates (m : w ∈ I) (e : ∀ y ∈ I, ad L K w *ᵥ y = 0) : w = 0 := eq_zero_of_all_row_pairings_zero blo_104 fun z => (dot_killing_mul_vec_eq_trace_2 w z).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun v => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e _ (i z _ (i.r m _)), zero_mulVec]⟩).eq_zero
theorem coordinate_form_nondegenerate : ∀ w ∈ I, (∀ y ∈ I, coordinate_bilinear_form L w y = 0) → w = 0 := fun _ m e => eq_zero_of_ad_annihilates blo_104 i m fun y f => ad_mul_vec_eq_zero_symm (eq_zero_of_all_row_pairings_zero blo_104 fun z => by
  rw [weighted_pullback_transpose, e _ (i.r f z), neg_zero])
theorem exists_orthogonal_centralizing_remainder (z : complex_coordinate_condition n K) : ∃ u ∈ I, ∀ w ∈ I, coordinate_bilinear_form L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 :=
  exists_approx_of_decomposition_invariant (fun x _ => i x) (coordinate_form_nondegenerate blo_104 i) (i z)
theorem mem_ideal_of_ad_mem_adjoin (m : b ∈ I) (e : ad L K s ∈ adjoin K {ad L K b}) : s ∈ I := by
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_orthogonal_centralizing_remainder blo_104 i s
  rwa [sub_eq_zero.1 (eq_zero_of_ad_eq_zero blo_104 (x := s - u) (ext_iff_mulVec.2 fun y => ?_))]
  obtain ⟨v, v1, v2⟩ := exists_orthogonal_centralizing_remainder blo_104 i y
  rw [← sub_add_cancel y v, zero_mulVec, mulVec_add, (mem_subfield_of_algebraic_sequence v v1).2, ad_sub_1, sub_mulVec, adjoint_kernel_of_mem_adjoin blo_104 e (ad_mul_vec_eq_zero_symm (v2 b m).2),
    ad_mul_vec_eq_zero_symm (v2 u u1).2, sub_self, add_zero]
variable (d : ideal_tuple_condition (ad L K a))
include d
theorem eq_zero_of_pairing_vanishes_3 (m : s ∈ relation_witness_compatible L I a) (e : ∀ t ∈ relation_witness_compatible L I a, coordinate_bilinear_form L s t = 0) : s = 0 :=
  quadratic_product_identity_1 blo_104 (d.reindex_bounded_family m.2) fun t f => e t ⟨mem_ideal_of_ad_mem_adjoin blo_104 i m.1 f, mem_adjoin_singleton_trans m.2 f⟩
variable [IsAlgClosed K] (le : h_arg_3013 ≤ I) (map_tensor_action_1 : a ∈ h_arg_3013)
  (homogeneous_relation_matrix : ∀ b ∈ h_arg_3013, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard)
include le map_tensor_action_1 homogeneous_relation_matrix
theorem exists_quartic_duplication_matrix (m : b ∈ h_arg_3013) (e : ad L K a *ᵥ b = 0) : ∃ s ∈ relation_witness_compatible L I a, IsNilpotent (ad L K (b - s)) := by
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_ad_jordan_decomposition_1 blo_104 b
  refine ⟨s, ⟨mem_ideal_of_ad_mem_adjoin blo_104 i (le m) s1, ?_⟩, mul_vec_eq_zero_of_det_ne_zero⟩
  have uniform_bound_self_adjoint_integral_matrix := adjoint_kernel_of_mem_adjoin blo_104 s1 (ad_mul_vec_eq_zero_symm e)
  have st : ∀ μ : K, ∀ v ∈ End.eigenspace (ad L K a).mulVecLin μ, ad L K s *ᵥ v ∈ End.eigenspace (ad L K a).mulVecLin μ :=
    fun μ v f => End.mem_eigenspace_iff.2 (show ad L K a *ᵥ _ = _ by
      rw [exists_section_derivative_matrix, ad_mul_vec_eq_zero_symm uniform_bound_self_adjoint_integral_matrix, ad_zero_2, zero_mulVec, zero_add, show ad L K a *ᵥ v = _ from End.mem_eigenspace_iff.1 f, mulVec_smul])
  let P := {q : K × K | ∃ v, v ≠ 0 ∧ ad L K a *ᵥ v = q.1 • v ∧ ad L K s *ᵥ v = q.2 • v}
  have group_action_of_lie_data : P.Finite := ((ad L K a).finite_spectrum.prod (ad L K s).finite_spectrum).subset fun q ⟨v, f, g⟩ =>
    ⟨mem_spec_iff.2 ⟨v, f, g.1⟩, mem_spec_iff.2 ⟨v, f, g.2⟩⟩
  obtain ⟨τ, t⟩ := (group_action_of_lie_data.image2 (fun q r => (r.1 - q.1) / (q.2 - r.2)) group_action_of_lie_data).infinite_compl.nonempty
  have cont_diff_at_smul_fderiv_apply := (congruent_of_commuting_nilpotent_difference blo_104 (x := a + τ • s) (y := a + τ • b) (by
    simp only [ad_add_3, ad_smul_of_comm_ring, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ad_mul_vec_self_1, e, uniform_bound_self_adjoint_integral_matrix, adjoint_kernel_of_mem_adjoin blo_104 s1 (ad_mul_vec_self_1 b), smul_zero,
      add_zero]) (by rw [add_sub_add_left_eq_sub, ← smul_sub, ad_smul_of_comm_ring]; exact mul_vec_eq_zero_of_det_ne_zero.smul τ)).ad
  have inj : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq ((Set.ncard_image_le group_action_of_lie_data).antisymm ((Set.ncard_le_ncard_of_injOn
    (fun q => q.1 + τ * q.2) (t := spectrum K (ad L K (a + τ • b))) (fun q f => by
      obtain ⟨v, f, g⟩ := f
      rw [mem_spectrum_iff_isRoot_charpoly, cont_diff_at_smul_fderiv_apply, ← mem_spectrum_iff_isRoot_charpoly]
      exact mem_spec_iff.2 ⟨v, f, by rw [ad_add_3, ad_smul_of_comm_ring, add_mulVec, smul_mulVec, g.1, g.2, add_smul, mul_smul]⟩) (fun q f r g o => by
      have : q.2 = r.2 := by_contra fun z => t ⟨q, f, r, g, (div_eq_iff (sub_ne_zero.2 z)).2 (by linear_combination -o)⟩
      exact Prod.ext (by linear_combination o - τ * this) this) (finite_spectrum _)).trans ((homogeneous_relation_matrix _ (add_mem map_tensor_action_1 (h_arg_3013.smul_mem τ m))).trans
    (Set.ncard_le_ncard (fun μ f => by
      obtain ⟨w, wei_121, f⟩ := mem_spec_iff.1 f
      obtain ⟨v, g, v0, ν, g'⟩ := exists_eigenvector_mem_invariant (st μ) (End.mem_eigenspace_iff.2 f) wei_121
      exact ⟨(μ, ν), ⟨v, v0, End.mem_eigenspace_iff.1 g, g'⟩, rfl⟩) (group_action_of_lie_data.image _))))) group_action_of_lie_data
  refine d.pow_mul_mem_of_span_mul_le (ψ := fun μ => (Function.invFunOn Prod.fst P μ).2) fun μ v f => ?_
  show ad L K s *ᵥ v = (Function.invFunOn Prod.fst P μ).2 • v
  generalize hν : (Function.invFunOn Prod.fst P μ).2 = ν
  have T : ∀ v, (ad L K s - ν • 1) *ᵥ v = ad L K s *ᵥ v - ν • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  refine sub_eq_zero.1 ((T v).symm.trans (by_contra fun z => ?_))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, ν', g⟩ := exists_eigenvector_mem_invariant (A := ad L K s) (W := (End.eigenspace (ad L K a).mulVecLin μ).map
    (ad L K s - ν • 1).mulVecLin) (by
      rintro _ ⟨u, g, rfl⟩
      exact ⟨_, st μ u g, by rw [mulVecLin_apply, mulVecLin_apply, T, T, mulVec_sub, mulVec_smul]⟩) ⟨v, End.mem_eigenspace_iff.2 f, rfl⟩ z
  rw [mulVecLin_apply] at u0 g
  obtain rfl : ν = ν' := hν.symm.trans (congrArg Prod.snd (inj.leftInvOn_invFunOn (x := (μ, ν')) ⟨_, u0,
    by rw [T]; exact End.mem_eigenspace_iff.1 (sub_mem (st μ u u1) (Submodule.smul_mem _ _ u1)), g⟩))
  obtain ⟨M, -, k⟩ := s2.exi_104 ν
  exact u0 (by rw [← k, T, g, sub_self, mulVec_zero])
theorem exists_orthogonal_remainder (st : ∀ y ∈ h_arg_3013, ad L K a *ᵥ y ∈ h_arg_3013) : ∀ b ∈ h_arg_3013 ⊔ relation_witness_compatible L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ relation_witness_compatible L I a,
    IsNilpotent (ad L K (b - s)) ∧ ∀ y ∈ h_arg_3013 ⊔ relation_witness_compatible L I a, coordinate_bilinear_form L y (b - s) = 0 := by
  have ta : ∀ s ∈ relation_witness_compatible L I a, ad L K a *ᵥ s = 0 := fun s m => ad_mul_vec_eq_zero_symm (adjoint_kernel_of_mem_adjoin blo_104 m.2 (ad_mul_vec_self_1 a))
  have c1 : ∀ b ∈ h_arg_3013 ⊔ relation_witness_compatible L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ relation_witness_compatible L I a, (b - s ∈ h_arg_3013 ⊔ relation_witness_compatible L I a ∧ ad L K a *ᵥ (b - s) = 0) ∧
      IsNilpotent (ad L K (b - s)) := fun b m e => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨s, s1, s2⟩ := exists_quartic_duplication_matrix blo_104 i d le map_tensor_action_1 homogeneous_relation_matrix f (by rwa [mulVec_add, ta t g, add_zero] at e)
    exact ⟨s + t, add_mem s1 g, ⟨sub_mem m (Submodule.mem_sup_right (add_mem s1 g)), by rw [mulVec_sub, e, ta _ (add_mem s1 g),
      sub_self]⟩, by rwa [add_sub_add_right_eq_sub]⟩
  have c2 : ∀ x, ad L K a *ᵥ x = 0 → IsNilpotent (ad L K x) → ∀ t ∈ relation_witness_compatible L I a, coordinate_bilinear_form L t x = 0 := fun x e k t m =>
    bilinear_form_eq_zero_of_commuting_nilpotent (adjoint_kernel_of_mem_adjoin blo_104 m.2 e) k
  intro b m e
  obtain ⟨s, s1, ⟨s2, mul_vec_eq_zero_of_det_ne_zero⟩, determinant_product_equations_of_pos⟩ := c1 b m e
  refine ⟨s, s1, determinant_product_equations_of_pos, fun y f => ?_⟩
  generalize b - s = x at *
  obtain ⟨M, m1, dot_product_singleton_words⟩ := d.weighted_monomial_mem
  have st' : ∀ y ∈ h_arg_3013 ⊔ relation_witness_compatible L I a, ad L K a *ᵥ y ∈ h_arg_3013 ⊔ relation_witness_compatible L I a := fun y f' => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 f'
    rw [mulVec_add, ta t g, add_zero]; exact Submodule.mem_sup_left (st u f)
  obtain ⟨t, t1, ⟨t2, matrix_submodule_bound_combined⟩, integral_base_of_positive_level⟩ := c1 _ (sub_mem f (trace_span_of_paired_scalars m1 st' _ (st' y f))) (dot_product_singleton_words y).1
  rw [← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), ← sub_add_cancel (y - _) t]
  generalize y - M *ᵥ ad L K a *ᵥ y - t = z at *
  obtain ⟨u, u1, ⟨-, triple_sub_one_mul_eq_zero⟩, u4⟩ := c1 _ (add_mem t2 s2) (by rw [mulVec_add, matrix_submodule_bound_combined, mul_vec_eq_zero_of_det_ne_zero, add_zero])
  obtain rfl := eq_zero_of_pairing_vanishes_3 blo_104 i d u1 fun v g => by
    have := c2 _ triple_sub_one_mul_eq_zero u4 v g
    rwa [map_sub, map_add, c2 z matrix_submodule_bound_combined integral_base_of_positive_level v g, c2 x mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos v g, add_zero, zero_sub, neg_eq_zero, coordinate_bilinear_form_comm] at this
  have := bilinear_form_eq_zero_of_commuting_nilpotent (ad_mul_vec_self_1 _) u4
  simp only [sub_zero, map_add, LinearMap.add_apply, bilinear_form_eq_zero_of_commuting_nilpotent (ad_mul_vec_self_1 _) integral_base_of_positive_level, bilinear_form_eq_zero_of_commuting_nilpotent (ad_mul_vec_self_1 _) determinant_product_equations_of_pos, coordinate_bilinear_form_comm x z, (dot_product_singleton_words y).2, weighted_pullback_transpose, mul_vec_eq_zero_of_det_ne_zero,
    c2 x mul_vec_eq_zero_of_det_ne_zero determinant_product_equations_of_pos t t1, map_zero] at this ⊢
  linear_combination this / 2

end finite_scale_index.LT.A.K
