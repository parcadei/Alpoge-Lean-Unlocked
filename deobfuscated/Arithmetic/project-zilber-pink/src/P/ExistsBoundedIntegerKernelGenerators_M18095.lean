import P.FieldRangeLeOfRatiosGenerate_M83302
import P.ScaledSpanPowMulMem_M85523

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SeparatingPolynomialData
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison Module
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data closed_subset_cone)
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : complex_coordinate_condition D.n ℝ} {y : complex_coordinate_condition D'.n ℝ} {G : RootCorootAxioms E.n}

variable (e) in
def res_100 (G : RootCorootAxioms E.n) : RootCorootAxioms D.n := (G.comap (append_linear_map ℚ e)).map (LinearMap.fst ℚ _ _)
variable (e) in
def exists_bounded_integer_kernel_generators (G : RootCorootAxioms E.n) : RootCorootAxioms D'.n := (G.comap (append_linear_map ℚ e)).comap (LinearMap.inr ℚ _ _)
theorem mem_place_image_iff {a} : a ∈ res_100 e G ↔ ∃ b, bound_succ_of_transfer e a b ∈ G := ⟨fun ⟨p, u, k⟩ => ⟨p.2, k ▸ u⟩, fun ⟨b, u⟩ => ⟨(a, b), u, rfl⟩⟩
theorem mem_fixed_kernel_iff {b} : b ∈ exists_bounded_integer_kernel_generators e G ↔ bound_succ_of_transfer e 0 b ∈ G := Iff.rfl
theorem linear_map_transfer (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ bound_succ_of_transfer e x y = bound_succ_of_transfer e (φ ∘ x) (φ ∘ y) := map_transfer_eq_transfer_map x y φ
theorem mem_kernel_iff_pairing_mem : y ∈ derivation_residue_set (exists_bounded_integer_kernel_generators e G) ↔ bound_succ_of_transfer e 0 y ∈ derivation_residue_set G := by
  simp only [L.mem_real_span_of_rational_duals, linear_map_transfer, mem_fixed_kernel_iff]
  exact forall_congr' fun φ => by rw [show φ ∘ (0 : complex_coordinate_condition D.n ℝ) = 0 from funext fun _ => φ.map_zero]
theorem mem_residue_iff_exists_lift : x ∈ derivation_residue_set (res_100 e G) ↔ ∃ y, bound_succ_of_transfer e x y ∈ derivation_residue_set G := by
  refine ⟨fun u => ?_, fun ⟨y, u⟩ => L.mem_real_span_of_rational_duals.2 fun φ => mem_place_image_iff.2 ⟨_, linear_map_transfer φ ▸ L.mem_real_span_of_rational_duals.1 u φ⟩⟩
  obtain ⟨p, a, b⟩ := (L.mul_vec_mem_of_generators (W := ((derivation_residue_set G).comap (append_linear_map ℝ e)).map (LinearMap.fst ℝ _ _))).2 (fun a u =>
    let ⟨b, u⟩ := mem_place_image_iff.1 u; ⟨(cartier_operator_of_perfect_field a, cartier_operator_of_perfect_field b), (congrArg (· ∈ derivation_residue_set G) (transfer_complexification a b)).mp (L.rational_cast_mem_real_span u), rfl⟩) u
  exact ⟨p.2, b ▸ a⟩
variable (e) in
def height_estimate_of_quartic_duplication (x : complex_coordinate_condition D.n ℝ) (W : Set (complex_coordinate_condition E.n ℝ)) : Set (complex_coordinate_condition D'.n ℝ) := {y | bound_succ_of_transfer e x y ∈ W}
variable (e) in
def uniform_arithmetic_bounds (Z : Set (complex_coordinate_condition D.n ℝ)) (V : Set (complex_coordinate_condition D'.n ℝ)) : Set (complex_coordinate_condition E.n ℝ) := {z | ∃ x ∈ Z, ∃ y ∈ V, z = bound_succ_of_transfer e x y}
theorem transfer_mem_product_iff {Z V} : bound_succ_of_transfer e x y ∈ uniform_arithmetic_bounds e Z V ↔ x ∈ Z ∧ y ∈ V :=
  ⟨fun ⟨_, a, _, b, k⟩ => let ⟨c, d⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 k; ⟨c ▸ a, d ▸ b⟩, fun u => ⟨_, u.1, _, u.2, rfl⟩⟩
variable (e) in
def product_matrix_hom : matrix_transformation_group D.n × matrix_transformation_group D'.n →* matrix_transformation_group E.n :=
  MonoidHom.mk' (fun p => exi_114 e p.1 p.2) fun p q => Units.ext (map_mul (bilinear_operation_bound ℤ e) (p.1.1, p.2.1) (q.1.1, q.2.1))
variable (e) in
def subgroup_correspondence (Γ : Subgroup (matrix_transformation_group D.n)) (Γ' : Subgroup (matrix_transformation_group D'.n)) (Δ : Subgroup (matrix_transformation_group E.n)) : Prop :=
  ∀ γ, γ ∈ Δ ↔ ∃ α ∈ Γ, ∃ β ∈ Γ', γ = exi_114 e α β

variable (h : analytic_polynomial_principle e)
include h
theorem small_range_sequence_restrict (a : E.SmallRangeSequence G (bound_succ_of_transfer e x y)) : D.SmallRangeSequence (res_100 e G) x :=
  ⟨((mem_product_domain_iff h x y).1 a.1).1, fun _ u _ v => let ⟨_, u⟩ := mem_place_image_iff.1 u; let ⟨_, v⟩ := mem_place_image_iff.1 v
    mem_place_image_iff.2 ⟨_, (congrArg (· ∈ G) (ad_pair_apply h _ _ _ _)).mp (a.2.1 _ u _ v)⟩, mem_residue_iff_exists_lift.2 ⟨y, a.2.2⟩⟩
theorem auxiliary_kernel_bound (a : E.SmallRangeSequence G (bound_succ_of_transfer e x y)) : D'.lie_subspace_compatible (exists_bounded_integer_kernel_generators e G) y ∧ height_estimate_of_quartic_duplication e x (E.analytic_sequence_of_auxiliary_hypotheses G (bound_succ_of_transfer e x y)) = D'.analytic_sequence_of_auxiliary_hypotheses (exists_bounded_integer_kernel_generators e G) y := by
  obtain ⟨b, c⟩ := (mem_product_domain_iff h x y).1 a.1
  refine ⟨⟨c, fun s u t v => ?_, fun s u => mem_kernel_iff_pairing_mem.2 ?_⟩, Set.ext fun t => and_congr ((mem_product_domain_iff h x t).trans (and_iff_right b)) ?_⟩
  · have := a.2.1 _ (mem_fixed_kernel_iff.1 u) _ (mem_fixed_kernel_iff.1 v)
    rwa [ad_pair_apply h, mulVec_zero] at this
  · have : ad E.L ℝ _ *ᵥ _ ∈ _ := L.lie_sub_of_sub a.2.1 _ a.2.2 _ (mem_kernel_iff_pairing_mem.1 (L.rational_cast_mem_real_span u))
    rwa [ad_pair_apply h, mulVec_zero] at this
  · rw [transfer_sub, sub_self, mem_kernel_iff_pairing_mem]
theorem transfer_mem_iff {a b} : bound_succ_of_transfer e a b ∈ E.pp (bound_succ_of_transfer e x y) ↔ a ∈ D.pp x ∧ b ∈ D'.pp y := by
  refine ⟨fun ⟨z, k⟩ => ?_, fun ⟨⟨s, u⟩, t, v⟩ => ⟨bound_succ_of_transfer e s t, u ▸ v ▸ ad_pair_apply h _ _ _ _⟩⟩
  obtain ⟨s, t, rfl⟩ := exists_split_fin_vector e z
  obtain ⟨u, v⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 ((ad_pair_apply h _ _ _ _).symm.trans k)
  exact ⟨⟨s, u⟩, t, v⟩
theorem paired_quadratic_form_add (a : E.SmallRangeSequence G (bound_succ_of_transfer e x y)) : E.dyadic_quadratic_valuation_bound G (bound_succ_of_transfer e x y) = D.dyadic_quadratic_valuation_bound (res_100 e G) x + D'.dyadic_quadratic_valuation_bound (exists_bounded_integer_kernel_generators e G) y := by
  let Q := (derivation_residue_set G ⊓ E.pp (bound_succ_of_transfer e x y)).comap (append_linear_map ℝ e)
  have q : finrank ℝ ↥(derivation_residue_set G ⊓ E.pp (bound_succ_of_transfer e x y)) = finrank ℝ Q := by
    rw [← Submodule.map_comap_eq_of_surjective (f := append_linear_map ℝ e) (fun z => let ⟨s, t, k⟩ := exists_split_fin_vector e z; ⟨(s, t), k.symm⟩)
      (derivation_residue_set G ⊓ E.pp (bound_succ_of_transfer e x y))]
    exact (Submodule.equivMapOfInjective _ (fun p q k => Prod.ext ((pair_eq_pair_iff_1 _ _ _ _).1 k).1 ((pair_eq_pair_iff_1 _ _ _ _).1 k).2) Q).finrank_eq.symm
  have r := ((LinearMap.fst ℝ _ _).domRestrict Q).finrank_range_add_finrank_ker
  have r1 : Q.map (LinearMap.fst ℝ _ _) = derivation_residue_set (res_100 e G) ⊓ D.pp x := by
    refine le_antisymm (fun _ ⟨p, u, k⟩ => k ▸ ⟨mem_residue_iff_exists_lift.2 ⟨_, u.1⟩, ((transfer_mem_iff h).1 u.2).1⟩) fun s u => ?_
    obtain ⟨t, v⟩ := mem_residue_iff_exists_lift.1 u.1
    have w : ad E.L ℝ _ *ᵥ ad E.L ℝ _ *ᵥ _ ∈ _ := L.lie_sub_of_sub a.2.1 _ a.2.2 _ (L.lie_sub_of_sub a.2.1 _ a.2.2 _ v)
    rw [ad_pair_apply h, ad_pair_apply h, L.ad_sq_eq_neg (small_range_sequence_restrict h a).1 u.2] at w
    exact neg_mem_iff.1 ⟨(_, _), ⟨w, (transfer_mem_iff h).2 ⟨neg_mem u.2, _, rfl⟩⟩, rfl⟩
  have r2 : Q ⊓ LinearMap.ker (LinearMap.fst ℝ _ _) = (derivation_residue_set (exists_bounded_integer_kernel_generators e G) ⊓ D'.pp y).map (LinearMap.inr ℝ _ _) := by
    refine le_antisymm (fun ⟨s, t⟩ u => ?_) fun _ ⟨t, u, k⟩ => k ▸ ⟨⟨mem_kernel_iff_pairing_mem.1 u.1, (transfer_mem_iff h).2 ⟨zero_mem _, u.2⟩⟩, rfl⟩
    obtain rfl : s = 0 := u.2
    exact ⟨t, ⟨mem_kernel_iff_pairing_mem.2 u.1.1, ((transfer_mem_iff h).1 u.1.2).2⟩, rfl⟩
  rw [LinearMap.range_domRestrict, r1, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq Q,
    Submodule.map_comap_subtype, r2, ← (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq, ← q,
    L.finrank_residue_inf_plane (L.lie_compatible_of_small_range a), L.finrank_residue_inf_plane (L.lie_compatible_of_small_range (small_range_sequence_restrict h a)), L.finrank_residue_inf_plane (auxiliary_kernel_bound h a).1] at r
  omega
theorem transfer_dimension_le (a : E.SmallRangeSequence G (bound_succ_of_transfer e x y)) : E.sd (bound_succ_of_transfer e x y) ≤ D.sd x + D'.dyadic_quadratic_valuation_bound (exists_bounded_integer_kernel_generators e G ⊓ D'.subobject_of_weighted_submodule y) y := by
  obtain ⟨b, c⟩ := (mem_product_domain_iff h x y).1 a.1
  have k : E.subobject_of_weighted_submodule (bound_succ_of_transfer e x y) ≤ ((D.subobject_of_weighted_submodule x).prod (D'.subobject_of_weighted_submodule y)).map (append_linear_map ℚ e) := transform_subobject_le_lie ⟨a.1, by
    rintro _ ⟨p, u, rfl⟩ _ ⟨q, v, rfl⟩
    exact ⟨(_, _), ⟨(L.small_range_sequence_of_det b).2.1 _ u.1 _ v.1, (L.small_range_sequence_of_det c).2.1 _ u.2 _ v.2⟩, (ad_pair_apply h _ _ _ _).symm⟩,
    L.mem_real_span_of_rational_duals.2 fun φ => ⟨(_, _), ⟨L.mem_real_span_of_rational_duals.1 (L.small_range_sequence_of_det b).2.2 φ, L.mem_real_span_of_rational_duals.1 (L.small_range_sequence_of_det c).2.2 φ⟩, (linear_map_transfer φ).symm⟩⟩
  have k' : ∀ s t, bound_succ_of_transfer e s t ∈ E.subobject_of_weighted_submodule (bound_succ_of_transfer e x y) → s ∈ D.subobject_of_weighted_submodule x ∧ t ∈ D'.subobject_of_weighted_submodule y := fun s t u =>
    let ⟨_, v, w⟩ := k u; let ⟨tez_100, twm_100⟩ := (pair_eq_pair_iff_1 _ _ _ _).1 w; ⟨tez_100 ▸ v.1, twm_100 ▸ v.2⟩
  exact (paired_quadratic_form_add h (L.small_range_sequence_of_det a.1)).le.trans (add_le_add (sandwiched_adjoint_mem fun s u => (mem_place_image_iff.1 u).elim fun t w => (k' s t w).1)
    (sandwiched_adjoint_mem fun t u => ⟨transform_subobject_le_lie a u, (k' 0 t u).2⟩))

variable {Γ : Subgroup (matrix_transformation_group D.n)} {Γ' : Subgroup (matrix_transformation_group D'.n)} {Δ : Subgroup (matrix_transformation_group E.n)} (v : RationalMatrixAlgebraConditions)
include v
theorem level_three_submodule_compatibility : subgroup_correspondence e (D.norm_kronecker_eq_mul 3) (D'.norm_kronecker_eq_mul 3) (E.norm_kronecker_eq_mul 3) := mem_block_group_iff h v.lv dvd_rfl
theorem exists_compatible_arithmetic_subgroup (a : is_arithmetic_subgroup D.L D.y₀ Γ) (a' : is_arithmetic_subgroup D'.L D'.y₀ Γ') : ∃ Δ, subgroup_correspondence e Γ Γ' Δ ∧ is_arithmetic_subgroup E.L E.y₀ Δ := by
  obtain ⟨a, T, t, b⟩ := a
  obtain ⟨a', T', t', b'⟩ := a'
  obtain ⟨-, R, r, c⟩ := exists_uniform_integral_span_bound v.lv ((v.reindex_sigma_of_admissible E).1 3 three_pos)
  refine ⟨(Γ.prod Γ').map (product_matrix_hom e), fun γ => ⟨fun ⟨p, u, k⟩ => ⟨_, u.1, _, u.2, k.symm⟩, fun ⟨α, u, β, w, k⟩ =>
    ⟨(α, β), ⟨u, w⟩, k.symm⟩⟩, fun _ ⟨p, u, k⟩ => k ▸ (real_block_matrix_condition_iff h _ _).2 ⟨a _ u.1, a' _ u.2⟩, _,
    r.image2 (fun s p => s * product_matrix_hom e p) (t.prod t'), fun γ g => ?_⟩
  obtain ⟨s, u, k⟩ := c γ g
  obtain ⟨α, m, β, m', k⟩ := (level_three_submodule_compatibility h v _).1 k
  obtain ⟨i, w, l⟩ := b α (algebraic_adjoin_of_dimension_gap v.lv m)
  obtain ⟨i', w', l'⟩ := b' β (algebraic_adjoin_of_dimension_gap v.lv m')
  refine ⟨_, ⟨s, u, (i, i'), ⟨w, w'⟩, rfl⟩, (i, i')⁻¹ * (α, β), ⟨l, l'⟩, ?_⟩
  rw [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, k]
  rfl

variable {𝓕 : Set (complex_coordinate_condition D.n ℝ → ℂ)} {𝓕' : Set (complex_coordinate_condition D'.n ℝ → ℂ)} {𝓖 : Set (complex_coordinate_condition E.n ℝ → ℂ)} (g : subgroup_correspondence e Γ Γ' Δ)
  (a : Ari_100 D Γ 𝓕) (a' : Ari_100 D' Γ' 𝓕') (b : Ari_100 E Δ 𝓖) {W : Set (complex_coordinate_condition E.n ℝ)} {Z : Set (complex_coordinate_condition D.n ℝ)} {V : Set (complex_coordinate_condition D'.n ℝ)}
include g a' b
theorem closed_fiber_of_closed (w : SiegelGeometry.F.Closed_1 E.X 𝓖 W) (u : x ∈ D.X) : SiegelGeometry.F.Closed_1 D'.X 𝓕' (height_estimate_of_quartic_duplication e x W) := by
  obtain ⟨c, d⟩ := saturation_of_divisor_data.1 ((b.cl W).1 w).1
  refine (a'.cl _).2 ⟨saturation_of_divisor_data.2 ⟨fun y t => ((mem_product_domain_iff h x y).1 (c t)).2, fun y t n => ?_⟩, saturation_eq_self_iff.2 fun β m y t => ?_⟩
  · obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := d _ ((mem_product_domain_iff h x y).2 ⟨u, t⟩) n
    exact ⟨_, affine_pullback_mem_of_point h v.ch f1 u, f2, fun s k => map_ring_bifiltration_exp_mul_exp _ k⟩
  · have := b.exi_104 w ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) t
    rwa [arithmetic_action_block_sum, one_matrix_action] at this
theorem addition_formula_derivatives (s : dyadic_derivation_condition E.L E.y₀ Δ W) (f : SiegelGeometry.F.matrix_domain_condition D'.X 𝓕' V) (l : V ⊆ height_estimate_of_quartic_duplication e x W) (u : y ∈ V) :
    ∃ G, E.SmallRangeSequence G (bound_succ_of_transfer e x y) ∧ W = mem_of_iterate_smul_relation Δ (E.analytic_sequence_of_auxiliary_hypotheses G (bound_succ_of_transfer e x y)) ∧ V ⊆ mem_of_iterate_smul_relation Γ' (D'.analytic_sequence_of_auxiliary_hypotheses (exists_bounded_integer_kernel_generators e G) y) := by
  obtain ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, z⟩ := a'.gen V f _ ((to_countable {G | ∃ t, E.SmallRangeSequence G (bound_succ_of_transfer e x t) ∧
    W = mem_of_iterate_smul_relation Δ (E.analytic_sequence_of_auxiliary_hypotheses G (bound_succ_of_transfer e x t))}).image fun G => mem_of_iterate_smul_relation Γ' (height_estimate_of_quartic_duplication e x (exists_uniform_specialization_bounds E.L E.y₀ G))) (by
      rintro _ ⟨G, ⟨t, m, -⟩, rfl⟩
      simp only [(small_range_sequence_spec m).2, (auxiliary_kernel_bound h m).2]
      exact (a'.affine_lie_morphism_of_torsion_fixed _ _ (auxiliary_kernel_bound h m).1).1.1) fun t w =>
    let ⟨G, m, k⟩ := b.local_fields_at_chart_center v s (l w); ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, subset_group_saturation _ _ ⟨m.1, m.2.2⟩⟩
  obtain ⟨β, i, r, w, rfl⟩ := z u
  have j := (g _).2 ⟨1, one_mem _, β, i, rfl⟩
  obtain ⟨G', c, d⟩ := specialization_bounds_eq v.lv (b.g1 j) m.2.1
  have o : ∀ r, bound_succ_of_transfer e x r ∈ exists_uniform_specialization_bounds E.L E.y₀ G → bound_succ_of_transfer e x (arithmeticAction_1 β r) ∈ exists_uniform_specialization_bounds E.L E.y₀ G' := fun r w =>
    d.le ⟨_, w, by rw [arithmetic_action_block_sum, one_matrix_action]⟩
  have m' : E.SmallRangeSequence G' (bound_succ_of_transfer e x (arithmeticAction_1 β r)) := ⟨(o r w).1, c, (o r w).2⟩
  refine ⟨G', m', by rw [k, ← (small_range_sequence_spec m').2, ← d, period_domain_image_eq j, (small_range_sequence_spec m).2], z.trans ?_⟩
  rw [← (auxiliary_kernel_bound h m').2, ← (small_range_sequence_spec m').2]
  exact (period_domain_image_eq i _).ge.trans (orbit_locus_mono fun _ ⟨r, w, k⟩ => k ▸ o r w)
include a
theorem closed_uniform_arithmetic_locus (z : SiegelGeometry.F.Closed_1 D.X 𝓕 Z) (w : SiegelGeometry.F.Closed_1 D'.X 𝓕' V) : SiegelGeometry.F.Closed_1 E.X 𝓖 (uniform_arithmetic_bounds e Z V) := by
  obtain ⟨c, d⟩ := saturation_of_divisor_data.1 ((a.cl Z).1 z).1
  obtain ⟨c', d'⟩ := saturation_of_divisor_data.1 ((a'.cl V).1 w).1
  refine (b.cl _).2 ⟨saturation_of_divisor_data.2 ⟨fun _ ⟨x, s, y, t, k⟩ => k ▸ (mem_product_domain_iff h x y).2 ⟨c s, c' t⟩, fun p t n => ?_⟩,
    saturation_eq_self_iff.2 fun γ m _ ⟨x, s, y, t, k⟩ => ?_⟩
  · obtain ⟨x, y, rfl⟩ := exists_split_fin_vector e p
    rcases not_and_or.1 (mt transfer_mem_product_iff.2 n) with n | n
    · obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := d x ((mem_product_domain_iff h x y).1 t).1 n
      exact ⟨_, left_coordinate_pullback_mem h v.ch f1, by rwa [transfer_inl], fun _ ⟨r, s, _, _, k⟩ => by rw [k, transfer_inl]; exact map_ring_bifiltration_exp_mul_exp r s⟩
    · obtain ⟨f, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := d' y ((mem_product_domain_iff h x y).1 t).2 n
      exact ⟨_, right_coordinate_pullback_mem h v.ch f1, by rwa [transfer_inr], fun _ ⟨_, _, r, s, k⟩ => by rw [k, transfer_inr]; exact map_ring_bifiltration_exp_mul_exp r s⟩
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    exact ⟨_, a.exi_104 z i s, _, a'.exi_104 w j t, k ▸ arithmetic_action_block_sum _ _ _ _⟩

end finite_scale_index.SeparatingPolynomialData
