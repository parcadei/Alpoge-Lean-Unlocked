import P.PadicComplexRealization_M34963
import P.FgAdjoinAndIsTranscendenceBasis_M72879
import P.TangentMinorCrossIdentity_M02029

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A Module Submodule
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {L : IntegralLieBracket n} {Z Z' Z'' : RootCorootAxioms n} {W : Submodule ℂ (complex_coordinate_condition n ℂ)}
theorem span_le_of_generators_mem (h : ∀ a ∈ Z, block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) ∈ W) : exists_uniform_bound_of_small_sq_integral Z ≤ W := span_le.2 (by
  rintro _ ⟨a, m, rfl⟩
  exact (congrArg (· ∈ W) (funext fun i => Complex.ofReal_ratCast (a i))).mp (h a m))
theorem mem_extension_iff {a : complex_coordinate_condition n ℚ} : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a) ∈ exists_uniform_bound_of_small_sq_integral Z ↔ a ∈ Z := root_coordinate_mem.trans mem_residue_set_iff
theorem block_pairing_identity (a b : complex_coordinate_condition n ℚ) : block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (ad L ℚ a *ᵥ b)) = B L (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field b)) := by rw [← real_ad_rat, coordinates_ad_mul_vec]
theorem ad_mem_of_mem_span (h : ∀ a ∈ Z, ∀ b ∈ Z', ad L ℚ a *ᵥ b ∈ Z'') : ∀ a ∈ exists_uniform_bound_of_small_sq_integral Z, ∀ b ∈ exists_uniform_bound_of_small_sq_integral Z', B L a b ∈ exists_uniform_bound_of_small_sq_integral Z'' := fun _ m =>
  mem_bilinear_preimage_iff.1 (span_le_of_generators_mem (W := trdeg_of_independent_coordinate_polynomials L (exists_uniform_bound_of_small_sq_integral Z') (exists_uniform_bound_of_small_sq_integral Z'')) (fun a u => mem_bilinear_preimage_iff.2 fun _ v => span_le_of_generators_mem (W := (exists_uniform_bound_of_small_sq_integral Z'').comap (B L _))
    (fun b w => show B L _ _ ∈ _ from block_pairing_identity (L := L) a b ▸ mem_extension_iff.2 (h a u b w)) v) m)
theorem complexification_preserves_dimension : finrank ℂ (exists_uniform_bound_of_small_sq_integral Z) = finrank ℚ Z := by
  have b := finBasis ℚ Z
  have i : LinearIndependent ℂ fun k => algebraMap ℚ ℂ ∘ (b k).1 :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' Z.subtype Z.ker_subtype)
  rw [show exists_uniform_bound_of_small_sq_integral Z = span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1) from le_antisymm (span_le.2 ?_)
    (span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, (b k).2, rfl⟩)), finrank_span_eq_card i, Fintype.card_fin]
  rintro _ ⟨a, m, rfl⟩
  exact (b.span_eq.ge.trans ((span_le (p := ((span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1)).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℂ).compLeft _ ∘ₗ Z.subtype))).2 (by rintro _ ⟨k, rfl⟩; exact subset_span ⟨k, rfl⟩))) (mem_top (x := ⟨a, m⟩))
section
variable {H : WeightedLieBasis n l} {s op m ν h} (r : WeightedAutomorphyData H s op m ν h)
variable (s op h) in
def pro_100 : s ⊕ s ⊕ s → complex_coordinate_condition n ℂ := Sum.elim (h ·) (Sum.elim (antilinear_part_eq ·) (antilinear_part_eq <| op ·))
theorem scale_separation_exp_le (k : ∀ i, pro_100 s op h i ∈ W) : span ℂ (Set.range (pro_100 s op h)) ≤ W := span_le.2 (Set.range_subset_iff.2 k)
theorem mem_add_subgroup_of_eq {x y} (e : x = y) (m : y ∈ W) : x ∈ W := e ▸ m
theorem stabilizer_fixes_basis (σ : InvariantTensorStabilizer) (a : Fin n) : S σ (antilinear_part_eq a) = antilinear_part_eq a :=
  funext fun i => (Pi.apply_single (fun _ => σ) (fun _ => map_zero σ) _ _ _).trans (by rw [map_one])
theorem projection_vanishes_on_nonzero_weights {a o} (e : H.wt a ≠ 0) : exists_bounded_projective_scaling H o (antilinear_part_eq a) = 0 := by
  rw [adjoint_chart_relation, coeff_derivative_recurrence]
  exact Int.cast_eq_zero.2 (by_contra fun z => e (add_eq_right.1 (H.transfer_invariant_valuation_predicate _ _ _ z).symm))
include r
theorem WeightedAutomorphyData.algebraic_independent_of_adjoin_eq_top : LinearIndependent ℂ (pro_100 s op h) := by
  have c := fun o : s => r.homogeneous_triple_comparison o (r.definable_coordinate_bounds o o.2)
  have d : ∀ o o' : s, op o ≠ o' := fun o o' e => by
    have := e ▸ (c o).deriv_eq_sub_base_value
    by_cases f : o'.1 = o
    · rw [f, (c o).two] at this; omega
    · rw [r.dot_singleton_coordinate o'.2 o.2 f] at this; omega
  refine .of_pairwise_dual_eq_zero_one _ (Sum.elim ((2 : ℂ)⁻¹ • exists_bounded_projective_scaling H ·) (Sum.elim (fun o => .proj o.1) fun o => .proj (op o))) ?_ ?_
  · rintro (o | o | o) (o' | o' | o') e
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (((r.co _).2 _).trans (Int.cast_eq_zero.2 (r.dot_singleton_coordinate o.2 o'.2 fun f => e (by rw [Subtype.ext f]))))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (projection_vanishes_on_nonzero_weights (r.definable_coordinate_bounds _ o'.2))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (projection_vanishes_on_nonzero_weights (c o').coroot_bracket_basis)
    · exact (r.co _).1 _ (r.definable_coordinate_bounds _ o.2)
    · exact Pi.single_eq_of_ne (fun f => e (by rw [Subtype.ext f])) _
    · exact Pi.single_eq_of_ne (d o' o).symm _
    · exact (r.co _).1 _ (c o).coroot_bracket_basis
    · exact Pi.single_eq_of_ne (d o o') _
    · exact Pi.single_eq_of_ne (fun f => e (by
        rw [Subtype.ext (H.one _ _ (add_right_cancel ((f ▸ (c o).adj_100).trans (c o').adj_100.symm)) (r.definable_coordinate_bounds _ o.2))])) _
  · rintro (o | o | o)
    · exact (congrArg ((2 : ℂ)⁻¹ * ·) ((r.co _).2 _)).trans (by rw [(c o).two]; norm_num)
    all_goals exact Pi.single_eq_same _ _
theorem WeightedAutomorphyData.exists_spanning_field_generators {x} (u : x ∈ hypersurface_complexity_bound_1 H) : ∀ y ∈ span ℂ (Set.range (pro_100 s op h)), B H.L x y ∈ span ℂ (Set.range (pro_100 s op h)) :=
  fun _ v => mem_comap.1 (scale_separation_exp_le (by
    rintro (o | o | o)
    · exact mem_comap.2 (mem_add_subgroup_of_eq (pairing_eq_zero_of_mem r.σ u (r.co _).1) (zero_mem _))
    · exact mem_comap.2 (mem_add_subgroup_of_eq (hypersurface_scaling_eq u _) (smul_mem _ _ (subset_span ⟨.inr (.inl o), rfl⟩)))
    · exact mem_comap.2 (mem_add_subgroup_of_eq (hypersurface_scaling_eq u _) (smul_mem _ _ (subset_span ⟨.inr (.inr o), rfl⟩)))) v)
theorem WeightedAutomorphyData.fg_adjoin_and_is_transcendence_basis : Lie.Sub H.L (span ℂ (Set.range (pro_100 s op h))) := fun _ u => mem_bilinear_preimage_iff.1 (scale_separation_exp_le (by
  have k : ∀ (o : s) (a : Fin n), a = o ∨ a = op o → antilinear_part_eq a ∈ span ℂ (Set.range (pro_100 s op h)) →
      antilinear_part_eq a ∈ trdeg_of_independent_coordinate_polynomials H.L (span ℂ (Set.range (pro_100 s op h))) (span ℂ (Set.range (pro_100 s op h))) := fun o a e v =>
    mem_bilinear_preimage_iff.2 fun _ w => mem_comap.1 (scale_separation_exp_le (by
      have g := smul_mem _ ((m o : ℂ) / 2) (subset_span (R := ℂ) (s := Set.range (pro_100 s op h)) ⟨.inl o, rfl⟩)
      have z : ∀ {y}, y = 0 → y ∈ span ℂ (Set.range (pro_100 s op h)) := fun y => y ▸ zero_mem _
      rintro (o' | o' | o')
      · exact (congrArg (· ∈ _) (prod_linear_combinations_eq_det_smul _ _)).mpr (neg_mem (r.exists_spanning_field_generators (r.co _).1 _ v))
      all_goals
        by_cases f : o.1 = o'
        swap
        · first | exact z (r.ad_mul_vec_eq_inclusion_mul_ad_mul_projection o.2 o'.2 f e).2.1 | exact z (r.ad_mul_vec_eq_inclusion_mul_ad_mul_projection o.2 o'.2 f e).2.2
        obtain rfl := Subtype.ext f
        rcases e with rfl | rfl <;> first
          | exact z (fderiv_chart_comp_symm _)
          | exact (congrArg (· ∈ _) (r.lie_generators_eq_smul o.2)).mpr g
          | exact (congrArg (· ∈ _) ((prod_linear_combinations_eq_det_smul _ _).trans (congrArg (-·) (r.lie_generators_eq_smul o.2)))).mpr (neg_mem g)) w)
  rintro (o | o | o)
  exacts [mem_bilinear_preimage_iff.2 (r.exists_spanning_field_generators (r.co _).1), k o _ (.inl rfl) (subset_span ⟨.inr (.inl o), rfl⟩),
    k o _ (.inr rfl) (subset_span ⟨.inr (.inr o), rfl⟩)]) u)
theorem WeightedAutomorphyData.exi_111 : finrank ℂ (span ℂ (Set.range (pro_100 s op h))) = 3 * finrank ℂ ↥(span ℂ (Set.range (pro_100 s op h)) ⊓ hypersurface_complexity_bound_1 H) := by
  obtain ⟨π, p1, p0⟩ : ∃ π : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ, (∀ x ∈ hypersurface_complexity_bound_1 H, π x = x) ∧ ∀ a, H.wt a ≠ 0 → π (antilinear_part_eq a) = 0 :=
    ⟨(diagonal fun i => if H.wt i = 0 then (1 : ℂ) else 0).mulVecLin, fun x u => funext fun i => by
      rw [mulVecLin_apply, mulVec_diagonal]
      split_ifs with e
      exacts [one_mul _, (zero_mul _).trans (u i e).symm], fun a e => by
      rw [mulVecLin_apply, diagonal_mulVec_single, if_neg e, zero_mul, Pi.single_zero]⟩
  rw [show span ℂ (Set.range (pro_100 s op h)) ⊓ hypersurface_complexity_bound_1 H = span ℂ (Set.range (pro_100 s op h ∘ .inl)) from le_antisymm
    (fun x u => (congrArg (· ∈ _) (p1 x (mem_inf.1 u).2)).mp (mem_comap.1 (scale_separation_exp_le ?_ (mem_inf.1 u).1))) (span_le.2 (by
      rintro _ ⟨o, rfl⟩; exact ⟨subset_span ⟨_, rfl⟩, (r.co _).1⟩)), finrank_span_eq_card r.algebraic_independent_of_adjoin_eq_top,
    finrank_span_eq_card (r.algebraic_independent_of_adjoin_eq_top.comp _ Sum.inl_injective), Fintype.card_sum, Fintype.card_sum]
  · omega
  rintro (o | o | o)
  · exact mem_comap.2 (mem_add_subgroup_of_eq (p1 _ (r.co _).1) (subset_span ⟨o, rfl⟩))
  · exact mem_comap.2 (mem_add_subgroup_of_eq (p0 _ (r.definable_coordinate_bounds _ o.2)) (zero_mem _))
  · exact mem_comap.2 (mem_add_subgroup_of_eq (p0 _ (r.homogeneous_triple_comparison _ (r.definable_coordinate_bounds _ o.2)).coroot_bracket_basis) (zero_mem _))
end
theorem submodule_condition_of_height_bound (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) : prime_matrix_condition_30 := fun D 𝔱 l H P s op m ν h h_loc_18639 M r w not_countable_image_ball permuted_coordinate_valuation_gap => by
  have u := (isUnit_iff_isUnit_det _).1 M.un
  have pi : ∀ x, P *ᵥ P⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have inj : Function.Injective P.mulVecLin := mulVec_injective_iff_isUnit.2 M.un
  have exists_integral_commutator_expansion : ∀ x y, B D.L (P *ᵥ x) (P *ᵥ y) = P *ᵥ B H.L x y := fun x y => by rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec, mulVec_mulVec, M.hm]
  have sg : ∀ (σ : InvariantTensorStabilizer) a, (P⁻¹ * P.map σ) a h_loc_18639 ≠ 0 → S σ (P *ᵥ antilinear_part_eq h_loc_18639) = (P⁻¹ * P.map σ) a h_loc_18639 • P *ᵥ antilinear_part_eq a := fun σ a e => by
    rw [← mulVec_smul, ← (M.sj σ).homogeneous_gradient_estimate e ((M.sj σ).weight_ne_zero_of_entry_ne_zero e w), ← mulVec_mulVec, pi, apply_mul_vec, stabilizer_fixes_basis]
  obtain ⟨V, hV⟩ : ∃ V, V = (span ℂ (Set.range (pro_100 s op h))).map P.mulVecLin := ⟨_, rfl⟩
  have sub : Lie.Sub D.L V := by
    rw [hV]
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, r.fg_adjoin_and_is_transcendence_basis x a y b, (exists_integral_commutator_expansion x y).symm⟩
  have exists_spanning_field_generators : ∀ x ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∀ y ∈ V, B D.L x y ∈ V := fun x a => by
    rw [hV, ← pi x]
    rintro _ ⟨y, b, rfl⟩
    exact ⟨_, r.exists_spanning_field_generators ((M.operator_relations_of_anticommutation _).1 ((pi x).symm ▸ a)) y b, (exists_integral_commutator_expansion _ y).symm⟩
  have v0 : P *ᵥ antilinear_part_eq h_loc_18639 ≠ 0 := fun z => not_countable_image_ball (by rw [z, map_zero])
  have mem : ∀ σ, S σ (P *ᵥ antilinear_part_eq h_loc_18639) ∈ V := fun σ => by
    obtain ⟨a, e⟩ : ∃ a, (P⁻¹ * P.map σ) a h_loc_18639 ≠ 0 := by
      by_contra! z
      refine stabilizer_map_ne_zero (σ := σ) v0 ?_
      rw [apply_mul_vec, stabilizer_fixes_basis, ← pi (_ *ᵥ _), mulVec_mulVec _ P⁻¹, mulVec_single_one, show (P⁻¹ * P.map σ).col h_loc_18639 = 0 from funext z, mulVec_zero]
    rw [sg σ a e, hV]
    obtain ⟨o, k, rfl | rfl⟩ := (permuted_coordinate_valuation_gap a).2 ⟨σ, e⟩
    exacts [smul_mem _ _ ⟨_, subset_span ⟨.inr (.inl ⟨_, k⟩), rfl⟩, rfl⟩, smul_mem _ _ ⟨_, subset_span ⟨.inr (.inr ⟨_, k⟩), rfl⟩, rfl⟩]
  have min : ∀ W, Lie.Sub D.L W → (∀ σ, S σ (P *ᵥ antilinear_part_eq h_loc_18639) ∈ W) → V ≤ W := fun W a b => by
    have k : ∀ o ∈ s, ∀ c, c = o ∨ c = op o → P *ᵥ antilinear_part_eq c ∈ W := fun o i c e =>
      let ⟨σ, f⟩ := (permuted_coordinate_valuation_gap c).1 ⟨o, i, e⟩; (W.smul_mem_iff f).1 (sg σ c f ▸ b σ)
    rw [hV, map_le_iff_le_comap, span_le]
    rintro _ ⟨o | o | o, rfl⟩
    · refine (W.smul_mem_iff (r.local_matrix_mul_vec_mem o.2)).1 ((congrArg (· ∈ W) ?_).mp (a _ (k _ o.2 _ (.inl rfl)) _ (k _ o.2 _ (.inr rfl))))
      exact (exists_integral_commutator_expansion _ _).trans (by rw [r.lie_generators_eq_smul o.2, mulVec_smul]; rfl)
    exacts [k _ o.2 _ (.inl rfl), k _ o.2 _ (.inr rfl)]
  obtain ⟨T, hT⟩ := van_200 a2 fun σ => min (V.comap (S σ)) (lie_sub_comap sub σ) fun ρ => mem (ρ.trans σ)
  have frame_residual : block_mem_lie_algebra_iff D.y₀ ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := root_coordinate_mem.2 M.exi_138.1.2.2
  have le : ∀ Z, D.Sub Z → P *ᵥ antilinear_part_eq h_loc_18639 ∈ exists_uniform_bound_of_small_sq_integral Z → T ≤ Z := fun Z a b x c =>
    mem_extension_iff.1 (min _ (ad_mem_of_mem_span a) (fun σ => stabilizer_maps_root_space σ _ b) (hT ▸ mem_extension_iff.2 c))
  have im : ∀ Z (W : Submodule ℂ _), P *ᵥ antilinear_part_eq h_loc_18639 ∈ exists_uniform_bound_of_small_sq_integral Z → (∀ x ∈ Z, block_mem_lie_algebra_iff (ad D.L ℝ D.y₀ *ᵥ cartier_operator_of_perfect_field x) ∈ W) → P *ᵥ antilinear_part_eq h_loc_18639 ∈ W := fun Z W a b => by
    have c : B D.L (block_mem_lie_algebra_iff D.y₀) (P *ᵥ antilinear_part_eq h_loc_18639) ∈ W := span_le_of_generators_mem (W := W.comap (B D.L _)) (fun x i => show B D.L _ _ ∈ W from coordinates_ad_mul_vec (L := D.L) _ _ ▸ b x i) a
    rw [← pi (block_mem_lie_algebra_iff D.y₀), exists_integral_commutator_expansion, hypersurface_scaling_eq ((M.operator_relations_of_anticommutation _).1 ((pi _).symm ▸ frame_residual)), mulVec_smul] at c not_countable_image_ball
    exact (W.smul_mem_iff (left_ne_zero_of_smul not_countable_image_ball)).1 c
  have n1 : ∀ x ∈ T, ad D.L ℝ D.y₀ *ᵥ cartier_operator_of_perfect_field x ∈ derivation_residue_set T := fun x a => root_coordinate_mem.1 (by rw [coordinates_ad_mul_vec, hT]; exact exists_spanning_field_generators _ frame_residual _ (hT ▸ mem_extension_iff.2 a))
  refine ⟨T, ⟨⟨⟨M.exi_138.1.1, fun x a y b => mem_extension_iff.1 (by rw [block_pairing_identity, hT]; exact sub _ (hT ▸ mem_extension_iff.2 a) _ (hT ▸ mem_extension_iff.2 b)), n1⟩,
    fun Z a b => le Z a (im T _ (hT ▸ mem (.refl ℂ)) fun x i => root_coordinate_mem.2 (b ⟨n1 x i, _, rfl⟩))⟩,
    fun x a y b => mem_extension_iff.1 (by rw [block_pairing_identity, hT]; exact exists_spanning_field_generators _ (mem_extension_iff.2 a) _ (hT ▸ mem_extension_iff.2 b)), ?_, ?_⟩, ?_⟩
  · rw [← complexification_preserves_dimension, ← complexification_preserves_dimension, map_inf_eq_inf, hT, show exists_uniform_bound_of_small_sq_integral 𝔱 = (hypersurface_complexity_bound_1 H).map P.mulVecLin from Submodule.ext fun x =>
      ⟨fun a => ⟨_, (M.operator_relations_of_anticommutation _).1 ((pi x).symm ▸ a), pi x⟩, fun ⟨y, a, b⟩ => b ▸ (M.operator_relations_of_anticommutation y).2 a⟩, hV, ← Submodule.map_inf _ inj,
      ← (equivMapOfInjective _ inj _).finrank_eq, ← (equivMapOfInjective _ inj _).finrank_eq, r.exi_111]
  · obtain ⟨Z, z, y, a, b⟩ : ∃ Z, integral_matrix_polynomial_bound.root_coroot_compatibility D.y₀ 𝔱 Z ∧ ∃ y ∈ derivation_residue_set Z, (P⁻¹ *ᵥ block_mem_lie_algebra_iff y) h_loc_18639 ≠ 0 := by
      by_contra! z
      have := im ⊤ (LinearMap.ker (LinearMap.proj h_loc_18639 ∘ₗ P⁻¹.mulVecLin)) (mem_cell_iff_scaled_bounds.2 fun _ => trivial) fun x _ =>
        M.exi_138.2.2.trans (iSup₂_le (a := ((LinearMap.ker (LinearMap.proj h_loc_18639 ∘ₗ P⁻¹.mulVecLin)).restrictScalars ℝ).comap
          ((Algebra.linearMap ℝ ℂ).compLeft _)) z) ⟨_, rfl⟩
      replace this : (P⁻¹ *ᵥ P *ᵥ antilinear_part_eq h_loc_18639) h_loc_18639 = 0 := this
      rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
      simp at this
    exact fun x c => z.2.2.2 x (le Z z.1.1.2.1 (basis_mem_of_invariant_subspace M.σ (W := (exists_uniform_bound_of_small_sq_integral Z).comap P.mulVecLin) (fun g i v j =>
      show P *ᵥ _ ∈ exists_uniform_bound_of_small_sq_integral Z from exists_integral_commutator_expansion g v ▸ ad_mem_of_mem_span z.2.1 _ ((M.operator_relations_of_anticommutation g).2 i) _ j) (show P *ᵥ _ ∈ exists_uniform_bound_of_small_sq_integral Z from (pi _).symm ▸ root_coordinate_mem.2 a) b w) c)
  rw [hT, hV, map_span]
  refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨o | o | o, rfl⟩, rfl⟩
    exacts [⟨_, o.2, .inl rfl⟩, ⟨_, o.2, .inr (.inl rfl)⟩, ⟨_, o.2, .inr (.inr rfl)⟩]
  · rintro ⟨o, k, rfl | rfl | rfl⟩
    exacts [⟨_, ⟨.inl ⟨o, k⟩, rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inl ⟨o, k⟩), rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inr ⟨o, k⟩), rfl⟩, rfl⟩]

end finite_scale_index.period_coordinate_list.MatrixModules
