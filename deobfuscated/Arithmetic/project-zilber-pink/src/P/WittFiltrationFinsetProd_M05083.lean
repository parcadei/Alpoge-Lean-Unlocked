import P.FirstFactorRelationOfProduct_M84396
import P.CoordinateMapMulVec_M48485
import P.MapExpSubOfIntertwines_M53171
import P.SemilinearDegreeTransfer_M63646
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArithmeticMatrix.coordinate_algebra_analytic_independence
open finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.int_102 finite_scale_index.L finite_scale_index.IsHypersurfacePresentation Matrix Module
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (FilteredMatrixExpansion)
variable {D D' E : IsHypersurfacePresentation} {σ : ℂ ≃+* ℂ} {T : CompatibleLevelSystem D} {T' : CompatibleLevelSystem D'} {P : CompatibleLevelSystem E}

theorem galois_compatibility_of_surjective_hom (y : FiberAnalyticHypotheses) {α : InvolutionPreservingRepresentation D'.n D.n ℚ} {p p' q u v} (pa : Pair T T') (h : D.Hom D' α)
    (on : ∀ x ∈ D'.X, ∃ z ∈ D.X, exists_positive_trace_ratio α *ᵥ z = x) (exists_injective_matrix_extension : Function.Surjective α.mulVecLin) (m : T.GaloisLevelCompatibility σ p p' u)
    (m' : T'.GaloisLevelCompatibility σ (exists_positive_trace_ratio α *ᵥ p) q v) : ∃ β, D.Hom D' β ∧ rational_matrix_bound_base v * map_mod_principal α = map_mod_principal β * rational_matrix_bound_base u ∧ q = exists_positive_trace_ratio β *ᵥ p' := by
  obtain ⟨U, c, c', t⟩ := (y.weighted_monomial_mem D).1
  have hd : ∀ a ∈ D.exists_common_valuation_denominator U, ∀ x ∈ D'.X, centralizes_rational_vector D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := on x q
    exact centralizes_map h.1 ((c' a).1 p z s)
  obtain ⟨β, lie_hom_of_commutator, rk, li, -, z, r⟩ := exists_quartic_duplication_matrix y.m0 y.conjugate_witt_matrix_relation MatrixNorm_1.analytic_polynomial_bound_condition_holds y.graph pa h m m' c c' t fun a p => ⟨_, projective_chart_of_centralizes m' (hd a p)⟩
  obtain ⟨-, a', -, eventually_one_le_weighted_norm_sq, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, commuting_span_involution_bound, -⟩ := T'.wf _ _ _ _ m'
  have h_subset_138 : Function.Surjective β.mulVecLin := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (rk.trans (by
    rw [Matrix.rank, LinearMap.range_eq_top.2 exists_injective_matrix_extension, finrank_top])))
  have e : q = exists_positive_trace_ratio β *ᵥ p' := sub_eq_zero.1 (eq_zero_of_ad_eq_zero D'.mem (exists_endomorphism_of_transcendence_basis fun s x => by
    rw [show _ *ᵥ x = 0 from ad_mem_of_mem_derivation_residue (W := ⊥) (fun x _ => ?_) x mem_derivation_residue_set_top, zero_mulVec]
    obtain ⟨x, rfl⟩ := h_subset_138 x
    obtain ⟨a, p, b, n, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have g : α *ᵥ b = β *ᵥ b := modulus_inj (by
      rw [← (mul_vec_skew_adjoint_eq commuting_span_involution_bound).1 (projective_chart_of_centralizes m' (hd b n)), ← skew_adjoint_equivariant, mulVec_mulVec, (scaled_compatibility_iff_intertwines eventually_one_le_weighted_norm_sq commuting_span_involution_bound).1 li, ← mulVec_mulVec,
        (mul_vec_skew_adjoint_eq eventually_one_le_weighted_norm_sq).1 (projective_chart_of_centralizes m ((c' b).1 n)), skew_adjoint_equivariant])
    rw [mulVecLin_apply, mulVec_add, perfect_field_map_add, mulVec_add, show _ *ᵥ cartier_operator_of_perfect_field _ = 0 from z a p, ad_sub_1,
      sub_mulVec, show _ *ᵥ cartier_operator_of_perfect_field _ = 0 from centralizes_map lie_hom_of_commutator ((c' b).1 n p' a'), ← g, show _ *ᵥ cartier_operator_of_perfect_field _ = 0 from hd b n q b', sub_zero,
      add_zero]
    exact zero_mem _))
  exact ⟨β, (r e).1, (scaled_compatibility_iff_intertwines eventually_one_le_weighted_norm_sq commuting_span_involution_bound).1 li, e⟩

section
variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ} (f : Fin m → Fin n)
theorem representation_ext_mul_vec {A B : InvolutionPreservingRepresentation m n R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := Matrix.toLin'.injective (LinearMap.ext h)
def complexity_select_option : InvolutionPreservingRepresentation m n ℚ := Matrix.of fun i j => if f i = j then 1 else 0
theorem map_selection_mul_vec (φ : ℚ →+* S) (z : complex_coordinate_condition n S) : (complexity_select_option f).map φ *ᵥ z = z ∘ f := funext fun i => by
  simp [complexity_select_option, mulVec, dotProduct, apply_ite φ, -eq_ratCast]
end

theorem proj_comp_smul_add (y : FiberAnalyticHypotheses) (f : Fin D.n → Fin E.n) {p p' q u v} (pa : Pair P T)
    (hb : ∀ x z, (ad E.L ℚ x *ᵥ z) ∘ f = ad D.L ℚ (x ∘ f) *ᵥ (z ∘ f)) (hX : ∀ z ∈ E.X, z ∘ f ∈ D.X)
    (on : ∀ x ∈ D.X, ∃ z ∈ E.X, z ∘ f = x) (exists_injective_matrix_extension : ∀ x : complex_coordinate_condition D.n ℚ, ∃ z, z ∘ f = x) (m : P.GaloisLevelCompatibility σ p p' u)
    (m' : T.GaloisLevelCompatibility σ (p ∘ f) q v) : ∃ β, E.Hom D β ∧ (∀ z, rational_matrix_bound_base v *ᵥ (z ∘ f) = map_mod_principal β *ᵥ rational_matrix_bound_base u *ᵥ z) ∧ q = exists_positive_trace_ratio β *ᵥ p' := by
  have e1 : ∀ z, complexity_select_option f *ᵥ z = z ∘ f := map_selection_mul_vec f (RingHom.id ℚ)
  have e2 : ∀ z, exists_positive_trace_ratio (complexity_select_option f) *ᵥ z = z ∘ f := map_selection_mul_vec f (Rat.castHom ℝ)
  have spe_100 : ∀ z, map_mod_principal (complexity_select_option f) *ᵥ z = z ∘ f := map_selection_mul_vec f (algebraMap ℚ period_map_absolute_value_bound)
  obtain ⟨β, a, b, c⟩ := galois_compatibility_of_surjective_hom y (α := complexity_select_option f) pa ⟨fun x => representation_ext_mul_vec fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e1, e1, e1, hb], fun z h => (e2 z).symm ▸ hX z h⟩
    (fun x h => (on x h).imp fun z k => ⟨k.1, (e2 z).trans k.2⟩) (fun x => (exists_injective_matrix_extension x).imp fun z k => (e1 z).trans k) m
    ((e2 p).symm ▸ m')
  exact ⟨β, a, fun z => by rw [← spe_100, mulVec_mulVec, b, mulVec_mulVec], c⟩

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem frame_comp_inl {α : Type} (x : complex_coordinate_condition D.n α) (x' : complex_coordinate_condition D'.n α) : (thi_100 e x x' ∘ fun a => e (.inl a)) = x := funext frame_matrix_inl
theorem frame_comp_inr {α : Type} (x : complex_coordinate_condition D.n α) (x' : complex_coordinate_condition D'.n α) : (thi_100 e x x' ∘ fun a => e (.inr a)) = x' := funext frame_right_apply
theorem exists_basis_with_denominators (A : InvolutionPreservingRepresentation D.n E.n ℚ) (B : InvolutionPreservingRepresentation D'.n E.n ℚ) : ∃ C : transform_compatible E.n ℚ, ∀ (S : Type) [CommRing S] (φ : ℚ → S) z,
    C.map φ *ᵥ z = thi_100 e (A.map φ *ᵥ z) (B.map φ *ᵥ z) :=
  ⟨Matrix.of (thi_100 e (R := complex_coordinate_condition E.n ℚ) A B), fun S _ φ z => funext fun i => by
    show (fun j => φ (thi_100 e (R := complex_coordinate_condition E.n ℚ) A B i j)) ⬝ᵥ z = _
    obtain ⟨a | a, rfl⟩ := e.surjective i
    · exact (congrArg (fun t : complex_coordinate_condition E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (frame_matrix_inl a)).trans (frame_matrix_inl (e := e) (x := A.map φ *ᵥ z) a).symm
    · exact (congrArg (fun t : complex_coordinate_condition E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (frame_right_apply a)).trans (frame_right_apply (e := e) (x' := B.map φ *ᵥ z) a).symm⟩

theorem witt_filtration_finset_prod (y : FiberAnalyticHypotheses) (h : analytic_polynomial_principle e) (pa : Pair P T) (pa' : Pair P T') {a a' v b b' v' z u} (m : T.GaloisLevelCompatibility σ a a' v)
    (m' : T'.GaloisLevelCompatibility σ b b' v') (n : P.GaloisLevelCompatibility σ (thi_100 e a b) z u) : ∃ w, P.GaloisLevelCompatibility σ (thi_100 e a b) (thi_100 e a' b') w := by
  have a0 := (T.wf _ _ _ _ m).1
  have exi_122 := (T'.wf _ _ _ _ m').1
  obtain ⟨β₁, h1, l1, e1⟩ := proj_comp_smul_add y (fun a => e (.inl a)) pa (fun x z => by
      obtain ⟨c, d, rfl⟩ := exists_frame_coordinates e x
      obtain ⟨c', d', rfl⟩ := exists_frame_coordinates e z
      rw [h.1, block_diagonal_mul_vec_1, frame_comp_inl, frame_comp_inl, frame_comp_inl]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := exists_frame_coordinates e z
      rw [frame_comp_inl]; exact ((h.2.1 c d).1 k).1) (fun x k => ⟨_, (h.2.1 x b).2 ⟨k, exi_122⟩, frame_comp_inl _ _⟩) (fun x => ⟨_, frame_comp_inl x 0⟩) n
    ((frame_comp_inl a b).symm ▸ m)
  obtain ⟨β₂, h2, exists_square_decomposition_of_quartic, e2⟩ := proj_comp_smul_add y (fun a => e (.inr a)) pa' (fun x z => by
      obtain ⟨c, d, rfl⟩ := exists_frame_coordinates e x
      obtain ⟨c', d', rfl⟩ := exists_frame_coordinates e z
      rw [h.1, block_diagonal_mul_vec_1, frame_comp_inr, frame_comp_inr, frame_comp_inr]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := exists_frame_coordinates e z
      rw [frame_comp_inr]; exact ((h.2.1 c d).1 k).2) (fun x k => ⟨_, (h.2.1 a x).2 ⟨a0, k⟩, frame_comp_inr _ _⟩) (fun x => ⟨_, frame_comp_inr 0 x⟩) n
    ((frame_comp_inr a b).symm ▸ m')
  obtain ⟨β, st⟩ := exists_basis_with_denominators (e := e) β₁ β₂
  have s1 : ∀ z, β *ᵥ z = thi_100 e (β₁ *ᵥ z) (β₂ *ᵥ z) := st ℚ id
  have s2 : ∀ z, exists_positive_trace_ratio β *ᵥ z = thi_100 e (exists_positive_trace_ratio β₁ *ᵥ z) (exists_positive_trace_ratio β₂ *ᵥ z) := st ℝ _
  have mul_vec_eq_zero_of_det_ne_zero : ∀ z, map_mod_principal β *ᵥ z = thi_100 e (map_mod_principal β₁ *ᵥ z) (map_mod_principal β₂ *ᵥ z) := st period_map_absolute_value_bound _
  obtain ⟨u', w, n', -⟩ := (y.m0 E P σ _ _ u n).1
  obtain ⟨s, tez_100, -⟩ := (y.m0 D T σ _ _ v m).1
  obtain ⟨s', twm_100, -⟩ := (y.m0 D' T' σ _ _ v' m').1
  have valuation_det_le_of_span : ∀ {v : ℕ → transform_compatible D.n ℤ} {v' : ℕ → transform_compatible D'.n ℤ}, representation_sequence_condition v → representation_sequence_condition v' → representation_sequence_condition fun N => block_diagonal_adjoint e (v N) (v' N) :=
    fun c c' N N' p d => block_diagonal_conjugate_iff.2 ⟨c N N' p d, c' N N' p d⟩
  have k : block_diagonal_adjoint e (rational_matrix_bound_base v) (rational_matrix_bound_base v') = map_mod_principal β * rational_matrix_bound_base u := representation_ext_mul_vec fun z => by
    obtain ⟨c, d, rfl⟩ := exists_frame_coordinates e z
    rw [block_diagonal_mul_vec_1, ← mulVec_mulVec, mul_vec_eq_zero_of_det_ne_zero, ← l1, ← exists_square_decomposition_of_quartic, frame_comp_inl, frame_comp_inr]
  have shifted_commutator_sandwich_eq_zero : rational_matrix_bound_base (fun N => block_diagonal_adjoint e (v N) (v' N) * u' N) = map_mod_principal β := by rw [surjective_intertwiner_comp_automorphism, block_adjoint_base_change, k, mul_assoc, w.i, mul_one]
  have mul_106 : map_mod_principal β * rational_matrix_bound_base (fun N => u N * block_diagonal_adjoint e (s N) (s' N)) = 1 := by
    rw [surjective_intertwiner_comp_automorphism, ← mul_assoc, ← k, block_adjoint_base_change, block_diagonal_adjoint_mul, tez_100.i, twm_100.i, block_diagonal_adjoint_one]
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun c d f => modulus_inj (by
    rw [← one_mulVec (skew_adjoint_of_hermitian_contraction c), ← one_mulVec (skew_adjoint_of_hermitian_contraction d), ← mul_eq_one_comm.1 mul_106, ← mulVec_mulVec, ← mulVec_mulVec, skew_adjoint_equivariant, skew_adjoint_equivariant, f])
  have c1 := (valuation_det_le_of_span tez_100.c twm_100.c).mul w.symm.c
  obtain ⟨B, rfl⟩ := exists_integral_matrix_lift c1 shifted_commutator_sandwich_eq_zero
  obtain ⟨β', i⟩ := un.exists_left_inv
  obtain ⟨C, rfl⟩ := exists_integral_matrix_lift (w.c.mul (valuation_det_le_of_span tez_100.symm.c twm_100.symm.c)) (β := β') (by
    rw [← one_mul (rational_matrix_bound_base _), ← map_rat_matrix_one, ← i, map_mod_principal_mul, mul_assoc, mul_106, mul_one])
  have i' : C * B = 1 := representation_ext (by rw [coordinate_map_mul_vec, i]; exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  let γ : matrix_transformation_group E.n := ⟨B, C, mul_eq_one_comm.1 i', i'⟩
  have lie_hom_of_commutator : E.Hom E (pairing_condition_of_abs_det_le B) := ⟨fun x => representation_ext_mul_vec fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, s1, s1, s1, h.1, block_diagonal_mul_vec_1, map_ad_mul_vec_1 h1.1, map_ad_mul_vec_1 h2.1],
    fun x k => (s2 x).symm ▸ (h.2.1 _ _).2 ⟨h1.2 x k, h2.2 x k⟩⟩
  have complex_linear_part_basis : arithmeticAction_1 γ = (exists_positive_trace_ratio (pairing_condition_of_abs_det_le B)).mulVec := (local_approximation_bound.action_matrix_mul_vec γ).symm
  have g : γ ∈ E.norm_kronecker_eq_mul 3 := Subgroup.subset_closure ⟨⟨fun x => representation_ext (by
      rw [coordinate_map_mul_vec, coordinate_map_mul_vec, map_ad_int_rat, map_ad_int_rat, int_mul_vec_cast_rat]; exact lie_hom_of_commutator.1 _), by
      rw [complex_linear_part_basis]; exact (commute_local_parameter_pow E E _ ⟨(rank_of_isUnit _ un).trans (Fintype.card_fin _), rfl, lie_hom_of_commutator⟩).1⟩,
    conjugate_period_lattice_trans (is_symm_congr ((conjugate_period_lattice_iff_local c1 (representation_sequence_condition.const B)).2 (shifted_commutator_sandwich_eq_zero.trans (parabolic_lie_automorphism_transform B).symm) 3 three_pos)) (by
      rw [← one_mul (1 : transform_compatible E.n ℤ)]
      exact conjugate_period_lattice_mul (block_diagonal_preserves_lattice (T.wf _ _ _ _ m).2.2.1 (T'.wf _ _ _ _ m').2.2.1) (P.wf _ _ _ _ n').2.2.1)⟩
  have := ((y.m0 E P σ _ _ u n).2.2.1 γ g).1
  rw [complex_linear_part_basis, s2, ← e1, ← e2] at this
  exact ⟨_, this⟩

open SiegelGeometry.scaled_corrections_mem_valuation_subring in
theorem exists_cone_evaluation_witness (G : is_admissible_matrix.ValuationGrowthHypotheses) {g M c 𝒯} (hg : is_admissible_matrix.Num_100 g M c 𝒯) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (hσ : σ (SiegelGeometry.dou_100 M) = SiegelGeometry.dou_100 M) {τ τ' : WittCoordinateLift g}
    (h : FilteredMatrixExpansion (SiegelGeometry.exi_130 g) (SiegelGeometry.number_field_evaluation_estimate M) σ τ τ') : ∃ v, SiegelGeometry.GaloisLevelCompatibility σ τ τ' v ∧ SiegelGeometry.congruent_at_prime 3 (v 3) 1 := by
  obtain ⟨t, v, m, k, e, hk⟩ := hg.exists_independent_descent σ τ h.1
  have M0 := hg.field_tower_polynomial_criterion.1
  have h2 : 0 < 2 * M ^ 2 := by positivity
  have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ k - 1 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hk.symm.trans hσ)
    have : (M : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
    rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' Complex.two_pi_I_ne_zero] at hn
    refine ⟨n, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  have c : SiegelGeometry.congruent_at_prime (2 * M ^ 2) (v (2 * M ^ 2)) 1 := by
    rw [e, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · have := d.mul_right ((1 : Matrix (Fin g) (Fin g) ℤ) i j)
      rwa [sub_mul, one_mul] at this
    all_goals simp [one_apply]
  obtain ⟨κ, com_109, V⟩ := m.val
  have p : HomogeneousEliminationData (SiegelGeometry.number_field_evaluation_estimate M t) fun i => σ (SiegelGeometry.number_field_evaluation_estimate M τ i) := ⟨κ, com_109, funext fun i => by
    have := V M _ h2 dvd_rfl fun a => (i a : ℕ)
    rw [rational_shift_invariance G.f.multivariate_polynomial_hypothesis_4 t M0 (w := fun a => (i a : ℕ)) fun a => by
      have := Finset.dvd_sum (s := Finset.univ) fun b _ => (c a b).mul_right (i b : ℕ)
      rwa [show ∑ b, _ = ((v (2 * M ^ 2) - 1) *ᵥ fun b => ((i b : ℕ) : ℤ)) a from rfl, sub_mulVec, one_mulVec] at this] at this
    simp only [Int.cast_natCast] at this
    exact this⟩
  obtain ⟨γ, u, rfl⟩ := hg.base.sep t m.tgt τ' h.2.1 (div_eq_of_homogeneous_elimination_1 p h.2.2)
  obtain ⟨ε, c1, c2⟩ := exists_equivalent_action G.f.matrix_nondegenerate γ (hg.base.symplectic_phase_eq γ u)
  have d3 : 3 ∣ 2 * M ^ 2 := (ad_cube_apply_eq_ad_apply.pow two_ne_zero).mul_left 2
  refine ⟨_, c2 t m.tgt ▸ galois_level_compatibility_translate G.ring_property_of_nondegenerate m ε (.inl (congruent_of_dvd (hg.field_tower_polynomial_criterion.2.1.mul_left 2) c1)), ?_⟩
  rw [← one_mul (1 : SiegelGeometry.upper_half_plane_relation g ℤ)]
  exact congruent_intertwiner_mul (congruent_of_dvd (ad_cube_apply_eq_ad_apply.mul_left 2) c1) (congruent_at_prime_trans (m.cyclotomic_exponents_compatible 3 _ h2 d3) (congruent_of_dvd d3 c))

theorem algebraic_condition_of_theta (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) (S : DerivationEmbeddingInvariance) : even_theta_bound S := by
  refine fun g => is_admissible_matrix.ThresholdIndexedPath.mono (a.b.analytic_number_field_condition g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B => ?_
  obtain ⟨bounded_aeval_int, al⟩ := (S.C B.D).base M M0 ad_cube_apply_eq_ad_apply
  obtain ⟨h_loc_4676, z0, pair_eq_code_of_equality⟩ := exists_primitive_residue_multiple (is_admissible_matrix.mem_algebraic_numbers_iff_1.1 (is_admissible_matrix.exp_inv_twice_square_mem_algebraic_numbers M0)) al
  obtain ⟨ζ, z, f⟩ := exists_primitive_residue_multiple z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := pair_eq_code_of_equality σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.analytic_polynomial_condition_13 g r M M0 hg.exists_independent_descent σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 ad_cube_apply_eq_ad_apply s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := filtered_expansion_of_coordinate_ratios 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := exists_nonzero_factor_scalars (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.eval_ne_zero_iff_eventually h.2.1.1) (bounded_aeval_int.model.ne _ h.2.1.2)
    (div_eq_of_homogeneous_elimination_1 (polarization_symm c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, lift_compatibility_of_intertwining, e'⟩ := (bounded_aeval_int.sep p c2.2.1 _ h.2.1.2).1 h2
  have padic_value_prime_zpow : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, SiegelGeometry.number_field_evaluation_estimate M (is_admissible_matrix.local_component_lifting T) = fun k => is_admissible_matrix.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have exists_ring_maps_with_nilpotent_images : is_admissible_matrix.local_component_lifting w = is_admissible_matrix.local_component_lifting T := by
    rw [(((a.l.module_condition_1 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [is_admissible_matrix.local_component_lifting, is_admissible_matrix.idempotent_glue_mul]
  obtain ⟨v, m1, curve_point_vanishing_of_fiber_hypotheses⟩ := exists_cone_evaluation_witness a.G hg ad_cube_apply_eq_ad_apply s1 (τ := is_admissible_matrix.local_component_lifting x.1) (τ' := is_admissible_matrix.local_component_lifting x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine div_eq_of_homogeneous_elimination_1 (y := SiegelGeometry.number_field_evaluation_estimate M (is_admissible_matrix.local_component_lifting T)) ?_ ?_
    · rw [padic_value_prime_zpow _ hx.1, padic_value_prime_zpow _ c1.2.1]; exact homogeneous_elimination_reindex _ c1.2.2
    · rw [← exists_ring_maps_with_nilpotent_images, padic_value_prime_zpow _ g2.1, padic_value_prime_zpow _ h.2.1.1, e]; exact homogeneous_elimination_reindex _ ((((a.b.adm_100 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨DifferentialValuationCut, t1, t2⟩ := y.uniform_points_of_local_bounds_2 g _ _ _ B.real_bound_of_theta_relations
  obtain ⟨u1, dot_product_singleton_words, -⟩ := t2 σ _ _ v m1 curve_point_vanishing_of_fiber_hypotheses
  obtain ⟨z', mem_subfield_of_algebraic_sequence, number_field_polynomial_data_2, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.image_kernel_factorizations x) (image_mem_iff_of_transform hx)
  have core_condition_22 := ((y.m0 _ (graded_matrix_ring (S.C B.D)) σ _ _ u m).2.2.1 δ (generated_le_of_subset ad_cube_apply_eq_ad_apply lift_compatibility_of_intertwining)).1
  rw [← e'] at core_condition_22
  exact witt_filtration_finset_prod y B.prod_map_permuted_ratio (P := graded_matrix_ring (S.C B.E)) (y.zero_free_polydisc_iff_ring_bifiltration g _ _ _ B.real_bound_of_theta_relations DifferentialValuationCut t1 _ _) (y.pc _ _ _ (S.C B.D)) dot_product_singleton_words core_condition_22 number_field_polynomial_data_2
end ArithmeticMatrix.coordinate_algebra_analytic_independence
