import P.ExistsPrimeLeOfDerivativeDetNotMem_M87236
import P.MatrixActionComp_M70550

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.Y
open Matrix
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates lift_mul_inv_and_inv_mul lift_mul_eq_lift_add)
theorem exists_finite_compact_cover (red : valuation_reduction_principle) (witt_linear_map : F.multivariate_polynomial_data_condition) (cn : smooth_continuity_condition_2) (h_loc_2298 : analytic_matrix_hypothesis) (bp : linear_relations_analytic_matrix_condition) (D : IsHypersurfacePresentation) (M : ℕ) (U : RootCorootAxioms D.n) (y : complex_coordinate_condition D.n ℝ) (M0 : 0 < M)
    (h : D.lie_subspace_compatible U y) : ∃ 𝒞 : Set D.CompactDomainData, 𝒞.Finite ∧ (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ γ ∈ D.norm_kronecker_eq_mul M, arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses U y ∧
      ∃ a ∈ 𝒞, arithmeticAction_1 γ x ∈ a.set) ∧ ∀ a ∈ 𝒞, a.K ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ (∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.OrthogonalTripotentDecomposition M k f ∧ wit_100 a k f := by
  have weighted_projectors_mul_inverse := L.zilber_pink_height_bound_holds_2
  have lv := L.canonical_heights
  have lie_compatible_arithmetic_action := L.group_module_condition_2
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.norm_kronecker_eq_mul 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.norm_kronecker_eq_mul 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : matrix_transformation_group D.n, (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)).mulVec = arithmeticAction_1 γ := fun γ => by
    rw [show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = exists_congruent_lift_of_small_coordinates ℝ γ by ext; simp [exists_positive_trace_ratio, inv_height_bound_iff_mul_mem]]; rfl
  have exists_ring_maps_with_nilpotent_images := fun γ : D.norm_kronecker_eq_mul 3 => lie_compatible_arithmetic_action D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 map_ring_bifiltration_exp_mul_exp using fun p : matrix_transformation_group D.n × D.norm_kronecker_eq_mul 3 => bp D M p.1 c _ _ M0 c0 (exists_ring_maps_with_nilpotent_images p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, adjoint_translation_formula, AdjointGeneratingTriple⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : matrix_transformation_group D.n × D.norm_kronecker_eq_mul 3 | p.1 ∈ PP ∧ (arithmeticAction_1 p.2.1 '' D.analytic_sequence_of_auxiliary_hypotheses U y ∩ {x | D.CompatibleValuationFamily p.1 c x}).Nonempty})
    (f := fun p => (p.1, arithmeticAction_1 p.2.1 '' D.analytic_sequence_of_auxiliary_hypotheses U y, exists_congruent_lift_of_small_coordinates (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => witt_linear_map D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, transform_compact_domain weighted_projectors_mul_inverse (ib _ p.2.2) '' 𝒞 p, adjoint_translation_formula.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := AdjointGeneratingTriple.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ arithmeticAction_1 p.2.1 '' D.analytic_sequence_of_auxiliary_hypotheses U y = arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y ∧ exists_congruent_lift_of_small_coordinates (ZMod M) p.2.1 = exists_congruent_lift_of_small_coordinates (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (arithmeticAction_1 γ x) (by rw [← (exists_ring_maps_with_nilpotent_images p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, by rw [L.matrix_mul_action_eq_comp_apply, ← e1, ← L.matrix_mul_action_eq_comp_apply, inv_mul_cancel, L.one_matrix_action], _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := lift_mul_eq_lift_add (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (lift_mul_inv_and_inv_mul _).2, ← L.matrix_lift_one] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← matrix_action_comp_1]
      exact (congrArg (D.PeriodUniformization · _ _) (linear_combination_equivariant weighted_projectors_mul_inverse (ib _ p.2.2) a _)).mpr (period_uniformization_of_local_parameter weighted_projectors_mul_inverse (ib _ p.2.2) a _ (a.exists_finite_valuation_cover_2.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨evr_100, blm_100, k, f, com_109, hf, l⟩ := map_ring_bifiltration_exp_mul_exp p a ha
    refine ⟨?_, fun j => ?_, k, _, com_109, ((h_loc_2298 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      weighted_projector_inverse_estimate weighted_projectors_mul_inverse cn h_loc_2298 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (exists_ring_maps_with_nilpotent_images p.2).2.1.ge (evr_100 hx)
      rwa [q, matrix_action_comp_1, inv_mul_cancel, arithmetic_action_one_apply]
    · obtain ⟨x, hx, e⟩ := blm_100 j
      have : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((transform_compact_domain weighted_projectors_mul_inverse (ib _ p.2.2) a).N j) = exists_congruent_lift_of_small_coordinates ℚ p.2.1⁻¹ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (inv_height_bound_iff_mul_mem p.2.1).mulVecLin x = exists_congruent_lift_of_small_coordinates ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (lift_mul_inv_and_inv_mul _).2, one_mulVec]
end finite_scale_index.analytic_on_complex_ball.Y
namespace finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (BoundedCentralizerWitness valuative_differential_condition bounded_presentation_embedding)
open analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
open analytic_matrix_data.MatrixNorms (ind_102)

variable {H D : IsHypersurfacePresentation} {z : complex_coordinate_condition D.n ℝ} {q : ℝ} {x : complex_coordinate_condition H.n ℝ}
theorem AffineLieEmbedding.affine_map_intertwines {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : AffineLieEmbedding H D φ z q) (y : complex_coordinate_condition H.n ℝ) : affine_map_intertwines D.L (φ *ᵥ y + z) * φ = φ * affine_map_intertwines H.L y :=
  intertwines_add intertwines_one (intertwine_smul _ (intertwine_sq (h.affine_ad_intertwines y)))
theorem AffineLieEmbedding.finite_type_of_open_fiber_point {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : AffineLieEmbedding H D φ z q) (y : complex_coordinate_condition H.n ℝ) :
    φᵀ * finite_type_of_open_fiber_point D.L (φ *ᵥ y + z) * φ = q • finite_type_of_open_fiber_point H.L y := by
  rw [L.finite_type_of_open_fiber_point, L.finite_type_of_open_fiber_point, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, h.affine_map_intertwines, ← Matrix.mul_assoc, h.scaled_mul_mem_filtration,
    smul_neg, smul_mul_assoc]
theorem AffineLieEmbedding.adjoin_generator_comparison {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : AffineLieEmbedding H D φ z q) (q0 : 0 < q) (m : φ *ᵥ x + z ∈ D.X) : x ∈ H.X := by
  have frame_residual := mem_homogeneous_system_1 (h.mem _ exists_bounded_polynomial_coefficients)
  obtain ⟨b, k, e⟩ := (lie_norm_bound _ D.L _ frame_residual).1.surjOn ((orbit_eq_of_mem (h.mem _ exists_bounded_polynomial_coefficients)).ge m)
  obtain ⟨b, rfl⟩ := (((lie_norm_bound _ D.L _ frame_residual).2.2.2.2.2.2 b k).2.2 (LinearMap.range φ.mulVecLin)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact ⟨_, (intertwine_mul_vec (h.hom u) v).symm⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨_, (intertwine_mul_vec (h.affine_ad_intertwines _) v).symm⟩)).1
    ⟨x - H.y₀, by rw [e, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  rw [chart_eq_block_adjoint frame_residual, mulVecLin_apply] at k
  have k' : b ∈ block_diagonal_adjoint H.L H.y₀ := ⟨h.inj (by rw [← intertwine_mul_vec (h.affine_map_intertwines _), mulVec_neg]; exact k.1), by
    have := (k.2.conjTranspose_mul_mul_same h.inj).smul (inv_pos.2 q0)
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, intertwining_sub intertwines_one (h.hom b), ← Matrix.mul_assoc,
      h.finite_type_of_open_fiber_point, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
  refine (map_mem_valuation_subring_iff H.mem).1.ge ⟨b, k', ((cayley_transform_eq_iff k').2 (h.inj ?_)).symm⟩
  have := (cayley_transform_eq_iff k).1 e.symm
  rwa [mulVec_add, mulVec_add, intertwine_mul_vec (intertwining_sub intertwines_one (h.hom b)), intertwine_mul_vec (intertwines_add intertwines_one (h.hom b)), sub_mulVec _ _ z, add_mulVec _ _ z, h.local_parameter,
    sub_zero, add_zero, add_left_inj] at this
theorem top (s : valuative_differential_condition H) {U : RootCorootAxioms H.n} (h : ∀ y ∈ H.X, y ∈ derivation_residue_set U) : U = ⊤ := by
  have a : analytic_matrix_data.MatrixNorms.exists_generic_point_of_prime H ≤ derivation_residue_set (sInf {U | ∀ y ∈ H.X, y ∈ derivation_residue_set U}) := Submodule.span_le.2 fun y m => mem_residue_set_sinf.2 fun _ k => k y m
  have b : ∀ V, (∀ y ∈ H.X, y ∈ derivation_residue_set V) → sInf {U | ∀ y ∈ H.X, y ∈ derivation_residue_set U} ≤ V := fun _ k => sInf_le k
  refine top_unique ((((s.2 _ fun x => b (Submodule.comap (ad H.L ℚ x).mulVecLin _) fun y m => mem_residue_set_comap.2
    (ad_rat_cast_2 (L := H.L) x ▸ a (analytic_matrix_data.MatrixNorms.valuation_approximation_of_dedekind _ (Submodule.subset_span m)))).resolve_left fun e => s.1 ?_).ge).trans (b _ h))
  have := a (Submodule.subset_span exists_bounded_polynomial_coefficients)
  rw [e] at this
  exact (mul_vec_mem_of_generators (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this
theorem exists_congruence_lift {A A' : transform_compatible H.n ℚ} {M : ℕ} (e : A * A' = 1) (a : H.Hom H A) (a' : H.Hom H A') (c : ∀ i j, ∃ m : ℤ, (A - 1) i j = M * m)
    (c' : ∀ i j, ∃ m : ℤ, (A' - 1) i j = M * m) : ∃ γ ∈ H.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ = A := by
  choose B b using c
  choose B' b' using c'
  let f : transform_compatible H.n ℤ →+* transform_compatible H.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have i : Function.Injective f := Matrix.map_injective Int.cast_injective
  have t : ∀ (A : transform_compatible H.n ℚ) (B : transform_compatible H.n ℤ), (∀ i j, (A - 1) i j = M * B i j) → f (1 + (M : ℤ) • B) = A := fun A B b => by
    rw [map_add, map_one]
    exact (eq_add_of_sub_eq' (Matrix.ext fun i j => (b i j).trans (Int.cast_mul (M : ℤ) _).symm)).symm
  have u := i (by rw [map_mul, t A (of B) b, t A' (of B') b', e, map_one] : f ((1 + (M : ℤ) • of B) * (1 + (M : ℤ) • of B')) = f 1)
  let γ : matrix_transformation_group H.n := ⟨_, _, u, mul_eq_one_comm.1 u⟩
  have g : pairing_condition_of_abs_det_le γ = A := t A B b
  have g' : ∀ y, arithmeticAction_1 γ y = exists_positive_trace_ratio A *ᵥ y := fun y => by rw [← g, integral_matrix_cast_eq]; rfl
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => i ?_, Set.Subset.antisymm (Set.image_subset_iff.2 fun y m => Set.mem_preimage.2 (Set.mem_of_eq_of_mem (g' y) (a.2 y m)))
    fun y m => ⟨_, a'.2 y m, (g' _).trans (show exists_positive_trace_ratio A *ᵥ exists_positive_trace_ratio A' *ᵥ y = y by
      rw [mulVec_mulVec, ← matrix_transform_mul_1, e, trace_ratio_one, one_mulVec])⟩⟩, fun i j => ⟨B i j, by
        rw [show γ.1 = 1 + (M : ℤ) • of B from rfl, add_sub_cancel_left]; rfl⟩⟩, g⟩
  rw [map_mul, map_mul, ← analytic_on_complex_ball.Y.ad_int_cast_2, ← analytic_on_complex_ball.Y.ad_int_cast_2, show f γ.1 = A from g, a.1, ← g]
  exact congrArg (ad H.L ℚ · * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) _ x i).symm)
theorem subring_contains_differential_values {a b : ℕ} (φ : Matrix (Fin a) (Fin b) ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i j, (d : ℚ) * φ i j ∈ (⊥ : Subring ℚ) :=
  (Int_101.projection_denominator_iff.1 ⟨∏ p : Fin a × Fin b, (φ p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.pos _, le_rfl, fun i j =>
    Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (φ p.1 p.2).den) (Finset.mem_univ (i, j))⟩).imp fun _ h => ⟨h.1, h.2.2⟩
variable {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem exists_bounded_stabilizer_lift (s : valuative_differential_condition H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) : ∃ K, 0 < K ∧ ∀ γ ∈ D.norm_kronecker_eq_mul K,
    arithmeticAction_1 γ '' ((exists_positive_trace_ratio φ).mulVec '' H.X) = (exists_positive_trace_ratio φ).mulVec '' H.X → ∃ γ' ∈ H.norm_kronecker_eq_mul 3, pairing_condition_of_abs_det_le γ * φ = φ * pairing_condition_of_abs_det_le γ' := by
  obtain ⟨ψ, i⟩ := exists_analytic_local_left_inverse r
  obtain ⟨⟨d, d0, hd⟩, d', d1, hd'⟩ := subring_contains_differential_values ψ, subring_contains_differential_values φ
  have c : ∀ A B : transform_compatible H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul (3 * (d * d')), arithmeticAction_1 γ '' ((exists_positive_trace_ratio φ).mulVec '' H.X) = (exists_positive_trace_ratio φ).mulVec '' H.X → pairing_condition_of_abs_det_le γ * φ = φ * (ψ * (pairing_condition_of_abs_det_le γ * φ)) ∧
      H.Hom H (ψ * (pairing_condition_of_abs_det_le γ * φ)) ∧ ∀ i j, ∃ m : ℤ, (ψ * (pairing_condition_of_abs_det_le γ * φ) - 1 : transform_compatible H.n ℚ) i j = (3 : ℕ) * m := fun γ m e => by
    obtain ⟨m1, dot_product_singleton_words⟩ := ((canonical_heights D _).1 γ).1 m
    replace e : ∀ y ∈ H.X, ∃ x ∈ H.X, exists_positive_trace_ratio φ *ᵥ x = exists_positive_trace_ratio (pairing_condition_of_abs_det_le γ * φ) *ᵥ y := fun y p => by
      rw [matrix_transform_mul_1, integral_matrix_cast_eq, ← mulVec_mulVec]; exact e.le ⟨_, ⟨y, p, rfl⟩, rfl⟩
    have w : pairing_condition_of_abs_det_le γ * φ = φ * (ψ * (pairing_condition_of_abs_det_le γ * φ)) := mulVec_injective (funext fun v => by
      obtain ⟨u, -, p⟩ := (top s (U := ((⊤ : RootCorootAxioms H.n).map φ.mulVecLin).comap (pairing_condition_of_abs_det_le γ * φ).mulVecLin) fun y p => mem_residue_set_comap.2
        (map_mem_of_generators_mem φ ▸ (e y p).imp fun _ t => ⟨mem_derivation_residue_set_top, t.2⟩)).ge (Submodule.mem_top (x := v))
      rw [← mulVec_mulVec _ φ, ← mulVec_mulVec _ ψ, ← show φ *ᵥ u = (pairing_condition_of_abs_det_le γ * φ) *ᵥ v from p, mulVec_mulVec u ψ, i, one_mulVec])
    refine ⟨w, ⟨fun x => c _ _ ?_, fun y p => ?_⟩, fun i j => ?_⟩
    · rw [← intertwine_mul w (a x).symm, ← intertwine_mul (a _).symm w, ← intertwine_mul_vec w]
      exact congrArg (· * φ) (mul_ad_eq_ad_mul m1 _)
    · obtain ⟨x, hx, t⟩ := e y p
      change exists_positive_trace_ratio _ *ᵥ y ∈ _
      rwa [matrix_transform_mul_1, ← mulVec_mulVec, ← t, mulVec_mulVec, ← matrix_transform_mul_1, ‹ψ * φ = 1›, trace_ratio_one, one_mulVec]
    choose B b using dot_product_singleton_words
    obtain ⟨m, t⟩ := Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hd i u) (sum_mem (t := Finset.univ) fun v _ =>
      mul_mem (intCast_mem _ (B u v)) (hd' v j)))
    refine ⟨m, ?_⟩
    rw [t, ← ‹ψ * φ = 1›, ← Matrix.mul_sub, ← Matrix.one_mul φ, ← Matrix.mul_assoc, mul_one, ← Matrix.sub_mul, Matrix.one_mul]
    simp only [mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [show (pairing_condition_of_abs_det_le γ - 1) u v = ((γ.1 - 1) u v : ℤ) by simp [pairing_condition_of_abs_det_le, one_apply], b]
    push_cast; ring
  refine ⟨3 * (d * d'), by positivity, fun γ m e => ?_⟩
  obtain ⟨⟨p1, p2, projection_eq_of_bracket_eq_zero⟩, r1, r2, add_le_mul_add_div⟩ := k γ m e, k γ⁻¹ (inv_mem m) (by rw [← congrArg (arithmeticAction_1 γ⁻¹ '' ·) e, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action])
  obtain ⟨γ', g, t⟩ := exists_congruence_lift (c _ _ (by rw [← intertwine_mul p1 r1, show pairing_condition_of_abs_det_le γ * pairing_condition_of_abs_det_le γ⁻¹ = 1 from (lift_mul_inv_and_inv_mul γ).1, intertwines_one])) p2 r2 projection_eq_of_bracket_eq_zero add_le_mul_add_div
  exact ⟨γ', g, t ▸ p1⟩
variable {N X : ℕ} (s' : valuative_differential_condition H) (s : valuative_differential_condition D) (b : bounded_presentation_embedding H D φ N X)
include s' s b
theorem centralizer_vanishing_criterion : AffineLieEmbedding H D (exists_positive_trace_ratio φ) 0 (D.n / H.n : ℕ) ∧ 0 < D.n / H.n ∧ ∀ A : transform_compatible D.n ℝ, (∀ T, ind_102 D T → A * T = T * A) → A * exists_positive_trace_ratio φ = 0 → A = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, k⟩ := lifted_constraint_subspace s' s b
  have n0 := Int_101.valuation_eq_uniformizer_pow_2 s
  have : NeZero D.n := ⟨n0.ne'⟩
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne one_ne_zero)
  have d : H.n ∣ D.n := ⟨_, (k _ (S i).pm).symm.trans (mul_comm _ _)⟩
  have h := fun x => (hom_intertwines_ad (α := φ) ⟨b.2.2.1, b.2.2.2.1⟩ x).symm
  obtain ⟨ψ, l⟩ := exists_analytic_local_left_inverse b.2.1
  refine ⟨⟨h, by rw [ad_zero_2, Matrix.zero_mul], fun y m => (add_zero (exists_positive_trace_ratio φ *ᵥ y)).symm ▸ b.2.2.2.1 y m, Function.LeftInverse.injective
    (g := (exists_positive_trace_ratio ψ).mulVec) fun v => by rw [mulVec_mulVec, ← matrix_transform_mul_1, l, trace_ratio_one, one_mulVec], exists_endomorphism_of_transcendence_basis fun u v => ?_⟩,
    Nat.div_pos (Nat.le_of_dvd n0 d) (Int_101.valuation_eq_uniformizer_pow_2 s'), fun A c z => ?_⟩
  · have n1 : (H.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Int_101.valuation_eq_uniformizer_pow_2 s').ne'
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2,
      Nat.cast_div d n1, smul_eq_mul, div_mul_eq_mul_div, ← Int_101.trace_ratio_eq s' s b (intertwine_mul (h u) (h v)) fun P c => by
        rw [← mul_assoc, ← c, mul_assoc, ← c, mul_assoc], mul_div_cancel_left₀ _ n1]
  · rw [← mul_one A, ← e1, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← (S j).zero_free_polydisc_iff_ring_bifiltration, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c _ (p j).1, Matrix.mul_assoc _ A, z]; simp
end finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
