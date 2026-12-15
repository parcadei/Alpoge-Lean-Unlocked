import P.ExistsRingMapsWithNilpotentImages_M75305
import P.ExistsMonicAnnihilatorOfCommute_M12687
import P.PairingRadicalEqZero_M95035

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.AlgebraicFunctions
open Matrix Complex finite_scale_index.L finite_scale_index.fib_100.ProjectivePolynomials
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}

theorem map_matrix_ad {n : ℕ} {L : IntegralLieBracket n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : complex_coordinate_condition n R) :
    φ.mapMatrix (ad L R x) = ad L S (φ ∘ x) := Matrix.ext fun i j => by
  simp only [RingHom.mapMatrix_apply, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    map_intCast, Function.comp_apply]
theorem ideal_bound_of_field_conditions (h : y ∈ D.X) {g : transform_compatible D.n ℚ} (hm : SurjectiveParabolicLieEndomorphism D.L (g.map (Rat.cast : ℚ → ℂ)))
    (u : IsUnit (g.map (Rat.cast : ℚ → ℂ))) (fx : exists_positive_trace_ratio g *ᵥ y = y) : D.OrderedFamilyIso D g := by
  replace u : IsUnit g := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero
    (((Rat.castHom ℂ).map_det _).symm.trans (by rw [z, map_zero])))
  obtain ⟨g', hg⟩ := u.exists_right_inv
  exact ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, map_ad_intertwining (Rat.castHom ℂ) hm, fun x m =>
    (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image (exists_positive_trace_ratio g *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := homogeneous_system_of_integral_extension D.L) ⟨y, h, fx⟩
      (Set.image_subset_iff.2 fun z b => SurjectiveParabolicLieEndomorphism.homogeneous_system_of_integral_extension (g := exists_positive_trace_ratio g) (map_ad_intertwining ofRealHom ((congrArg (SurjectiveParabolicLieEndomorphism D.L) (Matrix.ext fun i j =>
        ofReal_ratCast (g i j))).mpr hm)) (g' := exists_positive_trace_ratio g') (by rw [← matrix_transform_mul_1, hg, trace_ratio_one])
        (connectedComponentIn_subset _ _ b)) ⟨x, m, rfl⟩)⟩
def exi_103 (a s : ℂ) : ℂ := a * ((s * s - s) / 2) + a⁻¹ * ((s + s * s) / 2) + (1 - s * s)
theorem conjugate_cocharacter_mul_vec (a : ℂ) {s : ℂ} {v : complex_coordinate_condition D.n ℂ} (e : corrected_block_apply D.L (block_mem_lie_algebra_iff y) *ᵥ v = s • v) : exists_bounded_conjugate_cocharacter D y a *ᵥ v = exi_103 a s • v := by
  simp only [exists_bounded_conjugate_cocharacter, hypersurface_evaluation_eq, pm_eq_coordinate_eval, algebra_transform_2, algebra_transform_1, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e,
    mulVec_smul, exi_103]
  module
theorem commute_cocharacter_of_commute (a : ℂ) {M : transform_compatible D.n ℂ} (c : Commute M (D.complex_structure_intertwine y)) : Commute M (exists_bounded_conjugate_cocharacter D y a) := by
  have c1 : Commute _ (D.pm y) := ((c.smul_right I).sub_right (c.pow_right 2)).smul_right _
  have c2 : Commute _ (D.exi_101 y) := (((c.smul_right I).add_right (c.pow_right 2)).smul_right _).neg_right
  exact ((c2.smul_right a).add_right (c1.smul_right _)).add_right (((Commute.one_right M).sub_right c2).sub_right c1)
theorem eq_of_agree_on_eigenspaces {n : ℕ} {H M M' : transform_compatible n ℂ} (h : H * H * H = H)
    (e : ∀ s : ℂ, s = 0 ∨ s = 1 ∨ s = -1 → ∀ v, H *ᵥ v = s • v → M *ᵥ v = M' *ᵥ v) : M = M' := ext_iff_mulVec.2 fun v => by
  have h' : H *ᵥ H *ᵥ H *ᵥ v = H *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
  have e0 := e 0 (.inl rfl) (v - H *ᵥ H *ᵥ v) (by rw [mulVec_sub, h', sub_self, zero_smul])
  have e1 := e 1 (.inr (.inl rfl)) (H *ᵥ H *ᵥ v + H *ᵥ v) (by rw [mulVec_add, h', one_smul, add_comm])
  have e2 := e (-1) (.inr (.inr rfl)) (H *ᵥ H *ᵥ v - H *ᵥ v) (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
  simp only [mulVec_add, mulVec_sub] at e0 e1 e2
  linear_combination (norm := module) e0 + (2⁻¹ : ℂ) • e1 + (2⁻¹ : ℂ) • e2
theorem cocharacter_mul_inv (h : y ∈ D.X) {a : ℂ} (a0 : a ≠ 0) : SurjectiveParabolicLieEndomorphism D.L (exists_bounded_conjugate_cocharacter D y a) ∧ exists_bounded_conjugate_cocharacter D y a * exists_bounded_conjugate_cocharacter D y a⁻¹ = 1 := by
  have c : valuation_two_family_condition D.L (block_mem_lie_algebra_iff y) := coordinate_condition_of_mem (connectedComponentIn_subset _ _ h)
  refine ⟨fun z => eq_of_agree_on_eigenspaces c fun s m x e => ?_, eq_of_agree_on_eigenspaces c fun s m x e => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap z, ad_mul_vec_eq_neg_swap (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (eq_of_agree_on_eigenspaces c fun t m' w e' => ?_)
    have k : corrected_block_apply D.L (block_mem_lie_algebra_iff y) *ᵥ ad D.L ℂ x *ᵥ w = (s + t) • ad D.L ℂ x *ᵥ w := by
      rw [mulVec_mulVec, ← eq_sub_iff_add_eq.1 (ad_corrected_block_eq_commutator (block_mem_lie_algebra_iff y) x), add_mulVec, ← mulVec_mulVec, e, e', ad_smul_of_comm_ring, smul_mulVec,
        mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, conjugate_cocharacter_mul_vec a e, conjugate_cocharacter_mul_vec a e', conjugate_cocharacter_mul_vec a k, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ x *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    have := congrArg (· *ᵥ ad D.L ℂ x *ᵥ w) c
    simp only [← mulVec_mulVec, k, mulVec_smul, smul_smul] at this
    replace this := smul_left_injective ℂ z0 this
    congr 1
    rcases m with rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl <;>
      first | (norm_num [exi_103, a0]; done) | (norm_num at this)
  · rw [← mulVec_mulVec, conjugate_cocharacter_mul_vec _ e, mulVec_smul, conjugate_cocharacter_mul_vec _ e, smul_smul, one_mulVec]
    rcases m with rfl | rfl | rfl <;> norm_num [exi_103, a0]
theorem complex_structure_mul_conjugate (c : D.complex_matrix_function_condition y) (σ : ℂ ≃+* ℂ) : D.complex_structure_intertwine y *ᵥ (σ ∘ block_mem_lie_algebra_iff y) = 0 := by
  have M := (small_range_sequence_of_det c.1).2.2
  refine (Submodule.span_le (p := LinearMap.ker (D.complex_structure_intertwine y).mulVecLin)).2 ?_ (mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 M
    (φ ∘ₗ (σ.toRingHom.comp ofRealHom).toRatAlgHom.toLinearMap) : σ ∘ block_mem_lie_algebra_iff y ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y))
  rintro _ ⟨t, k, rfl⟩
  show D.complex_structure_intertwine y *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t) = 0
  rw [IsHypersurfacePresentation.complex_structure_intertwine, ad_complexification, ← complexify_mul_vec_1, ad_mul_residue_eq_zero c.2 y M _ (rational_cast_mem_real_span k)]
  exact funext fun _ => rfl
theorem is_integral_block_coordinate (c : D.complex_matrix_function_condition y) (i : Fin D.n) : IsIntegral ℚ (block_mem_lie_algebra_iff y i) := by
  have M := small_range_sequence_of_det c.1
  have p : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ c.1
  obtain ⟨b, evr_100, blm_100⟩ := exists_orthogonal_projection_1 (D.subobject_of_weighted_submodule y) (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (pairing_radical_eq_zero (lie_compatible_of_small_range M) _ (rational_cast_mem_real_span a) (real_pairing_zero_of_rat_pairing_zero k)) j)) ((scaled_mul_mem_filtration D.L ℚ)⁻¹ *ᵥ Pi.single i 1)
  have e := real_pairing_zero_of_rat_pairing_zero blm_100 y M.2.2
  rw [scaled_pairing_comm, show cartier_operator_of_perfect_field (_ - b) = cartier_operator_of_perfect_field _ - cartier_operator_of_perfect_field b from funext fun _ => Rat.cast_sub _ _, mulVec_sub, dotProduct_sub,
    sub_eq_zero, dot_killing_mul_vec_eq_trace_2 y (cartier_operator_of_perfect_field b), show scaled_mul_mem_filtration D.L ℝ = exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) from Matrix.ext fun i j => by simp [scaled_mul_mem_filtration, exists_positive_trace_ratio], lifted_matrix_mul_vec,
    mulVec_mulVec, mul_nonsing_inv _ (killing_det_ne_zero p).isUnit, one_mulVec, show cartier_operator_of_perfect_field (Pi.single i 1) = Pi.single i 1 from
      funext fun j => by simp [cartier_operator_of_perfect_field, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], dotProduct_single_one] at e
  have valuation_det_le_of_span := ad_mul_vec_eq_commutator (L := D.L) y (cartier_operator_of_perfect_field b)
  rw [ad_mul_residue_eq_zero c.2 y M.2.2 _ (rational_cast_mem_real_span evr_100), ad_zero_2, ad_rat_cast_2] at valuation_det_le_of_span
  rw [ad_rat_cast_2] at e
  generalize ad D.L ℚ b = A at e valuation_det_le_of_span
  have r : (ad D.L ℝ y * exists_positive_trace_ratio A) * (ad D.L ℝ y * exists_positive_trace_ratio A) * (ad D.L ℝ y * exists_positive_trace_ratio A) = exists_positive_trace_ratio (-(A * A)) * (ad D.L ℝ y * exists_positive_trace_ratio A) := by
    have k : Commute (ad D.L ℝ y) (exists_positive_trace_ratio A) := sub_eq_zero.1 valuation_det_le_of_span.symm
    rw [← pow_three', k.mul_pow, p.1, show exists_positive_trace_ratio (-(A * A)) = -(exists_positive_trace_ratio A * exists_positive_trace_ratio A) from
      (map_neg (Rat.castHom ℝ).mapMatrix _).trans (congrArg _ (matrix_transform_mul_1 _ _)), neg_mul, neg_mul, ← mul_assoc,
      ← (k.mul_right k).eq]
    noncomm_ring
  generalize ad D.L ℝ y * exists_positive_trace_ratio A = T at e r
  rw [show block_mem_lie_algebra_iff y i = (T.map ofRealHom).trace from (congrArg ofReal e).trans (AddMonoidHom.map_trace ofRealHom T),
    trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ m => ?_
  obtain ⟨v, v0, wed_100⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ μ).symm.trans (Polynomial.isRoot_of_mem_roots m))
  replace wed_100 : T.map ofRealHom *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at wed_100
    exact wed_100.symm
  obtain rfl | mu_ne_zero := eq_or_ne μ 0
  · exact isIntegral_zero
  have k := congrArg (fun M : transform_compatible D.n ℝ => M.map ofRealHom *ᵥ v) r
  simp only [Matrix.map_mul, ← mulVec_mulVec, wed_100, mulVec_smul] at k
  replace k : (-(A * A)).map (Rat.cast : ℚ → ℂ) *ᵥ v = (μ ^ 2) • v := by
    rw [pow_two, mul_smul, smul_right_injective _ mu_ne_zero k]
    exact congrArg (· *ᵥ v) (Matrix.ext fun i j => (ofReal_ratCast _).symm)
  refine IsIntegral.of_pow two_pos ⟨_, (-(A * A)).charpoly_monic, (smul_eq_zero.1 ((ev k _).symm.trans ?_)).resolve_right v0⟩
  rw [aeval_self_charpoly, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]

theorem tor (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) : rational_box_arithmetic_condition := by
  intro D y c
  classical
  obtain ⟨K, _, _, gram_pairing_constraint, eventually_residue_span_bound⟩ : ∃ K : Equ_100, FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ I ∈ K ∧ ∀ i, block_mem_lie_algebra_iff y i ∈ K := by
    have it : ∀ o : Option (Fin D.n), IsIntegral ℚ (o.elim I (block_mem_lie_algebra_iff y)) := fun o => by
      cases o
      · exact IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)
      · exact is_integral_block_coordinate c _
    obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ o : Option (Fin D.n), o.elim I (block_mem_lie_algebra_iff y) ∈ f.rootSet ℂ :=
      ⟨∏ o : Option (Fin D.n), minpoly ℚ (o.elim I (block_mem_lie_algebra_iff y)), fun o => (Polynomial.mem_rootSet_of_ne
        (Finset.prod_ne_zero_iff.2 fun o _ => minpoly.ne_zero (it o))).2 (by
          rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ o) (minpoly.aeval _ _))⟩
    have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
    have := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    exact ⟨IntermediateField.adjoin ℚ (f.rootSet ℂ), inferInstance, {}, IntermediateField.subset_adjoin _ _ (hf none),
      fun i => IntermediateField.subset_adjoin _ _ (hf (some i))⟩
  let ι : transform_compatible D.n K →+* transform_compatible D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have cont_diff_at_smul_fderiv_apply : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have tendsto_inv_pow_at_top_zero : D.complex_structure_intertwine y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, eventually_residue_span_bound i⟩, map_matrix_ad _ _⟩
  have mul_106 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.exi_101 y ∈ ι.range := neg_mem (cont_diff_at_smul_fderiv_apply _ mul_106 _ (add_mem (cont_diff_at_smul_fderiv_apply _ gram_pairing_constraint _ tendsto_inv_pow_at_top_zero) (pow_mem tendsto_inv_pow_at_top_zero 2)))
  have r2 : D.pm y ∈ ι.range := cont_diff_at_smul_fderiv_apply _ mul_106 _ (sub_mem (cont_diff_at_smul_fderiv_apply _ gram_pairing_constraint _ tendsto_inv_pow_at_top_zero) (pow_mem tendsto_inv_pow_at_top_zero 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (weighted_projectors_mul_inverse K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((exists_bounded_conjugate_cocharacter D y a).map σ) (exists_bounded_conjugate_cocharacter D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.complex_structure_intertwine y)) (D.complex_structure_intertwine y) := by
      have := ad_mul_vec_eq_commutator (L := D.L) (block_mem_lie_algebra_iff y) (σ.symm ∘ block_mem_lie_algebra_iff y)
      rw [show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ _ = 0 from complex_structure_mul_conjugate c _, ad_zero_2] at this
      exact (congrArg (Commute · _) (map_matrix_ad σ.symm.toRingHom (block_mem_lie_algebra_iff y))).mpr (sub_eq_zero.1 this.symm).symm
    exact commute_cocharacter_of_commute b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commute_cocharacter_of_commute a k).map σ.mapMatrix).symm)
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨K, l.map s, inferInstance, inferInstance, fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, cm,
    fun a mem_level_three_of_related a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (exists_square_decomposition_of_quartic τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : exists_bounded_conjugate_cocharacter D y a ∈ ι.range := add_mem (add_mem (cont_diff_at_smul_fderiv_apply _ mem_level_three_of_related _ r1) (cont_diff_at_smul_fderiv_apply _ (inv_mem mem_level_three_of_related) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (exists_bounded_conjugate_cocharacter D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (exists_square_decomposition_of_quartic τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, exists_square_decomposition_of_quartic _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ : SurjectiveParabolicLieEndomorphism D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y := by
    rw [eg]
    refine List.prod_induction (fun M => SurjectiveParabolicLieEndomorphism D.L M ∧ IsUnit M ∧ M *ᵥ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := cocharacter_mul_inv c.1 a0
    have z : exists_bounded_conjugate_cocharacter D y a *ᵥ (σ.symm ∘ block_mem_lie_algebra_iff y) = σ.symm ∘ block_mem_lie_algebra_iff y := by
      rw [conjugate_cocharacter_mul_vec a (s := 0) (by rw [corrected_block_apply, smul_mulVec, show ad D.L ℂ (block_mem_lie_algebra_iff y) *ᵥ _ = 0 from complex_structure_mul_conjugate c _, smul_zero, zero_smul])]
      simp [exi_103]
    refine ⟨map_ad_intertwining σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (exists_bounded_conjugate_cocharacter D y a) (σ.symm ∘ block_mem_lie_algebra_iff y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ block_mem_lie_algebra_iff y = block_mem_lie_algebra_iff y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : exists_positive_trace_ratio (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((complexify_mul_vec_1 _ y).trans ((congrArg (· *ᵥ block_mem_lie_algebra_iff y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans lift_compatibility_of_intertwining)) i)
  exact ⟨of g, ideal_bound_of_field_conditions c.1 g1 g2 fx, fx, eg⟩

end finite_scale_index.H.AlgebraicFunctions
