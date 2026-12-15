import P.ExistsMultipleOfEigenvalueMem_M71375
import P.AutomorphyFactorAction_M72960
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.Z.Ari_100
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation finite_scale_index.H finite_scale_index.L finite_scale_index.fib_100
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators Alg_100)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.analytic_on_complex_ball (smooth_continuity_condition_2)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition)
variable {M k l : ℕ} {D : IsHypersurfacePresentation} {α : transform_compatible D.n ℚ} {γ : matrix_transformation_group D.n} {x y : complex_coordinate_condition D.n ℝ} {f f' : complex_coordinate_condition D.n ℝ → ℂ} {ι ι' : Type}

def hypersurface_coefficient_family (E : Set (ι → ℂ)) (z : ι → ℂ) : Prop := ∀ P : MvPolynomial ι ℂ, (∀ e ∈ E, eval e P = 0) → eval z P = 0
theorem hypersurface_coefficient_family.map {E : Set (ι → ℂ)} {E' : Set (ι' → ℂ)} {z : ι → ℂ} (h : hypersurface_coefficient_family E z) (g : ι' → ι) (m : ∀ e ∈ E, e ∘ g ∈ E') :
    hypersurface_coefficient_family E' (z ∘ g) := fun P a => (eval_rename _ _ _).symm.trans (h _ fun e b => (eval_rename _ _ _).trans (a _ (m e b)))
theorem hypersurface_coefficient_family.eq {E : Set (ι → ℂ)} {z : ι → ℂ} (h : hypersurface_coefficient_family E z) (P Q : MvPolynomial ι ℂ) (a : ∀ e ∈ E, eval e P = eval e Q) :
    eval z P = eval z Q := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ fun e b => (map_sub _ _ _).trans (sub_eq_zero.2 (a e b))))
theorem ev_algebra_map_mul [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (c : ℂ) (u : ι → ℂ) :
    eval (c • u) P = c ^ k * eval u P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  rw [← h (mem_support_iff.1 a), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by simp [mul_pow])
theorem div_eq_of_sub_lt_inv_sq (θ : complex_coordinate_condition D.n ℝ → ι → ℂ) (c₀ : ι) (x : complex_coordinate_condition D.n ℝ) : exists_intermediate_field_with_indep_generators θ c₀ x = (θ x c₀)⁻¹ • θ x :=
  _root_.funext fun _ => div_eq_inv_mul _ _
theorem exists_point_of_nonvanishing_product [Fintype ι] {θ : complex_coordinate_condition D.n ℝ → ι → ℂ} {𝒯} (h : D.Base M θ 𝒯) {c₀ : ι} {u : ι → ℂ}
    (z : hypersurface_coefficient_family {e | ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ e = exists_intermediate_field_with_indep_generators θ c₀ x} u) (t : ∃ T ∈ 𝒯, ∏ i ∈ T, u i ≠ 0) :
    ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ u = exists_intermediate_field_with_indep_generators θ c₀ x := by
  have o : u c₀ = 1 := by
    simpa only [eval_X, map_one] using z.eq (MvPolynomial.X c₀) 1 (by
      rintro _ ⟨x, -, a, rfl⟩
      rw [eval_X, map_one]; exact div_self a)
  obtain ⟨x, m, p⟩ := h.model.image u (Function.ne_iff.2 ⟨c₀, o.trans_ne one_ne_zero⟩) t fun k P a b => z P (by
    rintro _ ⟨x, m, -, rfl⟩
    rw [div_eq_of_sub_lt_inv_sq, ev_algebra_map_mul a, b x m, mul_zero])
  exact ⟨x, m, (right_coordinate_ne_zero p c₀).1 (o.trans_ne one_ne_zero), _root_.funext fun b =>
    ((congrArg (u b / ·) o).trans (div_one _)).symm.trans (ratio_eq_of_homogeneous_elimination_1 p c₀ b)⟩

theorem tripotent_decomposition_mul (h : D.OrthogonalTripotentDecomposition M k f) (h' : D.OrthogonalTripotentDecomposition M l f') : D.OrthogonalTripotentDecomposition M (k + l) fun y => f y * f' y :=
  ⟨(intertwining_condition D).mul_mem h.1 h'.1, fun γ g y m => by beta_reduce; rw [h.2 γ g y m, h'.2 γ g y m]; ring⟩
theorem orthogonal_decomposition_pow (h : D.OrthogonalTripotentDecomposition M k f) (l : ℕ) : D.OrthogonalTripotentDecomposition M (k * l) fun y => f y ^ l :=
  ⟨(intertwining_condition D).pow_mem h.1 l, fun γ g y m => by beta_reduce; rw [h.2 γ g y m]; ring⟩
variable (cn : smooth_continuity_condition_2) (c : HomogeneousConePresentation D) (I : D.OrderedFamilyIso D α) (L : ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α * inv_height_bound_iff_mul_mem γ = inv_height_bound_iff_mul_mem δ * α)
include cn c I L
theorem exists_level_multiple_for_transform (h : D.OrthogonalTripotentDecomposition 3 k f) : D.OrthogonalTripotentDecomposition M k (analytic_matrix_data.height_estimate_of_quartic_duplication D (exists_positive_trace_ratio α) k f) := by
  refine ⟨analytic_matrix_data.K.automorphic_transform_mem cn lie_norm_bound lie_matrix_norm_bound c (analytic_matrix_data.K.finite_family_of_ordered_iso I) h.1, fun γ g y m => ?_⟩
  obtain ⟨δ, d, e⟩ := L γ g
  have z : ∀ γ : matrix_transformation_group D.n, (exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => (exists_positive_trace_ratio A).map ofRealHom) e
  simp only [matrix_transform_mul_1, action_matrix_mul_vec, Matrix.map_mul] at e0
  have e1 := ((analytic_matrix_data.K.automorphy_factor_action cn (analytic_matrix_data.K.lift_satisfies_family_condition cn g) m).2 _).symm.trans ((congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · y) e0).trans
    ((analytic_matrix_data.K.automorphy_factor_action cn (analytic_matrix_data.K.finite_family_of_ordered_iso I) m).2 _))
  have e2 : D.automorphy_factor_pow_ne_zero_and_continuous ((exists_positive_trace_ratio α).map ofReal) (arithmeticAction_1 γ y) * D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y =
      D.automorphy_factor_pow_ne_zero_and_continuous (δ.1.map Int.cast) (aeval_preserves_congruence D α y) * D.automorphy_factor_pow_ne_zero_and_continuous ((exists_positive_trace_ratio α).map ofReal) y := by rw [← z, ← z]; exact e1
  have spe_100 : aeval_preserves_congruence D α (arithmeticAction_1 γ y) = arithmeticAction_1 δ (aeval_preserves_congruence D α y) := by rw [← eval_mul_arithmetic_action, ← eval_mul_arithmetic_action, ← paired_matrix_action_mul, e, paired_matrix_action_mul]
  change f (aeval_preserves_congruence D α (arithmeticAction_1 γ y)) / _ = _ * (f (aeval_preserves_congruence D α y) / _)
  rw [spe_100, h.2 δ d _ (mul_vec_apply_mem_subring I m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (analytic_matrix_data.K.automorphy_factor_action cn (analytic_matrix_data.K.finite_family_of_ordered_iso I) (rescaled_vector_mem g m)).1)
    (pow_ne_zero _ (analytic_matrix_data.K.automorphy_factor_action cn (analytic_matrix_data.K.finite_family_of_ordered_iso I) m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem exists_extension_of_frame (C : D.LevelIndexedCoordinateFamily) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) {c₀ : Fin (C.r M)} {a : Fin (C.r 3)} {z : Fin (C.r M) ⊕ Fin (C.r 3) → ℂ}
    (h : hypersurface_coefficient_family {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e ∘ .inl = exists_intermediate_field_with_indep_generators (C.θ M) c₀ x ∧ e ∘ .inr = exists_intermediate_field_with_indep_generators (C.θ 3) a (aeval_preserves_congruence D α x)} z)
    (m : x ∈ D.X) (n : C.θ M x c₀ ≠ 0) (e : z ∘ .inl = exists_intermediate_field_with_indep_generators (C.θ M) c₀ x) : z ∘ .inr = exists_intermediate_field_with_indep_generators (C.θ 3) a (aeval_preserves_congruence D α x) := by
  obtain ⟨k, -, h3⟩ := (def_100 C).full
  obtain ⟨K, K0, hM⟩ := (C.base M M0 lie_word_functional_list).1.full
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero K0.ne'
  have f := fun b => exists_level_multiple_for_transform cn c I L ((h3 1 fun y => C.θ 3 y b).2 ⟨_, isHomogeneous_X ℂ b, fun y _ => (eval_X _).symm⟩)
  choose B evr_100 blm_100 using fun a b => (hM (k * 1) _).1 ((show k * 1 * K + k * 1 = (K + 1) * (k * 1) by ring) ▸
    tripotent_decomposition_mul (orthogonal_decomposition_pow (f a) K) (f b))
  have com_109 : ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ∃ J, J ≠ 0 ∧ ∀ a b,
      eval (exists_intermediate_field_with_indep_generators (C.θ M) c₀ x) (B a b) = J * (C.θ 3 (aeval_preserves_congruence D α x) a ^ K * C.θ 3 (aeval_preserves_congruence D α x) b) := fun x m n =>
    ⟨_, mul_ne_zero (pow_ne_zero (k * 1) (inv_ne_zero n)) (pow_ne_zero (K + 1) (inv_ne_zero (pow_ne_zero (k * 1)
      (analytic_matrix_data.K.automorphy_factor_action cn (analytic_matrix_data.K.finite_family_of_ordered_iso I) m).1))), fun a b => by
        rw [div_eq_of_sub_lt_inv_sq, ev_algebra_map_mul (evr_100 a b), ← blm_100 a b x m]
        change _ * ((C.θ 3 (aeval_preserves_congruence D α x) a / _) ^ K * (C.θ 3 (aeval_preserves_congruence D α x) b / _)) = _
        generalize D.automorphy_factor_pow_ne_zero_and_continuous ((exists_positive_trace_ratio α).map ofReal) x ^ (k * 1) = j
        ring⟩
  have r : ∀ (s t s' t' : Fin (C.r 3)) (P Q : MvPolynomial (Fin (C.r 3)) ℂ), (∀ w : Fin (C.r 3) → ℂ,
      w s ^ K * w t * eval (fun b => w b / w a) P = w s' ^ K * w t' * eval (fun b => w b / w a) Q) →
      C.θ 3 (aeval_preserves_congruence D α x) s ^ K * C.θ 3 (aeval_preserves_congruence D α x) t * eval (z ∘ .inr) P =
        C.θ 3 (aeval_preserves_congruence D α x) s' ^ K * C.θ 3 (aeval_preserves_congruence D α x) t' * eval (z ∘ .inr) Q := fun s t s' t' P Q w => by
    have := h.eq (rename .inl (B s t) * rename .inr P) (rename .inl (B s' t') * rename .inr Q) (by
      rintro y ⟨x, m, n, e, e'⟩
      obtain ⟨J, -, blo_104⟩ := com_109 x m n
      simp only [map_mul, eval_rename, e, e', blo_104, mul_assoc J]
      exact congrArg _ (w _))
    obtain ⟨J, complex_block_matrix, blo_104⟩ := com_109 x m n
    simp only [map_mul, eval_rename, e, blo_104, mul_assoc J] at this
    exact mul_left_cancel₀ complex_block_matrix this
  funext b
  change z (.inr b) = C.θ 3 (aeval_preserves_congruence D α x) b / C.θ 3 (aeval_preserves_congruence D α x) a
  obtain ⟨s, s0⟩ := Function.ne_iff.1 ((def_100 C).model.ne _ (mul_vec_apply_mem_subring I m))
  have r1 := r a a a b (MvPolynomial.X b) (MvPolynomial.X a) fun w => by simp only [eval_X]; ring
  have r2 := r a a a a (MvPolynomial.X a) 1 fun w => by by_cases o : w a = 0 <;> simp [o]
  have add_le_mul_add_div := r s s a a (MvPolynomial.X b) (MvPolynomial.X s ^ (K + 1) * MvPolynomial.X b) fun w => by
    by_cases o : w a = 0
    · simp [o]
    · simp only [map_mul, map_pow, eval_X, div_pow]
      field_simp
      ring
  simp only [eval_X, map_one, Function.comp_apply] at r1 r2 add_le_mul_add_div
  generalize C.θ 3 (aeval_preserves_congruence D α x) = w at r1 r2 add_le_mul_add_div s0
  by_cases o : w a = 0
  · rw [o, mul_zero, zero_mul] at add_le_mul_add_div
    rw [o, div_zero]
    exact (mul_eq_zero.1 add_le_mul_add_div).resolve_left (mul_ne_zero (pow_ne_zero _ s0) s0)
  · rw [mul_left_cancel₀ (mul_ne_zero (pow_ne_zero K o) o) r2, mul_one, mul_assoc] at r1
    exact (eq_div_iff o).2 ((mul_comm _ _).trans (mul_left_cancel₀ (pow_ne_zero K o) r1))
omit cn c I L

variable (C : D.LevelIndexedCoordinateFamily) {σ : ℂ ≃+* ℂ}
theorem zeta_mem_algebraic_numbers (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) : C.ζ M ∈ Alg_100 := mem_algebraicClosure_iff.2 (C.base M M0 lie_word_functional_list).2
theorem eq_zero_of_all_conjugates_killed {θ : complex_coordinate_condition D.n ℝ → ι → ℂ} (h : SiegelGeometry.F.FilteredMatrixExpansion D.X θ σ x y) (a : ι) : θ y a ≠ 0 ↔ θ x a ≠ 0 :=
  (right_coordinate_ne_zero h.2.2 a).trans (map_ne_zero σ)
theorem filtered_expansion_entries {θ : complex_coordinate_condition D.n ℝ → ι → ℂ} (h : SiegelGeometry.F.FilteredMatrixExpansion D.X θ σ x y) (a b : ι) : σ (exists_intermediate_field_with_indep_generators θ a x b) = exists_intermediate_field_with_indep_generators θ a y b :=
  (map_div₀ σ _ _).trans (ratio_eq_of_homogeneous_elimination_1 h.2.2 a b).symm
theorem exists_frame_representative (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (unit_equation_ratio_height_le : σ (C.ζ 3) = C.ζ 3) (blo_106 : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₁}
    (n : C.θ 3 x c₁ ≠ 0) (h : ∀ i, σ (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ x i) = exists_intermediate_field_with_indep_generators (C.θ 3) c₁ x i) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ u, C.GaloisLevelCompatibility σ x (arithmeticAction_1 γ x) u ∧ ConjugatePeriodLattice M (u M) 1 := by
  obtain ⟨x', u, a, b⟩ := (C.ex M σ M0 lie_word_functional_list blo_106).1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl unit_equation_ratio_height_le).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1
  obtain ⟨γ, g, rfl⟩ := ((def_100 C).sep _ m _ j.2.1).1 (homogeneous_elimination_of_weighted_matrix n ((eq_zero_of_all_conjugates_killed j _).2 n) fun i => (filtered_expansion_entries j _ i).symm.trans (h i))
  exact ⟨γ, g, u, a, b⟩

theorem norm_kronecker_eq_mul (cn : smooth_continuity_condition_2) (ch : holds_after_finite_extension.differential_continuity_condition_36) (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (exists_alg_equiv_of_fixed_values : relation_ideal_of_orbit_vanishing) (ga : number_field_prime_condition_16) : multivariate_polynomial_condition_14 := by
  intro D C M a 𝒜 c₀ L p m n
  obtain ⟨c, -⟩ := ch D
  have lie_word_functional_list := prime_power_modulus_comparison L
  refine ⟨fun y hy t => ?_, fun c₁ j n1 => ?_⟩
  · have z : hypersurface_coefficient_family {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e = weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x} y := fun P h => hy P (exists_alg_equiv_of_fixed_values _ _ P fun σ s => by
      have blo_106 := s _ (zeta_mem_algebraic_numbers C L.1 lie_word_functional_list)
      obtain ⟨x, u, a1, a2⟩ := (C.ex M σ L.1 lie_word_functional_list blo_106).1 p m
      have j := (C.ex M σ L.1 lie_word_functional_list blo_106).2 _ _ _ a1 a2
      exact h _ ⟨x, j.2.1, (eq_zero_of_all_conjugates_killed j _).2 n, _root_.funext
        (ga D C M a 𝒜 σ p x u L (s _ (zeta_mem_algebraic_numbers C three_pos dvd_rfl)) blo_106 a1 a2 c₀)⟩)
    obtain ⟨x, a1, a2, a3⟩ := exists_point_of_nonvanishing_product (C.base M L.1 lie_word_functional_list).1 (z.map .inl (by
      rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl⟩)) t
    refine ⟨x, a1, a2, _root_.funext ?_⟩
    rintro (j | ⟨i, s, b⟩)
    · exact (congrFun a3 j).symm
    · exact (congrFun (exists_extension_of_frame cn c (L.2.1.choose_spec.2 i).1.1 (L.2.2 i) C L.1 lie_word_functional_list (a := s)
        (z.map (Sum.map id fun b => (i, s, b)) (by rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl, rfl⟩)) a1 a2 a3) b).symm
  · rw [← IntermediateField.isAlgebraic_adjoin_iff]
    have k : ∀ i, exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p i ∈ IntermediateField.adjoin ℚ (Set.range (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p)) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    haveI : Countable (IntermediateField.adjoin ℚ (Set.range (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p))) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans (max_le (max_le Cardinal.mk_le_aleph0
        (Set.finite_range _).countable.le_aleph0) le_rfl))
    generalize IntermediateField.adjoin ℚ (Set.range (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p)) = F at *
    haveI : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
    haveI : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
    have z : ∀ M, 0 < M → 3 ∣ M → C.ζ M ∈ algebraicClosure F ℂ := fun M a b =>
      mem_algebraicClosure_iff.2 ((C.base M a b).2.tower_top F)
    have : IsAlgebraic (algebraicClosure F ℂ) (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p j) := (weighted_projectors_mul_inverse (algebraicClosure F ℂ).toSubfield
      ((Algebraic.countable F ℂ).mono fun a h => mem_algebraicClosure_iff.1 h).to_subtype).2.1 _
        ((Set.countable_range fun γ : matrix_transformation_group D.n => weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ (arithmeticAction_1 γ p) j).mono (by
          rintro _ ⟨σ, s, rfl⟩
          have unit_equation_ratio_height_le := s _ (z 3 three_pos dvd_rfl)
          have blo_106 := s _ (z M L.1 lie_word_functional_list)
          obtain ⟨γ, -, u, a1, a2⟩ := exists_frame_representative C L.1 lie_word_functional_list unit_equation_ratio_height_le blo_106 m n1 fun i =>
            s _ ((algebraicClosure F ℂ).algebraMap_mem ⟨_, k i⟩)
          exact ⟨γ, (ga D C M a 𝒜 σ p _ u L unit_equation_ratio_height_le blo_106 a1 a2 c₀ j).symm⟩))
    exact this.restrictScalars F

end finite_scale_index.Z.Ari_100
