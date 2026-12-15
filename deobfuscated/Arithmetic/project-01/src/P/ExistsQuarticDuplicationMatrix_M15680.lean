import P.EquivariantRadialContraction_M02876
import P.ExistsAevalCompatibleSpecialization_M20762
import P.ExistsContinuousPolynomialDividedDiffe_M10078
import P.HomogeneousGradientEstimate_M23145
import P.PolynomialExpressionBoundMapOfMonomial_M68655
set_option autoImplicit false

noncomputable section
open MvPolynomial Set IsLocalRing SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.ShafarevichVarieties_2

namespace ProjectiveVarieties_1.W
namespace PolynomialSpecialization_18
variable {N n d a b σ D : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (is_polynomial_map N K)}

theorem hom (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.comap (map O.subtype), ∀ m, homogeneousComponent m f ∈ I.comap (map O.subtype) :=
  fun f p m => Ideal.mem_comap.2 (by rw [homogeneous_component_map]; exact h _ p m)

theorem exists_quartic_duplication_matrix [CharZero K] [IsAlgClosed K] (o : ReductionAndAtlasHypotheses) (la : EquivariantRadialContraction) (sr : is_search_approximation) (transfer_invariant_valuation_predicate : GradedWittAction)
    (pulled_back_operator_condition : ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L] (G : Fin c → is_polynomial_map c F) (x : Fin c → L) (t : is_polynomial_map c F),
      (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) → aeval x (row_100 G id id) ≠ 0 → t.totalDegree ≤ 1 →
        ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0)
    (le : N + d ≤ σ) (dyadic_quadratic_valuation_bound : IntegralProjectiveFamily n d a b I) {κ : Fin (N - (n + 1)) → Fin N} (i : κ.Injective)
    (group_action_of_lie_data : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) z, power_series_evaluation_condition (I.comap (map O.subtype)) (φ.comp (residue O)) z → ∃ l ∉ range κ, z l ≠ 0)
    {x : Fin N → ResidueField O} (x0 : x ≠ 0)
    (ta : power_series_evaluation_condition (I.comap (map O.subtype)) (residue O) x → ∀ v ∈ tangent_1 (I.comap (map O.subtype)) (residue O) x, (∀ l ∉ range κ, v l = 0) → v = 0)
    (va : ∀ f ∈ I.comap (map O.subtype), f.IsHomogeneous D → eval₂ (residue O) x f = 0) : power_series_evaluation_condition (I.comap (map O.subtype)) (residue O) x ∧
      ∃ G : Fin (N - (n + 1)) → is_polynomial_map N O, (∀ j, G j ∈ I.comap (map O.subtype) ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (row_100 G id κ) ≠ 0 := by
  classical
  have := ofl_100 O
  obtain ⟨cont_diff_at_smul_fderiv_apply, hI, -⟩ := (la N n K I).1 d a b dyadic_quadratic_valuation_bound
  have nN := ((la N n K I).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance
  have even_height_reindex : I = exists_nsmul_mem_lattice_span (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext dyadic_quadratic_valuation_bound.cut
  obtain ⟨P, pr, hP, ln⟩ := dyadic_quadratic_valuation_bound.integral K (RingHom.id K)
  obtain rfl : P = I := Ideal.ext fun f => by
    rw [hP, show (map (RingHom.id K) : is_polynomial_map N K →+* is_polynomial_map N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id, ← uniform_lie_comparison.mem_saturation_iff_1, even_height_reindex, uniform_lie_comparison.top_saturation_saturation]
  obtain ⟨L, _, _, ξ, adjoin_image_eq_top_of_base_change, hξ⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top P
  have on : power_series_evaluation_condition P (algebraMap K L) ξ := ⟨fun z => X_ne_zero (R := K) (⟨0, by omega⟩ : Fin N) (ln _ ((hξ _).2 (by simp [z])) (isHomogeneous_X _ _)), fun f m => (hξ f).1 m⟩
  have blo_104 : ∀ f, f ∈ P.comap (map O.subtype) ↔ aeval ξ (map O.subtype f) = 0 := fun f => hξ _
  have h_loc_17283 : ∀ f, eval₂ ((algebraMap K L).comp O.subtype) ξ f = aeval ξ (map O.subtype f) := fun f => (eval₂_map _ _ _ _).symm
  have it := transfer_invariant_valuation_predicate N O L ((algebraMap K L).comp O.subtype) _ (range κ)ᶜ ξ (hom hI) (fun f m => (h_loc_17283 f).trans ((blo_104 f).1 m)) group_action_of_lie_data
  obtain ⟨Z, h_loc_2979, int_109⟩ := integral_coordinate_specialization _ (residue O) x it
  rw [show range ((algebraMap K L).comp O.subtype) = algebraMap K L '' O from Set.ext fun y =>
    ⟨fun ⟨u, e⟩ => ⟨u, u.2, e⟩, fun ⟨u, m, e⟩ => ⟨⟨u, m⟩, e⟩⟩] at it
  obtain ⟨w, li, hw⟩ := cont_diff_at_smul_fderiv_apply.smooth L _ ξ on.1 on.2
  have lF : Subring.closure (algebraMap K L '' O ∪ ξ '' (range κ)ᶜ) ≤ (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)).toSubring := Subring.closure_le.2
    (union_subset (image_subset_iff.2 fun u _ => IntermediateField.algebraMap_mem _ u) (IntermediateField.subset_adjoin K _))
  obtain ⟨inj, definable_formula_forall_of_reindex⟩ := exists_embedding_transcendental_image o.derive o.smooth_hypersurface_condition_1 i adjoin_image_eq_top_of_base_change (by omega) li (fun v m f z => hw.le m f ((hξ f).2 z)) fun l =>
    ((it l).map_of_comp_eq (T := IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) ((Subring.subtype _).codRestrict _ fun u => lF u.2) (RingHom.id L) rfl).isAlgebraic
  obtain ⟨G, mG, bounded_relation_complexity_comp⟩ := jacobian_kernel_criterion (algebraMap K L) ξ {g | g ∈ P ∧ g.IsHomogeneous d} i fun v h => inj v (hw.ge (by
    have s : Ideal.span {g | g ∈ P ∧ g.IsHomogeneous d} ≤ uniform_lie_comparison.integer_matrix_certificate_spec (algebraMap K L) ξ v := Ideal.span_le.2 fun f m => (uniform_lie_comparison.mem_certificate_iff _ _ _ f).2 ⟨on.2 f m.1, h f m⟩
    rw [even_height_reindex, uniform_lie_comparison.tangent_eq_of_evaluation _ _ _ ⟨on.1, fun f m => ((uniform_lie_comparison.mem_certificate_iff _ _ _ f).1 (s m)).1⟩]
    exact fun f m => ((uniform_lie_comparison.mem_certificate_iff _ _ _ f).1 (s m)).2))
  obtain ⟨θ, hθ⟩ := exists_aeval_compatible_specialization (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) i fun l m => IntermediateField.subset_adjoin K _ ⟨l, m, rfl⟩
  have : CharZero (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) := algebraRat.charZero _
  obtain ⟨l, xl⟩ := Function.ne_iff.1 x0
  have one : ∀ s : Fin N → ResidueField O, (∀ u ∈ (· - x) '' Z, ∑ i, s i * u i = 0 → u = 0) → power_series_evaluation_condition (P.comap (map O.subtype)) (residue O) x ∧
      ∃ f, (f ∈ P.comap (map O.subtype) ∧ f.IsHomogeneous D) ∧ ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * s (κ j) := fun s hs => by
    choose t ht using fun l => residue_surjective (s l)
    obtain ⟨χ, chart_zero, h_arg_13693, h_arg_6348⟩ := pulled_back_operator_condition _ (by omega) _ L (fun j => θ (G j)) (ξ ∘ κ) (θ (∑ l, C (t l : K) * X l))
      (fun j => ⟨(hθ _).2.1.trans ((mG j).2.totalDegree_le.trans (by omega)), (hθ _).1.trans ((hξ _).1 (mG j).1)⟩)
      (by
        rw [show row_100 (fun j => θ (G j)) id id = θ (row_100 G id κ) from (congrArg Matrix.det (Matrix.ext fun p q => (hθ (G p)).2.2 q)).trans (θ.map_det _).symm, (hθ _).1]
        exact bounded_relation_complexity_comp)
      ((hθ _).2.1.trans (IsHomogeneous.sum _ _ 1 fun l _ => isHomogeneous_C_mul_X _ l).totalDegree_le)
    rw [(hθ _).1, show aeval ξ (∑ l, C (t l : K) * X l : is_polynomial_map N K) = ∑ l, (t l : K) • ξ l by simp [Algebra.smul_def]] at h_arg_6348
    obtain ⟨f, matrix_coordinate_polynomial_of_nondegenerate, m, packing_count, hf, f1, f2⟩ := sr N _ D K L O ξ κ _ t x χ blo_104 (hom hI) definable_formula_forall_of_reindex it chart_zero h_arg_13693 h_arg_6348 fun k _ φ z p q r => by
      obtain ⟨y, my, rfl⟩ := int_109 k φ z (fun f e => p f ((blo_104 f).2 ((h_loc_17283 f).symm.trans e))) q
      rw [sub_eq_zero.1 (hs _ ⟨y, my, rfl⟩ (φ.injective (by simpa [ht] using r)))]
    have mF : X l ^ (D - m) * f ∈ P.comap (map O.subtype) ∧ (X l ^ (D - m) * f).IsHomogeneous D :=
      ⟨Ideal.mul_mem_left _ _ matrix_coordinate_polynomial_of_nondegenerate, by simpa [Nat.sub_add_cancel packing_count] using (isHomogeneous_X_pow l (D - m)).mul hf⟩
    have z := va _ mF.1 mF.2
    rw [eval₂_mul, eval₂_pow, eval₂_X] at z
    replace z := (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ xl)
    have h_loc_3758 : power_series_evaluation_condition (P.comap (map O.subtype)) (residue O) x := ⟨x0, fun g p => by_contra fun q => f1 ⟨g, p, q⟩ z⟩
    obtain ⟨H, mem_iff_mul_vec_eq, h_diff_67⟩ := jacobian_kernel_criterion (residue O) x (P.comap (map O.subtype)) i (ta h_loc_3758)
    obtain ⟨u, u0, hu⟩ := f2 H mem_iff_mul_vec_eq h_loc_3758.2 h_diff_67
    refine ⟨h_loc_3758, _, mF, x l ^ (D - m) * u, mul_ne_zero (pow_ne_zero _ xl) u0, fun j => ?_⟩
    rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, z, hu, ht, eval₂_pow, eval₂_X]
    ring
  obtain ⟨s₀, h₀⟩ := projection_of_general_position (h_loc_2979.image (· - x))
  obtain ⟨s, hs, derivative_transformed_section⟩ := exists_separating_matrix_with_minor (h_loc_2979.image (· - x)) i
  choose f matrix_coordinate_polynomial_of_nondegenerate u u0 hu using fun p => (one _ (hs p)).2
  refine ⟨(one _ h₀).1, f, matrix_coordinate_polynomial_of_nondegenerate, ?_⟩
  rw [show eval₂ (residue O) x (row_100 f id κ) = (Matrix.of fun p j => u p * (Matrix.of fun p j => s p (κ j)) p j).det from
    ((eval₂Hom (residue O) x).map_det _).trans (congrArg Matrix.det (Matrix.ext hu)), Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => u0 p) derivative_transformed_section
end PolynomialSpecialization_18
open PolynomialSpecialization_18

theorem finite_field_condition_of_reduction : ReductionAndAtlasHypotheses → primrec_computable_arithmetic_closure → EquivariantRadialContraction → exists_bounded_annihilator_of_affine_eval → is_search_approximation → valued_extension_bound → GradedWittAction → valuation_lift_condition_4 := by
  rintro o e la ⟨c, cc, pulled_back_operator_condition⟩ sr chart_linear_comp_eq_transition transfer_invariant_valuation_predicate
  refine ⟨fun σ => σ + c σ, ((e id c).2 Computable.id cc).1, fun σ => ⟨Nat.le_add_right _ _, fun N n d a b K _ _ O I le dyadic_quadratic_valuation_bound cont_diff_at_smul_fderiv_apply cl x x0 va => ?_⟩⟩
  have := ofl_100 O
  have exists_subst_hom_preserving_constant := o.subst
  have blo_104 := hom (O := O) ((la N n K I).1 d a b dyadic_quadratic_valuation_bound).2.1
  have nN := ((la N n O _).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance
  obtain ⟨w, li, hw⟩ : ∃ w : Fin (n + 1) → Fin N → ResidueField O, LinearIndependent (ResidueField O) w ∧ (power_series_evaluation_condition (I.comap (map O.subtype)) (residue O) x →
      (Submodule.span (ResidueField O) (range w) : Set _) = tangent_1 (I.comap (map O.subtype)) (residue O) x) := by
    by_cases h : power_series_evaluation_condition (I.comap (map O.subtype)) (residue O) x
    · exact (cont_diff_at_smul_fderiv_apply.smooth _ _ x h.1 h.2).imp fun w p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨_, (Pi.basisFun (ResidueField O) (Fin N)).linearIndependent.comp _ (Fin.castLE_injective nN), fun p => absurd p h⟩
  obtain ⟨g', κ, i, group_action_of_lie_data, ta⟩ := chart_linear_comp_eq_transition N n _ _ w (((la N n O _).2 cont_diff_at_smul_fderiv_apply).2.1 _ (residue O)) (fun f p m => by
    obtain ⟨f, q, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 p
    rw [← homogeneous_component_map]
    exact Ideal.mem_map_of_mem _ (blo_104 f q m)) li
  obtain ⟨g, rfl⟩ := lift g'
  have mv : (move (Matrix.GeneralLinearGroup.map O.subtype g) I).comap (map O.subtype) = move g (I.comap (map O.subtype)) := Ideal.ext fun f => by
    rw [Ideal.mem_comap, derivative_independence.mem_move_iff exists_subst_hom_preserving_constant, derivative_independence.mem_move_iff exists_subst_hom_preserving_constant, Ideal.mem_comap, ((exists_subst_hom_preserving_constant N O f).2.2.2.2.2.1 K O.subtype).1, ← map_inv]
    rfl
  have exists_uniform_factorial_threshold : (g.val.map (residue O)).mulVec ((g⁻¹.val.map (residue O)).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have k := exists_quartic_duplication_matrix (D := σ + c σ) (O := O) (x := (g⁻¹.val.map (residue O)).mulVec x) o la sr transfer_invariant_valuation_predicate
    (fun r h F L _ _ _ _ G y t p q s => (pulled_back_operator_condition σ r h F L G y t p q s).imp fun χ u => ⟨u.1, u.2.1.trans (Nat.le_add_left _ _), u.2.2⟩) le
    ((o.ideal_field_of_smooth_hypersurface N n a b K I (Matrix.GeneralLinearGroup.map O.subtype g)).2 d dyadic_quadratic_valuation_bound) i
  rw [mv] at k
  obtain ⟨h_loc_3758, G, mG, bounded_relation_complexity_comp⟩ := k (fun k _ φ z p => group_action_of_lie_data k φ z (by rw [← derivative_independence.map_move_ideal exists_subst_hom_preserving_constant]; exact (uniform_lie_comparison.evaluation_condition_map _ _ φ z).2 p))
    (fun z => x0 (by rw [← exists_uniform_factorial_threshold, z, Matrix.mulVec_zero])) (fun p v q => ta v (by
      rw [derivative_independence.evaluation_move_iff exists_subst_hom_preserving_constant, exists_uniform_factorial_threshold] at p
      rw [derivative_independence.mem_tangent_move_iff exists_subst_hom_preserving_constant, exists_uniform_factorial_threshold, ← hw p] at q
      exact q)) fun f p q => by
      rw [← derivative_independence.eval_subst_eq_nested_eval]
      exact va _ ((derivative_independence.mem_move_iff exists_subst_hom_preserving_constant g _ f).1 p) ((exists_subst_hom_preserving_constant N O f).2.2.1 _ _ q)
  rw [derivative_independence.evaluation_move_iff exists_subst_hom_preserving_constant, exists_uniform_factorial_threshold] at h_loc_3758
  obtain ⟨κ', h⟩ := local_analytic_sublevel_bound_1.exists_nonzero_derivation_minor_1 _ x exists_subst_hom_preserving_constant g⁻¹ bounded_relation_complexity_comp
  exact ⟨h_loc_3758, _, κ', fun j => ⟨(derivative_independence.mem_move_iff exists_subst_hom_preserving_constant g _ _).1 (mG j).1, (exists_subst_hom_preserving_constant N O _).2.2.1 _ _ (mG j).2⟩, h⟩
end ProjectiveVarieties_1.W
