import P.FieldRangeLeOfRatiosGenerate_M50004
import P.AdditionFormulaDerivatives_M70704

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Polynomial finite_scale_index.integral_matrix_polynomial_bound Subring LocalEvaluationField

theorem exists_algebraic_stabilizer (V : ValuationSubring ℂ) (G : Subgroup (ℂ ≃+* ℂ)) (A : Finset Alg_100) (h : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → σ ∈ G) :
    ∃ a : Alg_100, a.1 ∈ V ∧ ∀ σ, σ ∈ G ↔ σ a = a := by
  classical
  obtain ⟨a, -, -, k⟩ := exists_automorphism_determining_element V A
  haveI := (finite_orbit_of_is_algebraic (G := G) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (algebraic_number_map_is_algebraic a))).fintype
  let P : Alg_100[X] := ∏ w : MulAction.orbit G a.1, (X - .C ⟨w.1, let ⟨g, e⟩ := w.2; e ▸ (sq_le_sum_norm_pow_sq g a).2⟩)
  have e : P.map (algebraMap Alg_100 ℂ) = ∏ w : MulAction.orbit G a.1, (X - .C w.1) := by simp [P, Polynomial.map_prod]
  obtain ⟨b, m, u, w⟩ := exists_automorphism_determining_element V P.coeffs
  refine ⟨b, m, fun σ => ⟨fun s => ?_, fun s => ?_⟩⟩
  · refine IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField fun q => by simp) |>.2 ?_ u
    rintro _ ⟨c, t, rfl⟩
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 t
    have := (rat_linear_map_mem_lie_subalgebra (G := G) (C := FixedPoints.subring ℂ G) (fun _ u => u) (fun w : MulAction.orbit G a.1 => X - .C w.1)
      (fun g w => by rw [smul_sub, smul_X, smul_C]; rfl) n).2 ⟨σ, s⟩
    rwa [← e, coeff_map] at this
  · have : (P.map (algebraMap Alg_100 ℂ)).map σ.toRingHom = P.map (algebraMap Alg_100 ℂ) := Polynomial.ext fun n => by
      rw [coeff_map, coeff_map]
      by_cases z : P.coeff n = 0
      · simp [z]
      · exact w σ s _ (coeff_mem_coeffs z)
    have := congrArg (eval (σ a)) this
    simp only [e, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at this
    obtain ⟨⟨_, g, rfl⟩, -, t⟩ := Finset.prod_eq_zero_iff.1 (this.symm.trans (Finset.prod_eq_zero
      (Finset.mem_univ ⟨a.1, MulAction.mem_orbit_self _⟩) (sub_self _)))
    simpa using G.mul_mem g.2 (h (g.1⁻¹ * σ) (k _ (g.1.symm_apply_eq.2 (sub_eq_zero.1 t))))
theorem etale_inclusion_of_algebraic (etale_reduction_of_etale_coordinates : specialization_differential_valuation) {F : Type} [Field F] [Algebra Alg_100 F] {S : Subring F} {n : ℕ} {t : Fin n → S} (h : BoundedThetaHom t) {W : Subring ℂ}
    (e : (Int.castRingHom W).Etale) (q : ∀ a ∈ W, a ∈ Alg_100) : (inclusion (le_sup_left : S ≤ S ⊔ algebraic_relation_of_cofinite_specializations F W)).Etale := by
  letI := (inclusion (le_sup_left : S ≤ S ⊔ algebraic_relation_of_cofinite_specializations F W)).toAlgebra
  obtain ⟨mul_le_small_rpow, -, -, -, nm⟩ := etale_reduction_of_etale_coordinates n S t h
  haveI := (nm inferInstance).1
  haveI : FaithfulSMul S ↥(S ⊔ algebraic_relation_of_cofinite_specializations F W) := (faithfulSMul_iff_algebraMap_injective _ _).2 (inclusion_injective _)
  obtain ⟨_, exists_common_period_mod_ideal⟩ := etale_generator_criterion (R := S) (((algebraMap Alg_100 F).comp (W.subtype.codRestrict Alg_100 fun x => q _ x.2)).codRestrict (S ⊔ algebraic_relation_of_cofinite_specializations F W)
    fun x => le_sup_right (a := S) (derivation_variable_mem_supported x.2)) e Empty.elim (fun T u _ => top_unique fun x _ => by
      obtain ⟨y, r, e⟩ := (sup_le (fun y m => ⟨_, T.algebraMap_mem ⟨y, m⟩, rfl⟩) (weighted_sum_bound_1 fun c m => ⟨_, u ⟨c, m⟩, rfl⟩) :
        S ⊔ algebraic_relation_of_cofinite_specializations F W ≤ T.toSubring.map (S ⊔ algebraic_relation_of_cofinite_specializations F W).subtype) x.2
      exact (Subtype.ext e : y = x) ▸ r) fun i => i.elim
  haveI := Algebra.FinitePresentation.of_finiteType.1 exists_common_period_mod_ideal
  exact RingHom.etale_algebraMap.2 exists_large_orbit_image_subset.etale_of_formally_unramified

theorem norm_kronecker_eq_mul (van_200 : scalar_extension_hypothesis) (dec : polynomial_method_hypothesis) (etale_reduction_of_etale_coordinates : specialization_differential_valuation) : multivariate_polynomial_condition_14 := by
  intro D C s K W l H N A p hp v P M j E lv eventually_distance_bound_of_rationality hE
  classical
  haveI := A.fin.1
  obtain ⟨-, d2, d3⟩ := dec p v.V hp.out v.lt
  obtain ⟨h, e1, e2⟩ := P.exists_unique_adic_variable_lift M lv eventually_distance_bound_of_rationality j
  generalize hB : W.S j ⊔ W.B v.V.toSubring M (W.i j) = B at *
  have block_diagonal_adjoint : B ≤ W.Ari_100 M := hB ▸ sup_le (A.le_arithmetic_family_of_three_dvd lv.2) inf_le_left
  let G : Subgroup ((ℂ ≃+* ℂ) × (B ≃+* B)) :=
    { carrier := {g | DirectSumDecomposition v.V g.1 ∧ CompatibleLevelCorrespondences C g.1 M ∧ ∀ b : B, W.RationalAndLocalMatrixData g.1 M 1 b (g.2 b)}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b =>
        A.local_matrix_data_trans lv w.2.1 u.2.1 (block_diagonal_adjoint (Subtype.prop _)) (w.2.2 b) (u.2.2 _)⟩
      one_mem' := ⟨fun _ _ => Iff.rfl, .exists_root_reflection_matrix, fun b => A.local_matrix_data_refl lv.1 (block_diagonal_adjoint b.2)⟩
      inv_mem' := fun {g} u => ⟨u.1.symm, u.2.1.symm lv, fun b =>
        A.rational_and_local_matrix_data_symm (P.exists_base_coordinates_of_galois_stable_line u.1) lv u.2.1 (block_diagonal_adjoint b.2) (by simpa using u.2.2 (g.2.symm b))⟩ }
  have un : ∀ g ∈ G, ∀ (b : B) a, W.RationalAndLocalMatrixData g.1 M 1 b a → (g.2 b).1 = a := fun g u b a w =>
    let ⟨_, _, _, k⟩ := A.exists_admissible_action_iff_matrix_data (P.exists_base_coordinates_of_galois_stable_line u.1) lv u.2.1; ((k _ (block_diagonal_adjoint b.2) _).1 (u.2.2 b)).symm.trans ((k _ (block_diagonal_adjoint b.2) _).1 w)
  have ex : ∀ σ, DirectSumDecomposition v.V σ → CompatibleLevelCorrespondences C σ M → ∃ Ψ, (σ, Ψ) ∈ G := fun σ d m => by
    obtain ⟨_, Ψ, c, k⟩ := A.exists_admissible_action_iff_matrix_data (P.exists_base_coordinates_of_galois_stable_line d) lv m
    have f := fun a => A.admissible_action_fixes_level_elements (a := a) (j := j) c (P.exists_base_coordinates_of_galois_stable_line d)
    have st : ∀ Φ : W.F →+* W.F, (∀ a ∈ W.S j, Φ a = a) → (∀ a ∈ W.B v.V.toSubring M (W.i j), Φ a ∈ W.B v.V.toSubring M (W.i j)) →
        B ≤ B.comap Φ := fun Φ u w => hB.ge.trans (sup_le (fun a m => (congrArg (· ∈ B) (u a m)).mpr (hB.le (mem_sup_of_mem_left m)))
          fun a m => hB.le (mem_sup_right_1 (w a m)))
    exact ⟨Ψ.restrict B B fun a => ⟨@st Ψ f (fun _ => (c.B d lv).2) a, fun m => Ψ.symm_apply_apply a ▸ st Ψ.symm
      (fun a m => Ψ.symm_apply_eq.2 (f a m).symm) (fun a m => (c.B d lv).1 ((Ψ.apply_symm_apply a).symm ▸ m)) m⟩,
      d, m, fun b => (k _ (block_diagonal_adjoint b.2) _).2 rfl⟩
  have m768693 : ∀ σ, GeneratedFunctionAlgebra v.V σ → CompatibleLevelCorrespondences C σ M := fun σ i => let ⟨y, y', u, a, b, _⟩ := P.successor_submodule_condition σ M i lv eventually_distance_bound_of_rationality; ⟨y, y', u, a, b⟩
  obtain ⟨S, le, exists_unique_adic_variable_lift, sp, fx⟩ := van_200 p v.V W.F _ B h _ _ G (E.subtype (· ∈ B)) hp.out v.lt (A.exists_unique_adic_variable_lift j).1 e1 e2
    (fun σ i => ex σ (d2 σ i).1 (m768693 σ i)) (fun g u => ⟨u.1, fun b => ⟨fun m => Subtype.ext (un g u b _ (m.elim (A.local_matrix_data_refl_1 (P.exists_base_coordinates_of_galois_stable_line u.1) lv)
      fun m => (hE _ (Finset.mem_subtype.1 m)).2 _ u.1)), fun i => by
        obtain ⟨_, _, w, q, c, r⟩ := P.successor_submodule_condition _ M i lv eventually_distance_bound_of_rationality
        obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (P.exists_base_coordinates_of_galois_stable_line u.1) q
        let I := (Ideal.span {(p : B)}).radical
        obtain ⟨x, m, e⟩ := (hB.ge.trans (sup_le (fun a m => ⟨⟨a, hB.le (mem_sup_of_mem_left m)⟩, congrArg (Ideal.Quotient.mk I)
          (Subtype.ext (un g u _ _ (A.local_matrix_data_refl_1 (P.exists_base_coordinates_of_galois_stable_line u.1) lv m))), rfl⟩) fun a m => ⟨⟨a, hB.le (mem_sup_right_1 m)⟩, Ideal.Quotient.eq.2 (by
            obtain ⟨n, z⟩ := r Ψ t _ a m
            refine ⟨n, Ideal.mem_span_singleton.2 ⟨⟨_, hB.le (mem_sup_right_1 z)⟩, Subtype.ext ?_⟩⟩
            have := un g u ⟨a, hB.le (mem_sup_right_1 m)⟩ _ (((t.lv M lv a).2 m.1).symplectic_similitude_restriction (is_symm_congr c))
            have p0 : (p : W.F) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
            simp [this, mul_div_cancel₀ _ p0]), rfl⟩) :
          B ≤ (((Ideal.Quotient.mk I).comp g.2.toRingHom).eqLocus (Ideal.Quotient.mk I)).map B.subtype) b.2
        exact (Subtype.ext e : x = b) ▸ Ideal.Quotient.eq.1 m,
      fun c c' e w => un g u b _ (w ▸ (Subtype.ext e : c' = sq_le_sum_norm_pow_sq g.1 c) ▸ A.local_matrix_data_algebra_map c)⟩⟩)
    fun b => (A.exists_finite_valuation_neighborhood M lv _ (block_diagonal_adjoint b.2)).imp fun _ k g u w => Subtype.ext (un g u b _ (k _ w).2)
  have exists_subst_hom_preserving_constant : S ≤ B := le_sup_left.trans sp.le
  have specialize_integer_variables := ((etale_reduction_of_etale_coordinates _ _ _ (A.exists_unique_adic_variable_lift j).1).2.2.2.1 S (inclusion le)).1.2 exists_unique_adic_variable_lift
  obtain ⟨t, ht⟩ := (etale_reduction_of_etale_coordinates _ _ _ specialize_integer_variables).2.1.out
  obtain ⟨k, hk⟩ := (inferInstance : Module.Finite ℚ K).fg_top
  choose o ho using fun a : S => A.exists_finite_valuation_neighborhood M lv _ (block_diagonal_adjoint (exists_subst_hom_preserving_constant a.2))
  let G₁ : Subgroup (ℂ ≃+* ℂ) :=
    { carrier := {σ | bou_100 K σ ∧ CompatibleLevelCorrespondences C σ M ∧ ∀ a ∈ S, W.RationalAndLocalMatrixData σ M 1 a a}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b m =>
        A.local_matrix_data_trans lv w.2.1 u.2.1 (block_diagonal_adjoint (exists_subst_hom_preserving_constant m)) (w.2.2 b m) (u.2.2 b m)⟩
      one_mem' := ⟨fun _ _ => rfl, .exists_root_reflection_matrix, fun b m => A.local_matrix_data_refl lv.1 (block_diagonal_adjoint (exists_subst_hom_preserving_constant m))⟩
      inv_mem' := fun u => ⟨u.1.symm, u.2.1.symm lv, fun b m => A.rational_and_local_matrix_data_symm u.1 lv u.2.1 (block_diagonal_adjoint (exists_subst_hom_preserving_constant m)) (u.2.2 b m)⟩ }
  obtain ⟨a, measure_estimate_of_continuous_graph, ha⟩ := exists_algebraic_stabilizer v.V G₁ ((insert 1 t).biUnion o ∪ k.image fun x : K =>
      ⟨x, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom K.val)⟩) fun σ u => by
    have f : bou_100 K σ := fun x m => DFunLike.congr_fun (LinearMap.ext_on hk (f := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap)
      (g := K.val.toLinearMap) fun x m => u _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))) ⟨x, m⟩
    have w := fun b m => ho b σ fun c r => u c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, m, r⟩))
    obtain ⟨T, hT⟩ := A.exists_subring_iff_local_matrix_data f lv
    exact ⟨f, (w 1 (Finset.mem_insert_self _ _)).1, fun b m => (hT b (block_diagonal_adjoint (exists_subst_hom_preserving_constant m))).1 (Algebra.adjoin_le
      (S := subalgebraOfSubring (T.comap S.subtype)) (fun x r => (hT _ (block_diagonal_adjoint (exists_subst_hom_preserving_constant x.2))).2 (w x (Finset.mem_insert_of_mem r)).2)
        (ht.ge (trivial : (⟨b, m⟩ : S) ∈ ⊤)))⟩
  have dg : ∀ σ, DirectSumDecomposition v.V σ → CompatibleLevelCorrespondences C σ M → σ ∈ G₁ := fun σ d m => ⟨P.exists_base_coordinates_of_galois_stable_line d, m, fun b r => by
    obtain ⟨Ψ, u⟩ := ex σ d m
    simpa only [(fx ⟨b, exists_subst_hom_preserving_constant r⟩).2 r _ u] using u.2.2 ⟨b, exists_subst_hom_preserving_constant r⟩⟩
  obtain ⟨O, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := (d3 {a.1} (by simpa using algebraic_number_map_is_algebraic a)).1 (by simpa using ⟨measure_estimate_of_continuous_graph, fun σ i => (ha σ).1 (dg σ (d2 σ i).1 (m768693 σ i))⟩)
  have cl : ∀ L : Subfield ℂ, a.1 ∈ L → ∀ x ∈ O, x ∈ L := fun L u x m => Subfield.closure_le.2 (by simpa using u) (ist_100 m).2
  have permuted_coordinate_valuation_gap : S ⊔ algebraic_relation_of_cofinite_specializations W.F O ≤ B := (sup_le_sup_left (specialization_mono_1 fun x m => (ist_100 m).1) _).trans sp.le
  have gi : ∀ σ ∈ G₁, ∀ b ∈ S ⊔ algebraic_relation_of_cofinite_specializations W.F O, W.RationalAndLocalMatrixData σ M 1 b b := fun σ u b m => by
    obtain ⟨T, hT⟩ := A.exists_subring_iff_local_matrix_data u.1 lv
    refine (hT b (block_diagonal_adjoint (permuted_coordinate_valuation_gap m))).1 (sup_le (fun x r => (hT x (block_diagonal_adjoint (exists_subst_hom_preserving_constant r))).2 (u.2.2 x r)) (weighted_sum_bound_1 fun c r => (hT _ (specialization_relation_le_arithmetic_family (derivation_variable_mem_supported r))).2 ?_) m)
    simpa only [(Subtype.ext (cl (σ.toRingHom.eqLocusField (.id ℂ)) ((ha σ).1 u) _ r) : sq_le_sum_norm_pow_sq σ c = c)] using A.local_matrix_data_algebra_map (σ := σ) (M := M) c
  have fs : ∀ σ, W.absolute_value_profile_condition (S ⊔ algebraic_relation_of_cofinite_specializations W.F O) σ → σ ∈ G₁ := fun σ u => (ha σ).2 (u a (mem_sup_right_1 (derivation_variable_mem_supported (matrix_criterion_of_valuation_reduction _ (Finset.mem_singleton_self _)))))
  exact ⟨S ⊔ algebraic_relation_of_cofinite_specializations W.F O, ⟨le.trans le_sup_left, RingHom.Etale.stableUnderComposition _ _ exists_unique_adic_variable_lift (etale_inclusion_of_algebraic etale_reduction_of_etale_coordinates specialize_integer_variables def_101 (cl Alg_100.toSubfield a.2)),
    (le_sup_right.trans hB.le).trans (sp.ge.trans (sup_le_sup_right le_sup_left _)), A.generation_bounds_of_le_sup P.exists_fixed_tripotent_of_idempotent lv (le.trans le_sup_left) (permuted_coordinate_valuation_gap.trans hB.ge),
    fun σ => ⟨fun u => (fs σ u).2.1, fun u => u.elim (fun u => gi σ (fs σ u)) fun d b m y y' w z q c =>
      gi σ (dg σ d ⟨y, y', w, q, c⟩) b m y y' w z q c⟩⟩, permuted_coordinate_valuation_gap, fun b m =>
        mem_sup_of_mem_left ((fx ⟨b, (hE b m).1⟩).1 (Finset.mem_subtype.2 m))⟩

end finite_scale_index.extended_lie_algebra
