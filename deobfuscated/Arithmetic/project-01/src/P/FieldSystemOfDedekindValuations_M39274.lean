import P.BihomogeneousAtlasHypotheses_M32477
import P.IsIntegralOfPrimeLocalTests_M27245
import P.ScaledFromColsWeightLe_M62632
import P.ExistsValuationComparisonFamily_M15359
import P.ExistsNormalizedGenericPoint_M22247
import P.AdditionFormulaDerivatives_M36425
import P.ExistsChartForParameterFiber_M41044

set_option autoImplicit false
namespace ProjectiveVarieties_1.D
open MvPolynomial hiding funext
open IsLocalRing ProjectiveVarieties_1.B ProjectiveVarieties_1.B.AdjointGeneratingTriple ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
theorem field_system_of_dedekind_valuations : DedekindValuationHypotheses → homogeneous_representatives_mod_ideal → system_label_condition → valuation_derivation_transfer := by
  intro o matrix_reduction_of_auxiliary_bounds pr N n d a b K _ _ O I m cont_diff_at_smul_fderiv_apply R _ _ x V y D admissible_weight_valuation_bound_1 ⟨hV, v3, le_mul_pow_succ_of_div_le⟩ exists_valuation_comparison_family
  obtain ⟨-, -, measure_element, e₀, cn⟩ := matrix_reduction_of_auxiliary_bounds N n d a b K O I m cont_diff_at_smul_fderiv_apply
  have nN : n + 1 ≤ N := ((o.exists_bihomogeneous_coordinates N n O _).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance
  have mem_prime_ideal_iff_dvd : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  have h_loc_6023 : exists_nsmul_mem_lattice_span I = I := le_antisymm (W.mv_polynomial_differential_condition.pol_102 m).2 (uniform_lie_comparison.ideal_le_lattice_closure I)
  obtain ⟨ψ, hψ, exi_115⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ (z : Fin N → R) f, aeval z (map O.subtype f) = eval₂ ψ z f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun z f => eval₂_map _ _ _ f⟩
  have blo_104 : ∀ f ∈ I.comap (map O.subtype), ∀ k, homogeneousComponent k f ∈ I.comap (map O.subtype) := fun f h k =>
    Ideal.mem_comap.2 (adjoint_translation_formula.corrected_block_apply O.subtype k f ▸ ((o.exists_bihomogeneous_coordinates N n K I).1 d a b m).2.1 _ h k)
  have ExtendedLieSubalgebraData : ∀ f ∈ I.comap (map O.subtype), ∀ k, f.IsHomogeneous k → eval₂ ψ x f = 0 := fun f h k q =>
    (exi_115 x f).symm.trans ((admissible_weight_valuation_bound_1.1 _ k (q.map _)).1 h)
  have x0 : ∀ l, x l ≠ 0 := fun l z => measure_element l (uniform_lie_comparison.ideal_le_lattice_closure _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2
    ((admissible_weight_valuation_bound_1.1 _ 1 ((isHomogeneous_X O l).map _)).2 (by rw [map_X, aeval_X, z])))))
  have mem_valuation_subring_away_from_divisors : ∀ c : K, algebraMap K R c ∈ V → c ∈ O := fun c h => hV.le h
  have can := W.eventually_zero_of_wronskian_eq_zero.exists_lift_for_all_common_zeros cont_diff_at_smul_fderiv_apply.smooth
  simp only [exi_115] at v3 le_mul_pow_succ_of_div_le
  generalize I.comap (map O.subtype) = J at v3 le_mul_pow_succ_of_div_le mem_prime_ideal_iff_dvd blo_104 ExtendedLieSubalgebraData can cn
  have coordinate_components_invariant_1 : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) w, power_series_evaluation_condition J (φ.comp (residue O)) w → ∀ f ∈ exi_118 J,
      eval₂ (φ.comp (residue O)) w f = 0 := fun k _ φ w h f q =>
    (eval₂_map _ _ _ f).symm.trans (((uniform_lie_comparison.evaluation_condition_ideal_iff _ φ w).2 ((uniform_lie_comparison.evaluation_condition_map _ J φ w).2 h)).2 _ q)
  generalize exi_118 J = P at v3 le_mul_pow_succ_of_div_le cn coordinate_components_invariant_1
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have definable_bounded_exists : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, conjugate_matrix_action_bound, bounded_complexity_polynomial_locus⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have map_zeta_ratio_inv_action : ∀ l, z l l = 1 := fun l => (conjugate_matrix_action_bound l l).trans (div_self (x0 l))
  have symplectic_comparison_of_auxiliary_bounds : ∀ l (f : is_polynomial_map N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← bounded_complexity_polynomial_locus, adjoint_translation_formula.scaled_from_cols_weight_le ψ _ _ h, inv_pow, div_eq_inv_mul]
  have symplectic_matrix_satisfies_system : ∀ l, ∀ f ∈ J, ∀ k, f.IsHomogeneous k → eval₂ ψ (z l) f = 0 := fun l f q k h => by rw [symplectic_comparison_of_auxiliary_bounds l _ _ h, ExtendedLieSubalgebraData f q k h, zero_div]
  have mem_zero_locus_iff : ∀ l (f : is_polynomial_map N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [symplectic_comparison_of_auxiliary_bounds l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : is_polynomial_map N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (mem_zero_locus_iff l f k h).1).eq_of_not_lt (mt (mem_zero_locus_iff l f k h).2.1 a)
  have h_mem_446 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (mem_zero_locus_iff l (X j) 1 (isHomogeneous_X _ j)).1
  have h_mem_1566 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (mem_zero_locus_iff (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have integer_height_one_prime : ∀ l (w : R), ∃ (c : K) (f g : is_polynomial_map N O), V.valuation (eval₂ ψ (z l) f) = 1 ∧ V.valuation (eval₂ ψ (z l) g) = 1 ∧
      w = algebraMap K R c * (eval₂ ψ (z l) f / eval₂ ψ (z l) g) := fun l w => by
    obtain ⟨c, f, g, s, evr_100, blm_100, def_100, par_102, e⟩ := le_mul_pow_succ_of_div_le w
    exact ⟨c, f, g, v1 l f s evr_100 def_100, v1 l g s blm_100 par_102, by
      rw [symplectic_comparison_of_auxiliary_bounds l f s evr_100, symplectic_comparison_of_auxiliary_bounds l g s blm_100, div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← e]⟩
  have exists_chart_for_parameter_fiber : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (d' : ℕ) (F : Fin (N - (n + 1)) → is_polynomial_map N O)
      (κ : Fin (N - (n + 1)) → Fin N), (∀ j, F j ∈ J ∧ (F j).IsHomogeneous d') ∧ (∀ j, z l j ∈ U) ∧ U.valuation (eval₂ ψ (z l) (row_100 F id κ)) = 1 ∧
        V.valuation (eval₂ ψ (z l) (row_100 F id κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l₀, hl⟩ := AdjointGeneratingTriple.exi_138 U x0
    simp only [← conjugate_matrix_action_bound] at hl
    obtain ⟨φ, w, -, b, e⟩ := uniform_points_of_dehomogenization_2 ψ h hl
    obtain ⟨k, _, φ', x', n0, hx⟩ := pr N O (ResidueField U) ((residue U).comp φ) (residue U ∘ w) fun q => one_ne_zero
      (((residue U).map_one.symm.trans (congrArg (residue U) (Subtype.ext ((b l₀).trans (map_zeta_ratio_inv_action l₀)).symm))).trans (congrFun q l₀))
    have un : ∀ (f : is_polynomial_map N O) s, f.IsHomogeneous s → eval₂ (φ'.comp (residue O)) x' f ≠ 0 → U.valuation (eval₂ ψ (z l₀) f) = 1 := fun f s q r => by
      rw [← e]
      exact (U.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 fun t => r (hx f s q ((eval₂_comp_left _ _ _ f).symm.trans t)))
    have on : ∀ f ∈ J, eval₂ (φ'.comp (residue O)) x' f = 0 := adjoint_translation_formula.all blo_104 (P := RingHom.ker (eval₂Hom (φ'.comp (residue O)) x')) fun f q s r =>
      by_contra fun t => (valuation_eq_one_iff_mem_and_inv_mem.1 (un f s r t)).1 (symplectic_matrix_satisfies_system l₀ f q s r)
    obtain ⟨l, analytic_at_of_local_condition⟩ := Function.ne_iff.1 n0
    obtain ⟨d', F, S, κ, f1, f2, r⟩ := adjoint_translation_formula.exists_chart_for_parameter_fiber o.finite_ring_of_reduction o.gen _ blo_104 can x' l analytic_at_of_local_condition on
    have hm := (o.gen N O _ F).2.2.1 d' _ (fun j => (f1 j).2) id κ
    have u1 : U.valuation (z l₀ l) = 1 := by simpa only [eval₂_X] using un (X l) 1 (isHomogeneous_X _ l) (by rwa [eval₂_X])
    have adjoint_conjugate_bracket_coordinates : z l = (z l₀ l)⁻¹ • z l₀ := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, conjugate_matrix_action_bound, conjugate_matrix_action_bound, conjugate_matrix_action_bound, div_div_div_cancel_right₀ (x0 l₀)]
    refine ⟨l, S, d', F, κ, f1, fun j => ?_, ?_, v1 l _ _ hm fun q => f2 (coordinate_components_invariant_1 k φ' x' ⟨n0, on⟩ _ q), r⟩
    · rw [adjoint_conjugate_bracket_coordinates]
      exact mul_mem (valuation_eq_one_iff_mem_and_inv_mem.1 u1).2.2 (hl j)
    · rw [adjoint_conjugate_bracket_coordinates, adjoint_translation_formula.scaled_from_cols_weight_le ψ _ _ hm, map_mul, map_pow, map_inv₀, u1, un _ _ hm f2, inv_one, one_pow, one_mul]
  have derivation_relation_of_vanishing : ∀ (l : Fin N) (S : Fin n → Fin N) (F : Fin (N - (n + 1)) → is_polynomial_map N O) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, eval₂ ψ (z l) (F j) = 0) →
      V.valuation (eval₂ ψ (z l) (row_100 F id κ)) = 1 → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (eval_complexity_bound D u) ≤ V.valuation (eval_complexity_bound D fun k => z l (S k)) := fun l S F κ pair_eq_code_of_equality a r u hu => AdjointGeneratingTriple.bound D fun i => by
    have k := valuation_jacobian_estimate D ψ h_mem_1566 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (h_mem_446 l) F κ pair_eq_code_of_equality a
      (M := Submodule.span V (Set.range fun k => AdjointGeneratingTriple.exists_monic_division_degree_bound D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, map_zeta_ratio_inv_action, show AdjointGeneratingTriple.exists_monic_division_degree_bound D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨c, f, g, evr_100, blm_100, e⟩ := integer_height_one_prime l (u i)
    have h_mem_1919 : c ∈ O := mem_valuation_subring_away_from_divisors c (adjoint_translation_formula.algebraic_relation_of_cofinite_specializations (u := eval₂ ψ (z l) f / eval₂ ψ (z l) g) (by rw [map_div₀, evr_100, blm_100, div_one]) (by rw [← e]; exact hu i))
    have k' := k (C ⟨c, h_mem_1919⟩ * f)
    rw [eval₂_mul, eval₂_C] at k'
    rw [e, ← mul_div_assoc, ← hψ ⟨c, h_mem_1919⟩]
    exact valuation_eval_degree_bound D (a := ⟨_, mul_mem (h_mem_1566 _) (valuation_eq_one_iff_mem_and_inv_mem.1 evr_100).2.1⟩) (b := ⟨_, (valuation_eq_one_iff_mem_and_inv_mem.1 blm_100).2.1⟩) (valuation_eq_one_iff_mem_and_inv_mem.1 blm_100).2.2 k' (k g)
  obtain ⟨l₀, S₀, d₀, F₀, infinite_place_bounds_1, f₀, -, -, u₀, r₀⟩ := exists_chart_for_parameter_fiber V h_mem_1566
  have c₀ := derivation_relation_of_vanishing l₀ S₀ F₀ infinite_place_bounds_1 (fun j => symplectic_matrix_satisfies_system _ _ (f₀ j).1 _ (f₀ j).2) u₀ r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := adjoint_translation_formula.exists_coordinates_with_nonsingular_jacobian (V := V) D (fun w => by
    obtain ⟨c, f, g, evr_100, blm_100, e⟩ := integer_height_one_prime l₀ w
    refine ⟨c, _, (V.valuation_le_one_iff _).1 ?_, e⟩
    rw [map_div₀, evr_100, blm_100, div_one]) exists_valuation_comparison_family.dual
  have family_projection_1 := nz u0 (c₀ u hu)
  refine ⟨_, family_projection_1, c₀, fun M g g_of_lefschetz_and_symmetric_operators le U hU => ?_⟩
  have h_mem_2072 : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, d', F, κ, f1, h_loc_9732, weight_sequence_element_2, h_loc_9419, r⟩ := exists_chart_for_parameter_fiber U h_mem_2072
  refine ⟨fun k => z l (S k), fun k => h_loc_9732 _, ?_⟩
  rw [one_mul]
  have h_loc_15331 : UniformBounds_1.OrthogonalTripotentDecomposition (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ ValuedIntermediateField_2.exi_112 n) := by
    have := ValuedIntermediateField_2.exists_valuation_comparison_family (ValuedIntermediateField_2.exi_112 n) exists_valuation_comparison_family
    rwa [show y ∘ ValuedIntermediateField_2.exi_112 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (row_100 F id κ)) = 1 →
      W.valuation g ≤ W.valuation (eval_complexity_bound D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← bounded_complexity_polynomial_locus] at e
    simp only [conjugate_matrix_action_bound] at b ⊢
    exact (o.intermediate_valuation_condition_60 N n d' 0 M K O R _ Empty Unit ψ F Empty.elim _ Fin.elim0 (fun _ => x) _ g (fun j => (f1 j).2)
      (fun _ => ((o.gen N O _ F).1 R ψ x).1.2 ⟨definable_bounded_exists, fun j => ExtendedLieSubalgebraData _ (f1 j).1 _ (f1 j).2⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (admissible_weight_valuation_bound_1.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_loc_15331
      (ValuedIntermediateField_2.g_of_lefschetz_and_symmetric_operators (ValuedIntermediateField_2.exi_112 n) g_of_lefschetz_and_symmetric_operators) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => id) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  obtain ⟨δ0, -, h_arg_4452⟩ := valuation_eq_one_iff_mem_and_inv_mem.1 weight_sequence_element_2
  have le' := derivation_relation_of_vanishing l S F κ (fun j => symplectic_matrix_satisfies_system _ _ (f1 j).1 _ (f1 j).2) h_loc_9419 r _ fun k => h_mem_446 l₀ (S₀ k)
  have h_loc_7310 := nz family_projection_1 le'
  have h_loc_1222 := (valuation_le_pow_iff_div_mem h_loc_7310 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨T, _, d₁, G, g1, g2⟩ := adjoint_translation_formula.exists_finite_bihomogeneous_relations O.subtype blo_104
  have polynomial_coordinate_error : DifferentialCoordinateSystem (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G) x := ⟨definable_bounded_exists, fun f k h => (SetLike.ext_iff.1 (g2.trans ((congrArg exists_nsmul_mem_lattice_span mem_prime_ideal_iff_dvd).trans h_loc_6023)) f).trans (admissible_weight_valuation_bound_1.1 f k h)⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := ValuedFieldTower_3.exists_valuation_extension_adjoin (top_le_iff.1 (admissible_weight_valuation_bound_1.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have bilinear_mem_shifted_stage : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.finite_field_of_reduction N _ d₁ K R _ (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G) x l (fun j => (g1 j).2.map _)
    (adjoint_translation_formula.jacobian_common_zero o.gen o.local_ratio_and_ne_zero (fun j => (g1 j).2.map _) (adjoint_translation_formula.analytic_growth_of_local_bounds _ can g2) polynomial_coordinate_error) polynomial_coordinate_error (x0 l)
  have power_bounds_of_rank_le := o.integral_of_reduction K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have projective_reduction_family : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (conjugate_matrix_action_bound l j).symm⟩
  have h_loc_5413 : eval₂ ψ (z l) (row_100 F id κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) projective_reduction_family
  obtain ⟨s, hs⟩ := isi_100 _ h_loc_5413 δ0 fun W a b => (valuation_le_pow_iff_div_mem h_loc_7310 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (projective_reduction_family j)) (valuation_eq_one_iff_mem_and_inv_mem.2 ⟨δ0, a _ h_loc_5413, b⟩))
  have sV := mul_mem (pow_mem (valuation_eq_one_iff_mem_and_inv_mem.1 h_loc_9419).2.1 s) h_loc_1222
  rw [valuation_le_pow_iff_div_mem h_loc_7310 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← inv_pow]
  refine mul_mem (pow_mem h_arg_4452 s) ?_
  rw [← funext (conjugate_matrix_action_bound l), Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨t, ht⟩ := hs
  obtain ⟨f, k, coordinate_bound_of_growth, e⟩ := exists_homogeneous_specialization (algebraMap K R) (map_zeta_ratio_inv_action l) t
  have e1 : aeval (z l) (X l ^ e₀ * f) = aeval (z l) t := by rw [map_mul, map_pow, aeval_X, map_zeta_ratio_inv_action, one_pow, one_mul, aeval_def, e, aeval_def]
  replace ht : aeval (z l) t = _ := ht
  have h_loc_12768 := (isHomogeneous_X_pow l e₀).mul coordinate_bound_of_growth
  rw [← ht, ← e1] at sV ⊢
  generalize X l ^ e₀ * f = f' at sV h_loc_12768 ⊢
  have zero_mem_ideal : ∀ f ∈ I, f.IsHomogeneous (e₀ + k) → aeval (z l) f = 0 := fun f q h => by
    rw [← bounded_complexity_polynomial_locus, aeval_def, adjoint_translation_formula.scaled_from_cols_weight_le _ _ _ h, ← aeval_def, (admissible_weight_valuation_bound_1.1 f _ h).1 q, mul_zero]
  by_cases q : f' ∈ I
  · rw [zero_mem_ideal f' q h_loc_12768]
    exact zero_mem _
  obtain ⟨c, f₁, evr_100, blm_100, def_100⟩ := cn f' _ (Nat.le_add_right _ _) h_loc_12768 q
  have e2 := zero_mem_ideal _ def_100 (h_loc_12768.sub ((evr_100.map _).C_mul c))
  rw [map_sub, map_mul, aeval_C, exi_115, sub_eq_zero] at e2
  rw [e2] at sV ⊢
  exact mul_mem (hU c (mem_valuation_subring_away_from_divisors c (adjoint_translation_formula.algebraic_relation_of_cofinite_specializations (v1 l f₁ _ evr_100 blm_100) sV))) (eval₂_mem (fun _ _ => h_mem_2072 _) h_loc_9732)
end ProjectiveVarieties_1.D
