import P.IntegralValuationPresentation_M93984
import P.IsIntegralOfPrimeLocalTests_M27245
import P.ScaledFromColsWeightLe_M62632
import P.ExistsValuationComparisonFamily_M15359
import P.ExistsQuarticDuplicationMatrix_M24513

set_option autoImplicit false
namespace ProjectiveVarieties_1.B
open MvPolynomial hiding funext
open AdjointGeneratingTriple ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
theorem finite_index_of_intermediate_valuation : ArithmeticAtlasHypotheses → valuation_bound_condition_5 → prime_ideal_condition_2 := by
  intro o ib N n d K R _ _ _ _ O π I x hO ir m cont_diff_at_smul_fderiv_apply admissible_weight_valuation_bound_1 V y D ⟨hV, un, v3, le_mul_pow_succ_of_div_le⟩ exists_valuation_comparison_family
  obtain ⟨c, -, hc⟩ := o.valuation_submodule_of_reduction
  have fg : (Submodule.restrictScalars O (I.comap (map O.subtype)) ⊓ homogeneousSubmodule (Fin N) O (c (N + d))).FG := Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ I.comap (map O.subtype) ∧ f.IsHomogeneous (c (N + d)) := fun f => by
    rw [hG]
    rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨rk, on⟩ := (hc (N + d)).2 N n d 0 0 K O _ le_rfl m cont_diff_at_smul_fderiv_apply q G hO e
  obtain ⟨sc, st⟩ := o.cut N n d 0 0 K O _ hO m cont_diff_at_smul_fderiv_apply q G (fun j => (g1 j).1) rk on
  have nN : n + 1 ≤ N := ((o.exists_bihomogeneous_coordinates N n O _).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance
  have mem_prime_ideal_iff_dvd : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  obtain ⟨-, h_loc_6023, measure_element⟩ := ProjectiveVarieties_1.W.bounded_complex_curve_cover.is_term_prod_1 o.sat m
  obtain ⟨ψ, hψ, exi_115⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ f, aeval x (map O.subtype f) = eval₂ ψ x f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun f => eval₂_map _ _ _ f⟩
  have hd : ∀ j, (G j).IsHomogeneous (c (N + d)) := fun j => (g1 j).2
  have exists_uniform_factorial_threshold : ∀ j, eval₂ ψ x (G j) = 0 := fun j => (exi_115 _).symm.trans ((admissible_weight_valuation_bound_1.1 _ _ ((hd j).map _)).1 (g1 j).1)
  clear e hG fg rk on hc g1
  generalize c (N + d) = d' at hd
  simp only [exi_115] at v3 le_mul_pow_succ_of_div_le
  generalize I.comap (map O.subtype) = J at cont_diff_at_smul_fderiv_apply v3 le_mul_pow_succ_of_div_le st mem_prime_ideal_iff_dvd
  subst st
  have can : ExponentialIntegrabilityBounds n 0 0 0 (gen G) fun _ _ => 1 := ((o.sat N O _).2.2.2.2.2.1 n 0 0 0 _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) O, fun k _ φ z z0 h => by
    obtain ⟨w, a, b⟩ := cont_diff_at_smul_fderiv_apply.smooth k φ z z0 h
    exact ⟨w, 1, a, b, one_ne_zero, fun _ _ => by simp⟩⟩
  have x0 : ∀ l, x l ≠ 0 := fun l z => measure_element l ((admissible_weight_valuation_bound_1.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have definable_bounded_exists : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, conjugate_matrix_action_bound, bounded_complexity_polynomial_locus⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have map_zeta_ratio_inv_action : ∀ l, z l l = 1 := fun l => (conjugate_matrix_action_bound l l).trans (div_self (x0 l))
  have symplectic_comparison_of_auxiliary_bounds : ∀ l (f : is_polynomial_map N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← bounded_complexity_polynomial_locus, ValuedFieldTower_3.scaled_from_cols_weight_le ψ h, inv_pow, div_eq_inv_mul]
  have h_loc_383 : ∀ l j, eval₂ ψ (z l) (G j) = 0 := fun l j => by rw [symplectic_comparison_of_auxiliary_bounds l _ _ (hd j), exists_uniform_factorial_threshold, zero_div]
  have symplectic_matrix_satisfies_system : ∀ l, ∀ f ∈ exists_nsmul_mem_lattice_span (gen G), eval₂ ψ (z l) f = 0 := fun l => (((o.sat N O _).2.2.2.1 R ψ (z l)).1.2 (((o.gen N O _ G).1 R ψ (z l)).1.2
    ⟨fun h => one_ne_zero ((map_zeta_ratio_inv_action l).symm.trans (congrFun h l)), h_loc_383 l⟩)).2
  have specializes_of_normalized_monomials : ∀ l, ∀ f ∈ exists_nsmul_mem_lattice_span (exists_nsmul_mem_lattice_span (gen G) ⊔ Ideal.span {C π}), ∃ t, eval₂ ψ (z l) f = algebraMap K R π * eval₂ ψ (z l) t := fun l f h => by
    obtain ⟨e, s⟩ := h l
    obtain ⟨j, jJ, _, ht, s⟩ := Submodule.mem_sup.1 s
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    have a := congrArg (eval₂ ψ (z l)) s
    rw [eval₂_add, symplectic_matrix_satisfies_system l j jJ, zero_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_zeta_ratio_inv_action, one_pow, one_mul, hψ, mul_comm] at a
    exact ⟨t, a.symm⟩
  generalize exists_nsmul_mem_lattice_span (exists_nsmul_mem_lattice_span (gen G) ⊔ Ideal.span {C π}) = P at v3 le_mul_pow_succ_of_div_le specializes_of_normalized_monomials
  have mem_zero_locus_iff : ∀ l (f : is_polynomial_map N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [symplectic_comparison_of_auxiliary_bounds l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : is_polynomial_map N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (mem_zero_locus_iff l f k h).1).eq_of_not_lt (mt (mem_zero_locus_iff l f k h).2.1 a)
  have h_mem_446 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (mem_zero_locus_iff l (X j) 1 (isHomogeneous_X _ j)).1
  have h_mem_1566 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (mem_zero_locus_iff (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have hm := (o.gen N O _ G).2.2.1 d' (N - (n + 1)) hd
  have exists_chart_for_parameter_fiber : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, z l j ∈ U) ∧
      U.valuation (eval₂ ψ (z l) (row_100 G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l, hl⟩ := AdjointGeneratingTriple.exi_138 U x0
    simp only [← conjugate_matrix_action_bound] at hl
    obtain ⟨φ, w, -, b, e⟩ := uniform_points_of_dehomogenization_2 ψ h hl
    obtain ⟨S, ι, κ, -, u, r⟩ := o.finite_ring_of_reduction N n 0 0 0 d' O U _ φ G _ l w hd can (Subtype.ext ((b l).trans (map_zeta_ratio_inv_action l))) fun j => Subtype.ext ((e _).trans (h_loc_383 l j))
    exact ⟨l, S, ι, κ, hl, (congrArg U.valuation (e _)).symm.trans ((U.valuation_eq_one_iff _).1 u), r⟩
  have derivation_relation_of_vanishing : ∀ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), row_100 G ι κ ∉ P → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (eval_complexity_bound D u) ≤ V.valuation (eval_complexity_bound D fun k => z l (S k)) := fun l S ι κ a r u hu => AdjointGeneratingTriple.bound D fun i => by
    have k := valuation_jacobian_estimate D ψ h_mem_1566 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (h_mem_446 l) (fun i => G (ι i)) κ (fun i => h_loc_383 l _) (v1 l _ _ (hm ι κ) a)
      (M := Submodule.span V (Set.range fun k => AdjointGeneratingTriple.exists_monic_division_degree_bound D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, map_zeta_ratio_inv_action, show AdjointGeneratingTriple.exists_monic_division_degree_bound D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨f, g, s, evr_100, blm_100, def_100, e⟩ := le_mul_pow_succ_of_div_le _ (hu i)
    rw [e, ← div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← symplectic_comparison_of_auxiliary_bounds l f s evr_100, ← symplectic_comparison_of_auxiliary_bounds l g s blm_100]
    exact valuation_eval_degree_bound D (a := ⟨_, (mem_zero_locus_iff l f s evr_100).1⟩) (b := ⟨_, (mem_zero_locus_iff l g s blm_100).1⟩) (valuation_eq_one_iff_mem_and_inv_mem.1 (v1 l g s blm_100 def_100)).2.2 (k f) (k g)
  obtain ⟨l₀, S₀, ι₀, infinite_place_bounds_1, -, u₀, r₀⟩ := exists_chart_for_parameter_fiber V h_mem_1566
  have c₀ := derivation_relation_of_vanishing l₀ S₀ ι₀ infinite_place_bounds_1 (fun h => ((mem_zero_locus_iff l₀ _ _ (hm ι₀ infinite_place_bounds_1)).2.2 h).ne u₀) r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := exists_coordinates_with_nonsingular_jacobian D un.2.1 (fun h => ir.ne_zero (Subtype.ext h)) exists_valuation_comparison_family.dual
  have family_projection_1 := nz u0 (c₀ u hu)
  refine ⟨_, family_projection_1, c₀, fun M g g_of_lefschetz_and_symmetric_operators le U hU => ?_⟩
  have h_mem_2072 : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, ι, κ, h_loc_9732, weight_sequence_element_2, r⟩ := exists_chart_for_parameter_fiber U h_mem_2072
  refine ⟨fun k => z l (S k), fun k => h_loc_9732 _, ?_⟩
  rw [one_mul]
  have h_loc_15331 : UniformBounds_1.OrthogonalTripotentDecomposition (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ ValuedIntermediateField_2.exi_112 n) := by
    have := ValuedIntermediateField_2.exists_valuation_comparison_family (ValuedIntermediateField_2.exi_112 n) exists_valuation_comparison_family
    rwa [show y ∘ ValuedIntermediateField_2.exi_112 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (row_100 G ι κ)) = 1 →
      W.valuation g ≤ W.valuation (eval_complexity_bound D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← bounded_complexity_polynomial_locus] at e
    simp only [conjugate_matrix_action_bound] at b ⊢
    exact (ib N n d' 0 M K O R _ Empty Unit ψ G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd (fun _ => ((o.gen N O _ G).1 R ψ x).1.2 ⟨definable_bounded_exists, exists_uniform_factorial_threshold⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (admissible_weight_valuation_bound_1.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_loc_15331
      (ValuedIntermediateField_2.g_of_lefschetz_and_symmetric_operators (ValuedIntermediateField_2.exi_112 n) g_of_lefschetz_and_symmetric_operators) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  by_cases i : (algebraMap K R π)⁻¹ ∈ U
  · exact int U (exists_level_compatible_map ir hU i) h_loc_9732 weight_sequence_element_2
  have h_mem_1173 : ∀ f, eval₂ ψ (z l) f ∈ U := fun f => eval₂_mem (fun _ _ => h_mem_2072 _) h_loc_9732
  obtain ⟨δ0, -, h_arg_4452⟩ := valuation_eq_one_iff_mem_and_inv_mem.1 weight_sequence_element_2
  have le' := derivation_relation_of_vanishing l S ι κ (fun h => i (by
    obtain ⟨t, e⟩ := specializes_of_normalized_monomials l _ h
    rw [show (algebraMap K R π)⁻¹ = eval₂ ψ (z l) t * (eval₂ ψ (z l) (row_100 G ι κ))⁻¹ from inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, mul_inv_cancel₀ δ0])]
    exact mul_mem (h_mem_1173 t) h_arg_4452)) r _ fun k => h_mem_446 l₀ (S₀ k)
  have h_loc_7310 := nz family_projection_1 le'
  have h_loc_1222 := (valuation_le_pow_iff_div_mem h_loc_7310 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨h_loc_16674, -, bG, -⟩ := (o.gen N O _ G).2.2.2 K O.subtype
  have extend_matrix_subspace : exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G)) = I := by
    rw [h_loc_16674]
    exact le_antisymm (((o.sat N K _).2.2.1 I ((Ideal.map_mono (o.sat N O _).1).trans mem_prime_ideal_iff_dvd.le)).trans h_loc_6023.le) (mem_prime_ideal_iff_dvd.ge.trans ((o.sat N O _).2.2.2.2.2.2 K O.subtype).1)
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := ValuedFieldTower_3.exists_valuation_extension_adjoin (top_le_iff.1 (admissible_weight_valuation_bound_1.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have bilinear_mem_shifted_stage : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.finite_field_of_reduction N _ d' K R _ (eval_eq_zero_of_aeval_eq_zero_of_indep O.subtype G) x l (fun j => (hd j).map _) ((bG _).2 sc)
    ⟨definable_bounded_exists, fun f k h => (SetLike.ext_iff.1 extend_matrix_subspace f).trans (admissible_weight_valuation_bound_1.1 f k h)⟩ (x0 l)
  have power_bounds_of_rank_le := o.integral_of_reduction K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have projective_reduction_family : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (conjugate_matrix_action_bound l j).symm⟩
  have h_loc_5413 : eval₂ ψ (z l) (row_100 G ι κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) projective_reduction_family
  obtain ⟨s, hs⟩ := isi_100 _ h_loc_5413 δ0 fun W a b => (valuation_le_pow_iff_div_mem h_loc_7310 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (projective_reduction_family j)) (valuation_eq_one_iff_mem_and_inv_mem.2 ⟨δ0, a _ h_loc_5413, b⟩))
  obtain ⟨k, hk⟩ := den ir (T := (eval₂Hom ψ (z l)).range) (fun t => ⟨C t, (eval₂_C _ _ _).trans (hψ t)⟩) (Set.range_subset_iff.2 fun j => ⟨X j, (eval₂_X _ _ _).trans (conjugate_matrix_action_bound l j)⟩) hs
  obtain ⟨t, ht⟩ := AdjointGeneratingTriple.presentation_support_restriction (T := Set.range (eval₂ ψ (z l))) un.1 un.2.1 (mul_mem (pow_mem (mem_zero_locus_iff l _ _ (hm ι κ)).1 s) h_loc_1222) (by
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨f, a, b, e⟩ := exists_homogeneous_specialization ψ (map_zeta_ratio_inv_action l) t
    rw [← e] at h ⊢
    obtain ⟨t', e'⟩ := specializes_of_normalized_monomials l f ((mem_zero_locus_iff l f a b).2.1 h)
    exact ⟨_, ⟨t', rfl⟩, e'⟩) k hk
  rw [valuation_le_pow_iff_div_mem h_loc_7310 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← ht, ← inv_pow]
  exact mul_mem (pow_mem h_arg_4452 s) (h_mem_1173 t)
end ProjectiveVarieties_1.B
