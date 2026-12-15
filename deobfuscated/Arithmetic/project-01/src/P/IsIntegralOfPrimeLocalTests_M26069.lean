import P.AnalyticGroupCoordinatesAtOne_M68290
import P.IsIntegralOfPrimeLocalTests_M27245
import P.AevalPreservesCongruence_M66281
import P.ScaledFromColsWeightLe_M62632
import P.ExistsValuationComparisonFamily_M15359
import P.ExistsQuarticDuplicationMatrix_M24513

set_option autoImplicit false
namespace ProjectiveVarieties_1.G
open MvPolynomial hiding funext
open ProjectiveVarieties_1.B.AdjointGeneratingTriple ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ProjectiveVarieties_1.GeneralTypeCase_1
namespace paired_coordinate_map_2
variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R]
theorem isi_100 (A : Subalgebra K R) [IsFractionRing A R] [IsIntegrallyClosed A] (O : ValuationSubring R) {q : R}
    (h : ∀ W : ValuationSubring R, (∀ w ∈ A, w ∈ W ∧ (O.valuation w = 1 → w⁻¹ ∈ W)) → q ∈ W) :
    ∃ a ∈ A, ∃ s ∈ A, O.valuation s = 1 ∧ q = a * s⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : Submonoid A, ∀ s, s ∈ S ↔ O.valuation (s : R) = 1 :=
    ⟨{ carrier := {s | O.valuation (s : R) = 1}
       mul_mem' := fun {a b} p r => (map_mul O.valuation (a : R) b).trans (by rw [p, r, mul_one])
       one_mem' := map_one O.valuation }, fun _ => Iff.rfl⟩
  have le : S ≤ nonZeroDivisors A := fun s m =>
    mem_nonZeroDivisors_of_ne_zero fun z => (valuation_eq_one_iff_mem_and_inv_mem.1 ((hS s).1 m)).1 (congrArg Subtype.val z)
  have := isIntegrallyClosed_of_isLocalization (Localization.subalgebra.ofField R _ le) _ le
  have i : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le) R := (isIntegrallyClosed_iff_isIntegrallyClosedIn R).1 this
  have : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le).toSubring R := i
  obtain ⟨a, s, m, e⟩ : q ∈ Localization.subalgebra.ofField R _ le := by_contra fun n => by
    obtain ⟨W, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (Localization.subalgebra.ofField R _ le).toSubring) n
    exact b (h W fun w e => ⟨a (Subalgebra.algebraMap_mem _ (⟨w, e⟩ : A)), fun u => a ⟨1, ⟨w, e⟩, (hS _).2 u, (one_mul _).symm⟩⟩)
  exact ⟨a, a.2, s, s.2, (hS s).1 m, e⟩
theorem scaled_from_cols_weight_le {x : Fin N → R} (l : Fin N) {f : is_polynomial_map N K} {k : ℕ} (h : f.IsHomogeneous k) :
    eval₂ (algebraMap K R) (fun j => x j / x l) f = aeval x f / x l ^ k := by
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _, ValuedFieldTower_3.scaled_from_cols_weight_le _ h, inv_pow, div_eq_inv_mul, aeval_def]
theorem rep {x : Fin N → R} {O : ValuationSubring R} {l : Fin N} (x0 : x l ≠ 0) (m : ∀ j, x j / x l ∈ O) {a : R} (h : a ∈ Local_1 K x O) :
    ∃ f g : is_polynomial_map N K, O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) g) = 1 ∧
      a = eval₂ (algebraMap K R) (fun j => x j / x l) f / eval₂ (algebraMap K R) (fun j => x j / x l) g := by
  obtain ⟨f, g, k, l', hf, hg, frame_residual, m', u, rfl⟩ := h
  refine ⟨f, g, ?_, by rw [scaled_from_cols_weight_le l hf, scaled_from_cols_weight_le l hg, div_div_div_cancel_right₀ (pow_ne_zero k x0)]⟩
  have v : O.valuation (x l' / x l) = 1 := valuation_eq_one_iff_mem_and_inv_mem.2 ⟨div_ne_zero frame_residual x0, m l', by rw [inv_div]; exact m' l⟩
  rw [scaled_from_cols_weight_le l hg, ← div_mul_div_cancel₀ (pow_ne_zero k frame_residual), map_mul, u, ← div_pow, map_pow, v, one_pow, one_mul]
theorem derivation_relation_of_vanishing {c : ℕ} {J : Type} {G : J → is_polynomial_map N K} {z : Fin N → R} {l : Fin N} {S : Fin n → Fin N} {ι : Fin c → J} {κ : Fin c → Fin N}
    (D : Fin n → Derivation K R R) (map_zeta_ratio_inv_action : z l = 1) (h_loc_383 : ∀ j, eval₂ (algebraMap K R) z (G j) = 0)
    (r : ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) (V : ValuationSubring R) (hV : ∀ t, algebraMap K R t ∈ V) (h_mem_446 : ∀ j, z j ∈ V)
    (δ : V.valuation (eval₂ (algebraMap K R) z (row_100 G ι κ)) = 1) (u : Fin n → R) (hu : ∀ i, ∃ f g : is_polynomial_map N K,
      V.valuation (eval₂ (algebraMap K R) z g) = 1 ∧ u i = eval₂ (algebraMap K R) z f / eval₂ (algebraMap K R) z g) :
    V.valuation (eval_complexity_bound D u) ≤ V.valuation (eval_complexity_bound D fun k => z (S k)) := bound D fun i => by
  have k := valuation_jacobian_estimate D (algebraMap K R) hV (fun t b => (D b).map_algebraMap _) h_mem_446 (fun i => G (ι i)) κ (fun i => h_loc_383 _) δ
    (M := Submodule.span V (Set.range fun k => exists_monic_division_degree_bound D (z (S k)))) fun j h => by
      by_cases e : j = l
      · rw [e, map_zeta_ratio_inv_action, show exists_monic_division_degree_bound D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
        exact zero_mem _
      · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
        exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨f, g, b, e⟩ := hu i
  have m : ∀ f : is_polynomial_map N K, eval₂ (algebraMap K R) z f ∈ V := fun f => eval₂_mem (fun _ _ => hV _) h_mem_446
  rw [e]
  exact valuation_eval_degree_bound D (a := ⟨_, m f⟩) (b := ⟨_, m g⟩) (valuation_eq_one_iff_mem_and_inv_mem.1 b).2.2 (k f) (k g)
theorem g_of_lefschetz_and_symmetric_operators {D : Fin n → Derivation K R R} {m : ℕ} {g : R} (h : GT.Regular_1 D m g) : UniformBounds_1.PairedRepresentationBounds D m (fun _ => 1) g := fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun j => u j, fun j => (u j).2, ?_⟩
  rw [e, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _
end paired_coordinate_map_2
open paired_coordinate_map_2 in
theorem polynomial_condition_of_coordinate_frame : ValuedPolynomialConditions → CoordinateFrameHypotheses → polynomial_chart_condition_at_point := by
  intro o opposite_eigenvalues_mul_eq_one N n K R _ _ _ _ x y D O ⟨d, I, cont_diff_at_smul_fderiv_apply, cut, admissible_weight_valuation_bound_1⟩ exists_valuation_comparison_family hO
  have m₀ : IntegralProjectiveFamily n d 0 0 I := ⟨cut, cont_diff_at_smul_fderiv_apply.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (cont_diff_at_smul_fderiv_apply.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨q, G, hG⟩ := B.ProjectiveFinitePlaces.pro_100 I d
  have g1 := fun j => (hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨h_loc_6023, -, ⟨hd, sc', e, γ, can⟩, -⟩ := B.ProjectiveFinitePlaces.recover_ideal_from_homogeneous_generators o.toDedekindValuationHypotheses.toArithmeticAtlasHypotheses.toReductionAndAtlasHypotheses.toRadicalModuleHypotheses.toRadicalIdealCriteria o.local_ratio_and_ne_zero m₀ g1 fun f p => B.ProjectiveFinitePlaces.frobenius_semilinear_generation ((hG f).2 p)
  have nN : n + 1 ≤ N := ((o.exists_bihomogeneous_coordinates N n K _).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance
  have definable_bounded_exists : x ≠ 0 := fun z => (ProjectiveVarieties_1.W.bounded_complex_curve_cover.is_term_prod_1 o.sat m₀).2.2 ⟨0, by omega⟩
    ((admissible_weight_valuation_bound_1.1 _ 1 (isHomogeneous_X K _)).2 ((aeval_X x _).trans (congrFun z _)))
  obtain ⟨B, hB, dom, ⟨l, x0, matrix_entry_mem_valuation_ring⟩, h4⟩ := opposite_eigenvalues_mul_eq_one N K R x O definable_bounded_exists hO
  have projective_reduction_family := (h4 l x0).1 matrix_entry_mem_valuation_ring
  have mul_pair_indexed_matrix_apply : ∀ a, a ∈ Local_1 K x O ↔ a ∈ B := fun a => by rw [← hB]; rfl
  have exists_uniform_factorial_threshold : ∀ j, aeval x (G j) = 0 := fun j => (admissible_weight_valuation_bound_1.1 _ _ (hd j)).1 (g1 j).1
  have map_zeta_ratio_inv_action : (fun j => x j / x l) l = 1 := div_self x0
  have h_loc_383 : ∀ j, eval₂ (algebraMap K R) (fun j => x j / x l) (G j) = 0 := fun j => by rw [scaled_from_cols_weight_le l (hd j), exists_uniform_factorial_threshold, zero_div]
  obtain ⟨S, ι, κ, quotient_valuation_subring, r⟩ : ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N),
      O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (row_100 G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := by
    obtain ⟨φ, w, -, b, e⟩ := uniform_points_of_dehomogenization_2 (algebraMap K R) hO matrix_entry_mem_valuation_ring
    obtain ⟨S, ι, κ, -, u, r⟩ := o.finite_ring_of_reduction N n 0 0 _ d K O _ φ G _ l w hd can (Subtype.ext ((b l).trans map_zeta_ratio_inv_action)) fun j => Subtype.ext ((e _).trans (h_loc_383 j))
    exact ⟨S, ι, κ, (congrArg O.valuation (e _)).symm.trans ((O.valuation_eq_one_iff _).1 u), r⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := ValuedFieldTower_3.exists_valuation_extension_adjoin (top_le_iff.1 (admissible_weight_valuation_bound_1.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ x0]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have bilinear_mem_shifted_stage : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.finite_field_of_reduction N _ d K R _ G x l hd sc'
    ⟨definable_bounded_exists, fun f k h => (SetLike.ext_iff.1 h_loc_6023 f).trans (admissible_weight_valuation_bound_1.1 f k h)⟩ x0
  have power_bounds_of_rank_le := o.integral_of_reduction K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have image_mem_of_dual_frames : ∀ w, w ∈ Algebra.adjoin K (Set.range fun j => x j / x l) ↔ ∃ f : is_polynomial_map N K, eval₂ (algebraMap K R) (fun j => x j / x l) f = w :=
    fun w => by rw [Algebra.adjoin_range_eq_range_aeval]; rfl
  have AB : Algebra.adjoin K (Set.range fun j => x j / x l) ≤ B := Algebra.adjoin_le (Set.range_subset_iff.2 projective_reduction_family)
  have padic_value_prime_zpow : ∀ a : R, (∀ O' : ValuationSubring R, Local_1 K x O ⊆ O' → a ∈ O') → a ∈ Local_1 K x O := fun a h => by
    obtain ⟨a, map_tensor_action_1, s, ms, u, rfl⟩ := paired_coordinate_map_2.isi_100 (Algebra.adjoin K (Set.range fun j => x j / x l)) O fun W hW => h W fun w m => by
      obtain ⟨f, g, u, rfl⟩ := rep x0 matrix_entry_mem_valuation_ring m
      rw [div_eq_mul_inv]
      exact mul_mem (hW _ ((image_mem_of_dual_frames _).2 ⟨f, rfl⟩)).1 ((hW _ ((image_mem_of_dual_frames _).2 ⟨g, rfl⟩)).2 u)
    exact (mul_pair_indexed_matrix_apply _).2 (mul_mem (AB map_tensor_action_1) ((dom s (AB ms)).2 u))
  have δ0 := (valuation_eq_one_iff_mem_and_inv_mem.1 quotient_valuation_subring).1
  have family_projection_1 : (eval_complexity_bound D fun k => x (S k) / x l) ≠ 0 := fun b => by
    have h := derivation_relation_of_vanishing D map_zeta_ratio_inv_action h_loc_383 r ⊤ (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
      (valuation_eq_one_iff_mem_and_inv_mem.2 ⟨δ0, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) y fun i => by
        obtain ⟨a, b, exi_122, e⟩ := IsFractionRing.div_surjective (Algebra.adjoin K (Set.range fun j => x j / x l)) (y i)
        obtain ⟨f, lie_generators_eq_smul⟩ := (image_mem_of_dual_frames _).1 a.2
        obtain ⟨g, eg⟩ := (image_mem_of_dual_frames _).1 b.2
        refine ⟨f, g, valuation_eq_one_iff_mem_and_inv_mem.2 ⟨fun z => nonZeroDivisors.ne_zero exi_122 (Subtype.ext (eg.symm.trans z)), ValuationSubring.mem_top _,
          ValuationSubring.mem_top _⟩, ?_⟩
        rw [lie_generators_eq_smul, eg]
        exact e.symm
    have derivation_coordinate_eq_sum : eval_complexity_bound D y = 1 := (congrArg Matrix.det (Matrix.ext fun a b => (exists_valuation_comparison_family.dual a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
    rw [b, derivation_coordinate_eq_sum, map_zero, map_one] at h
    exact not_lt.2 h zero_lt_one
  refine ⟨⟨fun k => x (S k) / x l, ⟨fun k => (mul_pair_indexed_matrix_apply _).2 (projective_reduction_family _), family_projection_1, fun u hu => derivation_relation_of_vanishing D map_zeta_ratio_inv_action h_loc_383 r O hO matrix_entry_mem_valuation_ring quotient_valuation_subring u fun i => rep x0 matrix_entry_mem_valuation_ring (hu i)⟩,
    fun M g weierstrass_invariants_and_torsion_mem => padic_value_prime_zpow _ fun W hW => (valuation_le_pow_iff_div_mem family_projection_1 M).1 ?_⟩, padic_value_prime_zpow⟩
  have analytic_continuity_principle_1 : ∀ a ∈ B, a ∈ W := fun a m => hW ((mul_pair_indexed_matrix_apply a).2 m)
  have h_loc_5413 := AB ((image_mem_of_dual_frames _).2 ⟨row_100 G ι κ, rfl⟩)
  have h_loc_10316 : W.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (row_100 G ι κ)) = 1 := valuation_eq_one_iff_mem_and_inv_mem.2 ⟨δ0, analytic_continuity_principle_1 _ h_loc_5413, analytic_continuity_principle_1 _ ((dom _ h_loc_5413).2 quotient_valuation_subring)⟩
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _] at h_loc_10316
  have h_loc_15331 : UniformBounds_1.OrthogonalTripotentDecomposition (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ ValuedIntermediateField_2.exi_112 n) := by
    have := ValuedIntermediateField_2.exists_valuation_comparison_family (ValuedIntermediateField_2.exi_112 n) exists_valuation_comparison_family
    rwa [show y ∘ ValuedIntermediateField_2.exi_112 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  exact (o.intermediate_valuation_condition_60 N n d 0 M K K R _ Empty Unit (algebraMap K R) G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd
    (fun _ => ((o.gen N K _ G).1 R _ x).1.2 ⟨definable_bounded_exists, exists_uniform_factorial_threshold⟩) (fun t => Subalgebra.algebraMap_mem _ _) (fun i => i.elim0)
    (top_le_iff.1 (admissible_weight_valuation_bound_1.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_loc_15331 (ValuedIntermediateField_2.g_of_lefschetz_and_symmetric_operators (ValuedIntermediateField_2.exi_112 n) (paired_coordinate_map_2.g_of_lefschetz_and_symmetric_operators weierstrass_invariants_and_torsion_mem)) W
    (fun a => analytic_continuity_principle_1 _ (B.algebraMap_mem a)) (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ)
    fun _ => ⟨r, x0, fun j => analytic_continuity_principle_1 _ (projective_reduction_family j), h_loc_10316⟩).trans_eq (congrArg (W.valuation · ^ M)
      (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
end ProjectiveVarieties_1.G
