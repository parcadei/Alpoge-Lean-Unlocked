import Mathlib
import P.AffineHeightNonneg_M01719
import P.ExistsPeriodPairAdjoin_M96322
import P.WeierstrassFieldConditionHolds_M29465
import P.SectionNeZeroOfInterpolation_M21818
import P.FrameSeparatorEqSquare_M96382
import P.WeierstrassArithmeticLaw_M59705

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.F residue_matrix_condition_6.F.AffineWeierstrassArithmetic

noncomputable section

section h_arg_13545

variable {K : Type} [Field K] [CharZero K]

local notation "padic_matrix_set_transform" => AlgebraicClosure K

theorem exists_frame_with_parameter (W : WeierstrassCurve K) [W.IsElliptic] (l : padic_matrix_set_transform) (hl : weierstrass_point_condition_2 W l) :
    ∃ fr : Frame W, fr.lam = l := by
  obtain ⟨IterateGrowthBounds, h_loc_14091⟩ := hl
  have submodule_independence := congrArg WeierstrassCurve.b₂ h_loc_14091
  have finsupp_identity := congrArg WeierstrassCurve.b₄ h_loc_14091
  have h_loc_13110 := congrArg WeierstrassCurve.b₆ h_loc_14091
  have hD := congrArg WeierstrassCurve.Δ h_loc_14091
  rw [WeierstrassCurve.variableChange_b₂,
    show (W.baseChange padic_matrix_set_transform).b₂ = algebraMap K padic_matrix_set_transform W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (MarkedLabel l).b₂ = -4 * (1 + l) by simp [WeierstrassCurve.b₂, MarkedLabel, exists_adjoin_generator_smul_sq]; ring] at submodule_independence
  rw [WeierstrassCurve.variableChange_b₄,
    show (W.baseChange padic_matrix_set_transform).b₂ = algebraMap K padic_matrix_set_transform W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange padic_matrix_set_transform).b₄ = algebraMap K padic_matrix_set_transform W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (MarkedLabel l).b₄ = 2 * l by simp [WeierstrassCurve.b₄, MarkedLabel, exists_adjoin_generator_smul_sq]] at finsupp_identity
  rw [WeierstrassCurve.variableChange_b₆,
    show (W.baseChange padic_matrix_set_transform).b₂ = algebraMap K padic_matrix_set_transform W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange padic_matrix_set_transform).b₄ = algebraMap K padic_matrix_set_transform W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (W.baseChange padic_matrix_set_transform).b₆ = algebraMap K padic_matrix_set_transform W.b₆ from WeierstrassCurve.map_b₆ ..,
    show (MarkedLabel l).b₆ = 0 by simp [WeierstrassCurve.b₆, MarkedLabel, exists_adjoin_generator_smul_sq]] at h_loc_13110
  rw [WeierstrassCurve.variableChange_Δ,
    show (W.baseChange padic_matrix_set_transform).Δ = algebraMap K padic_matrix_set_transform W.Δ from WeierstrassCurve.map_Δ ..,
    show (MarkedLabel l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, MarkedLabel, exists_adjoin_generator_smul_sq]; ring] at hD
  rw [Units.val_inv_eq_inv_val] at submodule_independence finsupp_identity h_loc_13110 hD
  have hu : (IterateGrowthBounds.u : padic_matrix_set_transform) ≠ 0 := Units.ne_zero _
  have hb2 : algebraMap K padic_matrix_set_transform W.b₂ = -4 * (1 + l) * (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 - 12 * IterateGrowthBounds.r := by
    field_simp at submodule_independence; linear_combination submodule_independence
  have h_loc_15306 : algebraMap K padic_matrix_set_transform W.b₄ =
      2 * l * (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 4 - IterateGrowthBounds.r * algebraMap K padic_matrix_set_transform W.b₂ - 6 * IterateGrowthBounds.r ^ 2 := by
    field_simp at finsupp_identity; linear_combination finsupp_identity
  have h_loc_13604 : algebraMap K padic_matrix_set_transform W.b₆ = -(2 * IterateGrowthBounds.r * algebraMap K padic_matrix_set_transform W.b₄) -
      IterateGrowthBounds.r ^ 2 * algebraMap K padic_matrix_set_transform W.b₂ - 4 * IterateGrowthBounds.r ^ 3 := by
    field_simp at h_loc_13110; linear_combination h_loc_13110
  have h_ne_zero_249 : algebraMap K padic_matrix_set_transform W.Δ ≠ 0 :=
    (map_ne_zero (algebraMap K padic_matrix_set_transform)).mpr W.isUnit_Δ.ne_zero
  have h_loc_14352 : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
    rw [← hD]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) h_ne_zero_249
  have hlo_200 : l ≠ 0 := fun h => h_loc_14352 (by rw [h]; ring)
  have level_ne_one : l - 1 ≠ 0 := fun h => h_loc_14352 (by rw [h]; ring)
  have hu2 : (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have hei_103 : IterateGrowthBounds.r ≠ IterateGrowthBounds.r + (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 := fun h => hu2 (by linear_combination -h)
  have h_ne_143 : IterateGrowthBounds.r ≠ IterateGrowthBounds.r + (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 * l :=
    fun h => mul_ne_zero hu2 hlo_200 (by linear_combination -h)
  have h12 : IterateGrowthBounds.r + (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 ≠ IterateGrowthBounds.r + (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 * l :=
    fun h => mul_ne_zero hu2 level_ne_one (by linear_combination -h)
  refine ⟨⟨![IterateGrowthBounds.r, IterateGrowthBounds.r + (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2, IterateGrowthBounds.r + (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 * l], (IterateGrowthBounds.u : padic_matrix_set_transform), ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
    · linear_combination h_loc_13604 + 2 * (IterateGrowthBounds.r - IterateGrowthBounds.r) * h_loc_15306 + (IterateGrowthBounds.r - IterateGrowthBounds.r) ^ 2 * hb2
    · linear_combination h_loc_13604 + 2 * (IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 * h_loc_15306 + ((IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2) ^ 2 * hb2
    · linear_combination h_loc_13604 + 2 * ((IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 * l) * h_loc_15306 + ((IterateGrowthBounds.u : padic_matrix_set_transform) ^ 2 * l) ^ 2 * hb2
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact hlo_200 h | exact hlo_200 h.symm | exact level_ne_one (sub_eq_zero.mpr h)
  · simp
  · simp [Frame.lam]

end h_arg_13545

theorem finrank_adjoin_cubic_roots_le_six {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [IsAlgClosed E] (p : F[X]) (hp : p.natDegree ≤ 3) :
    Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) ≤ 6 := by
  have hsplit : (p.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have : Fact (p.map (algebraMap F E)).Splits := ⟨hsplit⟩
  have : p.IsSplittingField F (IntermediateField.adjoin F (p.rootSet E)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois F p.SplittingField := {}
  have h1 : Nat.card p.Gal = Module.finrank F p.SplittingField := IsGalois.card_aut_eq_finrank F _
  have h2 : Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) =
      Module.finrank F p.SplittingField :=
    (IsSplittingField.algEquiv (IntermediateField.adjoin F (p.rootSet E)) p).toLinearEquiv.finrank_eq
  have h3 : Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet E)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p E)
  have h4 : Nat.card (p.rootSet E) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact (Polynomial.ncard_rootSet_le _ _).trans hp
  have h5 : Nat.card (Equiv.Perm (p.rootSet E)) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  omega

section Main

variable {K : Type} [Field K] [NumberField K]

local notation "padic_matrix_set_transform" => AlgebraicClosure K

theorem theta_division_tower_add : weierstrass_frame_map_additivity := fun K _ _ W _ fr => (residue_matrix_condition_6.C.weierstrass_modular_condition_2 K W fr).2.1

theorem mem_of_fixed_by_frame {W : WeierstrassCurve K} (fr : Frame W) (x : padic_matrix_set_transform)
    (h : ∀ σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform, (∀ i, σ (fr.e i) = fr.e i) → σ x = x) : x ∈ preserves_product_and_polynomial W := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (preserves_product_and_polynomial W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact h σ (fun j => hσ _ (fr.measurable_event_mem_matrix_space j))

theorem polynomial_roots_of_map_eq_self {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ} {T : WittCoordinateLift W} (hS : SmoothHomogeneousPresentation W N T)
    (fr : Frame W) (σ : padic_matrix_set_transform ≃ₐ[K] padic_matrix_set_transform) (he : ∀ i, σ (fr.e i) = fr.e i) (p : padic_matrix_set_transform[X])
    (hp : p.map (σ : padic_matrix_set_transform →+* padic_matrix_set_transform) = p) :
    σ (∑ᶠ Q ∈ marked_points fr.lam (fr.PeriodGrowthBounds N T N), p.eval (definable_exists_of_reindexing Q)) =
      ∑ᶠ Q ∈ marked_points fr.lam (fr.PeriodGrowthBounds N T N), p.eval (definable_exists_of_reindexing Q) := by
  have hfin := finite_marked_points theta_division_tower_add hS fr (dvd_refl N)
  have e1 := AddEquiv.map_finsum_mem (σ : padic_matrix_set_transform ≃+* padic_matrix_set_transform).toAddEquiv (fun Q => p.eval (definable_exists_of_reindexing Q)) hfin
  refine Eq.trans e1 ?_
  apply finsum_mem_eq_of_bijOn (conj σ (frame_lambda_fixed fr σ he)) (bij_on_marked_points_conj theta_division_tower_add hS fr N σ he)
  intro Q _
  rw [coordinate_conj]
  have e2 : (σ : padic_matrix_set_transform →+* padic_matrix_set_transform) (p.eval (definable_exists_of_reindexing Q)) = (p.map (σ : padic_matrix_set_transform →+* padic_matrix_set_transform)).eval ((σ : padic_matrix_set_transform →+* padic_matrix_set_transform) (definable_exists_of_reindexing Q)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hp] at e2
  exact e2

theorem weierstrass_model_condition_6 : residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassModel_3.cubic_splitting_with_bounded_finrank := by
  intro K _ _ W _ N l h_loc_1720 hst hN
  obtain ⟨T, hT, h_loc_23734⟩ := hst
  have hS : SmoothHomogeneousPresentation W N T := ⟨hN, hT, h_loc_23734⟩
  obtain ⟨fr, rfl⟩ := exists_frame_with_parameter W l h_loc_1720
  have h_inj_134 : Function.Injective (AddMonoidHom.mk' fr.field_range_le_of_ratios_generate (theta_division_tower_add K W fr)) :=
    (residue_matrix_condition_6.C.weierstrass_modular_condition_2 K W fr).2.2.1
  have h_loc_125 : addOrderOf (fr.field_range_le_of_ratios_generate T) = N := by
    rw [← hT]; exact addOrderOf_injective (AddMonoidHom.mk' fr.field_range_le_of_ratios_generate (theta_division_tower_add K W fr)) h_inj_134 T
  have h_le_1542 : fr.PeriodGrowthBounds N T N = AddSubgroup.zmultiples (fr.field_range_le_of_ratios_generate T) := by
    simp [Frame.PeriodGrowthBounds, Nat.div_self (by omega : 0 < N)]
  have h_loc_9543 : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ fr.lam = fr.lam →
      (f fr.lam).map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = f fr.lam := by
    intro σ hl; simp [f, hl]
  have mem_base_of_mem_dvr_localizations : affine_height_le_of_pullback_vanishes fr.lam (fr.PeriodGrowthBounds N T N) ∈ preserves_product_and_polynomial W := by
    apply mem_of_fixed_by_frame fr
    intro σ he
    exact polynomial_roots_of_map_eq_self hS fr σ he _ (by rw [← Polynomial.derivative_map, h_loc_9543 σ (frame_lambda_fixed fr σ he)])
  have height_pair_one : homogeneous_quotient_span_eq_iff fr.lam (fr.PeriodGrowthBounds N T N) ∈ preserves_product_and_polynomial W := by
    have e : homogeneous_quotient_span_eq_iff fr.lam (fr.PeriodGrowthBounds N T N) = ∑ᶠ Q ∈ marked_points fr.lam (fr.PeriodGrowthBounds N T N),
        (C 2 * f fr.lam + X * derivative (f fr.lam)).eval (definable_exists_of_reindexing Q) := by
      unfold homogeneous_quotient_span_eq_iff; apply finsum_mem_congr rfl; intro Q _; simp
    rw [e]
    apply mem_of_fixed_by_frame fr
    intro σ he
    exact polynomial_roots_of_map_eq_self hS fr σ he _ (by
      simp [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        h_loc_9543 σ (frame_lambda_fixed fr σ he), map_ofNat])

  set C0 := fr.PeriodGrowthBounds N T N with analytic_geometry
  have hl : fr.lam ∈ preserves_product_and_polynomial W := fr.frame_polynomial_map.2
  have log_height_nat_cast_le_finrank_mul : ∀ n : ℕ, ((n : AlgebraicClosure K)) ∈ preserves_product_and_polynomial W := fun n => natCast_mem (preserves_product_and_polynomial W) n
  have h4 : (4 : AlgebraicClosure K) ∈ preserves_product_and_polynomial W := by exact_mod_cast log_height_nat_cast_le_finrank_mul 4
  have h5 : (5 : AlgebraicClosure K) ∈ preserves_product_and_polynomial W := by exact_mod_cast log_height_nat_cast_le_finrank_mul 5
  have h7 : (7 : AlgebraicClosure K) ∈ preserves_product_and_polynomial W := by exact_mod_cast log_height_nat_cast_le_finrank_mul 7
  have nor_101 : exists_adjoin_generator_smul_sq fr.lam ∈ preserves_product_and_polynomial W := by unfold exists_adjoin_generator_smul_sq; exact neg_mem (add_mem (one_mem _) hl)
  have hc1 : fr.lam - 5 * affine_height_le_of_pullback_vanishes fr.lam C0 ∈ preserves_product_and_polynomial W := sub_mem hl (mul_mem h5 mem_base_of_mem_dvr_localizations)
  have hc0 : -4 * exists_adjoin_generator_smul_sq fr.lam * affine_height_le_of_pullback_vanishes fr.lam C0 - 7 * homogeneous_quotient_span_eq_iff fr.lam C0 ∈ preserves_product_and_polynomial W :=
    sub_mem (mul_mem (mul_mem (neg_mem h4) nor_101) mem_base_of_mem_dvr_localizations) (mul_mem h7 height_pair_one)
  let preserves_sum_symplectic_forms : (preserves_product_and_polynomial W)[X] := X ^ 3 + C (⟨exists_adjoin_generator_smul_sq fr.lam, nor_101⟩ : preserves_product_and_polynomial W) * X ^ 2 +
    C (⟨fr.lam - 5 * affine_height_le_of_pullback_vanishes fr.lam C0, hc1⟩ : preserves_product_and_polynomial W) * X + C (⟨_, hc0⟩ : preserves_product_and_polynomial W)
  have h_loc_8429 : preserves_sum_symplectic_forms.map (algebraMap (preserves_product_and_polynomial W) (AlgebraicClosure K)) = g fr.lam C0 := by
    simp [preserves_sum_symplectic_forms, g]
  have h_loc_11171 : preserves_sum_symplectic_forms.natDegree = 3 := by simp only [preserves_sum_symplectic_forms]; compute_degree!
  have h_monic_12 : preserves_sum_symplectic_forms.Monic := by simp only [preserves_sum_symplectic_forms]; monicity!
  have h_le_984 : preserves_sum_symplectic_forms ≠ 0 := h_monic_12.ne_zero
  set P := g fr.lam C0 with h_loc_20177
  have h_monic_43 : P.Monic := by rw [← h_loc_8429]; exact h_monic_12.map _
  have hPdeg : P.natDegree = 3 := by rw [← h_loc_8429, Polynomial.natDegree_map, h_loc_11171]
  have h_loc_233 : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = 3 := by rw [splits_iff_card_roots.mp h_loc_233, hPdeg]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have hP : P = (X - C a) * ((X - C b) * (X - C c)) := by
    rw [Splits.eq_prod_roots_of_monic h_loc_233 h_monic_43, habc]
    simp

  let K1 : IntermediateField (preserves_product_and_polynomial W) (AlgebraicClosure K) := IntermediateField.adjoin (preserves_product_and_polynomial W) (preserves_sum_symplectic_forms.rootSet (AlgebraicClosure K))
  have scaled_root_bound : ∀ x : AlgebraicClosure K, P.eval x = 0 → x ∈ K1 := by
    intro x hx
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨h_le_984, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h_loc_8429]
    exact hx
  have ha : a ∈ K1 := scaled_root_bound a (by rw [hP]; simp)
  have hb : b ∈ K1 := scaled_root_bound b (by rw [hP]; simp)
  have hc : c ∈ K1 := scaled_root_bound c (by rw [hP]; simp)
  have h_mem_1541 : fr.lam ∈ K1 := IntermediateField.algebraMap_mem K1 (⟨fr.lam, hl⟩ : preserves_product_and_polynomial W)
  have hfd : FiniteDimensional (preserves_product_and_polynomial W) K1 := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨h0, h1⟩ := Polynomial.mem_rootSet.mp hx
    exact (IsAlgebraic.isIntegral ⟨preserves_sum_symplectic_forms, h0, h1⟩)
  have h_finite_42 : FiniteDimensional ℚ K1 := Module.Finite.trans (preserves_product_and_polynomial W) K1
  have hNF : NumberField K1 :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap (preserves_product_and_polynomial W) K1).injective
      to_finiteDimensional := h_finite_42 }
  have exists_weighted_homogeneous_monic_relation : Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K := by
    have h1 := Module.finrank_mul_finrank ℚ (preserves_product_and_polynomial W) K1
    have h2 := residue_matrix_condition_6.F.weierstrass_field_property_holds K W
    have h3 := finrank_adjoin_cubic_roots_le_six (E := AlgebraicClosure K) preserves_sum_symplectic_forms (le_of_eq h_loc_11171)
    rw [← h1]
    calc Module.finrank ℚ (preserves_product_and_polynomial W) * Module.finrank (preserves_product_and_polynomial W) K1 ≤ (6 * Module.finrank ℚ K) * 6 :=
          Nat.mul_le_mul h2 h3
      _ = 36 * Module.finrank ℚ K := by ring
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ι : AlgebraicClosure K →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure K)).toRingHom
  obtain ⟨m, h_inj_166, hm⟩ := residue_matrix_condition_6.C.weierstrass_arithmetic_law (AlgebraicClosure K) ℂ ι fr.lam
  have h_finite_78 : Finite C0 := by
    rw [h_le_1542]
    have hfo : IsOfFinAddOrder (fr.field_range_le_of_ratios_generate T) := addOrderOf_pos_iff.mp (by omega)
    exact hfo.finite_zmultiples
  obtain ⟨_, _, _, _, h_loc_11062⟩ := residue_matrix_condition_6.F.weierstrass_field_condition_holds_2 (AlgebraicClosure K) ℂ ι fr.lam m hm C0
  have is_unit_of_matrix_base_change : C0.map m = AddSubgroup.zmultiples (m (fr.field_range_le_of_ratios_generate T)) := by
    rw [h_le_1542, AddMonoidHom.map_zmultiples]
  have h_loc_18929 : addOrderOf (m (fr.field_range_le_of_ratios_generate T)) = N := by
    rw [addOrderOf_injective m h_inj_166, h_loc_125]
  have homogeneous_pred := residue_matrix_condition_6.C.weierstrass_modular_condition_1 K W fr
  have hlo_200 : ι fr.lam ≠ 0 := (map_ne_zero ι).mpr homogeneous_pred.1
  have level_ne_one : ι fr.lam ≠ 1 := fun h => homogeneous_pred.2 (ι.injective (h.trans (map_one ι).symm))
  obtain ⟨Λ, h_loc_13869, h_arg_12184⟩ := exists_lattice_with_prescribed_period (ι fr.lam) hlo_200 level_ne_one (m (fr.field_range_le_of_ratios_generate T)) N hN h_loc_18929
  refine ⟨ι, Λ, h_loc_13869, K1, inferInstance, hNF, ι.comp (algebraMap K1 (AlgebraicClosure K)),
    ⟨fr.lam, h_mem_1541⟩, ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], rfl, ?_, exists_weighted_homogeneous_monic_relation⟩
  rw [h_arg_12184, ← is_unit_of_matrix_base_change, h_loc_11062, ← h_loc_20177, hP]
  simp [Fin.prod_univ_three, Polynomial.map_mul, mul_assoc]

end Main

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

theorem weierstrass_model_arithmetic : residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassModel_3.cubic_splitting_with_bounded_finrank := WeierstrassPolynomial_3.weierstrass_model_condition_6

end residue_matrix_condition_6.WeierstrassPolynomials_1
