import P.ModelLiftingPrinciples_M30599

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Cone Genus_1 OppositeUnipotentFactorization

variable {g n : ℕ}

private theorem ordered_family_iso_trans_1 (nonvanishing_on_closed_ball_of_frequently : Genus_1.mv_polynomial_absolute_value_condition_2) {R : Type} [CommRing R] {C C' C'' : FixedPairDecomposition R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.OrderedFamilyIso C' μ Φ) (h' : C'.OrderedFamilyIso C'' ν Ψ) : C.OrderedFamilyIso C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((nonvanishing_on_closed_ball_of_frequently R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem ordered_family_iso_of_ring_eq_1 (nonvanishing_on_closed_ball_of_frequently : Genus_1.mv_polynomial_absolute_value_condition_2) {R : Type} [CommRing R] {C C' : FixedPairDecomposition R g}
    (h : C.ring = C'.ring) : C.OrderedFamilyIso C' 1 AlgEquiv.refl :=
  ⟨(nonvanishing_on_closed_ball_of_frequently R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private def laurent_series_map_add_hom {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') : R⸨X⸩ →+ R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem ring_le_of_map_le (hb : absolute_polynomial_bound) {R K : Type} [CommRing R] [CommRing K] (α : R →+* K)
    (hα : Function.Injective α) {A B : FixedPairDecomposition R g} (hA : A.theta_value_entry_nonvanishing) (hB : B.theta_value_entry_nonvanishing)
    (h : (A.map α).ring ≤ (B.map α).ring) : A.ring ≤ B.ring := by
  rw [FixedPairDecomposition.ring, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have hmem : (A.f j).map α ∈ (B.map α).ring :=
    h (((hb R g A hA).2.2.2.2.2.1 K α).2.2.2.1 _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have h_loc_3686 := ((hb R g B hB).2.2.2.2.2.1 K α).1
  have e1 := ((hb K g (B.map α) h_loc_3686).1 _).1 hmem
  have hinj : Function.Injective (laurent_series_map_add_hom α) := by
    intro a b hab
    ext n
    exact hα (congrArg (fun y : K⸨X⸩ => y.coeff n) hab)
  refine ((hb R g B hB).1 _).2 (hinj ?_)
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine e1.trans (finsum_congr fun l => ?_)
  ext n
  simp [laurent_series_map_add_hom, FixedPairDecomposition.map]

private theorem map_aeval_int {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (MvPolynomial.aeval y p) = MvPolynomial.aeval (f ∘ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem complete_dvr_cell_criterion (cells : CoreHypotheses) {O' K' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] [Field K'] [Algebra O' K']
    [IsFractionRing O' K'] (hg : 0 < g) (h_loc_18716 : IsUnit (small g : O')) {D : FixedPairDecomposition O' g} (hD : D.theta_value_entry_nonvanishing) :
    ∃ (D' : FixedPairDecomposition O' g) (Φ : O'⸨X⸩ ≃ₐ[O'] O'⸨X⸩), D'.theta_value_entry_nonvanishing ∧ D'.RelatedMatrixImages ∧ IsUnit D'.exists_section_derivative_matrix ∧ D.OrderedFamilyIso D' 1 Φ := by
  have hb := cells.specializes_to_endomorphism_polynomial.core_identity_2
  have nonvanishing_on_closed_ball_of_frequently := cells.specializes_to_endomorphism_polynomial.submodule_eq_2
  set α := algebraMap O' K'
  have hα : Function.Injective α := IsFractionRing.injective O' K'
  have h_loc_5176 := ((hb O' g D hD).2.2.2.2.2.1 K' α).1
  obtain ⟨D₁, h_le_6526, h_loc_16034, h_loc_22401⟩ := cells.model O' K' g (D.map α) hg h_loc_5176
    (fun j hj => ⟨(D.map α).f j, Algebra.subset_adjoin ⟨j, rfl⟩, (hb K' g _ h_loc_5176).2.1 j hj.1,
      fun n => RingHom.mem_range.2 ⟨_, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => by rw [one_smul]; exact RingHom.mem_range.2 ⟨_, rfl⟩⟩)
  have heq : D.ring = D₁.ring := le_antisymm (ring_le_of_map_le hb α hα hD h_le_6526 h_loc_16034.ge)
    (ring_le_of_map_le hb α hα h_le_6526 hD h_loc_16034.le)
  obtain ⟨b, D', hme_100⟩ := cells.parabolic_factorization_criterion O' g D₁ hg h_loc_18716 h_le_6526 h_loc_22401
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := hme_100
  have h := ordered_family_iso_trans_1 nonvanishing_on_closed_ball_of_frequently (ordered_family_iso_of_ring_eq_1 nonvanishing_on_closed_ball_of_frequently heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem coordinate_factor_map {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : CyclicInvariantDivisor R g n) :
    (M.map ρ).eval2_pderiv_sum_smul_map = ρ ∘ M.eval2_pderiv_sum_smul_map := by
  funext p
  cases p <;> rfl

private theorem cyclic_divisor_map_map {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (M : CyclicInvariantDivisor R g n) : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := rfl

private theorem point_transfer_map {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M : CyclicInvariantDivisor R g n}
    (h : M.PointTransferHypotheses) : (M.map ρ).PointTransferHypotheses := by
  intro L _ _ ρ₀
  rw [cyclic_divisor_map_map]
  simpa using h L (ρ₀.comp ρ)

private theorem is_form_map (hb : absolute_polynomial_bound) (hml : pairing_absolute_value_hypothesis) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] (ρ : R →+* R') {M : CyclicInvariantDivisor R g n} {S₀ : Finset ℕ} (h : M.IsForm_1 S₀) : (M.map ρ).IsForm_1 S₀ :=
  ⟨⟨((hb R g M.toFixedPairDecomposition h.1.1).2.2.2.2.2.1 R' ρ).1,
    fun j w hw => by show ρ (M.c j w) = 0; rw [h.1.2.1 j w hw, map_zero],
    ((hb R g M.toFixedPairDecomposition h.1.1).2.2.2.2.2.1 R' ρ).2.2.1 h.1.2.2.1, h.1.2.2.2⟩,
    ((hml R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩

private theorem coordinate_factor_comp_scale {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → sta_100 n}
    {cell : Fin Q.r → Finset ℕ} (hQ : Isw_100 g n S₀ Q co cell) {M M' : CyclicInvariantDivisor L g n} {μ : Lˣ}
    (hs : M.ScaleHierarchy μ M') : M'.eval2_pderiv_sum_smul_map ∘ co = Q.eval_weighted_homogeneous_scale (μ : L) (M.eval2_pderiv_sum_smul_map ∘ co) := by
  funext p
  simp only [Function.comp_apply, System.eval_weighted_homogeneous_scale]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem scale_hierarchy_map {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M M' : CyclicInvariantDivisor R g n}
    {μ : Rˣ} (hs : M.ScaleHierarchy μ M') : (M.map ρ).ScaleHierarchy (Units.map (ρ : R →* R') μ) (M'.map ρ) := by
  refine ⟨hs.1, fun p => ?_⟩
  rw [coordinate_factor_map, coordinate_factor_map, Function.comp_apply, Function.comp_apply, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem scale_hierarchy_symm {R : Type} [CommRing R] {M M' : CyclicInvariantDivisor R g n} {μ : Rˣ} (hs : M.ScaleHierarchy μ M') :
    M'.ScaleHierarchy μ⁻¹ M := by
  refine ⟨hs.1.symm, fun p => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem cyclic_divisor_form_comparison (hml : pairing_absolute_value_hypothesis) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → sta_100 n} {cell : Fin Q.r → Finset ℕ} (hQ : Isw_100 g n S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {M M' : CyclicInvariantDivisor L g n} (hM : M.IsForm_1 S₀) (hM' : M'.IsForm_1 S₀) {μ : Lˣ} (hs : M.ScaleHierarchy μ M')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.filtered_piece_le_homogeneous_image (M.eval2_pderiv_sum_smul_map ∘ co)) :
    (z.1, Q.eval_weighted_homogeneous_scale (μ : L) z.2) ∈ Q.filtered_piece_le_homogeneous_image (M'.eval2_pderiv_sum_smul_map ∘ co) := by
  obtain ⟨b, D, hme_100, hDz⟩ := (hQ.filtered_piece_le_homogeneous_image L M hM z).1 hz
  obtain ⟨D', -, -, hDs, -, -⟩ := (hml L g n D hg hme_100.2.1).2.1 μ
  obtain ⟨b', hb'⟩ := (hml L g n M hg hM.2).2.2.2.2.1 μ M' D D' (cell z.1) b hs hDs hme_100
  refine (hQ.filtered_piece_le_homogeneous_image L M' hM' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact coordinate_factor_comp_scale hQ hDs

private theorem cyclic_divisor_comparison (hb : absolute_polynomial_bound) (hml : pairing_absolute_value_hypothesis) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → sta_100 n} {cell : Fin Q.r → Finset ℕ} (hQ : Isw_100 g n S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {M M' : CyclicInvariantDivisor E g n} (hM : M.IsForm_1 S₀) (hM' : M'.IsForm_1 S₀) {μ : Eˣ} (hs : M.ScaleHierarchy μ M')
    (h : Q.finite_lattice_configuration (M.eval2_pderiv_sum_smul_map ∘ co)) : Q.finite_lattice_configuration (M'.eval2_pderiv_sum_smul_map ∘ co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  rw [← Function.comp_assoc, ← coordinate_factor_map] at hz
  have h1 := cyclic_divisor_form_comparison hml hg hQ (is_form_map hb hml hg ρ hM') (is_form_map hb hml hg ρ hM)
    (scale_hierarchy_symm (scale_hierarchy_map ρ hs)) hz
  rw [coordinate_factor_map, Function.comp_assoc] at h1
  obtain ⟨z', hz', h_loc_20426⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.eval_weighted_homogeneous_scale (μ : E) z'.2), cyclic_divisor_form_comparison hml hg hQ hM hM' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj h_loc_20426
  refine Prod.ext e1 (funext fun p => ?_)
  have spe_100 := congrFun e2 p
  simp only [System.eval_weighted_homogeneous_scale, Function.comp_apply, map_mul, map_zpow₀] at spe_100 ⊢
  rw [← spe_100]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem arithmetic_valuation_principle : uniform_growth_condition := by
  intro finite_condition_of_radial_contraction mat_106 hml _ g n S₀ Q co cell hg hQ F _ _ M S hM hlo_168 E _ _ _ _ hsplit v wed_100 hW
  have hb := finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial.core_identity_2
  have hvu : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E (Set.univ : Set (FinitePlace F)) := by
    rw [((finite_condition_of_radial_contraction.sums_1.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w} := ⟨w, rfl, hw⟩
  have h_loc_23872 : w ∉ S := fun h_loc_23872 => wed_100 ⟨w, h_loc_23872, hw⟩
  have hcomp := (finite_condition_of_radial_contraction.sums_1.2.2.1 F E).2.2 w v hvw
  have h_ne_zero_1165 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_loc_15931 : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.deg_101.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, h_le_2598, hiso⟩ := hlo_168 w h_loc_23872
  have h_loc_22968 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, h_loc_15931, inv_one]
    · simp [h_ne_zero_1165]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, com_102⟩ :=
    finite_condition_of_radial_contraction.aeval_unramified_of_derivations_eq_zero F E w O hO v hvw
  have : CharZero L := charZero_of_injective_ringHom ι.injective
  have hθ : (τ.comp (algebraMap O' K')).comp ρ = (ι.comp (algebraMap F E)).comp O.subtype := by
    ext a
    have e1 := DFunLike.congr_fun h1 a
    have e2 := DFunLike.congr_fun h2 (a : F)
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [e1]
    exact e2
  set κ : F →+* L := ι.comp (algebraMap F E)
  set σ : O' →+* L := τ.comp (algebraMap O' K')
  have h_loc_6198 : (D.map ρ).theta_value_entry_nonvanishing := ((hml O g n D hg hD).2.2.2.2.2.2 O' ρ).1
  have h_loc_16841 : IsUnit (small g : O') := by simpa using h_loc_22968.map ρ
  obtain ⟨Dc, Φ, h_loc_1476, h_arg_6580, h_arg_6126, h_arg_2809⟩ := complete_dvr_cell_criterion (K' := K') finite_condition_of_radial_contraction.cells hg h_loc_16841 h_loc_6198.1
  have h_mem_1423 : ∀ i, ∃ p', DifferentialGenericPoint Dc p' ∧ ∀ j, (D.map ρ).val i j = value_1 p' (Φ ((D.map ρ).f j)) := fun i =>
    (((mat_106 O' g (D.map ρ).toFixedPairDecomposition h_loc_6198.1).2 _ (h_loc_6198.2 i)).2.2.2.2.2 Dc 1 Φ h_loc_1476 h_arg_2809).1.exists
  choose complex_coordinate_components h_loc_17970 using h_mem_1423
  let evaluation_hom_condition : CyclicInvariantDivisor O' g n := ⟨Dc, complex_coordinate_components⟩
  have h_loc_17854 : evaluation_hom_condition.theta_value_entry_nonvanishing := ⟨h_loc_1476, fun i => (h_loc_17970 i).1⟩
  have h_loc_21894 : (D.map ρ).OrderedFamilyIso evaluation_hom_condition 1 Φ := ⟨h_arg_2809, fun i j => (h_loc_17970 i).2 j⟩
  have h_loc_16577 : evaluation_hom_condition.PointTransferHypotheses :=
    ((hml O' g n (D.map ρ) hg h_loc_6198).2.2.2.1 evaluation_hom_condition 1 Φ h_loc_17854 h_loc_21894).2.1 (point_transfer_map ρ h_le_2598)
  obtain ⟨Sc, hSc⟩ : evaluation_hom_condition.card_mul_error_le ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨h_loc_1476.card, h_loc_1476.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (evaluation_hom_condition.eval2_pderiv_sum_smul_map ∘ co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' evaluation_hom_condition Sc h_loc_16841 h_loc_17854 h_arg_6580 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with h_le_1312
    have hic := (h_loc_16577 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra h_loc_6260
    apply hl
    have hm : MvPolynomial.aeval (evaluation_hom_condition.eval2_pderiv_sum_smul_map ∘ co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 h_loc_6260
    rw [h_le_1312, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨M₁, Φ₁, hM₁, hs, h_arg_11801, h_arg_12917⟩ := (hml F g n M hg hM.2).2.1 μ
  have h_loc_13654 : M₁.IsForm_1 S₀ := h_arg_12917 S₀ hM
  have h_loc_8072 := (hml F g n M hg hM.2).2.2.2.2.2.2 L κ
  have h_loc_7579 := (hml F g n M₁ hg hM₁).2.2.2.2.2.2 L κ
  obtain ⟨h_arg_10275, ha⟩ := h_loc_8072.2.2 M₁ μ Φ₁ hM₁ h_arg_11801
  have derivation_mem_2 : (D.map O.subtype).theta_value_entry_nonvanishing := ((hml O g n D hg hD).2.2.2.2.2.2 F O.subtype).1
  obtain ⟨h_arg_13140, hb'⟩ := h_loc_8072.2.2 _ μ Ψ derivation_mem_2 hiso
  rw [cyclic_divisor_map_map, ← hθ, ← cyclic_divisor_map_map] at hb'
  have h_loc_25111 := ((hml O' g n (D.map ρ) hg h_loc_6198).2.2.2.2.2.2 L σ)
  obtain ⟨h_loc_7990, hc⟩ := h_loc_25111.2.2 evaluation_hom_condition 1 Φ h_loc_17854 h_loc_21894
  have h_loc_4809 := ((hml O' g n evaluation_hom_condition hg h_loc_17854).2.2.2.2.2.2 L σ).1
  have ha' := ((hml L g n (M.map κ) hg h_loc_8072.1).2.2.2.1 _ _ _ h_loc_7579.1 ha).1
  have coefficient_norm_4 := ((hml L g n (M₁.map κ) hg h_loc_7579.1).2.2.2.1 _ _ _ h_loc_8072.1 ha').2.2.2 _ _ _ h_loc_25111.1 hb'
  have hL := ((hml L g n (M₁.map κ) hg h_loc_7579.1).2.2.2.1 _ _ _ h_loc_25111.1 coefficient_norm_4).2.2.2 _ _ _ h_loc_4809 hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have h_loc_5561 := is_form_map hb hml hg κ h_loc_13654
  have h_loc_3776 : IsUnit (small g : L) := (Nat.cast_ne_zero.2 h_ne_zero_1165).isUnit
  have h_loc_24878 := (hb O' g Dc h_loc_1476).2.2.2.2.2.1 L σ
  obtain ⟨bL, hbL, h_arg_8821⟩ := (finite_condition_of_radial_contraction.cells.finite_set_bound_12 L g (M₁.map κ).toFixedPairDecomposition hg h_loc_3776 h_loc_5561.1.1).2
    (evaluation_hom_condition.map σ).toFixedPairDecomposition _ h_loc_24878.1 hL.1 (h_loc_24878.2.2.1 h_arg_6580).1
  have h_loc_12335 : (M₁.map κ).pair_decomposition_compatible_1 (cell Sc) bL (evaluation_hom_condition.map σ) := by
    rw [hSc]
    refine ⟨⟨hbL, h_loc_24878.2.2.1 h_arg_6580, ?_⟩, h_loc_4809, _, hL, h_arg_8821⟩
    show IsUnit (Dc.map σ).exists_section_derivative_matrix
    rw [h_loc_24878.2.1]
    exact h_arg_6126.map σ
  have h_mem_294 : (Sc, (evaluation_hom_condition.map σ).eval2_pderiv_sum_smul_map ∘ co) ∈ Q.filtered_piece_le_homogeneous_image ((M₁.map κ).eval2_pderiv_sum_smul_map ∘ co) :=
    (hQ.filtered_piece_le_homogeneous_image L _ h_loc_5561 _).2 ⟨bL, evaluation_hom_condition.map σ, h_loc_12335, rfl⟩
  rw [coordinate_factor_map κ M₁, Function.comp_assoc] at h_mem_294
  have h_loc_19613 : Q.finite_lattice_configuration ((M.map (algebraMap F E)).eval2_pderiv_sum_smul_map ∘ co) := by
    rw [coordinate_factor_map, Function.comp_assoc]; exact hsplit
  have h_loc_150 := cyclic_divisor_comparison hb hml hg hQ (is_form_map hb hml hg (algebraMap F E) hM)
    (is_form_map hb hml hg (algebraMap F E) h_loc_13654) (scale_hierarchy_map (algebraMap F E) hs) h_loc_19613
  rw [coordinate_factor_map, Function.comp_assoc] at h_loc_150
  obtain ⟨z, hz, h_loc_20426⟩ := h_loc_150 L ι _ h_mem_294
  obtain ⟨coordinate_height_bound_one, hz2⟩ := Prod.mk.inj h_loc_20426
  have h_loc_9577 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (evaluation_hom_condition.eval2_pderiv_sum_smul_map (co p))) := fun p =>
    (congrFun hz2 p).symm.trans (congrFun (coordinate_factor_map σ evaluation_hom_condition) (co p))
  have hx : Q.eval_weighted_homogeneous_scale (μ : F) (M.eval2_pderiv_sum_smul_map ∘ co) = M₁.eval2_pderiv_sum_smul_map ∘ co := (coordinate_factor_comp_scale hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((com_102 _ _ (h_loc_9577 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (evaluation_hom_condition.eval2_pderiv_sum_smul_map ∘ co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have h_le_3730 : ι a = τ (algebraMap O' K' u) := by
      rw [map_aeval_int, ← coordinate_height_bound_one, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [map_aeval_int, coordinate_factor_map]
      rfl
    have harnack_imaginary_part : v a ≤ 1 := ((com_102 _ _ h_le_3730).1).2 (RingHom.mem_range.2 ⟨u, rfl⟩)
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_le_3730
      exact (hl.map (τ.comp (algebraMap O' K'))).ne_zero h_le_3730.symm
    have h_le_7315 : ι a⁻¹ = τ (algebraMap O' K' ↑hl.unit⁻¹) := by
      rw [map_units_inv, IsUnit.unit_spec, map_inv₀, map_inv₀, h_le_3730]
    have hai : v a⁻¹ ≤ 1 := ((com_102 _ _ h_le_7315).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩)
    have height_bound_prod : v a * v a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hane, map_one]
    exact le_antisymm harnack_imaginary_part (by nlinarith [apply_nonneg v a, apply_nonneg v a⁻¹])
  · intro a ha
    have hT : IntermediateField.adjoin F (Set.range z.2) ≤ ((τ.fieldRange).comap ι).toIntermediateField
        (fun c => (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨ρ' c, DFunLike.congr_fun h2 c⟩)) :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨p, rfl⟩
        exact (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨_, (h_loc_9577 p).symm⟩))
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 ((Subfield.mem_comap).1 (hT ha))
    exact (com_102 a b hb.symm).2

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
