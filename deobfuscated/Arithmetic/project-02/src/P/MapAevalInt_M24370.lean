import P.ModelLiftingPrinciples_M31198

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
open Cone OppositeUnipotentFactorization

variable {g : ℕ}

private theorem map_coefficient_1 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : FixedPairDecomposition R g) (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem map_map_1 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (C : FixedPairDecomposition R g) : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem pair_decomposition_map_one {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C : FixedPairDecomposition R g}
    (h : C.pair_decomposition_condition fun _ : Unit => (1 : R)) : (C.map ρ).pair_decomposition_condition fun _ : Unit => (1 : R') := by
  intro L _ _ ρ₀
  rw [map_map_1]
  simpa using h L (ρ₀.comp ρ)

private theorem ordered_family_iso_trans (nonvanishing_on_closed_ball_of_frequently : mv_polynomial_absolute_value_condition_2) {R : Type} [CommRing R] {C C' C'' : FixedPairDecomposition R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.OrderedFamilyIso C' μ Φ) (h' : C'.OrderedFamilyIso C'' ν Ψ) : C.OrderedFamilyIso C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((nonvanishing_on_closed_ball_of_frequently R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem ordered_family_iso_symm (nonvanishing_on_closed_ball_of_frequently : mv_polynomial_absolute_value_condition_2) {R : Type} [CommRing R] {C C' : FixedPairDecomposition R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.OrderedFamilyIso C' μ Φ) : C'.OrderedFamilyIso C μ⁻¹ Φ.symm := by
  refine ⟨(((nonvanishing_on_closed_ball_of_frequently R).2 μ).2 Φ h.1).1, ?_⟩
  have e : ((Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩).comp (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) = AlgHom.id R _ := by
    ext y; simp
  rw [← h.2, Subalgebra.map_map, e, Subalgebra.map_id]

private theorem ordered_family_iso_of_ring_eq (nonvanishing_on_closed_ball_of_frequently : mv_polynomial_absolute_value_condition_2) {R : Type} [CommRing R] {C C' : FixedPairDecomposition R g}
    (h : C.ring = C'.ring) : C.OrderedFamilyIso C' 1 AlgEquiv.refl :=
  ⟨(nonvanishing_on_closed_ball_of_frequently R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private theorem ordered_family_iso_map (hb : absolute_polynomial_bound) (nonvanishing_on_closed_ball_of_frequently : mv_polynomial_absolute_value_condition_2) {R R' : Type} [CommRing R] [CommRing R']
    (ρ : R →+* R') {C C' : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hC' : C'.theta_value_entry_nonvanishing) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.OrderedFamilyIso C' μ Φ) : ∃ Φ', (C.map ρ).OrderedFamilyIso (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h1, h2⟩ := (((nonvanishing_on_closed_ball_of_frequently R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hb R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h1 h2⟩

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
  have h_loc_20532 := ((hb O' g D₁ h_le_6526).2.2.2.2.2.1 K' α).1
  have heq : D.ring = D₁.ring := le_antisymm (ring_le_of_map_le hb α hα hD h_le_6526 h_loc_16034.ge)
    (ring_le_of_map_le hb α hα h_le_6526 hD h_loc_16034.le)
  obtain ⟨b, D', hme_100⟩ := cells.parabolic_factorization_criterion O' g D₁ hg h_loc_18716 h_le_6526 h_loc_22401
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := hme_100
  have h := ordered_family_iso_trans nonvanishing_on_closed_ball_of_frequently (ordered_family_iso_of_ring_eq nonvanishing_on_closed_ball_of_frequently heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem weighted_monomial_scale_hierarchy {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hQ : Isw_100 g S₀ Q co cell) {C C' : FixedPairDecomposition L g} {μ : Lˣ} (hs : C.ScaleHierarchy μ C') :
    C'.exists_embedding_tensor_retraction co = Q.eval_weighted_homogeneous_scale (μ : L) (C.exists_embedding_tensor_retraction co) := by
  funext p
  simp only [FixedPairDecomposition.exists_embedding_tensor_retraction, System.eval_weighted_homogeneous_scale]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem scale_hierarchy_map {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C C' : FixedPairDecomposition R g} {μ : Rˣ}
    (hs : C.ScaleHierarchy μ C') : (C.map ρ).ScaleHierarchy (Units.map (ρ : R →* R') μ) (C'.map ρ) := by
  refine ⟨hs.1, fun j w => ?_⟩
  rw [map_coefficient_1, map_coefficient_1, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem scale_hierarchy_symm {R : Type} [CommRing R] {C C' : FixedPairDecomposition R g} {μ : Rˣ} (hs : C.ScaleHierarchy μ C') :
    C'.ScaleHierarchy μ⁻¹ C := by
  refine ⟨hs.1.symm, fun j w => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem is_form_map (hb : absolute_polynomial_bound) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    {C : FixedPairDecomposition R g} {S₀ : Finset ℕ} (h : C.IsForm_1 S₀) : (C.map ρ).IsForm_1 S₀ :=
  ⟨((hb R g C h.1).2.2.2.2.2.1 R' ρ).1, fun j w hw => by rw [map_coefficient_1, h.2.1 j w hw, map_zero],
    ((hb R g C h.1).2.2.2.2.2.1 R' ρ).2.2.1 h.2.2.1, h.2.2.2⟩

private theorem cyclic_divisor_form_comparison (hb : absolute_polynomial_bound) (aev_102 : divisor_space_polynomial_system_condition) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : Isw_100 g S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {C C' : FixedPairDecomposition L g} (hC : C.IsForm_1 S₀) (hC' : C'.IsForm_1 S₀) {μ : Lˣ} (hs : C.ScaleHierarchy μ C')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.filtered_piece_le_homogeneous_image (C.exists_embedding_tensor_retraction co)) :
    (z.1, Q.eval_weighted_homogeneous_scale (μ : L) z.2) ∈ Q.filtered_piece_le_homogeneous_image (C'.exists_embedding_tensor_retraction co) := by
  obtain ⟨b, D, hme_100, hDz⟩ := (hQ.filtered_piece_le_homogeneous_image L C hC z).1 hz
  obtain ⟨D', -, -, hDs, -⟩ := (hb L g D hme_100.1.2.1).2.2.2.2.1 μ
  obtain ⟨b', hb'⟩ := (aev_102 L g C D hg hC.1).1 μ C' D' (cell z.1) b hs hDs hme_100
  refine (hQ.filtered_piece_le_homogeneous_image L C' hC' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact weighted_monomial_scale_hierarchy hQ hDs

private theorem cyclic_divisor_comparison (hb : absolute_polynomial_bound) (aev_102 : divisor_space_polynomial_system_condition) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : Isw_100 g S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {C C' : FixedPairDecomposition E g} (hC : C.IsForm_1 S₀) (hC' : C'.IsForm_1 S₀) {μ : Eˣ} (hs : C.ScaleHierarchy μ C')
    (h : Q.finite_lattice_configuration (C.exists_embedding_tensor_retraction co)) : Q.finite_lattice_configuration (C'.exists_embedding_tensor_retraction co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  have h1 := cyclic_divisor_form_comparison hb aev_102 hg hQ (is_form_map hb ρ hC') (is_form_map hb ρ hC)
    (scale_hierarchy_symm (scale_hierarchy_map ρ hs)) (z := z) hz
  obtain ⟨z', hz', h_loc_20426⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.eval_weighted_homogeneous_scale (μ : E) z'.2), cyclic_divisor_form_comparison hb aev_102 hg hQ hC hC' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj h_loc_20426
  refine Prod.ext e1 (funext fun p => ?_)
  have spe_100 := congrFun e2 p
  simp only [System.eval_weighted_homogeneous_scale, Function.comp_apply, map_mul, map_zpow₀] at spe_100 ⊢
  rw [← spe_100]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem valuation_family_criterion_1 : auxiliary_hypothesis_11 := by
  intro sums_1 cells aev_102 _ integral_series_of_derivative_unit g S₀ Q co cell hg hQ F _ _ C S hC hlo_168 E _ _ _ _ hsplit v wed_100 hW
  have hb := cells.specializes_to_endomorphism_polynomial.core_identity_2
  have nonvanishing_on_closed_ball_of_frequently := cells.specializes_to_endomorphism_polynomial.submodule_eq_2
  have hvu : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E (Set.univ : Set (FinitePlace F)) := by
    rw [((sums_1.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ DenseRationalPlaceSystem.exists_field_extension_of_integral E {w} := ⟨w, rfl, hw⟩
  have h_loc_23872 : w ∉ S := fun h_loc_23872 => wed_100 ⟨w, h_loc_23872, hw⟩
  have hcomp := (sums_1.2.2.1 F E).2.2 w v hvw
  have h_ne_zero_1165 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_loc_15931 : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.deg_101.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, h_le_2598, hiso⟩ := hlo_168 w h_loc_23872
  have h_loc_22968 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, h_loc_15931, inv_one]
    · simp [h_ne_zero_1165]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, com_102⟩ := integral_series_of_derivative_unit F E w O hO v hvw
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
  have h_loc_6198 := ((hb O g D hD).2.2.2.2.2.1 O' ρ).1
  have h_loc_16841 : IsUnit (small g : O') := by simpa using h_loc_22968.map ρ
  obtain ⟨evaluation_hom_condition, Φ, h_loc_17854, h_arg_721, h_arg_11769, h_loc_21894⟩ := complete_dvr_cell_criterion (K' := K') cells hg h_loc_16841 h_loc_6198
  have h_loc_16577 : evaluation_hom_condition.pair_decomposition_condition fun _ : Unit => (1 : O') :=
    (aev_102 O' g (D.map ρ) evaluation_hom_condition hg h_loc_6198).2.1 1 Φ h_loc_17854 h_loc_21894 (pair_decomposition_map_one ρ h_le_2598)
  obtain ⟨Sc, hSc⟩ : evaluation_hom_condition.card_mul_error_le ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨h_loc_17854.card, h_loc_17854.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (evaluation_hom_condition.exists_embedding_tensor_retraction co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' evaluation_hom_condition Sc h_loc_16841 h_loc_17854 h_arg_721 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with h_le_1312
    have hic := (h_loc_16577 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra h_loc_6260
    apply hl
    have hm : MvPolynomial.aeval (evaluation_hom_condition.exists_embedding_tensor_retraction co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 h_loc_6260
    rw [h_le_1312, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨C₁, Φ₁, hC₁, hs, h_arg_11801, -, -, hn₁, he₁⟩ := (hb F g C hC.1).2.2.2.2.1 μ
  have h_loc_417 : C₁.IsForm_1 S₀ := ⟨hC₁, he₁ hC.2.1, hn₁ hC.2.2.1, hs.1.trans hC.2.2.2⟩
  obtain ⟨h_arg_10275, ha⟩ := ordered_family_iso_map hb nonvanishing_on_closed_ball_of_frequently κ hC.1 hC₁ h_arg_11801
  have derivation_mem_2 := ((hb O g D hD).2.2.2.2.2.1 F O.subtype).1
  obtain ⟨h_arg_13140, hb'⟩ := ordered_family_iso_map hb nonvanishing_on_closed_ball_of_frequently κ hC.1 derivation_mem_2 hiso
  rw [map_map_1, ← hθ, ← map_map_1] at hb'
  obtain ⟨h_loc_7990, hc⟩ := ordered_family_iso_map hb nonvanishing_on_closed_ball_of_frequently σ h_loc_6198 h_loc_17854 h_loc_21894
  have hL := ordered_family_iso_trans nonvanishing_on_closed_ball_of_frequently (ordered_family_iso_trans nonvanishing_on_closed_ball_of_frequently (ordered_family_iso_symm nonvanishing_on_closed_ball_of_frequently ha) hb') hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have h_loc_24688 := is_form_map hb κ h_loc_417
  have h_loc_3776 : IsUnit (small g : L) := (Nat.cast_ne_zero.2 h_ne_zero_1165).isUnit
  obtain ⟨bL, hbL, -⟩ := (cells.finite_set_bound_12 L g (C₁.map κ) hg h_loc_3776 h_loc_24688.1).2 (evaluation_hom_condition.map σ) _
    ((hb O' g evaluation_hom_condition h_loc_17854).2.2.2.2.2.1 L σ).1 hL (((hb O' g evaluation_hom_condition h_loc_17854).2.2.2.2.2.1 L σ).2.2.1 h_arg_721).1
  have h_loc_12335 : (C₁.map κ).pair_decomposition_compatible_1 (cell Sc) bL (evaluation_hom_condition.map σ) := by
    rw [hSc]
    refine ⟨hbL, ((hb O' g evaluation_hom_condition h_loc_17854).2.2.2.2.2.1 L σ).2.2.1 h_arg_721, ?_⟩
    rw [((hb O' g evaluation_hom_condition h_loc_17854).2.2.2.2.2.1 L σ).2.1]
    exact h_arg_11769.map σ
  have h_mem_294 : (Sc, (evaluation_hom_condition.map σ).exists_embedding_tensor_retraction co) ∈ Q.filtered_piece_le_homogeneous_image ((C₁.map κ).exists_embedding_tensor_retraction co) :=
    (hQ.filtered_piece_le_homogeneous_image L _ h_loc_24688 _).2 ⟨bL, evaluation_hom_condition.map σ, h_loc_12335, rfl⟩
  have h_loc_150 := cyclic_divisor_comparison hb aev_102 hg hQ (is_form_map hb (algebraMap F E) hC)
    (is_form_map hb (algebraMap F E) h_loc_417) (scale_hierarchy_map (algebraMap F E) hs) hsplit
  obtain ⟨z, hz, h_loc_20426⟩ := h_loc_150 L ι _ h_mem_294
  obtain ⟨coordinate_height_bound_one, hz2⟩ := Prod.mk.inj h_loc_20426
  have h_loc_9577 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (evaluation_hom_condition.exists_embedding_tensor_retraction co p)) := fun p => (congrFun hz2 p).symm
  have hx : Q.eval_weighted_homogeneous_scale (μ : F) (C.exists_embedding_tensor_retraction co) = C₁.exists_embedding_tensor_retraction co := (weighted_monomial_scale_hierarchy hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((com_102 _ _ (h_loc_9577 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (evaluation_hom_condition.exists_embedding_tensor_retraction co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have h_le_3730 : ι a = τ (algebraMap O' K' u) := by
      rw [map_aeval_int, ← coordinate_height_bound_one, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [map_aeval_int]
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

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance
