import Statements.EffectiveFaltingsCosets
import P.AckermannFaltingsBounds_M74223

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace EffectiveFaltingsCosetsProof

theorem definitions_eq_2 :
    @EffectiveFaltingsCosets.AbelianSetting.Algebraic = @_root_.AbelianSetting_1.Algebraic_1 ∧
    @EffectiveFaltingsCosets.AbelianSetting.Ground = @_root_.AbelianSetting_1.Ground_1 ∧
    @EffectiveFaltingsCosets.AbelianSetting.specMap = @_root_.AbelianSetting_1.specMap_1 ∧
    @EffectiveFaltingsCosets.AbelianSetting.value = @_root_.AbelianSetting_1.value_1 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.w_arith.V.EffectiveForm_1.jump_1 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w_arith.V.EffectiveForm_1.Bounded_1 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w_arith.V.EffectiveForm_1.Exceptional_1 ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w_arith.V.EffectiveForm_1.Alg_102 ∧
    @EffectiveFaltingsCosets.Arithmetic.AmpleCotangent.Tangent = @_root_.w_arith.AmpleCotangent_1.Tangent_1 ∧
    @EffectiveFaltingsCosets.Corollaries.GeneratedCotangent.specialise = @_root_.Corollaries_1.GeneratedCotangent_1.specialise_1 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous = @_root_.Corollaries_1.LogCotangent_1.Homogeneous_1 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Interior = @_root_.Corollaries_1.LogCotangent_1.Interior_1 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.logValue = @_root_.Corollaries_1.LogCotangent_1.logValue_1 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Sized = @_root_.Corollaries_1.LogCotangent_1.Sized_1 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight = @_root_.Corollaries_1.LogCotangent_1.coeffHeight_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev to_abelian_variety {K : Type} [Field K] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K) :
    _root_.AbelianSetting_1.AbelianVariety_1 K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev of_abelian_variety {K : Type} [Field K] (A : _root_.AbelianSetting_1.AbelianVariety_1 K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev charts_to_affine_ratio_cover {K : EffectiveFaltingsCosets.AbelianSetting.Ground} {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AbelianSetting_1.AbelianVariety_1.AffineRatioCover (K := K) (to_abelian_variety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev affine_ratio_cover_to_charts {K : _root_.AbelianSetting_1.Ground_1} {A : _root_.AbelianSetting_1.AbelianVariety_1 K} {m : ℕ}
    (c : A.AffineRatioCover m) : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts (K := K) (of_abelian_variety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.tangent_minor_self_eq_one, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev homogeneous_coefficient_system {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ) : _root_.Corollaries_1.LogCotangent_1.HomogeneousCoefficientSystem ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.radial, ω.glue⟩

abbrev complete_projective_addition_laws {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ} (G : ω.GroupLaw) : _root_.Corollaries_1.LogCotangent_1.HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws (homogeneous_coefficient_system ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

abbrev log_forms_of_coefficients {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : _root_.Corollaries_1.LogCotangent_1.HomogeneousCoefficientSystem ρ) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.split_coordinate_poly, ω.glue⟩

abbrev log_forms_group_law {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : _root_.Corollaries_1.LogCotangent_1.HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.GroupLaw (log_forms_of_coefficients ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

theorem exists_bihomogeneous_coordinates :
    EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist ↔ _root_.AbelianSetting_1.effective_faltings_condition_3 := by
  constructor
  · intro h K ist_101 A r c
    exact @h K ist_101 (of_abelian_variety A) r (affine_ratio_cover_to_charts c)
  · intro h K ist_101 A r c
    exact @h K ist_101 (to_abelian_variety A) r (charts_to_affine_ratio_cover c)

theorem exists_edge_representatives (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B ↔ _root_.AbelianSetting_1.effective_faltings_bound_1 a B := by
  constructor
  · intro h g K ist_101 A r c
    exact @h g K ist_101 (of_abelian_variety A) r (affine_ratio_cover_to_charts c)
  · intro h g K ist_101 A r c
    exact @h g K ist_101 (to_abelian_variety A) r (charts_to_affine_ratio_cover c)

open w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1 w_arith.NatBounds.LogCotangent_1 in
theorem abelian_faltings_coset_bound_iff (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ↔ _root_.AbelianSetting_1.effective_faltings_bound_1 a (faltings_coset_bound a) :=
  EffectiveFaltingsCosetsProof.exists_edge_representatives a _

theorem uniform (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a B ↔ _root_.Corollaries_1.LogCotangent_1.effective_faltings_bounds a B := by
  constructor
  · intro h g k ist_101 ite_101 r ι ι' ite_102 fou_104 ρ hρ ω G
    exact @h g k ist_101 ite_101 r ι ι' ite_102 fou_104 ρ hρ (log_forms_of_coefficients ω) (log_forms_group_law G)
  · intro h g k ist_101 ite_101 r ι ι' ite_102 fou_104 ρ hρ ω G
    exact @h g k ist_101 ite_101 r ι ι' ite_102 fou_104 ρ hρ (homogeneous_coefficient_system ω) (complete_projective_addition_laws G)

open w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1 w_arith.NatBounds.LogCotangent_1 in
theorem log_cotangent_coset_bound_iff (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a fun g d => a (g + d)) ↔ _root_.Corollaries_1.LogCotangent_1.effective_faltings_bounds a (faltings_coset_bound a) :=
  EffectiveFaltingsCosetsProof.uniform a _

theorem list (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a B ↔ _root_.Corollaries_1.LogCotangent_1.extension_degree_and_log_height_bounds a B := by
  constructor
  · intro h g k ist_101 ite_101 θ r ι ι' ite_102 ρ hρ ω G
    exact @h g k ist_101 ite_101 θ r ι ι' ite_102 ρ hρ (log_forms_of_coefficients ω) (log_forms_group_law G)
  · intro h g k ist_101 ite_101 θ r ι ι' ite_102 ρ hρ ω G
    exact @h g k ist_101 ite_101 θ r ι ι' ite_102 ρ hρ (homogeneous_coefficient_system ω) (complete_projective_addition_laws G)

open w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1 Corollaries_1.LogCotangent_1 w_arith.NatBounds.LogCotangent_1 in
theorem listSum (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a fun g d => a (g + d)) ↔ _root_.Corollaries_1.LogCotangent_1.extension_degree_and_log_height_bounds a (faltings_coset_bound a) :=
  EffectiveFaltingsCosetsProof.list a _

theorem constant_size_eq : @EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC = @_root_.w_arith.ConstantTuple_1.constantSizeC_1 := rfl

theorem comparison_constant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.w_arith.E.ConstantFamily_1.comparisonConstant_1 := rfl

theorem diagonal_comparison_constant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.w_arith.E.ConstantFamily_1.comparisonConstantDiagonal_1 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.w_arith.E.ConstantFamily_1.comparisonConstantDiagonal_1
  rw [comparison_constant_eq]

theorem auxiliary_constant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.w_arith.E.auxiliaryConstant_1 := rfl

theorem constant_m_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM = @_root_.w_arith.E.constantM_1 := rfl

theorem constant_c_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC = @_root_.w_arith.E.constantC_1 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC _root_.w_arith.E.constantC_1
  rw [constant_size_eq]

theorem constant_h_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH = @_root_.w_arith.E.constantH_1 := rfl

theorem derivative_constant_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant = @_root_.w_arith.E.derivativeConstant_1 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant _root_.w_arith.E.derivativeConstant_1
  rw [constant_h_eq, constant_c_eq, constant_m_eq]

theorem constant_zero_eq : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero = @_root_.w_arith.E.constantZero_1 := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero _root_.w_arith.E.constantZero_1
  rw [derivative_constant_eq, diagonal_comparison_constant_eq, auxiliary_constant_eq]

theorem primitive_element_constant_eq : @EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant = @_root_.w_arith.primitiveElementConstant_1 := rfl

theorem norm_form_constant_eq : @EffectiveFaltingsCosets.Arithmetic.normFormConstant = @_root_.w_arith.normFormConstant_1 := rfl

theorem relative_constant_eq_packing_degree_bound : @EffectiveFaltingsCosets.Arithmetic.cRel = @_root_.w_arith.packing_polynomial_degree_bound_1 := rfl

theorem block_size_eq : @EffectiveFaltingsCosets.Arithmetic.blockSize = @_root_.w_arith.blockSize_1 := by
  delta EffectiveFaltingsCosets.Arithmetic.blockSize _root_.w_arith.blockSize_1
  rw [relative_constant_eq_packing_degree_bound, norm_form_constant_eq, primitive_element_constant_eq]

theorem effective_jump_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.w_arith.V.EffectiveForm_1.jump_1 := rfl

theorem base_bound_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound = @_root_.w_arith.V.EffectiveForm_1.baseBound_1 := rfl

theorem vojta_bound_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound = @_root_.w_arith.V.EffectiveForm_1.vojtaBound_1 := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound _root_.w_arith.V.EffectiveForm_1.vojtaBound_1
  rw [effective_jump_eq, base_bound_eq]

theorem vojta_constant_eq : @EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst = @_root_.w_arith.VojtaEffective_1.vojtaConst_1 := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst _root_.w_arith.VojtaEffective_1.vojtaConst_1
  rw [vojta_bound_eq, constant_zero_eq, block_size_eq]

theorem effective_vojta_iteration : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ↔
    ((∀ j : ℕ, Computable (_root_.w_arith.V.EffectiveForm_1.jump_1^[j] _root_.w_arith.VojtaEffective_1.vojtaConst_1)) ∧
      (type_of% @_root_.w_arith.EffectiveRankBounds.exists_complementary_rank_minor) ∧
      (type_of% @_root_.AbelianSetting_1.effective_faltings_condition_holds) ∧
      (type_of% @_root_.AbelianSetting_1.effective_faltings_bound_of_iterated_jump) ∧
      (type_of% @_root_.w_arith.NatBounds.LogCotangent_1.faltings_coset_bound_of_vojta) ∧
      (type_of% @_root_.w_arith.NatBounds.LogCotangent_1.vojta_iterate_coset_bound)) := by
  rw [vojta_constant_eq]
  unfold EffectiveFaltingsCosets.ExplicitWith
  rw [effective_jump_eq, exists_bihomogeneous_coordinates, abelian_faltings_coset_bound_iff (_root_.w_arith.V.EffectiveForm_1.jump_1^[5] _root_.w_arith.VojtaEffective_1.vojtaConst_1),
    log_cotangent_coset_bound_iff (_root_.w_arith.V.EffectiveForm_1.jump_1^[4] _root_.w_arith.VojtaEffective_1.vojtaConst_1), listSum (_root_.w_arith.V.EffectiveForm_1.jump_1^[6] _root_.w_arith.VojtaEffective_1.vojtaConst_1)]

theorem ackermann_bounds_iff_sharp_mordell_conditions : EffectiveFaltingsCosets.AckermannBounds ↔
    ((type_of% @_root_.AbelianSetting_1.effective_faltings_bound_ackermann) ∧
      (type_of% @_root_.w_arith.NatBounds.LogCotangent_1.ackermann_growth_certificate)) := by
  unfold EffectiveFaltingsCosets.AckermannBounds
  rw [exists_edge_representatives, list]

theorem cut (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCutCosetsWith a B e ↔ _root_.AbelianSetting_1.effective_faltings_coset_bounds_1 a B e := by
  constructor
  · intro h g K ist_101 A r c
    exact @h g K ist_101 (of_abelian_variety A) r (affine_ratio_cover_to_charts c)
  · intro h g K ist_101 A r c
    exact @h g K ist_101 (to_abelian_variety A) r (charts_to_affine_ratio_cover c)

theorem cut_out_in_weight_iff : EffectiveFaltingsCosets.CutOutInWeight ↔ (type_of% @_root_.AbelianSetting_1.ackermann_faltings_bounds) := by
  unfold EffectiveFaltingsCosets.CutOutInWeight
  rw [EffectiveFaltingsCosetsProof.cut]

theorem sta_101 : EffectiveFaltingsCosets.Statement ↔
    (((∀ j : ℕ, Computable (_root_.w_arith.V.EffectiveForm_1.jump_1^[j] _root_.w_arith.VojtaEffective_1.vojtaConst_1)) ∧
      (type_of% @_root_.w_arith.EffectiveRankBounds.exists_complementary_rank_minor) ∧
      (type_of% @_root_.AbelianSetting_1.effective_faltings_condition_holds) ∧
      (type_of% @_root_.AbelianSetting_1.effective_faltings_bound_of_iterated_jump) ∧
      (type_of% @_root_.w_arith.NatBounds.LogCotangent_1.faltings_coset_bound_of_vojta) ∧
      (type_of% @_root_.w_arith.NatBounds.LogCotangent_1.vojta_iterate_coset_bound)) ∧
      ((type_of% @_root_.AbelianSetting_1.effective_faltings_bound_ackermann) ∧
      (type_of% @_root_.w_arith.NatBounds.LogCotangent_1.ackermann_growth_certificate)) ∧
      (type_of% @_root_.AbelianSetting_1.ackermann_faltings_bounds)) :=
  and_congr effective_vojta_iteration (and_congr ackermann_bounds_iff_sharp_mordell_conditions cut_out_in_weight_iff)

theorem explicit_faltings_cosets_with_vojta_constant : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst :=
  effective_vojta_iteration.mpr ⟨fun j => (_root_.w_arith.NatBounds.LogCotangent_1.computable_iterated_faltings_bound j).1,
    @_root_.w_arith.EffectiveRankBounds.exists_complementary_rank_minor,
    @_root_.AbelianSetting_1.effective_faltings_condition_holds,
    @_root_.AbelianSetting_1.effective_faltings_bound_of_iterated_jump,
    @_root_.w_arith.NatBounds.LogCotangent_1.faltings_coset_bound_of_vojta,
    @_root_.w_arith.NatBounds.LogCotangent_1.vojta_iterate_coset_bound⟩

theorem faltings_cosets_ackermann_bounds : EffectiveFaltingsCosets.AckermannBounds :=
  ackermann_bounds_iff_sharp_mordell_conditions.mpr ⟨_root_.AbelianSetting_1.effective_faltings_bound_ackermann, _root_.w_arith.NatBounds.LogCotangent_1.ackermann_growth_certificate⟩

theorem faltings_cosets_cut_out_in_weight : EffectiveFaltingsCosets.CutOutInWeight :=
  cut_out_in_weight_iff.mpr _root_.AbelianSetting_1.ackermann_faltings_bounds

theorem statement_proved_2 : EffectiveFaltingsCosets.Statement :=
  ⟨explicit_faltings_cosets_with_vojta_constant, faltings_cosets_ackermann_bounds, faltings_cosets_cut_out_in_weight⟩

end EffectiveFaltingsCosetsProof

end
