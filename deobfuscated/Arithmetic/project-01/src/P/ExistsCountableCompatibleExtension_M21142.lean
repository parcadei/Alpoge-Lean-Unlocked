import P.DistLeOfRareResidueError_M67198
import P.MapBlockDiagonalProduct_M17221
import P.GaloisFamilyEstimate_M09177

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : Fin_101.{0} ℚ} {N : Fin_101.{0} 𝔽}

private theorem restrict_scalars_scalar_matrix {ι : Type} [DecidableEq ι] (a : 𝔽) :
    exists_lift_of_reduction b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [exists_lift_of_reduction]
  · simp [exists_lift_of_reduction, h]

private theorem complexity_select_product {ι κ : Type} (f : κ → ι) :
    exists_lift_of_reduction b (complexity_select_option 𝔽 f) = complexity_select_option ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [exists_lift_of_reduction, complexity_select_option]
    · simp [exists_lift_of_reduction, complexity_select_option, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [exists_lift_of_reduction, complexity_select_option, h]

private theorem scalar_matrix_mem_weighted_product {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (int_102.Sub.wei_100 fun _ : n => U).map (exists_lift_of_reduction b (a • (1 : Matrix ι ι 𝔽))) ≤ int_102.Sub.wei_100 fun _ : n => U := by
  rw [restrict_scalars_scalar_matrix]
  exact ProjectiveMatrix.map_kronecker_product_le_product _ U

omit [Algebra ℚ 𝔽] in
private theorem map_scalar_matrix_le {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_action_smul, one_matrix_action]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem card_cast_ne_zero [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace RestrictionOfScalarsMeasure
variable (st : RestrictionOfScalarsMeasure b M N) [Nonempty n]

omit [Nonempty n] in
private theorem map_scalar_le_2 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (exists_lift_of_reduction b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (map_scalar_matrix_le S a)

include st in
private theorem embedded_submodule_le_iff {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : Fin_101.eta_100 (S ⊓ T) = Fin_101.eta_100 S := by
    have e := congrArg Fin_101.eta_100 (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.eta_100, st.eta_100] at e
    exact mul_left_cancel₀ (card_cast_ne_zero (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (Fin_101.subspace_measure_strict_mono lt).ne
  · exact inf_eq_left.1 eq

private theorem emi_100 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.embedded_submodule_le_iff.1 h.le) (st.embedded_submodule_le_iff.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem exists_polynomial_over_subfield {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem exists_auxiliary_integer {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = int_102.Sub.wei_100 fun _ : n => U := by
  classical exact st.exists_theta_mem_mul_with_smul_identity _ (scalar_matrix_mem_weighted_product U)

omit [Nonempty n] in
private theorem exists_group_hom_of_mul_on_points (φ : M.toint_102.Hom M.toint_102) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.exists_theta_mem_mul_with_smul_identity _ fun a => ?_
  rw [← φ.map_polynomial_action]
  exact φ.mono (st.map_scalar_le_2 S a)

private def exists_countable_compatible_extension (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (int_102.Sub.wei_100 fun _ : n => U)
  monotone' U V h := st.embedded_submodule_le_iff.1 (by
    rw [st.exists_polynomial_over_subfield (st.exists_auxiliary_integer U), st.exists_polynomial_over_subfield (st.exists_auxiliary_integer V)]
    exact int_102.Sub.weighted_product_mono fun _ => h)

private theorem weighted_product_const {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.exists_countable_compatible_extension ι U) = int_102.Sub.wei_100 fun _ : n => U :=
  st.exists_polynomial_over_subfield (st.exists_auxiliary_integer U)

private def transport_submodule (φ : M.toint_102.Hom M.toint_102) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem submodule_equivalence_naturality (φ : M.toint_102.Hom M.toint_102) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.transport_submodule φ ι S) = φ.app _ (st.e ι S) :=
  st.exists_polynomial_over_subfield (st.exists_group_hom_of_mul_on_points φ S)

private def eventually_siegel_family_estimate (φ : M.toint_102.Hom M.toint_102) : N.toint_102.Hom N.toint_102 where
  app ι _ :=
    { toFun := st.transport_submodule φ ι
      map_sup' := fun S T => st.emi_100 (by simp only [map_sup, submodule_equivalence_naturality])
      map_inf' := fun S T => st.emi_100 (by simp only [map_inf, submodule_equivalence_naturality])
      map_top' := st.emi_100 (by simp only [map_top, submodule_equivalence_naturality])
      map_bot' := st.emi_100 (by simp only [map_bot, submodule_equivalence_naturality]) }
  map_polynomial_action t S := st.emi_100 (by
    show st.e _ (st.transport_submodule φ _ (S.map t)) = st.e _ ((st.transport_submodule φ _ S).map t)
    simp only [st.map, submodule_equivalence_naturality, φ.map_polynomial_action])
  matrix_identity_2 t S := st.emi_100 (by
    show st.e _ (st.transport_submodule φ _ (S.exi_108 t)) = st.e _ ((st.transport_submodule φ _ S).exi_108 t)
    simp only [st.comap, submodule_equivalence_naturality, φ.matrix_identity_2])

private theorem transfer_app_commutes (φ : M.toint_102.Hom M.toint_102) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.eventually_siegel_family_estimate φ).app ι S) = φ.app _ (st.e ι S) :=
  st.submodule_equivalence_naturality φ S

private def induced_subobject_action {G : Type} [Group G] (a : int_102.AdmissibleSubobjectAction G M.toint_102)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), Fin_101.eta_100 ((a.hom g).app ι S) = Fin_101.eta_100 S) : Fin_101.AdmissibleSubobjectAction G N where
  hom g := st.eventually_siegel_family_estimate (a.hom g)
  one ι _ S := st.emi_100 (by rw [transfer_app_commutes, a.one])
  mul g h ι _ S := st.emi_100 (by simp only [transfer_app_commutes, a.mul])
  eta_100 g ι _ S := mul_left_cancel₀ (card_cast_ne_zero (n := n)) (by rw [← st.eta_100, ← st.eta_100, transfer_app_commutes, hlg])

private theorem measure_extension_eq {ι : Type} [Fintype ι] (U : M.Sub ι) : Fin_101.eta_100 (st.exists_countable_compatible_extension ι U) = Fin_101.eta_100 U := by
  refine mul_left_cancel₀ (card_cast_ne_zero (n := n)) ?_
  rw [← st.eta_100, weighted_product_const, Fin_101.product_dimension_eq_sum]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem compatible_extension_top {ι : Type} [Fintype ι] : st.exists_countable_compatible_extension ι ⊤ = ⊤ :=
  st.emi_100 (by rw [weighted_product_const, int_102.Sub.weighted_product_top, map_top])

private theorem compatible_extension_inf {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.exists_countable_compatible_extension ι (U ⊓ V) = st.exists_countable_compatible_extension ι U ⊓ st.exists_countable_compatible_extension ι V :=
  st.emi_100 (by rw [map_inf (st.e ι), weighted_product_const, weighted_product_const, weighted_product_const]; exact int_102.Sub.weighted_product_inf (fun _ => U) fun _ => V)

private theorem weighted_product_iterated {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (int_102.Sub.wei_100 fun i => st.exists_countable_compatible_extension Unit (U i)) = int_102.Sub.wei_100 fun _ : n => int_102.Sub.wei_100 U := by
  rw [int_102.Sub.coordinate_product_eq_inf, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.weighted_product_const, complexity_select_product]
  refine int_102.Sub.ext fun x => ?_
  simp only [int_102.Sub.finset_inf_val, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    int_102.Sub.mem_selection_preimage_iff, int_102.Sub.mem_weighted_product_iff, Function.comp_apply]
  exact forall_comm

private theorem measure_extension_sum_eq {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽) (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * Fin_101.eta_100 (⨆ i, int_102.Sub.homogeneous_gradient_estimate (fun r => v r i) (st.exists_countable_compatible_extension Unit (U i))) =
      Fin_101.eta_100 (⨆ p : κ × n, int_102.Sub.homogeneous_gradient_estimate (fun r => exists_lift_of_reduction b v r p) (U p.1)) := by
  rw [Fin_101.isup_column_images_eq_product_map, ← st.eta_100, st.map, st.weighted_product_iterated]
  exact congrArg Fin_101.eta_100 (ProjectiveMatrix.map_restrict_scalars_eq_supremum b v U)

private theorem equivariant_action_of_compatibility (A : NormalizedMeasureAction ℚ) (st : RestrictionOfScalarsMeasure b A.M N) :
    A.EquivariantRankPreservingMap N (st.exists_countable_compatible_extension Unit) (st.induced_subobject_action A.act A.ratio_multiplier_eq) where
  eta_100 := st.measure_extension_eq
  top := st.compatible_extension_top
  act g S := st.emi_100 (by
    show st.e _ ((st.eventually_siegel_family_estimate (A.act.hom g)).app Unit (st.exists_countable_compatible_extension Unit S)) = _
    rw [transfer_app_commutes, weighted_product_const, weighted_product_const, int_102.Hom.app_weighted_product])
  pair _ _ _ _ a a' := by
    rw [← compatible_extension_inf, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, measure_extension_eq]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (card_cast_ne_zero (n := n)) (by
    rw [st.measure_extension_sum_eq, st.measure_extension_sum_eq]
    exact A.power c (exists_lift_of_reduction b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end RestrictionOfScalarsMeasure
end Stable

theorem number_field_matrix_theorem : number_field_prime_condition_17 := by
  intro der_100 A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := der_100 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (RestrictionOfScalarsMeasure.equivariant_action_of_compatibility A st).lifted_constraint_subspace
           st := st
           act := fun g _ _ S => st.transfer_app_commutes (A.act.hom g) S
           ext := st.exists_countable_compatible_extension
           ext_of_sum_coordinates := fun _ _ U => st.weighted_product_const U
           step := fun _ _ => rfl }⟩

end w_arith.AllDegreesForm_1
