module
public import P.LocalValuationCondition_M30898
public import P.AlgebraicDependenceOfBasis_M04074
public import P.ExistsValuationSubringComapEq_M60120
public import P.CoprimeCurveDegreeCriterion_M44279

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open MvPolynomial w_arith.log_derivative_unit_det_criterion.idempotent_transform_condition ultrafilter_box_absolute_value_condition

theorem absolute_value_condition_holds_5 : ultrafilter_box_absolute_value_condition := by
  intro pole place comap K M ι _ _ _ _ _ _ n τ R D H ρ hτ h_arg_2192 hKM h_loc_3178 h_arg_10736 h_le_487 h_mem_2352 h_ne_zero_173 h_loc_20087 h_loc_3534 hρ
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := h_arg_2192
  obtain ⟨g, hg⟩ := h_arg_10736
  set u : Finset M := t.image (algebraMap K M) ∪ g ∪ Finset.univ.biUnion (fun j => g.image (D j)) ∪ {ρ}
  set K₁ := IntermediateField.adjoin ℚ (u : Set M)
  have hu : ∀ y ∈ u, y ∈ K₁ := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have hsK : ∀ j, ∀ x ∈ (g : Set M), x ∈ K₁ ∧ D j x ∈ K₁ := by
    intro j x hx
    refine ⟨hu x (by simp [u, Finset.mem_coe.mp hx]), hu _ ?_⟩
    simp only [u, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    exact Or.inl (Or.inr ⟨j, Finset.mem_univ _, x, hx, rfl⟩)
  have h_loc_23712 : ∀ x ∈ (g : Set M), x ∈ R := fun x hx => hg ▸ Algebra.subset_adjoin hx
  have h_le_3995 : R ≤ K₁.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le fun x hx => hu x (by simp [u, Finset.mem_coe.mp hx])
  have h_mem_1420 : ρ ∈ K₁ := hu ρ (by simp [u])
  have h_loc_21391 : ∀ x : K, algebraMap K M x ∈ K₁ := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (t : Set K) := ht ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hu _ (by simp [u, Finset.mem_coe.mp hx])
    | algebraMap q => rw [← IsScalarTower.algebraMap_apply]; exact K₁.algebraMap_mem q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  set F := IntermediateField.adjoin ℚ (g : Set M)
  have h_loc_21359 : R ≤ F.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  have hstab : ∀ j, ∀ y ∈ K₁, D j y ∈ K₁ := fun j y hy =>
    derivation_mem_of_is_integral (D j) F K₁ (derivation_mem_of_mem_adjoin_1 (D j) K₁ g (hsK j)) hy
      (IsAlgebraic.tower_top_of_subalgebra_le h_loc_21359 (h_loc_3178 y)).isIntegral
  set R₁ : Subalgebra ℚ K₁ := R.comap K₁.val with hR₁
  let d := fun j => restrict_derivation_to_intermediate_field (D j) K₁ (hstab j)
  let φ₀ : R₁ →+* R :=
    { toFun := fun r => ⟨((r : K₁) : M), r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ₀ :=
    ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : M)) hab)),
      fun r => ⟨⟨⟨r, h_le_3995 r.2⟩, r.2⟩, rfl⟩⟩
  let φ := RingEquiv.ofBijective φ₀ hφ
  have hcomp : (algebraMap R M).comp (φ : R₁ →+* R) = (K₁.val : K₁ →+* M).comp (algebraMap R₁ K₁) :=
    RingHom.ext fun _ => rfl
  have hinj : Function.Injective (K₁.val : K₁ →+* M) := Subtype.val_injective
  have hint : ∀ y : K₁, IsIntegral R (y : M) → IsIntegral R₁ y := fun y hy =>
    transport_along_injective_ring_hom φ (K₁.val : K₁ →+* M) hinj hcomp hy
  have h_loc_18570 : (⊤ : IntermediateField ℚ K₁).FG := by
    refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' (u : Set M),
      u.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
    apply IntermediateField.map_injective K₁.val
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, hu y hy⟩, rfl⟩), ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have h_loc_8245 : R₁.FG := by
    refine Subalgebra.fg_of_fg_map R₁ K₁.val Subtype.val_injective ?_
    rw [hR₁, Subalgebra.map_comap_eq, inf_eq_left.mpr fun r hr => ⟨⟨r, h_le_3995 hr⟩, rfl⟩]
    exact ⟨g, hg⟩
  have h_loc_18713 : ∀ y : K₁, IsAlgebraic R₁ y := fun y =>
    (isAlgebraic_ringHom_iff_of_comp_eq φ (K₁.val : K₁ →+* M) hinj hcomp).mp (h_loc_3178 y)
  have h_mem_341 : H ∈ K₁ := h_le_3995 h_mem_2352
  have h_le_7006 : ¬ IsIntegral R₁ (⟨ρ, h_mem_1420⟩ : K₁) := fun h =>
    hρ (by simpa using IsIntegral.map_of_comp_eq (φ : R₁ →+* R) (K₁.val : K₁ →+* M) hcomp h)
  obtain ⟨s, T, v, hT, h_mem_2323, h_lt_581, exh_100, z, hz, h_loc_3506⟩ := coprime_curve_degree_criterion pole place R₁ d ⟨H, h_mem_341⟩ ⟨ρ, h_mem_1420⟩ h_loc_18570
    h_loc_18713 h_loc_8245 (fun j r hr => hint _ (by simpa [d] using h_le_487 j _ hr)) h_mem_2352 (fun e => h_ne_zero_173 (congrArg Subtype.val e))
    (fun j => hint _ (by simpa [d] using h_loc_20087 j)) (hint _ (by simpa using h_loc_3534)) h_le_7006
  have : Algebra.IsAlgebraic K M := hKM
  have : Algebra.IsAlgebraic K₁ M := ⟨fun y => IsAlgebraic.tower_top_of_subalgebra_le h_le_3995 (h_loc_3178 y)⟩
  obtain rfl := transcendence_basis_of_algebraic_tower (M := M) hτ hT
  obtain ⟨O, hO⟩ := exists_valuation_subring_comap_eq (K₁.val : K₁ →+* M) v.valuationSubring
  have hmem : ∀ y : K₁, (y : M) ∈ O ↔ v y ≤ 1 := fun y => by
    rw [← Valuation.mem_valuationSubring_iff, ← hO, ValuationSubring.mem_comap]
    rfl
  have h_loc_22068 : ρ ∉ O := fun h => absurd ((hmem ⟨ρ, h_mem_1420⟩).mp h) (not_le.mpr h_lt_581)
  have height_ratio_le : V.SchemeSetting_1.IsDivisorial_1 ℚ (s + 1) O := by
    refine ⟨fun a => (hmem (algebraMap ℚ K₁ a)).mpr (h_mem_2323 _ (R₁.algebraMap_mem a)),
      fun h => h_loc_22068 (h ▸ ValuationSubring.mem_top _), fun i => (z i : M), fun i => (hmem (z i)).mpr (hz i),
      fun P hP => ?_⟩
    have hP1 := h_loc_3506 P hP
    have hy0 : aeval z P ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
    have com_102 : aeval (fun i => (z i : M)) P = ((aeval z P : K₁) : M) := (comp_aeval_apply (f := z) K₁.val P).symm
    erw [com_102]
    refine valuation_eq_one_of_inv_le_one O.valuation (fun h => hy0 (Subtype.val_injective h))
      ((O.valuation_le_one_iff _).mpr ((hmem _).mpr hP1.le)) ((O.valuation_le_one_iff _).mpr ?_)
    rw [← IntermediateField.coe_inv, hmem, map_inv₀, hP1, inv_one]
  refine ⟨O, comap K M (s + 1) O hKM height_ratio_le, fun r hr => (hmem ⟨r, h_le_3995 hr⟩).mpr (h_mem_2323 _ hr), h_loc_22068, fun j x => ?_⟩
  exact (hmem (d j ⟨_, h_loc_21391 x⟩ / ⟨_, h_loc_21391 x⟩)).mpr (exh_100 j _)

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
