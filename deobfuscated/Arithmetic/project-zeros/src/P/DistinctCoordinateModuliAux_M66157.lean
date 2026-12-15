module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.PolynomialListPairBound_M86260
public import P.SumOptionOption_M44447
public import P.GaloisCoordinateRelation_M94374
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def cast_coordinate_family {D : Type} {n n' : ℕ} (h : n = n') (X : characteristic_locus → mem_of_coordinate_extension D n) : characteristic_locus → mem_of_coordinate_extension D n' :=
  fun ω => cast (congrArg (mem_of_coordinate_extension D) h) (X ω)

theorem power_basis_bound_cast (E : BlowupSequenceOpenCover L) {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : galois_weight_type L)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D n) : E.ℛ.pow_100 a n X = E.ℛ.pow_100 a n' (cast_coordinate_family h X) := by
  subst h
  rfl

theorem controlled_fiber_map_cast (E : BlowupSequenceOpenCover L) {n n' : ℕ} (h : n = n') (X : characteristic_locus → mem_of_coordinate_extension E.w.D n) :
    E.S.ControlledFiberMap X = E.S.ControlledFiberMap (cast_coordinate_family h X) := by
  subst h
  rfl

theorem add_residue_representatives_cast (E : BlowupSequenceOpenCover L) {n n' k k' : ℕ} (h : n = n') (h' : k = k') (X : characteristic_locus → mem_of_coordinate_extension E.w.D n)
    (Y : characteristic_locus → mem_of_coordinate_extension E.w.D k) : E.add_residue_representatives (cast_coordinate_family h X) (cast_coordinate_family h' Y) = cast_coordinate_family h (E.add_residue_representatives X Y) := by
  subst h
  subst h'
  rfl

theorem translate_one_eq_add_residues (E : BlowupSequenceOpenCover L) {q q' : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q') :
    E.w.galois_translate 1 X (fun o => (1 : 𝓞 L) * E.w.conjugate_integer_family 1 Y o) = E.add_residue_representatives X Y := by
  funext o j
  simp only [com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_translate, com_125.Field.Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, BlowupSequenceOpenCover.add_residue_representatives, translate_coordinates, basis_coordinates_mod, com_125.Field.exists_uniform_adjoint_residual_bound, one_mul,
    Pi.add_apply]
  congr 1
  rw [Module.Basis.repr_sum_self]
  simp

def invariant_siegel_sum {ι : Type} [DecidableEq ι] {x y : ι} (hxy : x ≠ y) : Option (Option (pair_index_type x y)) ≃ ι where
  toFun o := match o with
    | none => x
    | some none => y
    | some (some z) => z.1
  invFun i := if h : i = x then none else if h' : i = y then some none else some (some ⟨i, h, h'⟩)
  left_inv o := by
    rcases o with _ | _ | z
    · simp
    · simp [hxy.symm]
    · simp [z.2.1, z.2.2]
  right_inv i := by
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']

def split_two_coordinates_equiv (D : Type) {ι : Type} [DecidableEq ι] (q : ι → ℕ) {x y : ι} (hxy : x ≠ y) {n₁ n₂ : ℕ}
    (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) :
    (∀ i, mem_of_coordinate_extension D (q i)) ≃ mem_of_coordinate_extension D n₁ × mem_of_coordinate_extension D n₂ × (pair_index_type x y → mem_of_coordinate_extension D n₂) where
  toFun c := (cast (congrArg (mem_of_coordinate_extension D) hx) (c x), cast (congrArg (mem_of_coordinate_extension D) (hz y hxy.symm)) (c y),
    fun z => cast (congrArg (mem_of_coordinate_extension D) (hz z.1 z.2.1)) (c z.1))
  invFun p i := if h : i = x then cast (congrArg (mem_of_coordinate_extension D) ((congrArg q h).trans hx)).symm p.1
    else if h' : i = y then cast (congrArg (mem_of_coordinate_extension D) (hz i h)).symm p.2.1
    else cast (congrArg (mem_of_coordinate_extension D) (hz i h)).symm (p.2.2 ⟨i, h, h'⟩)
  left_inv c := by
    funext i
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']
  right_inv p := by
    obtain ⟨a, b, f⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [hxy.symm]
    · funext z
      simp [z.2.1, z.2.2]

theorem distinct_coordinate_moduli_aux (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y) (q : ι → ℕ)
    [∀ z, NeZero (q z)] {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) (hx : q x = n₁)
    (hz : ∀ z, z ≠ x → q z = n₂) (blo_104 : E.coordinate_extension_condition X) :
    siegel_uniformization_1 fun ω => (cast_coordinate_family hx (X x) ω, cast_coordinate_family (hz y hxy.symm) (X y) ω,
      fun z : pair_index_type x y => cast_coordinate_family (hz z.1 z.2.1) (X z.1) ω) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv blo_104 (split_two_coordinates_equiv E.w.D q hxy hx hz)

theorem joint_uniform_residue_addition (E : BlowupSequenceOpenCover L) {ν : Type} [Fintype ν] [DecidableEq ν] {n n' : ℕ} [NeZero n] [NeZero n']
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D n) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D n') (T : ν → characteristic_locus → mem_of_coordinate_extension E.w.D n')
    (h : siegel_uniformization_1 fun ω => (X ω, Y ω, fun z => T z ω)) : siegel_uniformization_1 fun ω => (E.add_residue_representatives X Y ω, Y ω, fun z => T z ω) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h
    { toFun := fun p => (fun j => p.1 j + (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      invFun := fun p => (fun j => p.1 j - (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

theorem witt_list_bound_mono (E : BlowupSequenceOpenCover L) {f f' : BlowupSequenceOpenCover.PolynomialListBounds L} (h : ∀ τ j, f τ j ≤ f' τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.exists_multiple_of_eigenvalue_mem f τ k μ ≤ E.exists_multiple_of_eigenvalue_mem f' τ k μ := by
  unfold BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem
  apply Finset.sum_le_sum
  intro j _
  have := h τ j
  split_ifs <;> first | exact le_rfl | positivity | (exfalso; omega)

theorem encoding_size_coordinate_estimate (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → galois_weight_type L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X X' : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (blo_104 : E.coordinate_extension_condition X)
    (hF : ∀ z, E.EncodingSizeBounds m (a z) (q z)) (h_arg_8132 : X' x = E.add_residue_representatives (X x) (X y)) (h_arg_5831 : ∀ z, z ≠ x → X' z = X z) :
    E.residue_family_element a q X' = E.ℛ.pow_100 (a x) n₁ (E.add_residue_representatives (cast_coordinate_family hx (X x)) (cast_coordinate_family (hz y hxy.symm) (X y))) ⊞₂
      E.ℛ.pow_100 (a y) n₂ (cast_coordinate_family (hz y hxy.symm) (X y)) ⊞₂
      E.residue_family_element (fun z : pair_index_type x y => a z.1) (fun _ => n₂) (fun z => cast_coordinate_family (hz z.1 z.2.1) (X z.1)) := by
  let U := E.add_residue_representatives (cast_coordinate_family hx (X x)) (cast_coordinate_family (hz y hxy.symm) (X y))
  let Y₀ := cast_coordinate_family (hz y hxy.symm) (X y)
  let T₀ : pair_index_type x y → characteristic_locus → mem_of_coordinate_extension E.w.D n₂ := fun z => cast_coordinate_family (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (pair_index_type x y)) → galois_weight_type L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := GaloisMeasureFamilies.nested_option_cases (ι := pair_index_type x y) n₁ n₂ n₂
  let vector_action_mul_apply : ∀ o, characteristic_locus → mem_of_coordinate_extension E.w.D (qq o) := GaloisMeasureFamilies.extended_coordinate_family U Y₀ T₀
  have complex_real_data : siegel_uniformization_1 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := joint_uniform_residue_addition E _ _ _ (distinct_coordinate_moduli_aux E hxy q X hx hz blo_104)
  have hJX : E.coordinate_extension_condition vector_action_mul_apply := GaloisMeasureFamilies.galois_coordinate_relation _ _ _ complex_real_data
  have h_loc_15316 : ∀ o, E.EncodingSizeBounds m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.EncodingSizeBounds m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.EncodingSizeBounds m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.EncodingSizeBounds m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := joint_iff_marginals_and_independence.1 hJX
  have hxo : ∀ o, mem_polar_cone_1 (E.ℛ.pow_100 (a' o) (qq o) (vector_action_mul_apply o)) ∧ bou_100 (vector_action_mul_apply o) (E.ℛ.pow_100 (a' o) (qq o) (vector_action_mul_apply o)) := by
    intro o
    have hT : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a' o) :=
      ⟨(h_loc_15316 o).1, (h_loc_15316 o).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (h_loc_15316 o).2.2.2.1⟩
    exact ⟨E.ℛ.preserved_under_nonneg_shift (vector_action_mul_apply o) hT (h_loc_15316 o).2.2.2.2 (hX'.1 o), E.ℛ.fix (vector_action_mul_apply o) hT (h_loc_15316 o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.toMaskedCoefficientBounds.is_dense_of_hypotheses
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hX'.2 hxo
  let e : Option (Option (pair_index_type x y)) ≃ ι := invariant_siegel_sum hxy
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ o, E.ℛ.pow_100 (a (e o)) (q (e o)) (X' (e o)) = E.ℛ.pow_100 (a' o) (qq o) (vector_action_mul_apply o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.pow_100 (a x) (q x) (X' x) = E.ℛ.pow_100 (a x) n₁ (E.add_residue_representatives (cast_coordinate_family hx (X x)) (cast_coordinate_family (hz y hxy.symm) (X y)))
      rw [h_arg_8132, add_residue_representatives_cast]
      exact power_basis_bound_cast E hx (a x) _
    · show E.ℛ.pow_100 (a y) (q y) (X' y) = E.ℛ.pow_100 (a y) n₂ Y₀
      rw [h_arg_5831 y hxy.symm]
      exact power_basis_bound_cast E _ (a y) _
    · show E.ℛ.pow_100 (a z.1) (q z.1) (X' z.1) = E.ℛ.pow_100 (a z.1) n₂ (T₀ z)
      rw [h_arg_5831 z.1 z.2.1]
      exact power_basis_bound_cast E _ (a z.1) _
  calc E.residue_family_element a q X' = prime_power_fiber_scaling_finset_sum Finset.univ (fun i => E.ℛ.pow_100 (a i) (q i) (X' i)) := rfl
    _ = prime_power_fiber_scaling_finset_sum (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.pow_100 (a i) (q i) (X' i)) := by
      rw [Finset.map_univ_equiv]
    _ = prime_power_fiber_scaling_finset_sum Finset.univ (fun o => E.ℛ.pow_100 (a (e o)) (q (e o)) (X' (e o))) :=
      PrimeAverages.sum_character_map h_loc_5357 e.toEmbedding (fun o _ => by
        show E.ℛ.pow_100 (a (e o)) (q (e o)) (X' (e o)) ∈ 𝒦
        rw [exists_ad_nilpotent_eigenvector_of_row_pairings o]
        exact hmem o)
    _ = prime_power_fiber_scaling_finset_sum Finset.univ (fun o => E.ℛ.pow_100 (a' o) (qq o) (vector_action_mul_apply o)) := by
      congr 1
      funext o
      exact exists_ad_nilpotent_eigenvector_of_row_pairings o
    _ = _ := GaloisMeasureFamilies.sum_option_option h_loc_5357 _ hmem

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_2

end
