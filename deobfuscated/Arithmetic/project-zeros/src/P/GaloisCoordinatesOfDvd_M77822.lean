module

public import P.SmallRangeSequence_M22798
public import P.FiniteUnionLeSum_M19182
public import P.ExistsUnitBasisImage_M90820
public import P.UniformizationOfBasisResidues_M89008

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeIndependence
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_coordinates_of_dvd (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)]
    (height_ratio_le : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (A : κ → characteristic_locus → mem_of_coordinate_extension w.D q) (hA : siegel_uniformization_1 fun o k => A k o)
    (E : Unit × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o i => E i o)
    (h_loc_3274 : Indep (fun o i => E i o) fun o k => A k o) :
    siegel_uniformization_1 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E ((), i.2) o + w.pow_100 P n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (A i.1 o))) := by
  have hrd : ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.pow_100 P n (τ • a) =
      ((w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) a := by
    intro τ a
    rw [FlatUltrafilterModel.pow_100, dif_pos hP]
    rfl
  rcases height_ratio_le with height_ratio_le | hcard
  ·
    let coordinate_polynomials_1 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ =>
      (w.prime_power_reduction P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)
    have hb : Function.Bijective (real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1) := w.reduction_comp_galois hP n
    let c : ZMod q →+* ZMod ((P : ℕ) ^ n) := ZMod.castHom height_ratio_le _
    let φ : (κ → mem_of_coordinate_extension w.D q) →+ (κ → mem_of_coordinate_extension w.D ((P : ℕ) ^ n)) :=
      { toFun := fun a k j => c (a k j)
        map_zero' := by
          funext k j
          simp
        map_add' := fun a b => by
          funext k j
          simp }
    have hφ : Function.Surjective φ := by
      intro y
      refine ⟨fun k j => (((y k j).val : ℕ) : ZMod q), funext fun k => funext fun j => ?_⟩
      show c _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hY : siegel_uniformization_1 fun o => φ (fun k => A k o) := siegel_uniformization_1.comp hA (prime_condition_of_surjective φ hφ)
    have hR : siegel_uniformization_1 fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.pow_100 P n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (A i.1 o)) := by
      have h := uniformization_of_basis_residues (w.is_transcendence_basis_sum_elim 1) coordinate_polynomials_1 hb hY
      convert h using 1
      funext o i
      rw [hrd, map_adjoint_residual_eq_sum]
      simp only [real_linear_of_complex_matrix]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = c (A i.1 o j) * _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hRA : observable_relation (fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.pow_100 P n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (A i.1 o)))
        (fun o k => A k o) := by
      intro o o' h
      funext i
      have h1 := congrFun h i.1
      simp only at h1
      simp only [h1]
    have hRE := (Indep.mono h_loc_3274 (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl _) hRA).symm
    have key := (Indep.finite_polynomial_system_estimate hR hRE fun e =>
      Equiv.addLeft (fun i : κ × (L ≃ₐ[ℚ] L) => e ((), i.2))).1
    convert key using 1
    funext o i
    simp only [Equiv.coe_addLeft, Pi.add_apply]
  · rcases isEmpty_or_nonempty κ with hκ | eva_108
    ·
      refine ⟨⟨∅, by intro o o' _; exact funext fun i => isEmptyElim i.1⟩, fun c => ?_⟩
      have hc : Fintype.card (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨c, fun f => funext fun i => isEmptyElim i.1⟩
      have szp_100 : ∀ o, (fun i : κ × (L ≃ₐ[ℚ] L) =>
          E ((), i.2) o + w.pow_100 P n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (A i.1 o))) = c :=
        fun o => funext fun i => isEmptyElim i.1
      simp only [thi_100, szp_100, Set.setOf_true, probReal_univ, hc]
      norm_num
    ·
      obtain ⟨com_109⟩ := eva_108
      have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
      let g : (κ → mem_of_coordinate_extension w.D q) → Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) :=
        fun a i => w.pow_100 P n (i.2 • exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (a com_109))
      have key := (Indep.finite_polynomial_system_estimate hE h_loc_3274 fun a => Equiv.addRight (g a)).1
      let e1 : Unit ≃ κ :=
        { toFun := fun _ => com_109
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun k => Subsingleton.elim _ _ }
      let Φ : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
        Equiv.arrowCongr (Equiv.prodCongr e1 (Equiv.refl _)) (Equiv.refl _)
      have grading_compatibility_of_conjugation := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv key Φ
      convert grading_compatibility_of_conjugation using 1
      funext o i
      obtain ⟨k, τ⟩ := i
      obtain rfl := Subsingleton.elim k com_109
      rfl

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.PrimeIndependence
