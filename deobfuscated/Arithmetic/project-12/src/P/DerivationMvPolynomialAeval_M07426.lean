module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial Module

namespace absolute_value_reduction_3

theorem derivation_mv_polynomial_aeval {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (x : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

theorem homogeneous_presentation_bound {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation ℚ K K) (i : ν) : ∑ l, D (x l) * aeval x (pderiv l (ρ i)) = 0 := by
  have h := derivation_mv_polynomial_aeval D x (ρ i)
  rw [hρ i, map_zero] at h
  simpa only [mul_comm] using h.symm

theorem jacobian_condition_at_common_zero {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (dif_105 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) (D : Derivation ℚ K K)
    (hD : ∀ t, D (x (.inl t)) = 0) (j : ν) : D (x (.inr j)) = 0 := by
  have wed_100 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (fun j => D (x (.inr j))) = 0 := by
    funext i
    have h := homogeneous_presentation_bound hρ D i
    rw [Fintype.sum_sum_type] at h
    simp only [hD, zero_mul, Finset.sum_const_zero, zero_add] at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero dif_105 wed_100) j

theorem transcendence_basis_over_bot {K ι : Type} [Field K] [CharZero K] {v : ι → K}
    (wed_100 : IsTranscendenceBasis ℚ v) : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp wed_100

theorem field_criterion_of_generating_relations (h_loc_6143 : number_field_arithmetic_condition_7) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hgen : gen x = ⊤)
    (hρ : ∀ i, aeval x (ρ i) = 0) (dif_105 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    refine IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin ℚ (Set.range x))
  obtain ⟨u, finite_family_of_valuation_bound, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range (x ∘ .inl))
    (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Fintype u := ((Set.finite_range x).subset hut).fintype
  let e := (Fintype.equivFin u).symm
  obtain ⟨D, -, h_loc_10976⟩ := h_loc_6143 K ⊥ _ _ (transcendence_basis_over_bot (hu.comp_equiv e))
  have hus : u ⊆ Set.range (x ∘ .inl) := by
    intro z hz
    by_contra hzs
    set i := e.symm ⟨z, hz⟩
    have h0 : ∀ t, D i (x (.inl t)) = 0 := by
      intro t
      have hm : x (.inl t) ∈ u := finite_family_of_valuation_bound ⟨t, rfl⟩
      have h := h_loc_10976 i (e.symm ⟨_, hm⟩)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      rw [h, ite_eq_right_iff]
      intro hij
      exact (hzs ⟨t, by simpa [i] using congrArg Subtype.val (e.symm.injective hij).symm⟩).elim
    obtain ⟨l, rfl⟩ := hut hz
    have hl : D i (x l) = 0 := by
      cases l with
      | inl t => exact h0 t
      | inr j => exact jacobian_condition_at_common_zero hρ dif_105 (D i) h0 j
    have h1 := h_loc_10976 i i
    simp only [Function.comp_apply, i, Equiv.apply_symm_apply, ite_true] at h1
    exact zero_ne_one (hl.symm.trans h1)
  have hb := hu.isAlgebraic
  rw [Subtype.range_coe, Set.Subset.antisymm hus finite_family_of_valuation_bound] at hb
  exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, hb⟩

end absolute_value_reduction_3

open absolute_value_reduction_3 in
theorem absolute_value_reduction_1 : absolute_value_reduction_3 := by
  intro h_loc_6143 h_arg_3723 σ ν K _ _ _ _ _ _ ρ x hgen hρ dif_105 hind
  have denominator_mul_height_le_prod := transcendence_basis_over_bot (field_criterion_of_generating_relations h_loc_6143 hgen hρ dif_105 hind)
  let e := (Fintype.equivFin σ).symm
  obtain ⟨D, -, h_loc_10976⟩ := h_loc_6143 K ⊥ _ _ (denominator_mul_height_le_prod.comp_equiv e)
  let φ : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun d t => d (x (.inl t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun d hd => h_arg_3723 K ⊥ K _ _ denominator_mul_height_le_prod d ?_ fun t => congrFun hd t
    intro z hz
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact d.map_algebraMap q
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨∑ t, f t • D (e.symm t), funext fun s => ?_⟩
    have h := fun t => h_loc_10976 (e.symm t) (e.symm s)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, e.symm.injective.eq_iff] at h
    simp [φ, h]
  let b := Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  have hb : ∀ s, φ (b s) = Pi.single s 1 := fun s => by
    simp only [b, Basis.coe_ofEquivFun]
    exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).apply_symm_apply _
  refine ⟨b, hρ, dif_105, fun s t => ?_, fun s i => homogeneous_presentation_bound hρ (b s) i⟩
  have h := congrFun (hb s) t
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at h
  simpa only [eq_comm] using h

end w_arith.V.EffectiveForm_1.Field
