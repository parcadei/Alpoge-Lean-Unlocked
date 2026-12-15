module
public import P.IntermediateFieldCondition_M54019

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.integer_integrality_condition_2
open MvPolynomial

private theorem aeval_rat_mem_intermediate_field {k E ι : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    (F' : IntermediateField k E) (v : ι → E) (wed_100 : ∀ i, v i ∈ F') (g : MvPolynomial ι ℚ) :
    aeval v g ∈ F' := by
  induction g using MvPolynomial.induction_on with
  | C c => rw [aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem F' c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (wed_100 i)

private theorem hom_rat_mem_of_variables_mem {k E ι : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    (F' : IntermediateField k E) (ψ : MvPolynomial ι ℚ →+* E) (wed_100 : ∀ i, ψ (X i) ∈ F')
    (g : MvPolynomial ι ℚ) : ψ g ∈ F' := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have h := eq_ratCast (ψ.comp MvPolynomial.C) c
    rw [RingHom.comp_apply] at h
    rw [h]; exact SubfieldClass.ratCast_mem F' c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (wed_100 i)

private theorem rational_polynomial_hom_ext {ι B : Type} [Field B]
    (f g : MvPolynomial ι ℚ →+* B) (h : ∀ i, f (X i) = g (X i)) (p : MvPolynomial ι ℚ) : f p = g p := by
  have hfg : f = g := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) h
    have h1 := eq_ratCast (f.comp MvPolynomial.C) c
    have h2 := eq_ratCast (g.comp MvPolynomial.C) c
    rw [RingHom.comp_apply] at h1 h2
    rw [h1, h2]
  rw [hfg]

theorem finite_intermediate_field_base_change {k E C : Type} [Field k] [NumberField k] [Field E] [Field C] [CharZero C]
    [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C] [IsScalarTower k E C] {r : ℕ}
    (F : IntermediateField k E) [FiniteDimensional k F] (y : Fin (r + 1) → C) (hd : intermediate_field_tuple_condition F y)
    {N : ℕ} (γ : Fin N → E) {K' : Type} [Field K'] [CharZero K'] (ι : K' →+* C)
    (hι : ∀ t : K', ∃ P Q : MvPolynomial (Fin (r + 1) ⊕ Fin N) ℚ,
      aeval (Sum.elim y fun j => algebraMap E C (γ j)) Q ≠ 0 ∧
        ι t * aeval (Sum.elim y fun j => algebraMap E C (γ j)) Q = aeval (Sum.elim y fun j => algebraMap E C (γ j)) P)
  :
    ∃ (F' : Type) (_ : Field F') (_ : NumberField F'), ∀ A : Subalgebra ℚ K', A.FG → Nonempty (A →ₐ[ℚ] F') := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let F' : IntermediateField k E := F ⊔ IntermediateField.adjoin k (Set.range γ)
  haveI : FiniteDimensional k (IntermediateField.adjoin k (Set.range γ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional k F' := IntermediateField.finiteDimensional_sup _ _
  haveI : CharZero F' := charZero_of_injective_algebraMap (algebraMap k F').injective
  haveI : FiniteDimensional ℚ F' := Module.Finite.trans k F'
  refine ⟨F', inferInstance, ⟨⟩, fun A hA => ?_⟩
  obtain ⟨s, rfl⟩ := hA
  choose P Q hQ hPQ using hι
  set z : Fin (r + 1) ⊕ Fin N → C := Sum.elim y fun j => algebraMap E C (γ j) with hz
  let sub : MvPolynomial (Fin (r + 1) ⊕ Fin N) ℚ →ₐ[ℚ] MvPolynomial (Fin (r + 1)) E :=
    aeval (Sum.elim X fun j => MvPolynomial.C (γ j))
  have h_loc_6000 : ∀ g, aeval y (sub g) = aeval z g := fun g =>
    rational_polynomial_hom_ext ((aeval y).toRingHom.comp sub.toRingHom) (aeval z).toRingHom
      (fun i => by cases i <;> simp [sub, z]) g
  have h_loc_11762 : ∀ (x : Fin (r + 1) → E) g, eval x (sub g) = aeval (Sum.elim x γ) g := fun x g =>
    rational_polynomial_hom_ext ((eval x).comp sub.toRingHom) (aeval (Sum.elim x γ)).toRingHom
      (fun i => by cases i <;> simp [sub]) g
  let q : MvPolynomial (Fin (r + 1)) E := ∏ t ∈ s, sub (Q t)
  have hq : aeval y q ≠ 0 := by
    simp only [q, map_prod, h_loc_6000]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => hQ t
  obtain ⟨x, hxF, h_loc_6467, hrel⟩ := hd q hq
  let L := Localization.Away q
  have hunit : ∀ t : (s : Set K'), IsUnit (algebraMap _ L (sub (Q t))) := fun t =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun t => sub (Q t)) (show (t : K') ∈ s from t.2)))
      (IsLocalization.Away.algebraMap_isUnit (S := L) q)
  let w : ↥(s : Set K') → L := fun t => algebraMap _ L (sub (P t)) * ↑(hunit t).unit⁻¹
  let h_loc_16835 : L →+* C := IsLocalization.Away.lift q (g := (aeval y).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  let h_loc_11764 : L →+* E := IsLocalization.Away.lift q (g := eval x) (isUnit_iff_ne_zero.mpr h_loc_6467)
  have h_loc_21456 : ∀ a, h_loc_16835 (algebraMap _ L a) = aeval y a := fun a => IsLocalization.Away.lift_eq _ _ a
  have h_loc_21112 : ∀ a, h_loc_11764 (algebraMap _ L a) = eval x a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hlo_102 : ∀ h : L, h_loc_16835 h = 0 → h_loc_11764 h = 0 := by
    intro h hh
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj q h
    have hY := congrArg h_loc_16835 ha
    have hX := congrArg h_loc_11764 ha
    rw [map_mul, hh, zero_mul, h_loc_21456] at hY
    rw [map_mul, map_pow, h_loc_21112, h_loc_21112, hrel a hY.symm] at hX
    exact (mul_eq_zero.mp hX).resolve_right (pow_ne_zero _ h_loc_6467)
  have hw : ∀ t, h_loc_16835 (w t) = ι t := fun t => by
    simp only [w, map_mul, map_units_inv, IsUnit.unit_spec, h_loc_21456, h_loc_6000]
    rw [← div_eq_mul_inv, div_eq_iff (hQ t)]
    exact (hPQ t).symm
  let θ : MvPolynomial (s : Set K') ℚ →+* L := eval₂Hom ((algebraMap (MvPolynomial (Fin (r + 1)) E) L).comp (algebraMap ℚ (MvPolynomial (Fin (r + 1)) E))) w
  let π : MvPolynomial (s : Set K') ℚ →ₐ[ℚ] Algebra.adjoin ℚ (s : Set K') :=
    aeval fun t => ⟨t, Algebra.subset_adjoin t.2⟩
  have h_loc_7243 : ∀ g, (π g : K') = aeval Subtype.val g := fun g =>
    rational_polynomial_hom_ext ((Algebra.adjoin ℚ (s : Set K')).val.toRingHom.comp π.toRingHom)
      (aeval Subtype.val).toRingHom (fun i => by simp [π]) g
  have h_surj_2 : Function.Surjective (π : MvPolynomial (s : Set K') ℚ →+* Algebra.adjoin ℚ (s : Set K')) := by
    intro a
    have hmem : (a : K') ∈ (aeval (R := ℚ) (Subtype.val : ↥(s : Set K') → K')).range := by
      rw [← Algebra.adjoin_eq_range]; exact a.2
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, Subtype.ext (by rw [AlgHom.coe_toRingHom, h_loc_7243]; exact hg)⟩
  let ψ : MvPolynomial (s : Set K') ℚ →+* E := h_loc_11764.comp θ
  have exists_det_difference_representation : RingHom.ker (π : MvPolynomial (s : Set K') ℚ →+* Algebra.adjoin ℚ (s : Set K')) ≤ RingHom.ker ψ := by
    intro g hg
    rw [RingHom.mem_ker] at hg ⊢
    have hg' : π g = 0 := hg
    have h0 : ι (aeval Subtype.val g) = 0 := by rw [← h_loc_7243, hg']; simp
    apply hlo_102
    rw [← h0]
    exact rational_polynomial_hom_ext (h_loc_16835.comp θ) (ι.comp (aeval Subtype.val).toRingHom)
      (fun t => by simp [θ, hw]) g
  let ρ := (π : MvPolynomial (s : Set K') ℚ →+* Algebra.adjoin ℚ (s : Set K')).liftOfSurjective h_surj_2 ⟨ψ, exists_det_difference_representation⟩
  have hρ : ∀ a, ρ a ∈ F' := by
    intro a
    obtain ⟨g, rfl⟩ := h_surj_2 a
    rw [RingHom.liftOfSurjective_comp_apply]
    refine hom_rat_mem_of_variables_mem F' ψ (fun t => ?_) g
    have hmem : ∀ g, eval x (sub g) ∈ F' := by
      intro g
      rw [h_loc_11762]
      refine aeval_rat_mem_intermediate_field F' _ (fun i => ?_) g
      cases i with
      | inl l => exact (le_sup_left : F ≤ F') (hxF l)
      | inr j =>
        have hj : γ j ∈ IntermediateField.adjoin k (Set.range γ) :=
          IntermediateField.subset_adjoin k _ (Set.mem_range_self j)
        exact (le_sup_right : IntermediateField.adjoin k (Set.range γ) ≤ F') hj
    simp only [ψ, θ, RingHom.comp_apply, eval₂Hom_X', w, map_mul, map_units_inv, IsUnit.unit_spec, h_loc_21112]
    exact mul_mem (hmem _) (inv_mem (hmem _))
  exact ⟨(ρ.codRestrict F' hρ).toRatAlgHom⟩

end Corollaries_1.LogCotangent_1.integer_integrality_condition_2
