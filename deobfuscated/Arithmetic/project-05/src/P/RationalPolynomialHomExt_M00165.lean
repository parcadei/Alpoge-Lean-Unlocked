module
public import P.LieSubalgebraReduction_M77372

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.valuation_approximation_property_1
open MvPolynomial

private theorem eval_mem_of_coeff_mem {E σ : Type} [Field E] (F' : Subfield E) (z : σ → E) (hz : ∀ i, z i ∈ F')
    (P : MvPolynomial σ E) (hP : ∀ m, P.coeff m ∈ F') : eval z P ∈ F' := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun m _ => mul_mem (hP m) (prod_mem fun i _ => pow_mem (hz i) _)

private theorem map_mem_of_variables_mem {E ι : Type} [Field E] [CharZero E] (F' : Subfield E)
    (ψ : MvPolynomial ι ℚ →+* E) (wed_100 : ∀ i, ψ (X i) ∈ F') (g : MvPolynomial ι ℚ) : ψ g ∈ F' := by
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

theorem exists_rational_presentation_over_subfield {E C σ K' : Type} [Field E] [Field C] [Algebra E C] [Field K'] [CharZero K']
    (ι : K' →+* C) (y : σ → C) (F' : Subfield E) (S : Finset K')
    (hS : ∀ t ∈ S, ∃ P Q : MvPolynomial σ E, (∀ m, P.coeff m ∈ F') ∧ (∀ m, Q.coeff m ∈ F') ∧ aeval y Q ≠ 0 ∧
      ι t * aeval y Q = aeval y P) :
    ∃ q : MvPolynomial σ E, aeval y q ≠ 0 ∧ ∀ z : σ → E, (∀ i, z i ∈ F') → is_specialization_over E y z → aeval z q ≠ 0 →
      ∃ φ : Algebra.adjoin ℚ (S : Set K') →+* E, (∀ t, φ t ∈ F') ∧
        ∀ (t : Algebra.adjoin ℚ (S : Set K')) (P Q : MvPolynomial σ E), aeval y Q ≠ 0 →
          ι t * aeval y Q = aeval y P → φ t * aeval z Q = aeval z P := by
  classical
  haveI : CharZero C := charZero_of_injective_ringHom ι.injective
  haveI : CharZero E := (algebraMap E C).charZero
  choose! P Q hP hQ h_ne_zero_775 hPQ using hS
  let q : MvPolynomial σ E := ∏ t ∈ S, Q t
  have hq : aeval y q ≠ 0 := by
    simp only [q, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun t ht => h_ne_zero_775 t ht
  refine ⟨q, hq, fun z h_loc_4881 hspec hqz => ?_⟩
  have h_ne_zero_403 : eval z q ≠ 0 := by rwa [← coe_aeval_eq_eval]
  let L := Localization.Away q
  have hunit : ∀ t : (S : Set K'), IsUnit (algebraMap _ L (Q t)) := fun t =>
    isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem Q (show (t : K') ∈ S from t.2)))
      (IsLocalization.Away.algebraMap_isUnit (S := L) q)
  let w : ↥(S : Set K') → L := fun t => algebraMap _ L (P t) * ↑(hunit t).unit⁻¹
  let h_loc_16835 : L →+* C := IsLocalization.Away.lift q (g := (aeval y).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  let h_loc_11764 : L →+* E := IsLocalization.Away.lift q (g := eval z) (isUnit_iff_ne_zero.mpr h_ne_zero_403)
  have h_loc_21456 : ∀ a, h_loc_16835 (algebraMap _ L a) = aeval y a := fun a => IsLocalization.Away.lift_eq _ _ a
  have h_loc_21112 : ∀ a, h_loc_11764 (algebraMap _ L a) = eval z a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hlo_102 : ∀ h : L, h_loc_16835 h = 0 → h_loc_11764 h = 0 := by
    intro h hh
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj q h
    have hY := congrArg h_loc_16835 ha
    have hX := congrArg h_loc_11764 ha
    rw [map_mul, hh, zero_mul, h_loc_21456] at hY
    have ha0 : eval z a = 0 := by rw [← coe_aeval_eq_eval]; exact hspec a hY.symm
    rw [map_mul, map_pow, h_loc_21112, h_loc_21112, ha0] at hX
    exact (mul_eq_zero.mp hX).resolve_right (pow_ne_zero _ h_ne_zero_403)
  have hw : ∀ t, h_loc_16835 (w t) = ι t := fun t => by
    simp only [w, map_mul, map_units_inv, IsUnit.unit_spec, h_loc_21456]
    rw [← div_eq_mul_inv, div_eq_iff (h_ne_zero_775 t t.2)]
    exact (hPQ t t.2).symm
  let θ : MvPolynomial (S : Set K') ℚ →+* L :=
    eval₂Hom ((algebraMap (MvPolynomial σ E) L).comp (algebraMap ℚ (MvPolynomial σ E))) w
  let π : MvPolynomial (S : Set K') ℚ →ₐ[ℚ] Algebra.adjoin ℚ (S : Set K') :=
    aeval fun t => ⟨t, Algebra.subset_adjoin t.2⟩
  have h_loc_7243 : ∀ g, (π g : K') = aeval Subtype.val g := fun g =>
    rational_polynomial_hom_ext ((Algebra.adjoin ℚ (S : Set K')).val.toRingHom.comp π.toRingHom)
      (aeval Subtype.val).toRingHom (fun i => by simp [π]) g
  have h_surj_2 : Function.Surjective (π : MvPolynomial (S : Set K') ℚ →+* Algebra.adjoin ℚ (S : Set K')) := by
    intro a
    have hmem : (a : K') ∈ (aeval (R := ℚ) (Subtype.val : ↥(S : Set K') → K')).range := by
      rw [← Algebra.adjoin_eq_range]; exact a.2
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, Subtype.ext (by rw [AlgHom.coe_toRingHom, h_loc_7243]; exact hg)⟩
  have hθ : ∀ g, h_loc_16835 (θ g) = ι (aeval Subtype.val g) := fun g =>
    rational_polynomial_hom_ext (h_loc_16835.comp θ) (ι.comp (aeval Subtype.val).toRingHom) (fun t => by simp [θ, hw]) g
  let ψ : MvPolynomial (S : Set K') ℚ →+* E := h_loc_11764.comp θ
  have exists_det_difference_representation : RingHom.ker (π : MvPolynomial (S : Set K') ℚ →+* Algebra.adjoin ℚ (S : Set K')) ≤
      RingHom.ker ψ := by
    intro g hg
    rw [RingHom.mem_ker] at hg ⊢
    have hg' : π g = 0 := hg
    have h0 : ι (aeval Subtype.val g) = 0 := by rw [← h_loc_7243, hg']; simp
    exact hlo_102 _ (by rw [hθ, h0])
  let ρ := (π : MvPolynomial (S : Set K') ℚ →+* Algebra.adjoin ℚ (S : Set K')).liftOfSurjective h_surj_2 ⟨ψ, exists_det_difference_representation⟩
  have hρ : ∀ a, ρ a ∈ F' := by
    intro a
    obtain ⟨g, rfl⟩ := h_surj_2 a
    rw [RingHom.liftOfSurjective_comp_apply]
    refine map_mem_of_variables_mem F' ψ (fun t => ?_) g
    simp only [ψ, θ, RingHom.comp_apply, eval₂Hom_X', w, map_mul, map_units_inv, IsUnit.unit_spec, h_loc_21112]
    exact mul_mem (eval_mem_of_coeff_mem F' z h_loc_4881 _ (hP t t.2))
      (inv_mem (eval_mem_of_coeff_mem F' z h_loc_4881 _ (hQ t t.2)))
  refine ⟨ρ, hρ, fun t P' Q' _ hPQ' => ?_⟩
  obtain ⟨g, rfl⟩ := h_surj_2 t
  rw [RingHom.liftOfSurjective_comp_apply]
  have hgt : ι ((π : MvPolynomial (S : Set K') ℚ →+* Algebra.adjoin ℚ (S : Set K')) g : K') = h_loc_16835 (θ g) := by
    rw [hθ, AlgHom.coe_toRingHom, h_loc_7243]
  have h0 := hlo_102 (θ g * algebraMap _ L Q' - algebraMap _ L P') (by
    rw [map_sub, map_mul, h_loc_21456, h_loc_21456, ← hgt, hPQ', sub_self])
  rw [map_sub, map_mul, h_loc_21112, h_loc_21112, sub_eq_zero] at h0
  simp only [ψ, RingHom.comp_apply, coe_aeval_eq_eval]
  exact h0

end Corollaries_1.LogCotangent_1.valuation_approximation_property_1
