module
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.PolynomialFieldExtension_2
open MvPolynomial TrivSqZeroExt

variable {k : Type} [Field k] {r : ℕ}

abbrev polynomial_quotient (J : Ideal (MvPolynomial (Fin (r + 1)) k)) : Type :=
  FractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J)

def augmented_substitution (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime] : Fin (r + 1) → polynomial_quotient J :=
  fun l => algebraMap _ _ (Ideal.Quotient.mk J (X l))

variable (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]

theorem eval_affine_combination (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (augmented_substitution J) p = algebraMap _ (polynomial_quotient J) (Ideal.Quotient.mk J p) := by
  have h : aeval (augmented_substitution J) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) (polynomial_quotient J)).comp
        (Ideal.Quotient.mkₐ k J) :=
    algHom_ext fun l => by simp [augmented_substitution]
  exact DFunLike.congr_fun h p

theorem augmented_eval_eq_zero_iff (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (augmented_substitution J) p = 0 ↔ p ∈ J := by
  rw [eval_affine_combination, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem adjoin_augmented_substitution_eq_top : IntermediateField.adjoin k (Set.range (augmented_substitution J)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have hmem : ∀ a : MvPolynomial (Fin (r + 1)) k ⧸ J,
      algebraMap _ (polynomial_quotient J) a ∈ IntermediateField.adjoin k (Set.range (augmented_substitution J)) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← eval_affine_combination]
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (r + 1)) k ⧸ J) z
  exact div_mem (hmem a) (hmem b)

private theorem fraction_field_projective_coordinates [CharZero k] {L : Type} [Field L] [Algebra k L]
    [Algebra (MvPolynomial (Fin (r + 1)) k ⧸ J) L] [IsScalarTower k (MvPolynomial (Fin (r + 1)) k ⧸ J) L] [IsFractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J) L]
    (x : Fin (r + 1) → L) (hxl : ∀ l, x l = algebraMap _ L (Ideal.Quotient.mk J (X l))) (φ : Fin (r + 1) → L)
    (h : ∀ s ∈ J, ∑ l, aeval x (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k L L, ∀ l, D (x l) = φ l := by
  classical
  have hx : ∀ p, aeval x p = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have h' : aeval x = (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) L).comp (Ideal.Quotient.mkₐ k J) :=
      algHom_ext fun l => by simp [hxl]
    exact fun p => DFunLike.congr_fun h' p
  let σ₀ : MvPolynomial (Fin (r + 1)) k →ₐ[k] TrivSqZeroExt L L := aeval fun l => inl (x l) + inr (φ l)
  have h_loc_3616 : ∀ p, (σ₀ p).fst = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have hcomp : (fstHom k L L).comp σ₀ = aeval x := algHom_ext fun l => by simp [σ₀]
    exact fun p => (DFunLike.congr_fun hcomp p).trans (hx p)
  have h_loc_11656 : ∀ p, (σ₀ p).snd = ∑ l, aeval x (pderiv l p) * φ l := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [σ₀, algebraMap_eq_inl']
    | add p q hp hq => simp only [map_add, snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      have hX : (σ₀ (X i)).snd = φ i := by simp [σ₀]
      have hd : ∀ l, aeval x (pderiv l (p * X i)) =
          (if i = l then aeval x p else 0) + x i * aeval x (pderiv l p) := by
        intro l
        rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          aeval_X]
        split_ifs <;> simp [mul_comm]
      rw [map_mul, snd_mul, hp, h_loc_3616, h_loc_3616, hX, ← hx, ← hxl, op_smul_eq_mul, smul_eq_mul, Finset.sum_mul]
      simp only [hd, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  have exists_det_difference_representation : ∀ s ∈ J, σ₀ s = 0 := fun s hs => by
    ext
    · rw [h_loc_3616, fst_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
    · rw [h_loc_11656, snd_zero]
      exact h s hs
  let σA : (MvPolynomial (Fin (r + 1)) k ⧸ J) →ₐ[k] TrivSqZeroExt L L := Ideal.Quotient.liftₐ J σ₀ exists_det_difference_representation
  have h_loc_12459 : ∀ p, σA (Ideal.Quotient.mk J p) = σ₀ p := fun p => rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J), IsUnit (σA y) := by
    intro y
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (y : MvPolynomial (Fin (r + 1)) k ⧸ J)
    rw [isUnit_iff_isUnit_fst, ← hp, h_loc_12459, h_loc_3616, isUnit_iff_ne_zero, hp]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr (nonZeroDivisors.coe_ne_zero y)
  let h_loc_16526 : L →+* TrivSqZeroExt L L :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (g := σA.toRingHom) hunit
  have h_loc_13210 : ∀ a, h_loc_16526 (algebraMap _ L a) = σA a := fun a => IsLocalization.lift_eq _ _
  have hfst : ∀ z, (h_loc_16526 z).fst = z := by
    have key : (fstHom k L L).toRingHom.comp h_loc_16526 = RingHom.id _ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (RingHom.ext fun a => ?_)
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      change (h_loc_16526 (algebraMap _ L _)).fst = algebraMap _ L _
      rw [h_loc_13210, h_loc_12459, h_loc_3616]
    exact fun z => RingHom.congr_fun key z
  have hk : ∀ c : k, h_loc_16526 (algebraMap k L c) = inl (algebraMap k L c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (r + 1)) k ⧸ J) L, h_loc_13210, σA.commutes, algebraMap_eq_inl']
    exact congrArg inl (IsScalarTower.algebraMap_apply k _ L c)
  let f : L →ₗ[k] L :=
    { toFun := fun z => (h_loc_16526 z).snd
      map_add' := fun a b => by simp
      map_smul' := fun c z => by
        change (h_loc_16526 (c • z)).snd = c • (h_loc_16526 z).snd
        rw [Algebra.smul_def, map_mul, hk, snd_mul, fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul,
          Algebra.smul_def] }
  refine ⟨Derivation.mk' f fun a b => ?_, fun l => ?_⟩
  · simp [f, snd_mul, hfst, smul_eq_mul]
    ring
  · change (h_loc_16526 (x l)).snd = φ l
    rw [hxl, h_loc_13210, h_loc_12459]
    simp [σ₀]

theorem exists_normalized_derivation [CharZero k] (φ : Fin (r + 1) → polynomial_quotient J)
    (h : ∀ s ∈ J, ∑ l, aeval (augmented_substitution J) (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k (polynomial_quotient J) (polynomial_quotient J), ∀ l, D (augmented_substitution J l) = φ l :=
  fraction_field_projective_coordinates J (augmented_substitution J) (fun _ => rfl) φ h

theorem card_le_transcendence_degree [CharZero k] {ι₀ : Type} [Fintype ι₀] (v : ι₀ → Fin (r + 1) → polynomial_quotient J)
    (wed_100 : LinearIndependent (polynomial_quotient J) v)
    (h : ∀ j, ∀ s ∈ J, ∑ l, aeval (augmented_substitution J) (pderiv l s) * v j l = 0) :
    (Fintype.card ι₀ : Cardinal) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (augmented_substitution J))) := by
  classical
  choose D hD using fun j => exists_normalized_derivation J (v j) (h j)
  have hli : LinearIndependent (polynomial_quotient J) D := by
    rw [Fintype.linearIndependent_iff] at wed_100 ⊢
    intro g hg
    refine wed_100 g (funext fun l => ?_)
    have hl := congrArg (fun d : Derivation k (polynomial_quotient J) (polynomial_quotient J) => d (augmented_substitution J l)) hg
    simpa [hD, Finset.sum_apply] using hl
  obtain ⟨n, y, hy⟩ := IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := polynomial_quotient J)
    (K := polynomial_quotient J) (adjoin_augmented_substitution_eq_top J)
  obtain ⟨b, -⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (K := polynomial_quotient J) hy
  have : Module.Finite (polynomial_quotient J) (Derivation k (polynomial_quotient J) (polynomial_quotient J)) :=
    Module.Finite.of_basis b
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hcard
  rw [adjoin_augmented_substitution_eq_top, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast hcard

end Corollaries_1.LogCotangent_1.PolynomialFieldExtension_2
