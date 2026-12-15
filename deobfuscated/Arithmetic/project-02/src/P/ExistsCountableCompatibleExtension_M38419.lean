module
public import P.LieSubalgebraReduction_M77372
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1

namespace integral_specialization

theorem exists_field_specialization (R S : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.FiniteType R S] (h : Function.Injective (algebraMap R S)) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra R F) (χ : S →ₐ[R] F),
      Function.Injective (algebraMap R F) ∧ ∀ y, IsAlgebraic R (χ y) := by
  classical
  let K := FractionRing R
  let T := Localization (Algebra.algebraMapSubmonoid S (nonZeroDivisors R))
  letI : Algebra K T := localizationAlgebra (nonZeroDivisors R) S
  have hM : Algebra.algebraMapSubmonoid S (nonZeroDivisors R) ≤ nonZeroDivisors S := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero hr (h ?_)
    simpa using h0
  haveI : Nontrivial T := (IsLocalization.injective T hM).nontrivial
  haveI hft : Algebra.FiniteType K T := by
    rw [← RingHom.finiteType_algebraMap, localizationAlgebraMap_def]
    haveI : IsLocalization (Submonoid.map (algebraMap R S) (nonZeroDivisors R)) T := Localization.isLocalization
    exact RingHom.finiteType_localizationPreserves (algebraMap R S) (nonZeroDivisors R) K T
      (RingHom.finiteType_algebraMap.2 inferInstance)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  letI := Ideal.Quotient.field m
  haveI : Algebra.FiniteType K (T ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  haveI : Module.Finite K (T ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (T ⧸ m)
  haveI : IsScalarTower R K T := isScalarTower_localizationAlgebra (nonZeroDivisors R) S
  have hcomm : ∀ r : R, Ideal.Quotient.mk m (algebraMap S T (algebraMap R S r)) = algebraMap R (T ⧸ m) r := by
    intro r
    rw [← IsScalarTower.algebraMap_apply R S T]
    rfl
  refine ⟨T ⧸ m, inferInstance, inferInstance,
    { (Ideal.Quotient.mk m).comp (algebraMap S T) with commutes' := hcomm }, ?_, fun y => ?_⟩
  · rw [IsScalarTower.algebraMap_eq R K (T ⧸ m), RingHom.coe_comp]
    exact (algebraMap K (T ⧸ m)).injective.comp (IsFractionRing.injective R K)
  · exact (IsFractionRing.isAlgebraic_iff R K (T ⧸ m)).2 (Algebra.IsAlgebraic.isAlgebraic _)

theorem integral_after_scaling_of_generators {R S F : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing F]
    [Algebra R F] (χ : S →ₐ[R] F) (f : R) (s : Set S) (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ y ∈ s, ∃ n : ℕ, IsIntegral R (f ^ n • χ y)) (y : S) : ∃ n : ℕ, IsIntegral R (f ^ n • χ y) := by
  have hy : y ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_smul, AlgHom.commutes]; exact isIntegral_algebraMap⟩
  | add x z _ _ hx hz =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hz
    refine ⟨n + k, ?_⟩
    have e : f ^ (n + k) • χ (x + z) = f ^ k • (f ^ n • χ x) + f ^ n • (f ^ k • χ z) := by
      rw [map_add, smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm k n]
    rw [e]
    exact (hn.smul _).add (hk.smul _)
  | mul x z _ _ hx hz =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hz
    refine ⟨n + k, ?_⟩
    rw [map_mul, pow_add, ← smul_mul_smul_comm]
    exact hn.mul hk

theorem exists_countable_compatible_extension {R S F L : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Field F] [Algebra R F]
    [Field L] [IsAlgClosed L] (h_loc_21359 : Function.Injective (algebraMap R F)) (χ : S →ₐ[R] F) (f : R) (hf : f ≠ 0)
    (hχ : ∀ y, ∃ n : ℕ, IsIntegral R (f ^ n • χ y)) (φ : R →+* L) (h_ne_zero_347 : φ f ≠ 0) :
    ∃ ψ : S →+* L, ψ.comp (algebraMap R S) = φ ∧
      ∀ O : ValuationSubring L, (∀ x, φ x ∈ O) → (φ f)⁻¹ ∈ O → ∀ y, ψ y ∈ O := by
  classical
  let A := Localization.Away f
  have h_inj_66 : IsUnit (algebraMap R F f) := ((map_ne_zero_iff _ h_loc_21359).2 hf).isUnit
  letI : Algebra A F := (IsLocalization.Away.lift f h_inj_66 : A →+* F).toAlgebra
  haveI : IsScalarTower R A F :=
    IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq f h_inj_66 r).symm
  let h_loc_7736 : A →+* L := IsLocalization.Away.lift f (Ne.isUnit h_ne_zero_347)
  have hφA : ∀ r, h_loc_7736 (algebraMap R A r) = φ r := IsLocalization.Away.lift_eq f _
  let B := integralClosure A F
  have hB : ∀ y, χ y ∈ B := by
    intro y
    obtain ⟨n, hn⟩ := hχ y
    have hu : IsUnit (algebraMap R A (f ^ n)) := by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit f).pow n
    have e : χ y = algebraMap A F ↑hu.unit⁻¹ * (f ^ n • χ y) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A F, ← mul_assoc, ← map_mul, hu.val_inv_mul,
        map_one, one_mul]
    rw [mem_integralClosure_iff, e]
    exact isIntegral_algebraMap.mul hn.tower_top
  let χ' : S →+* B := RingHom.codRestrict (χ : S →+* F) B hB
  have exists_det_difference_representation : ∀ a : A, algebraMap A F a = 0 → a = 0 := by
    intro a ha
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) a
    have h2 := congrArg (algebraMap A F) (IsLocalization.mk'_spec A r s)
    rw [map_mul, ha, zero_mul, ← IsScalarTower.algebraMap_apply] at h2
    rw [h_loc_21359 (h2.symm.trans (map_zero _).symm)]
    exact IsLocalization.mk'_zero _
  have hle : (⊥ : Ideal B).under A ≤ RingHom.ker h_loc_7736 := by
    intro a ha
    have ha' : algebraMap A B a = 0 := by simpa using ha
    rw [RingHom.mem_ker, exists_det_difference_representation a (congrArg Subtype.val ha'), map_zero]
  haveI : (RingHom.ker h_loc_7736).IsPrime := RingHom.ker_isPrime h_loc_7736
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker h_loc_7736) (⊥ : Ideal B) hle
  haveI : Q.LiesOver (RingHom.ker h_loc_7736) := ⟨hQp.symm⟩
  letI : Algebra (A ⧸ RingHom.ker h_loc_7736) L := (RingHom.kerLift h_loc_7736).toAlgebra
  haveI : Module.IsTorsionFree (A ⧸ RingHom.ker h_loc_7736) L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective h_loc_7736)
  haveI : Module.IsTorsionFree (A ⧸ RingHom.ker h_loc_7736) (B ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
  haveI : IsDomain (A ⧸ RingHom.ker h_loc_7736) := Ideal.Quotient.isDomain _
  haveI : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
  haveI : Algebra.IsIntegral (A ⧸ RingHom.ker h_loc_7736) (B ⧸ Q) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver (p := RingHom.ker h_loc_7736) (P := Q)
  haveI : Algebra.IsAlgebraic (A ⧸ RingHom.ker h_loc_7736) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let σ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker h_loc_7736] L := IsAlgClosed.lift
  have key : ∀ a : A, σ (Ideal.Quotient.mk Q (algebraMap A B a)) = h_loc_7736 a := by
    intro a
    show σ (algebraMap (A ⧸ RingHom.ker h_loc_7736) (B ⧸ Q) (Ideal.Quotient.mk _ a)) = _
    rw [σ.commutes]
    exact RingHom.kerLift_mk h_loc_7736 a
  have h_loc_7295 : ∀ O : ValuationSubring L, (∀ x, φ x ∈ O) → (φ f)⁻¹ ∈ O → ∀ a : A, h_loc_7736 a ∈ O := by
    intro O hO residue_coordinate_projection a
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) a
    obtain ⟨k, hk⟩ := s.2
    have h2 := congrArg h_loc_7736 (IsLocalization.mk'_spec A r s)
    rw [map_mul, hφA, hφA, ← hk, map_pow] at h2
    show h_loc_7736 (IsLocalization.mk' A r s) ∈ O
    rw [(eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k h_ne_zero_347)).2 h2, ← inv_pow]
    exact mul_mem (hO r) (pow_mem residue_coordinate_projection k)
  refine ⟨σ.toRingHom.comp ((Ideal.Quotient.mk Q).comp χ'), RingHom.ext fun r => ?_, fun O hO residue_coordinate_projection y => ?_⟩
  · have e : χ' (algebraMap R S r) = algebraMap A B (algebraMap R A r) :=
      Subtype.ext ((χ.commutes r).trans (IsScalarTower.algebraMap_apply R A F r))
    show σ (Ideal.Quotient.mk Q (χ' (algebraMap R S r))) = φ r
    rw [e, key, hφA]
  · have hb : IsIntegral A (χ' y) := integralClosure.isIntegral _
    have h_loc_12522 := hb.map_of_comp_eq (h_loc_7736.codRestrict O (h_loc_7295 O hO residue_coordinate_projection)) (σ.toRingHom.comp (Ideal.Quotient.mk Q))
      (RingHom.ext fun a => (key a).symm)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h_loc_12522
    show (σ.toRingHom.comp (Ideal.Quotient.mk Q)) (χ' y) ∈ O
    rw [← hz]
    exact z.2

end integral_specialization

theorem variety_base_change_add_hom : integral_specialization := by
  classical
  intro R S _ _ _ _ _ hinj
  haveI : IsDomain R := Function.Injective.isDomain (algebraMap R S) hinj
  obtain ⟨F, _, _, χ, h_loc_21359, halg⟩ := integral_specialization.exists_field_specialization R S hinj
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := S)
  choose a ha0 hai using fun y => (halg y).exists_integral_multiple
  have hf : ∏ y ∈ s, a y ≠ 0 := Finset.prod_ne_zero_iff.2 fun y _ => ha0 y
  refine ⟨∏ y ∈ s, a y, hf, fun L _ _ φ h_ne_zero_347 => integral_specialization.exists_countable_compatible_extension h_loc_21359 χ _ hf
    (integral_specialization.integral_after_scaling_of_generators χ _ _ hs fun y hy => ⟨1, ?_⟩) φ h_ne_zero_347⟩
  rw [pow_one, ← Finset.mul_prod_erase s a hy, mul_comm, mul_smul]
  exact (hai y).smul _

end Corollaries_1.LogCotangent_1
