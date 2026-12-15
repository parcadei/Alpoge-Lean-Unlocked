module
public import P.IsFractionFieldImage_M05035
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open TrivSqZeroExt

theorem coordinate_derivation_variable_2 {s : ℕ} {K : Type} [Field K] [Algebra (extension_index_2 s) K] [FiniteDimensional (extension_index_2 s) K]
    (i : Fin s) : ∃ D : Derivation ℤ K K, ∀ j,
      D (algebraMap (extension_index_2 s) K (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X j))) = if i = j then 1 else 0 := by
  classical
  let ι : integral_parameter_space s →+* K := (algebraMap (extension_index_2 s) K).comp (algebraMap (integral_parameter_space s) (extension_index_2 s))
  let h_loc_2974 : integral_parameter_space s →ₐ[ℤ] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun j => inl (algebraMap (extension_index_2 s) K (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X j))) + inr (if i = j then (1 : K) else 0)
  have h0 : ∀ p, (h_loc_2974 p).fst = ι p := by
    have key : (fstHom ℤ K K).toRingHom.comp h_loc_2974.toRingHom = ι := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun (RingHom.ext_int
          (((fstHom ℤ K K).toRingHom.comp h_loc_2974.toRingHom).comp MvPolynomial.C) (ι.comp MvPolynomial.C)) r
      · simp [h_loc_2974, ι]
        split_ifs <;> simp
    intro p
    exact RingHom.congr_fun key p
  have hinj : Function.Injective ι :=
    (algebraMap (extension_index_2 s) K).injective.comp (IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s))
  have hunit : ∀ y : nonZeroDivisors (integral_parameter_space s), IsUnit (h_loc_2974 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h0, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hinj (by rw [h, map_zero]))
  let σ1 : extension_index_2 s →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (integral_parameter_space s)) (g := h_loc_2974.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (integral_parameter_space s) (extension_index_2 s) p) = h_loc_2974 p := fun p => IsLocalization.lift_eq _ _
  have hfst : ∀ f : extension_index_2 s, (σ1 f).fst = algebraMap (extension_index_2 s) K f := by
    have key : (fstHom ℤ K K).toRingHom.comp σ1 = algebraMap (extension_index_2 s) K := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (integral_parameter_space s)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = algebraMap (extension_index_2 s) K (algebraMap (integral_parameter_space s) (extension_index_2 s) p)
      rw [hσ1, h0]
      rfl
    intro f
    exact RingHom.congr_fun key f
  haveI : CharZero (extension_index_2 s) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (integral_parameter_space s) (extension_index_2 s))
  haveI : Algebra.IsAlgebraic (extension_index_2 s) K := Algebra.IsAlgebraic.of_finite (extension_index_2 s) K
  haveI : Algebra.IsSeparable (extension_index_2 s) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (extension_index_2 s) K := Algebra.FormallyEtale.of_isSeparable (extension_index_2 s) K
  letI : Algebra (extension_index_2 s) (TrivSqZeroExt K K) := σ1.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[extension_index_2 s] K :=
    { (fstHom ℤ K K).toRingHom with commutes' := fun f => hfst f }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have exists_det_difference_representation : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[extension_index_2 s] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (extension_index_2 s) K) π hπ exists_det_difference_representation
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ exists_det_difference_representation y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toIntLinearMap fun a b => ?_, fun j => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · show (σ (algebraMap (extension_index_2 s) K (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X j)))).snd = _
    have h : σ (algebraMap (extension_index_2 s) K (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X j))) =
        σ1 (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X j)) :=
      σ.commutes (algebraMap (integral_parameter_space s) (extension_index_2 s) (MvPolynomial.X j))
    rw [h, hσ1]
    simp [h_loc_2974]
    split_ifs <;> simp

theorem intermediate_field_integrality_19 : nonempty_coordinate_derivations := by
  intro s K _
  choose D hD using fun i => coordinate_derivation_variable_2 (s := s) (K := K) i
  exact ⟨⟨D, hD⟩⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
