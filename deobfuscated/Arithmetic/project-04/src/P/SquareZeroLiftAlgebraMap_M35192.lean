module
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace w_arith.AnalyticHypotheses

variable {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

open TrivSqZeroExt

def Derivation.derivation_dual_number_hom (D : Derivation R A A) : A →+* TrivSqZeroExt K K where
  toFun a := inl (algebraMap A K a) + inr (algebraMap A K (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [D.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

omit [Algebra R K] [IsScalarTower R A K] in
theorem Derivation.derivation_denominator_is_unit (D : Derivation R A A) (y : nonZeroDivisors A) :
    IsUnit (Derivation.derivation_dual_number_hom (K := K) D y) := by
  rw [isUnit_iff_isUnit_fst]
  simp [Derivation.derivation_dual_number_hom, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) y.2]

def Derivation.derivation_square_zero_lift_1 (D : Derivation R A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (Derivation.derivation_denominator_is_unit (K := K) D)

omit [Algebra R K] [IsScalarTower R A K] in
private theorem derivation_extension_apply_1 (D : Derivation R A A) (a : A) :
    Derivation.derivation_square_zero_lift_1 (K := K) D (algebraMap A K a) =
      inl (algebraMap A K a) + inr (algebraMap A K (D a)) :=
  IsLocalization.lift_eq _ _

omit [Algebra R K] [IsScalarTower R A K] in
private theorem dual_number_hom_apply (D : Derivation R A A) (x : K) :
    (Derivation.derivation_square_zero_lift_1 (K := K) D x).fst = x := by
  have h : (fstHom K K K).toRingHom.comp (Derivation.derivation_square_zero_lift_1 (K := K) D) = RingHom.id K :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => by
      simp [derivation_extension_apply_1])
  exact RingHom.congr_fun h x

def Derivation.extend_derivation_1 (D : Derivation R A A) : Derivation R K K where
  toFun x := (Derivation.derivation_square_zero_lift_1 (K := K) D x).snd
  map_add' x y := by simp
  map_smul' r x := by
    rw [Algebra.smul_def, map_mul, snd_mul, dual_number_hom_apply, IsScalarTower.algebraMap_apply R A K,
      derivation_extension_apply_1]
    simp [D.map_algebraMap, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp [snd_mul, dual_number_hom_apply]
    ring

theorem Derivation.square_zero_lift_algebra_map (D : Derivation R A A) (a : A) :
    Derivation.extend_derivation_1 (K := K) D (algebraMap A K a) = algebraMap A K (D a) := by
  change (Derivation.derivation_square_zero_lift_1 (K := K) D (algebraMap A K a)).snd = _
  simp [derivation_extension_apply_1]

end w_arith.AnalyticHypotheses
