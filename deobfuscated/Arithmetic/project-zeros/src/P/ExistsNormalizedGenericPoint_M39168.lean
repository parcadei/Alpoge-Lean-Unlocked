module
public import Mathlib

@[expose] public section

open scoped TensorProduct
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ValuedPolynomials_1
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def FilteredValuationUnit (K P : Type) [Field K] [CommRing P] [Algebra K P] : Prop :=
  ∀ p : P, (∀ φ : P →ₐ[K] K, φ p = 0) → p = 0

def push (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : P ⊗[K] A →ₐ[K] R ⊗[K] A :=
  Algebra.TensorProduct.map φ (AlgHom.id K A)

@[simp] theorem push_tmul (φ : P →ₐ[K] R) (p : P) (a : A) : push A φ (p ⊗ₜ a) = φ p ⊗ₜ a := rfl

section Contract
variable {M : Type} [AddCommGroup M] [Module K M]

def weight_bound_of_log_separation (P : Type) [CommRing P] [Algebra K P] (f : Module.Dual K M) : P ⊗[K] M →ₗ[P] P :=
  (TensorProduct.AlgebraTensorModule.rid K P P).toLinearMap ∘ₗ LinearMap.baseChange P f

@[simp] theorem dual_evaluation_tmul (f : Module.Dual K M) (p : P) (x : M) : weight_bound_of_log_separation P f (p ⊗ₜ x) = f x • p := by
  simp [weight_bound_of_log_separation]

theorem eq_zero_of_dual_contractions_zero {z : P ⊗[K] M} (h : ∀ f : Module.Dual K M, weight_bound_of_log_separation P f z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis K M
  refine (Algebra.TensorProduct.basis P b).forall_coord_eq_zero_iff.mp fun i => ?_
  rw [← h (b.coord i)]
  clear h
  induction z with
  | tmul p x => simp [Algebra.TensorProduct.basis_repr_tmul, Algebra.smul_def, mul_comm]
  | add u v hu wed_100 => simp only [map_add, hu, wed_100]
end Contract

theorem dual_contraction_push (φ : P →ₐ[K] R) (f : Module.Dual K A) (z : P ⊗[K] A) :
    weight_bound_of_log_separation R f (push A φ z) = φ (weight_bound_of_log_separation P f z) := by
  induction z with
  | tmul p a => simp
  | add u v hu wed_100 => simp only [map_add, hu, wed_100]

theorem FilteredValuationUnit.ext (hP : FilteredValuationUnit K P) {z z' : P ⊗[K] A} (h : ∀ φ : P →ₐ[K] K, push A φ z = push A φ z') : z = z' := by
  refine sub_eq_zero.mp (eq_zero_of_dual_contractions_zero fun f => hP _ fun φ => ?_)
  rw [← dual_contraction_push, map_sub, h, sub_self, map_zero]

def den (K : Type) [Field K] : MvPolynomial (Fin 4) K := MvPolynomial.X 0 * MvPolynomial.X 1

theorem coordinate_factor_nonzero : den K ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

abbrev GeneralPosition_1 (K : Type) [Field K] : Type := Localization.Away (den K)

def exi_109 (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) : GeneralPosition_1 K →ₐ[K] R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (den K)) (f := MvPolynomial.aeval x)
    (by rintro ⟨_, n, rfl⟩; simpa [den] using h.pow n)

theorem generic_point_algebra_map (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) (p : MvPolynomial (Fin 4) K) :
    exi_109 x h (algebraMap _ (GeneralPosition_1 K) p) = MvPolynomial.aeval x p := by
  simp [exi_109]

theorem algebraic_independence_affine_shift [Infinite K] : FilteredValuationUnit K (GeneralPosition_1 K) := by
  intro p hp
  obtain ⟨⟨q, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (den K)) p
  dsimp only at hp
  suffices q = 0 by simp [this]
  refine mul_left_cancel₀ coordinate_factor_nonzero (MvPolynomial.funext fun x => ?_)
  by_cases hx : x 0 * x 1 = 0
  · simp [den, hx]
  have e := congrArg (exi_109 x (isUnit_iff_ne_zero.mpr hx)) (IsLocalization.mk'_spec (GeneralPosition_1 K) q
    ⟨den K ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩)
  rw [map_mul, hp, zero_mul, generic_point_algebra_map] at e
  have hq : MvPolynomial.eval x q = 0 := e.symm
  simp [hq]

theorem exists_generic_evaluation (s t : Rˣ) (a b : R) : ∃ (φ : GeneralPosition_1 K →ₐ[K] R) (s' t' : (GeneralPosition_1 K)ˣ) (a' b' : GeneralPosition_1 K),
    Units.map (φ : GeneralPosition_1 K →* R) s' = s ∧ Units.map (φ : GeneralPosition_1 K →* R) t' = t ∧ φ a' = a ∧ φ b' = b := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (GeneralPosition_1 K) (.X 0) *
      algebraMap (MvPolynomial (Fin 4) K) (GeneralPosition_1 K) (.X 1)) := by
    simpa [den] using IsLocalization.Away.algebraMap_isUnit (S := GeneralPosition_1 K) (den K)
  refine ⟨exi_109 ![(s : R), t, a, b] (s * t).isUnit, (isUnit_of_mul_isUnit_left hu).unit,
    (isUnit_of_mul_isUnit_right hu).unit, algebraMap (MvPolynomial (Fin 4) K) _ (.X 2),
    algebraMap (MvPolynomial (Fin 4) K) _ (.X 3), ?_, ?_, ?_, ?_⟩
  all_goals try (ext; simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec])
  all_goals exact (generic_point_algebra_map (K := K) _ _ (.X _)).trans (MvPolynomial.aeval_X _ _)
end Ari_102.PrimeLocalAnalysis.ValuedPolynomials_1
