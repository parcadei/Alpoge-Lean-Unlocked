import P.EtaleCoordinateChart_M33794
import P.ComputableNatMul_M19748

section

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
variable {K F : padic_galois_group}

def variety_map_condition {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} (φ : weierstrass_representation_space A →+ weierstrass_representation_space B) :
    Prop :=
  ∃ f : pullback A.X.hom (spec_map_2 (algebraMap K rational_alg_closure)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ spec_map_2 (algebraMap F rational_alg_closure) ∧
    ∀ (P : weierstrass_representation_space A) (s : Spec (.of rational_alg_closure) ⟶ pullback A.X.hom
      (spec_map_2 (algebraMap K rational_alg_closure))),
      s ≫ pullback.fst _ _ = P.point_morphism → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).point_morphism = s ≫ f

structure EquivariantVarietyHom {A B : ProperIntegralVariety K} (φ : weierstrass_representation_space A →+ weierstrass_representation_space B) : Prop where
  alg : variety_map_condition φ
  smul : ∀ (g : number_field_extension_data_1 K) P, φ (g • P) = g • φ P

attribute [instance] PadicClosureEmbedding.prime

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : padic_galois_group}

def dedekind_growth_condition_2 : Prop :=
  ∀ (K : padic_galois_group) (X : ProperIntegralVariety K) (U : X.X.left.Opens) (t : Fin (variety_complexity X) →
    Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (variety_complexity X) → ℂ) →+ variety_base_change X σ), AbelianExponentialMap t u →
    ∃ v : (Fin (variety_complexity X) → ℂ) →+ variety_base_change X τ, AbelianExponentialMap t v

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open CategoryTheory AlgebraicGeometry Limits MonObj

variable {K F : padic_galois_group}

theorem exists_morphism_on_weierstrass_points {A : ProperIntegralVariety K} {B : ProperIntegralVariety F}
    {φ : weierstrass_representation_space A →+ weierstrass_representation_space B} : variety_map_condition φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (spec_map_2 (algebraMap K rational_alg_closure)) ≫ spec_map_2
      (algebraMap F rational_alg_closure))
      ⟶ B.X, ∀ (P : weierstrass_representation_space A) (s : spec_over_field (algebraMap F rational_alg_closure) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.point_morphism → s.left ≫ pullback.snd _ _ = 𝟙 _ →
        (φ P).point_morphism_1 = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end ExplicitBounds_1.AbelianVariety_1

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : padic_galois_group}

theorem variety_map_id (A : ProperIntegralVariety K) : variety_map_condition (AddMonoidHom.id (weierstrass_representation_space A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem variety_map_condition.comp {A : ProperIntegralVariety K} {B : ProperIntegralVariety F} {C : ProperIntegralVariety M}
    {ψ : weierstrass_representation_space B →+ weierstrass_representation_space C}
    {φ : weierstrass_representation_space A →+ weierstrass_representation_space B} (hψ : variety_map_condition ψ) (hφ : variety_map_condition φ) :
      variety_map_condition (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem variety_map_condition.add {A : ProperIntegralVariety K} {B : ProperIntegralVariety F}
    {φ ψ : weierstrass_representation_space A →+ weierstrass_representation_space B} (hφ : variety_map_condition φ)
    (hψ : variety_map_condition ψ) : variety_map_condition (φ + ψ) := by
  rw [exists_morphism_on_weierstrass_points] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem variety_map_condition.exi_106 {A : ProperIntegralVariety K} {B : ProperIntegralVariety F}
    {φ : weierstrass_representation_space A →+ weierstrass_representation_space B} (hφ : variety_map_condition φ) :
    variety_map_condition (-φ) := by
  rw [exists_morphism_on_weierstrass_points] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end ExplicitBounds_1.AbelianVariety_1

end

end

namespace ExplicitBounds_1.AbelianVariety_1

open Filter Topology
section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem product_map_valuation_condition [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω]
    (o : S →ₐ[F] F)
    (h : ∀ a, section_specialization_condition o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    section_specialization_condition (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := section_specialization_condition.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l =>
      t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (section_specialization_condition.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

end

end ExplicitBounds_1.AbelianVariety_1
