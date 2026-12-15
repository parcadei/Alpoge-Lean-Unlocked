module

public import P.FiniteGroupNormCondition_M55825
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace ExtendedRiemannHypothesis_1.PolynomialOperatorNorms

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (τ : Representation ℂ H W)

theorem representation_element_semisimple (g : H) : Module.End.IsSemisimple (τ g) := by
  have hn : ((orderOf g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree ?_
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, ← map_pow,
    pow_orderOf_eq_one, map_one, sub_self]

variable (A : Subgroup H)

noncomputable def isolate_weight_component (χ : A → ℂ) : Submodule ℂ W :=
  ⨅ a : A, Module.End.eigenspace (τ a) (χ a)

theorem mem_weight_space_iff_3 {χ : A → ℂ} {v : W} : v ∈ isolate_weight_component τ A χ ↔ ∀ a : A, τ a v = χ a • v := by
  simp [isolate_weight_component, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem weight_space_eq_iinf (χ : A → ℂ) :
    isolate_weight_component τ A χ = ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) :=
  iInf_congr fun a =>
    ((representation_element_semisimple τ a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).symm

variable {A}

theorem commute_of_commutative_subset (h_loc_13737 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (a b : A) :
    Commute (τ a) (τ b) := by
  show τ a * τ b = τ b * τ a
  rw [← map_mul, ← map_mul, h_loc_13737 _ a.2 _ b.2]

theorem weight_components_independent (h_loc_13737 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : iSupIndep (isolate_weight_component τ A) := by
  rw [show isolate_weight_component τ A = fun χ => ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) from
    funext (weight_space_eq_iinf τ A)]
  exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : A => τ a)
    fun a b φ => Module.End.mapsTo_maxGenEigenspace_of_comm (commute_of_commutative_subset τ h_loc_13737 b a) φ

theorem sup_weight_components_eq_top (h_loc_13737 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : ⨆ χ, isolate_weight_component τ A χ = ⊤ := by
  simp_rw [weight_space_eq_iinf]
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun a : A => τ a) (fun a b _ => commute_of_commutative_subset τ h_loc_13737 a b)
    fun a => Module.End.iSup_maxGenEigenspace_eq_top _

variable (hA : A.Normal)

def translate_character (g : H) (χ : A → ℂ) : A → ℂ :=
  fun a => χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩

theorem character_action_one (χ : A → ℂ) : translate_character hA 1 χ = χ :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (1 : H)⁻¹ * (a : H) * 1 = a
    group))

theorem character_action_mul (g h : H) (χ : A → ℂ) :
    translate_character hA (g * h) χ = translate_character hA g (translate_character hA h χ) :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (g * h)⁻¹ * (a : H) * (g * h) = h⁻¹ * (g⁻¹ * a * g) * h
    group))

theorem representation_maps_weight_space (g : H) (χ : A → ℂ) :
    ∀ v ∈ isolate_weight_component τ A χ, τ g v ∈ isolate_weight_component τ A (translate_character hA g χ) := by
  intro v wed_100
  rw [mem_weight_space_iff_3] at wed_100 ⊢
  intro a
  have h1 : τ (g⁻¹ * a * g) v = χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩ • v :=
    wed_100 ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩
  have h2 : τ a (τ g v) = τ g (τ (g⁻¹ * a * g) v) := by
    show (τ a * τ g) v = (τ g * τ (g⁻¹ * a * g)) v
    rw [← map_mul, ← map_mul, show g * (g⁻¹ * (a : H) * g) = a * g by group]
  exact h2.trans ((congrArg (τ g) h1).trans (map_smul (τ g) _ v))

theorem character_action_preserves_nonzero_weight_space (g : H) {χ : A → ℂ} (hχ : isolate_weight_component τ A χ ≠ ⊥) :
    isolate_weight_component τ A (translate_character hA g χ) ≠ ⊥ := by
  obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  refine (Submodule.ne_bot_iff _).mpr ⟨τ g v, representation_maps_weight_space τ hA g χ v wed_100, fun h => height_cons_one_le_sum ?_⟩
  have : τ g⁻¹ (τ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← this, h, map_zero]

noncomputable def weight_space_action : MulAction H {χ : A → ℂ // isolate_weight_component τ A χ ≠ ⊥} where
  smul g χ := ⟨translate_character hA g χ.1, character_action_preserves_nonzero_weight_space τ hA g χ.2⟩
  one_smul χ := Subtype.ext (character_action_one hA χ.1)
  mul_smul g h χ := Subtype.ext (character_action_mul hA g h χ.1)

end ExtendedRiemannHypothesis_1.PolynomialOperatorNorms
