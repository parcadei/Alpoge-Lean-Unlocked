module

public import P.ExistsBoundAfterMatrixMap_M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
universe u

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

theorem matrix_action_eq_reindex (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1)
    (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : arithmeticAction_1 W t x = fun k => x (f k) := by
  funext k
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), h₁, one_smul]

end act

namespace int_102.Sub
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem ext_apply_of_mem {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Sub.ext h

theorem subobject_le_iff {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem subfield_condition_top (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := by
  rw [Sub.top_carrier]; exact Submodule.mem_top

theorem mem_bot_of_empty_variables {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := by
  rw [Sub.bot_val, Submodule.mem_bot]

theorem mem_inf_iff_1 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem mem_adjoin_inv_iff_mul_pow_mem {A B : M.Sub ι} {x : ι → M.W} :
    x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := by
  rw [Sub.val_sup_1, Submodule.mem_sup]

theorem map_le_iff_le_comap_1 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} :
    A.map t ≤ B ↔ A ≤ B.exi_108 t :=
  Sub.map_le_iff_le_comap_2

theorem map_unit_smul {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := by
  obtain ⟨u, rfl⟩ := hc
  ext y
  rw [Sub.variable_pow_eq_sum_iff_map, Sub.variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(u : R) • x, A.1.smul_mem _ hx, by rw [matrix_action_smul, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((u⁻¹ : Rˣ) : R) • x, A.1.smul_mem _ hx, ?_⟩
    rw [matrix_action_smul, map_smul, smul_smul, Units.mul_inv, one_smul]

theorem matrix_map_unit_smul {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.exi_108 (c • t) = B.exi_108 t := by
  obtain ⟨u, rfl⟩ := hc
  ext x
  rw [Sub.mem_matrix_preimage_iff, Sub.mem_matrix_preimage_iff, matrix_action_smul]
  refine ⟨fun h => ?_, fun h => B.1.smul_mem _ h⟩
  have := B.1.smul_mem ((u⁻¹ : Rˣ) : R) h
  rwa [smul_smul, Units.inv_mul, one_smul] at this

omit [Fintype ι] in
theorem sub_eq_of_is_empty [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem

end int_102.Sub

end Ari_102
