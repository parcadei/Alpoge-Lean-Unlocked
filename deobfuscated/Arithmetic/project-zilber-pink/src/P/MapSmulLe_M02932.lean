module
public import P.RelativeMeasureTransfer_M05017
public import P.LeadingTermEqNegSum_M00266
public import P.PadicComplexValuation_M73159
public import P.DomainMul_M02695
public import P.ImageTopEqPower_M50779

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102

section Stable
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Closed_1}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem indexed_submodule_inf {A B : T.Sub (κ × D)} (hA : indexed_submodule_condition T ω A) (hB : indexed_submodule_condition T ω B) :
    indexed_submodule_condition T ω (A ⊓ B) := fun a =>
  le_inf ((int_102.Sub.map_monomial_1 _ inf_le_left).trans (hA a)) ((int_102.Sub.map_monomial_1 _ inf_le_right).trans (hB a))

theorem indexed_submodule_sup {A B : T.Sub (κ × D)} (hA : indexed_submodule_condition T ω A) (hB : indexed_submodule_condition T ω B) :
    indexed_submodule_condition T ω (A ⊔ B) := fun a => by
  have e : scalar_subobject_transform T ω a (A ⊔ B) = scalar_subobject_transform T ω a A ⊔ scalar_subobject_transform T ω a B := int_102.Sub.subspace_correspondence_map_sup _ _ _
  rw [e]
  exact sup_le_sup (hA a) (hB a)

theorem indexed_submodule_block_image [DecidableEq D] (t : Matrix κ' κ O) {A : T.Sub (κ × D)} (hA : indexed_submodule_condition T ω A) :
    indexed_submodule_condition T ω (block_matrix_image T ω t A) := fun a => by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  unfold scalar_subobject_transform block_matrix_image
  rw [int_102.Sub.ring_map_comp_compatible, ← domain_mul, hc, domain_mul, ← int_102.Sub.ring_map_comp_compatible]
  exact int_102.Sub.map_monomial_1 _ (hA a)

end Stable

theorem map_power_le_power {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    (T.o.pow ι).map t ≤ T.o.pow κ := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [int_102.Sub.aeval_mem_submodule_pow] at hx ⊢
  intro k
  convert Submodule.sum_mem T.o.1 (fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem T.o.1 (t k i) (hx i)) using 1
  funext
  simp [binary_map_apply_eq_sum, Finset.sum_apply]

namespace RelativeMeasureTransfer
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Closed_1} {ω : Module.Basis D ℤ O}
  {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (prime_ideal_data : RelativeMeasureTransfer T ω P 𝔓 u f)

theorem indexed_submodule_condition_image (A : prime_ideal_data.T'.Sub κ) : indexed_submodule_condition T ω (prime_ideal_data.J κ A) := (prime_ideal_data.product_submodule_compat _).1 ⟨A, rfl⟩

theorem submodule_reconstruction_eq {S : T.Sub (κ × D)} (hS : indexed_submodule_condition T ω S) : prime_ideal_data.J κ (prime_ideal_data.project_submodule S) = S := by
  obtain ⟨A, hA⟩ := (prime_ideal_data.product_submodule_compat S).2 hS
  have h : ∃ A, prime_ideal_data.J κ A = S := ⟨A, hA⟩
  unfold project_submodule
  rw [dif_pos h]
  exact h.choose_spec

theorem prime_component_inf (A B : prime_ideal_data.T'.Sub κ) : prime_ideal_data.J κ (A ⊓ B) = prime_ideal_data.J κ A ⊓ prime_ideal_data.J κ B := by
  have hC := prime_ideal_data.submodule_reconstruction_eq (indexed_submodule_inf (prime_ideal_data.indexed_submodule_condition_image A) (prime_ideal_data.indexed_submodule_condition_image B))
  have key : A ⊓ B = prime_ideal_data.project_submodule (prime_ideal_data.J κ A ⊓ prime_ideal_data.J κ B) := by
    apply le_antisymm
    · apply (prime_ideal_data.J κ).le_iff_le.1
      rw [hC]
      exact le_inf ((prime_ideal_data.J κ).monotone inf_le_left) ((prime_ideal_data.J κ).monotone inf_le_right)
    · apply le_inf
      · apply (prime_ideal_data.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_left
      · apply (prime_ideal_data.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_right
  rw [key, hC]

theorem prime_ideal_map_sup (A B : prime_ideal_data.T'.Sub κ) : prime_ideal_data.J κ (A ⊔ B) = prime_ideal_data.J κ A ⊔ prime_ideal_data.J κ B := by
  have hC := prime_ideal_data.submodule_reconstruction_eq (indexed_submodule_sup (prime_ideal_data.indexed_submodule_condition_image A) (prime_ideal_data.indexed_submodule_condition_image B))
  have key : A ⊔ B = prime_ideal_data.project_submodule (prime_ideal_data.J κ A ⊔ prime_ideal_data.J κ B) := by
    apply le_antisymm
    · apply sup_le
      · apply (prime_ideal_data.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_left
      · apply (prime_ideal_data.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_right
    · apply (prime_ideal_data.J κ).le_iff_le.1
      rw [hC]
      exact sup_le ((prime_ideal_data.J κ).monotone le_sup_left) ((prime_ideal_data.J κ).monotone le_sup_right)
  rw [key, hC]

end RelativeMeasureTransfer

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem matrix_measure_at_prime (ℓ : Nat.Primes) : (h.A.pl ℓ).T.matrix_measure_condition ℓ := fun S hS q hq => h.A.exists_monic_annihilator_of_commute ℓ S hS q hq

theorem to_field_scalar_matrix {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [toF, Matrix.one_apply, hij]

theorem map_smul_le {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (c : L) :
    S.map (c • (1 : Matrix κ κ L)) ≤ S := by
  rw [int_102.Sub.le_iff_pointwise, int_102.Sub.coe_map_eq_map_arithmetic_action, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, Ari_102.matrix_action_smul, Ari_102.one_matrix_action]
  exact S.1.smul_mem c hx

theorem submodule_map_smul {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) {c : L} (hc : c ≠ 0) :
    S.map (c • (1 : Matrix κ κ L)) = S := by
  refine le_antisymm (h.map_smul_le S c) ?_
  calc S = (S.map (c⁻¹ • (1 : Matrix κ κ L))).map (c • (1 : Matrix κ κ L)) := by
        rw [int_102.Sub.ring_map_comp_compatible, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
          int_102.Sub.map_one_1]
    _ ≤ S.map (c • (1 : Matrix κ κ L)) := int_102.Sub.map_monomial_1 _ (h.map_smul_le S _)

theorem embedding_map_base_change {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (cast_int_matrix ℚ (derivation_frame_base_change h.ω t)) := by
  rw [h.e_map, derivation_frame_map_cast h.ω h.b h.b_eq]

theorem frame_base_change_bound {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ') :
    h.e κ (S.exi_108 (toF t)) = (h.e κ' S).exi_108 (cast_int_matrix ℚ (derivation_frame_base_change h.ω t)) := by
  rw [h.matrix_subspace_compatibility, derivation_frame_map_cast h.ω h.b h.b_eq]

theorem prime_local_condition_1 (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    indexed_submodule_condition (h.A.pl ℓ).T h.ω (h.A.disjoint_average_norm_dist_bounds ℓ (h.e κ S)) := fun a => by
  unfold scalar_subobject_transform block_matrix_image
  calc (h.A.disjoint_average_norm_dist_bounds ℓ (h.e κ S)).map (derivation_frame_base_change h.ω (a • (1 : Matrix κ κ (𝓞 L))))
      ≤ h.A.disjoint_average_norm_dist_bounds ℓ ((h.e κ S).map (cast_int_matrix ℚ (derivation_frame_base_change h.ω (a • (1 : Matrix κ κ (𝓞 L)))))) := h.A.local_subspace_map ℓ _ _
    _ = h.A.disjoint_average_norm_dist_bounds ℓ (h.e κ (S.map (toF (a • (1 : Matrix κ κ (𝓞 L)))))) := by rw [h.embedding_map_base_change]
    _ ≤ h.A.disjoint_average_norm_dist_bounds ℓ (h.e κ S) := by
        apply (h.A.disjoint_average_norm_dist_bounds ℓ).monotone
        apply OrderHomClass.mono
        rw [to_field_scalar_matrix]
        exact h.map_smul_le S _

theorem average_norm_sup (ℓ : Nat.Primes) {U U' : h.W.M.Sub Unit} (hU : U ∈ h.W.arithmetic_bounds_of_common_scale) (hU' : U' ∈ h.W.arithmetic_bounds_of_common_scale) :
    h.A.disjoint_average_norm_dist_bounds ℓ (h.e Unit U ⊔ h.e Unit U') = h.A.disjoint_average_norm_dist_bounds ℓ (h.e Unit U) ⊔ h.A.disjoint_average_norm_dist_bounds ℓ (h.e Unit U') := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  obtain ⟨x', a', hx', rfl⟩ := hU'
  rw [h.step_eq_ext x a hx, h.step_eq_ext x' a' hx', h.ext_of_sum_coordinates, h.ext_of_sum_coordinates, h.A.weighted_product_comparison_1, h.A.weighted_product_comparison_1]
  have hs : int_102.Sub.wei_100 (fun _ : h.D => (h.A.F x).step a) ⊔ int_102.Sub.wei_100 (fun _ : h.D => (h.A.F x').step a') =
      int_102.Sub.wei_100 (fun _ : h.D => (h.A.F x).step a ⊔ (h.A.F x').step a') :=
    (int_102.Sub.weighted_product_sup (fun _ : h.D => (h.A.F x).step a) (fun _ : h.D => (h.A.F x').step a')).symm
  rw [hs, h.A.weighted_product_comparison_1, h.exact ℓ _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩]
  exact int_102.Sub.weighted_product_sup (fun _ : h.D => h.A.disjoint_average_norm_dist_bounds ℓ ((h.A.F x).step a)) (fun _ : h.D => h.A.disjoint_average_norm_dist_bounds ℓ ((h.A.F x').step a'))

end Ext

end com_125.Field
