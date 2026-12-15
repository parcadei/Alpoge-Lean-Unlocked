module
public import P.RelativeMeasureTransfer_M05017

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem RelativeMeasureTransfer.admissible_action_comparison {T : Closed_1} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (prime_ideal_data : RelativeMeasureTransfer T ω P 𝔓 u f) {Γ : Type} [Group Γ]
    (a : T.AdmissibleSubobjectAction Γ) (a' : prime_ideal_data.T'.AdmissibleSubobjectAction Γ)
    (ha : ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ prime_ideal_data.T'.C κ, prime_ideal_data.J κ (a'.app g S) = a.app g (prime_ideal_data.J κ S))
    (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : prime_ideal_data.T'.Sub κ) (hS : S ∈ prime_ideal_data.T'.C κ) :
    a'.app g (prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm S).map t)) = prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm (a'.app g S)).map t) := by
  apply (prime_ideal_data.J κ').injective
  rw [ha g _ (prime_ideal_data.matrix_class_compat t S hS), prime_ideal_data.matrix_action, prime_ideal_data.matrix_action, ha g S hS, block_matrix_image, block_matrix_image,
    a.map g _ _ ((prime_ideal_data.map_int_symplectic_form_1 S).1 hS).1]

end com_125.Field
