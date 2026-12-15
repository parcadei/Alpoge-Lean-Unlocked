module
public import P.NumField_Finset_M67439
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.NumberFieldResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem exists_ideal_representatives {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.loc_100, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ rep : mem_of_coordinate_extension D N₀ → 𝓞 L, ∀ r, rep r ∈ Ideal.span {G.loc_100, (G.S : 𝓞 L)} ∧ basis_coordinates_mod b N₀ (rep r) = r ∧
      (basis_coordinate_size b (rep r) : ℝ) ≤ c * A * N₀ := by
  classical
  set 𝔞 : Ideal (𝓞 L) := Ideal.span {G.loc_100, (G.S : 𝓞 L)} with h_arg_1920
  set 𝔫 : Ideal (𝓞 L) := Ideal.span {((N₀ : ℕ) : 𝓞 L)} with h_arg_923
  have hd : Fintype.card D ≠ 0 := by
    haveI := b.index_nonempty
    exact Fintype.card_ne_zero
  have h_loc_1079 : ((N₀ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₀)
  have h_loc_22759 : ((G.S : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
  have h_mem_1565 : ((G.S : ℕ) : 𝓞 L) ∈ 𝔞 := Ideal.subset_span (by simp)
  have h_ne_39 : 𝔞 ≠ ⊥ := fun h => h_loc_22759 ((Submodule.eq_bot_iff _).1 h _ h_mem_1565)
  have h_ne_123 : 𝔫 ≠ ⊥ := by
    rw [h_arg_923, Ne, Ideal.span_singleton_eq_bot]
    exact h_loc_1079
  have h_ne_229 : 𝔞 * 𝔫 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  have hcop : Nat.Coprime N₀ G.S := Nat.Coprime.pow_right _ hN₀
  have h_loc_9115 : (N₀ : ℤ) * Nat.gcdA N₀ G.S + (G.S : ℤ) * Nat.gcdB N₀ G.S = 1 := by
    have h := Nat.gcd_eq_gcd_ab N₀ G.S
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have h1 : ((N₀ : ℕ) : 𝓞 L) * ((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L)
      + ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) = 1 := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 L)) h_loc_9115
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h
    exact h
  obtain ⟨x, hxa, hxd⟩ : ∃ x : mem_of_coordinate_extension D N₀ → 𝓞 L, (∀ r, x r ∈ 𝔞) ∧ ∀ r, exists_uniform_adjoint_residual_bound b r - x r ∈ 𝔫 := by
    refine ⟨fun r => ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * exists_uniform_adjoint_residual_bound b r, fun r => ?_, fun r => ?_⟩
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_mem_1565)
    · have he : exists_uniform_adjoint_residual_bound b r - ((G.S : ℕ) : 𝓞 L) * ((Nat.gcdB N₀ G.S : ℤ) : 𝓞 L) * exists_uniform_adjoint_residual_bound b r
          = ((N₀ : ℕ) : 𝓞 L) * (((Nat.gcdA N₀ G.S : ℤ) : 𝓞 L) * exists_uniform_adjoint_residual_bound b r) := by
        linear_combination (-(exists_uniform_adjoint_residual_bound b r)) * h1
      rw [he, h_arg_923]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  obtain ⟨left_representation, h_loc_1029, hsize⟩ := G.law.differential_cover_transform h_ne_229
  have h_le_6664 : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ≤ (A * N₀) ^ Fintype.card D := by
    rw [map_mul, h_arg_923, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis b, Nat.cast_mul,
      Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hnorm (by positivity)
  have scaled_root_bound : (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ A * N₀ := by
    calc (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D)
        ≤ ((A * N₀) ^ Fintype.card D) ^ ((1 : ℝ) / Fintype.card D) :=
          Real.rpow_le_rpow (by positivity) h_le_6664 (by positivity)
      _ = A * N₀ := by rw [one_div]; exact Real.pow_rpow_inv_natCast (by positivity) hd
  have hc : 0 ≤ c := le_trans zero_le_one G.law.one_le
  have h_le_1972 : 𝔞 * 𝔫 ≤ 𝔞 := Ideal.mul_le_left
  have h_le_6049 : 𝔞 * 𝔫 ≤ 𝔫 := Ideal.mul_le_right
  refine ⟨fun r => left_representation (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)), fun r => ⟨?_, ?_, ?_⟩⟩
  · have hy := (Ideal.Quotient.eq).1 (h_loc_1029 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have h := Ideal.add_mem 𝔞 (h_le_1972 hy) (hxa r)
    rwa [sub_add_cancel] at h
  · have hy := (Ideal.Quotient.eq).1 (h_loc_1029 (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
    have hmem := Ideal.sub_mem 𝔫 (h_le_6049 hy) (hxd r)
    rw [sub_sub_sub_cancel_right] at hmem
    have hz := (coordinates_mod_eq_zero_iff b N₀ _).2 hmem
    calc basis_coordinates_mod b N₀ (left_representation (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)))
        = basis_coordinates_mod b N₀ ((left_representation (Ideal.Quotient.mk (𝔞 * 𝔫) (x r)) - exists_uniform_adjoint_residual_bound b r) + exists_uniform_adjoint_residual_bound b r) := by
          rw [sub_add_cancel]
      _ = r := by rw [basis_coordinates_mod_add, hz, basis_coordinates_mod_lift_1, zero_add]
  · calc (basis_coordinate_size b (left_representation (Ideal.Quotient.mk (𝔞 * 𝔫) (x r))) : ℝ)
        ≤ c * (Ideal.absNorm (𝔞 * 𝔫) : ℝ) ^ ((1 : ℝ) / Fintype.card D) := hsize _
      _ ≤ c * (A * N₀) := mul_le_mul_of_nonneg_left scaled_root_bound hc
      _ = c * A * N₀ := by ring

end com_125.Field.NumberFieldResidues
