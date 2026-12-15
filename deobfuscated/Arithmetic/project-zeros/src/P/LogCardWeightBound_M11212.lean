module
public import P.NormalizedWeightCoordinates_M68843

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteEntropy.ModularCounting_1

open ExtendedRiemannHypothesis_1.Filter

theorem log_card_weight_bound {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)) (eva_108 : 𝓔.Nonempty)
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) {B : ℝ} (hB : 0 ≤ B) (noe_100 : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ B) :
    Real.log 𝓔.card + (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * Real.log N
      ≤ (Fintype.card (NormalizedWeightCoordinates κ m) : ℝ) * Real.log (2 * B + 1) := by
  have is_unit_of_matrix_base_change : ∀ x : EquivariantDomainMap 𝓔 N, domain_weight_vector 𝓔 N x ∈ Fintype.piFinset (fun _ : NormalizedWeightCoordinates κ m => Finset.Icc (-⌊B⌋) ⌊B⌋) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    rw [Finset.mem_Icc]
    have h1 := abs_le.mp (noe_100 x α)
    constructor
    · rw [neg_le]
      exact Int.le_floor.mpr (by push_cast; linarith [h1.1])
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (EquivariantDomainMap 𝓔 N)
      ≤ (Fintype.piFinset fun _ : NormalizedWeightCoordinates κ m => Finset.Icc (-⌊B⌋) ⌊B⌋).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn (domain_weight_vector 𝓔 N) (by intro x _; exact is_unit_of_matrix_base_change x)
      (by intro a _ b _ hab; exact hinj hab)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at hcard
  have h_loc_1609 : Fintype.card (EquivariantDomainMap 𝓔 N) = 𝓔.card * N ^ Fintype.card (NormalizedWeightCoordinates κ m) := by
    simp [EquivariantDomainMap, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card]
  rw [h_loc_1609] at hcard
  have first_period_eq : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hM : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ≤ 2 * B + 1 := by
    have e : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℤ) = ⌊B⌋ + 1 - -⌊B⌋ := Int.toNat_of_nonneg (by omega)
    have e' : (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - -⌊B⌋ : ℤ) : ℝ) := by exact_mod_cast e
    rw [e']
    push_cast
    linarith [Int.floor_le B]
  have h_loc_14222 : (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (NormalizedWeightCoordinates κ m) ≤ (2 * B + 1) ^ Fintype.card (NormalizedWeightCoordinates κ m) := by
    calc (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (NormalizedWeightCoordinates κ m)
        = ((𝓔.card * N ^ Fintype.card (NormalizedWeightCoordinates κ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((⌊B⌋ + 1 - -⌊B⌋).toNat ^ Fintype.card (NormalizedWeightCoordinates κ m) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (((⌊B⌋ + 1 - -⌊B⌋).toNat : ℕ) : ℝ) ^ Fintype.card (NormalizedWeightCoordinates κ m) := by push_cast; ring
      _ ≤ (2 * B + 1) ^ Fintype.card (NormalizedWeightCoordinates κ m) := pow_le_pow_left₀ (by positivity) hM _
  have hE : (0 : ℝ) < 𝓔.card := by exact_mod_cast eva_108.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have := Real.log_le_log (by positivity) h_loc_14222
  rw [Real.log_mul hE.ne' (by positivity), Real.log_pow, Real.log_pow] at this
  exact this

end ExtendedRiemannHypothesis_1.Base.FiniteEntropy.ModularCounting_1
