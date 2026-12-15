module
public import P.ExistsRightInverseMinorBound_M08549

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace IntegralBasisPrimeParameters
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem exists_independent_subset_rank_bound (q₀ : Nat.Primes) (e n N B₀ R' : ℕ) [NeZero B₀] [NeZero R'] (π : ℕ → 𝓞 L) (prime_weight_2 : ℝ)
    (law : ResidueRepresentativeBound b c) (he : 1 ≤ e) (h_le_5475 : 1 ≤ prime_weight_2) (hπ : ∀ k, NumberField.house (π k : L) ≤ prime_weight_2)
    (hu : c ^ 4 * prime_weight_2 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ))
    (hB : c ^ 4 * prime_weight_2 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)) (hdvd : (q₀ : ℕ) ^ e ∣ B₀)
    {Δ : Type} (Z₀ : characteristic_locus → Δ) (h_le_8020 : Loc Z₀) :
    ∃ G : IntegralBasisPrimeParameters b c, G.q₀ = q₀ ∧ G.e = e ∧ G.n = n ∧ G.N = N ∧ G.B₀ = B₀ ∧ G.R' = R' ∧ G.π = π ∧ G.prime_weight_2 = prime_weight_2 ∧
      Indep (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω)))
        Z₀ := by
  classical
  have hq : ∀ m : ℕ, NeZero ((q₀ : ℕ) ^ m * B₀) :=
    fun m => ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : NeZero ((q₀ : ℕ) ^ (2 * e * n) * R') :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : ∀ k : Fin n, NeZero ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀) := fun k => hq _
  obtain ⟨E, hE, hi⟩ := Ari_102.PrimeLocalAnalysis.exists_independent_subset_rank_bound
    (((k : Fin n) → mem_of_coordinate_extension D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)) × mem_of_coordinate_extension D B₀ ×
      mem_of_coordinate_extension D ((q₀ : ℕ) ^ (2 * e * n) * R') × (Fin N → mem_of_coordinate_extension D ((q₀ : ℕ) ^ (2 * e * n) * R') × mem_of_coordinate_extension D B₀)) h_le_8020
  let G : IntegralBasisPrimeParameters b c :=
    { q₀ := q₀, e := e, n := n, N := N, B₀ := B₀, R' := R', π := π, prime_weight_2 := prime_weight_2, law := law,
      one_le_exponent := he, one_le_value := h_le_5475, norm_embedding_le_mul_height_of_ne_zero := hπ, le_u := hu, scaled_prime_power_le := hB, prime_pow_dvd := hdvd,
      X := fun k ω => if h : k < n then (E ω).1 ⟨k, h⟩ else 0
      Z := fun ω => (E ω).2.1
      R := fun ω => (E ω).2.2.1
      admissible_parameter_pair := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0
      hypersurface_coefficient_family := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0
      eventually_norm_sub_fderiv_le_second_variable := by
        have key : (fun ω => ((fun k : Fin n => if h : (k : ℕ) < n then (E ω).1 ⟨k, h⟩ else 0), (E ω).2.1,
            (E ω).2.2.1, fun j : Fin N => ((if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0),
              if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0))) = E := by
          funext ω
          simp
        rw [key]
        exact hE }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have key : (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
      fun j : Fin G.N => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω))) = E := by
    funext ω
    simp [G]
  rw [key]
  exact hi

end IntegralBasisPrimeParameters
end com_125.Field
