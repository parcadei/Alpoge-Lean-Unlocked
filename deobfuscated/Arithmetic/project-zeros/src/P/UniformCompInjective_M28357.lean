module
public import P.ExistsCommonCoordinateIndexing_M92860
public import P.UniformizationOfLt_M24775
public import P.ExistsResidueCoordinateApproximation_M13903
public import P.UniformizationOfBasisResidues_M89008
public import P.InvariantPairApproximation_M30483
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EventFunctionalMono_M01722
public import P.FrameVanishingAndIndependence_M56023

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisOrbit_1
open Ari_102 Ari_102.PrimeLocalAnalysis com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.IntegralBasisPrimeParameters com_125.Field.IntegralBasisPrimeParameters.ArithmeticGaloisAction_1 ExtendedRiemannHypothesis_1.GaloisAction

namespace NumberFieldGalois_1

theorem uniform_comp_injective {σ ι D : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype D]
    [DecidableEq D] {m : ℕ} [NeZero m] {E : characteristic_locus → ι → mem_of_coordinate_extension D m} (hE : siegel_uniformization_1 E) {f : σ → ι}
    (hf : Function.Injective f) : siegel_uniformization_1 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → mem_of_coordinate_extension D m) →+ (σ → mem_of_coordinate_extension D m) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  have h := hE.comp (prime_condition_of_surjective φ hφ)
  exact h

theorem combined_error_le_quarter {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 0 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (h_loc_7348 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ h_loc_7348
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by positivity
  rw [mul_add]
  linarith

theorem ultrascale_sqrt_error_bound {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (h_loc_7348 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + 2 * m / Q + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ h_loc_7348
  have a3 : d * (2 * m / Q) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * m / Q) = 2 * d * m / Q by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    apply div_le_div_of_nonneg_right _ hQ.le
    have : 0 ≤ d * m := mul_nonneg hd hm
    nlinarith
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by have : (0 : ℝ) ≤ N := by linarith
                                    positivity
  rw [mul_add, mul_add]
  linarith

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem conjugacy_level_le_bound : (G.is_conjugate_at_level : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.prime_weight_2 := G.one_le_value
  have hq : (0 : ℝ) ≤ G.is_conjugate_at_level := Nat.cast_nonneg _
  calc (G.is_conjugate_at_level : ℝ) = 1 * 1 * G.is_conjugate_at_level := by ring
    _ ≤ c ^ 4 * G.prime_weight_2 * G.is_conjugate_at_level := by gcongr
    _ ≤ G.B₀ := G.scaled_prime_power_le

def split_index_embedding {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : Fin (G.n + 1) :=
  ⟨exists_common_coordinate_indexing G k γ, by
    rcases γ with a | j
    · have := a.2
      simp only [exists_common_coordinate_indexing, Sum.elim_inl]
      omega
    · have := j.2
      simp only [exists_common_coordinate_indexing, Sum.elim_inr]
      omega⟩

theorem split_index_injective {k : ℕ} (hk : k < G.n) : Function.Injective (split_index_embedding G hk) := by
  intro γ γ' h
  have h' : exists_common_coordinate_indexing G k γ = exists_common_coordinate_indexing G k γ' := congrArg Fin.val h
  rcases γ with a | j <;> rcases γ' with a' | j'
  · simp only [exists_common_coordinate_indexing, Sum.elim_inl] at h'
    exact congrArg Sum.inl (Fin.ext h')
  · have := a.2
    simp only [exists_common_coordinate_indexing, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · have := a'.2
    simp only [exists_common_coordinate_indexing, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · simp only [exists_common_coordinate_indexing, Sum.elim_inr] at h'
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem split_index_ne_pivot {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : ((split_index_embedding G hk γ : Fin (G.n + 1)) : ℕ) ≠ k := by
  rcases γ with a | j
  · have := a.2
    simp only [split_index_embedding, exists_common_coordinate_indexing, Sum.elim_inl]
    omega
  · simp only [split_index_embedding, exists_common_coordinate_indexing, Sum.elim_inr]
    omega

end NumberFieldGalois_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset}
  {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {p₀ : PadicComplexValuation L} {scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L)}

theorem exists_prime_power_approximation (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {k : ℕ} (hk : k < G.n) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.τ / 4) E (fun γ => w.conjugate_integer_family 1 (split_residue_coordinates G k γ)) := by
  classical
  have hP' : P ∈ w.GermExpressionBound := hF.log_terms_le_fractional_powers.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, h_loc_16118, hpr⟩ := G.exists_residue_coordinate_approximation hk.le ((P : ℕ) ^ sc.n)
  have hU := NumberFieldGalois_1.uniform_comp_injective h_loc_16118 (NumberFieldGalois_1.split_index_injective G hk)
  have outside_exceptional_primes := prime_power_basis_representation (w.prime_power_window_2 P hP') (w.prime_power_reduction P hP' sc.n) (w.is_transcendence_basis_sum_elim 1) hU
  refine ⟨fun p o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (conjugate_residue_map (w.prime_power_reduction P hP' sc.n)) (E₀ o (NumberFieldGalois_1.split_index_embedding G hk p.1)) p.2,
    ?_, ?_⟩
  · convert outside_exceptional_primes
  · intro α τ'
    refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun o ho => ⟨NumberFieldGalois_1.split_index_embedding G hk α, NumberFieldGalois_1.split_index_ne_pivot G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have h_loc_7348 := NumberFieldGalois_1.conjugacy_level_le_bound G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.is_conjugate_at_level : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.exists_uniform_witt_lifts P hP
      have h2 := hF.residue_condition
      have hQ : (0 : ℝ) < G.is_conjugate_at_level := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      exact NumberFieldGalois_1.combined_error_le_quarter (by positivity) (by positivity) (by positivity) hQ hu h_loc_7348 h1 h2
    · have hiv : w.conjugate_integer_family 1 (split_residue_coordinates G k α) o = G.integral_coordinate_family k (exists_common_coordinate_indexing G k α) o := congrFun (integral_coordinate_skip_index G hk α) o
      show real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (conjugate_residue_map (w.prime_power_reduction P hP' sc.n)) (E₀ o (NumberFieldGalois_1.split_index_embedding G hk α)) τ' =
        w.pow_100 P sc.n (τ' • w.conjugate_integer_family 1 (split_residue_coordinates G k α) o)
      rw [heq, linear_map_basis_coordinates_mod, conjugate_residue_map_apply, hiv]
      simp only [FlatUltrafilterModel.pow_100, dif_pos hP']
      rfl

theorem exists_galois_prime_power_approximation (hF : GaloisPrimeCompatibility w G c sc g p₀ scaled_pair_sum) {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ}
    (hk : k < G.n) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ sc.n),
      w.prime_power_approximation_1 P sc.n (sc.τ / 4) E (fun γ => w.conjugate_integer_family 1 (split_integral_residue_coordinates G c₀ k γ)) := by
  classical
  have hP' : P ∈ w.GermExpressionBound := hF.log_terms_le_fractional_powers.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, h_loc_16118, hpr⟩ := G.exists_distinct_coordinate_mismatch hc hk.le ((P : ℕ) ^ sc.n)
  have hU := NumberFieldGalois_1.uniform_comp_injective h_loc_16118 (NumberFieldGalois_1.split_index_injective G hk)
  have outside_exceptional_primes := prime_power_basis_representation (w.prime_power_window_2 P hP') (w.prime_power_reduction P hP' sc.n) (w.is_transcendence_basis_sum_elim 1) hU
  refine ⟨fun p o => real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (conjugate_residue_map (w.prime_power_reduction P hP' sc.n)) (E₀ o (NumberFieldGalois_1.split_index_embedding G hk p.1)) p.2,
    ?_, ?_⟩
  · convert outside_exceptional_primes
  · intro α τ'
    refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun o ho => ⟨NumberFieldGalois_1.split_index_embedding G hk α, NumberFieldGalois_1.split_index_ne_pivot G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have h_loc_7348 := NumberFieldGalois_1.conjugacy_level_le_bound G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.is_conjugate_at_level : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.exists_uniform_witt_lifts P hP
      have h2 := hF.residue_condition
      have hQ : (0 : ℝ) < G.is_conjugate_at_level := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hN : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
      exact NumberFieldGalois_1.ultrascale_sqrt_error_bound (by positivity) hN (by positivity) hQ hu h_loc_7348 h1 h2
    · have hiv : w.conjugate_integer_family 1 (split_integral_residue_coordinates G c₀ k α) o = G.integral_prime_coordinate c₀ k (exists_common_coordinate_indexing G k α) o :=
        congrFun (prime_coordinate_skip_index G hc hk α) o
      show real_linear_of_complex_matrix (w.is_transcendence_basis_sum_elim 1) (conjugate_residue_map (w.prime_power_reduction P hP' sc.n)) (E₀ o (NumberFieldGalois_1.split_index_embedding G hk α)) τ' =
        w.pow_100 P sc.n (τ' • w.conjugate_integer_family 1 (split_integral_residue_coordinates G c₀ k α) o)
      rw [heq, linear_map_basis_coordinates_mod, conjugate_residue_map_apply, hiv]
      simp only [FlatUltrafilterModel.pow_100, dif_pos hP']
      rfl

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisOrbit_1
