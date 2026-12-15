module
public import P.UltrafilterGaloisBounds_M67883
public import P.KerMaximalAndLiesOver_M07723

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {c : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA is_term_binary_apply : κ → ℕ} {S : κ → ValuativeRankOneBounds g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)} {V : ∀ α, characteristic_locus → Θ α} {Ps : Finset (PadicComplexValuation L)}
  {s : κ → PadicComplexValuation L → ℝ}

theorem card_places_over_prime_le (Ps : Finset (PadicComplexValuation L)) (P : Nat.Primes) (hP : Num_100 L P) :
    (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hcard : Nat.card (𝓞 L →+* prime_field_alg_closure P) = Module.finrank ℚ L :=
    card_residue_maps_eq_finrank (L := L) (P : ℕ) hP
  haveI : Finite (𝓞 L →+* prime_field_alg_closure P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  let F : (Ps.filter fun p => p.1.P = P) → (𝓞 L →+* prime_field_alg_closure P) := fun x =>
    cast (congrArg (fun Q => 𝓞 L →+* prime_field_alg_closure Q) (Finset.mem_filter.1 x.2).2) x.1.1.ι
  have hF : Function.Injective F := by
    rintro ⟨⟨⟨scaled_corrections_mem_valuation_subring, h_loc_21267⟩, g1⟩, m1⟩ ⟨⟨⟨BinaryPolynomial_1, ι2⟩, g2⟩, dot_product_singleton_words⟩ he
    have h1 : scaled_corrections_mem_valuation_subring = P := (Finset.mem_filter.1 m1).2
    have h2 : BinaryPolynomial_1 = P := (Finset.mem_filter.1 dot_product_singleton_words).2
    subst h1
    subst h2
    have hι : h_loc_21267 = ι2 := (cast_inj _).1 he
    subst hι
    rfl
  calc (Ps.filter fun p => p.1.P = P).card = Nat.card (Ps.filter fun p => p.1.P = P) :=
        (Nat.card_eq_finsetCard _).symm
    _ ≤ Nat.card (𝓞 L →+* prime_field_alg_closure P) := Nat.card_le_card_of_injective F hF
    _ = Module.finrank ℚ L := hcard

theorem card_places_le_degree_mul (Ps : Finset (PadicComplexValuation L)) (T : ℝ) (adj_101 : 0 ≤ T) (hT : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ T) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * T := by
  classical
  have hlo_133 : ∀ P ∈ Ps.image (fun p : PadicComplexValuation L => p.1.P),
      (Ps.filter fun p => p.1.P = P).card ≤ Module.finrank ℚ L := by
    intro P hP
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 hP
    exact card_places_over_prime_le Ps p0.1.P p0.2
  have h1 := Finset.card_le_mul_card_image (f := fun p : PadicComplexValuation L => p.1.P) Ps (Module.finrank ℚ L) hlo_133
  have h2 : (Ps.image fun p : PadicComplexValuation L => p.1.P).card ≤ ⌊T⌋₊ := by
    calc (Ps.image fun p : PadicComplexValuation L => p.1.P).card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
          · intro P hP
            have hP' : P ∈ Ps.image (fun p : PadicComplexValuation L => p.1.P) := hP
            obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hP'
            show ((p0.1.P : ℕ)) ∈ Finset.Icc 1 ⌊T⌋₊
            exact Finset.mem_Icc.2 ⟨p0.1.P.2.one_lt.le, Nat.le_floor (hT p0 hp0)⟩
          · intro a _ b _ hab
            exact Subtype.ext hab
      _ = ⌊T⌋₊ := by simp
  have h3 : ((Ps.image fun p : PadicComplexValuation L => p.1.P).card : ℝ) ≤ T :=
    (Nat.cast_le.2 h2).trans (Nat.floor_le adj_101)
  calc (Ps.card : ℝ) ≤ ((Module.finrank ℚ L * (Ps.image fun p : PadicComplexValuation L => p.1.P).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = Module.finrank ℚ L * ((Ps.image fun p : PadicComplexValuation L => p.1.P).card : ℝ) := by push_cast; ring
    _ ≤ Module.finrank ℚ L * T := by gcongr

theorem UltrafilterGaloisBounds.prime_le_scale (h : UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s) : ∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T := by
  intro p hp
  obtain ⟨-, -, ten_101, -⟩ := h.finite_place_sum_bound p hp
  have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  haveI : Nonempty w.D := w.b.index_nonempty
  exact (le_self_pow₀ h1 Fintype.card_ne_zero).trans ten_101

theorem UltrafilterGaloisBounds.card_places_le_finrank_mul_scale (h : UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s) :
    (Ps.card : ℝ) ≤ Module.finrank ℚ L * sc.T := by
  exact card_places_le_degree_mul Ps sc.T ((Nat.cast_nonneg _).trans h.card) h.prime_le_scale

theorem card_local_coordinate_family (κ : Type) [Fintype κ] (Ps : Finset (PadicComplexValuation L)) (n : ℕ) :
    Fintype.card (local_coordinate_family κ Ps n) = Fintype.card κ + Ps.card * (Fintype.card κ * (2 * n + 1)) := by
  simp only [local_coordinate_family, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]

theorem UltrafilterGaloisBounds.card_local_family_le (h : UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Fintype.card (local_coordinate_family κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have adj_101 : (0 : ℝ) ≤ sc.T := zero_le_one.trans pol_110
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h_loc_16052 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
    have hlo_156 : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have h_le_5742 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h_loc_102 : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) h_le_5742 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h_loc_102 has_matrix_derivative_at_ratio
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  rw [card_local_coordinate_family]
  push_cast
  have hk := h.card
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hm' : (Ps.card : ℝ) ≤ sc.T / 100 * sc.T := h.card_places_le_finrank_mul_scale.trans (mul_le_mul_of_nonneg_right h_loc_16052 adj_101)
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hA : (Fintype.card κ : ℝ) * (2 * sc.n + 1) ≤ sc.T * (2 * sc.T + 1) :=
    mul_le_mul hk (by linarith) (by positivity) adj_101
  have hB : (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * sc.n + 1)) ≤
      (sc.T / 100 * sc.T) * (sc.T * (2 * sc.T + 1)) :=
    mul_le_mul hm' hA (by positivity) (by positivity)
  have polynomial_relation_iff : (10 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have combined_bound_eq : 10 * sc.T ^ 3 ≤ sc.T ^ 4 := by
    have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right polynomial_relation_iff (by positivity)
  have integral_base_eq : 10 * sc.T ≤ sc.T ^ 4 := by
    have h_loc_24669 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
    linarith
  nlinarith

theorem UltrafilterGaloisBounds.finrank_mul_card_coordinates_le (h : UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s) (hT : (10 : ℝ) ^ 20 ≤ sc.T)
    (hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10)) (hn : (sc.n : ℝ) ≤ sc.T) :
    (Module.finrank ℚ L : ℝ) * Fintype.card (local_coordinate_family κ Ps sc.n) ≤ sc.T ^ 5 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have adj_101 : (0 : ℝ) ≤ sc.T := zero_le_one.trans pol_110
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h_loc_16052 : (Module.finrank ℚ L : ℝ) ≤ sc.T / 100 := by
    have e : (sc.T ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
    have hlo_156 : (Module.finrank ℚ L : ℝ) ^ 10 ≤ sc.T := by
      have := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 10
      rwa [e] at this
    by_contra hlt
    push_neg at hlt
    have h_le_5742 : (10 : ℝ) ^ 18 ≤ Module.finrank ℚ L := by linarith
    have h_loc_102 : ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) h_le_5742 9
    have hsplit : (Module.finrank ℚ L : ℝ) ^ 10 = Module.finrank ℚ L * (Module.finrank ℚ L : ℝ) ^ 9 := by ring
    have hC : (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 ≤ (Module.finrank ℚ L : ℝ) ^ 10 := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left h_loc_102 has_matrix_derivative_at_ratio
    have hlt' : sc.T / 100 * ((10 : ℝ) ^ 18) ^ 9 < (Module.finrank ℚ L : ℝ) * ((10 : ℝ) ^ 18) ^ 9 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    nlinarith
  have hN := h.card_local_family_le hT hd hn
  have lie_103 : (0 : ℝ) ≤ Fintype.card (local_coordinate_family κ Ps sc.n) := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
  calc (Module.finrank ℚ L : ℝ) * Fintype.card (local_coordinate_family κ Ps sc.n) ≤ (sc.T / 100) * (sc.T ^ 4 / 2) :=
        mul_le_mul h_loc_16052 hN lie_103 (by positivity)
    _ = sc.T ^ 5 / 200 := by ring
    _ ≤ sc.T ^ 5 := by linarith

end com_125.Field.Quantitative_1.subspace_bound_condition
