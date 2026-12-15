module
public import P.GaloisScaleData_M64671
public import P.ReduceProjectiveInteger_M34956
public import P.PrimePowerSumEqSumComponents_M87564
public import P.UniformFamilyIntegralBound_M08896
public import P.SiegelUniformizationRowAdd_M09271
public import P.ObservableRelationPrimePowerZeroOne_M72875

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

namespace GaloisAction_4

theorem row_transvection_comm_1 {ι : Type} [DecidableEq ι] {m : ℕ} (E : ι → characteristic_locus → ZMod m) {i j i' j' : ι} (hi'i : i' ≠ i)
    (h_arg_8563 : i' ≠ j) (h_ne_46 : j' ≠ i) (s χ : ZMod m) :
    row_transvection (row_transvection E i' j' χ) i j s = row_transvection (row_transvection E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [row_transvection, Function.update_of_ne hi'i.symm, Function.update_of_ne h_arg_8563.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [row_transvection, Function.update_of_ne hi'i, Function.update_of_ne h_ne_46]
    · simp [row_transvection, Function.update_of_ne hα, Function.update_of_ne hα']

theorem equal_profile_character_estimate (w : com_125.FlatUltrafilterModel) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} (hb : ∀ i, nonnegative_function_family_bound n (b i)) {i j : ι} (hij : i ≠ j) (h_ne_zero_1195 : b i = b j)
    (χ : ZMod ((P : ℕ) ^ n)) {F : ι → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hF : siegel_uniformization_1 fun o α => F α o) :
    w.homogeneous_mem_span_of_degree_gt P n b (row_transvection F i j χ) = w.homogeneous_mem_span_of_degree_gt P n b F := by
  have key := com_125.FlatUltrafilterModel.witness_update_of_weight_le w P h7 hb hij 0 (fun m μ _ => by simp [h_ne_zero_1195]) 1 χ hF
  convert key using 2
  funext α o
  by_cases h : α = i
  · subst h; simp [row_transvection]
  · simp [row_transvection, Function.update_of_ne h]

def gal_200 {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ} (E : Option κ × G → characteristic_locus → ZMod m) (j : κ)
    (scaled_pair_sum : G) (c : G → ZMod m) (S : Finset G) : Option κ × G → characteristic_locus → ZMod m :=
  fun i o => if i.1 = none ∧ i.2 ∈ S ∧ i.2 ≠ scaled_pair_sum then E i o + c i.2 * E (some j, i.2) o else E i o

variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ}

theorem galois_row_update_empty (E : Option κ × G → characteristic_locus → ZMod m) (j : κ) (scaled_pair_sum : G) (c : G → ZMod m) :
    gal_200 E j scaled_pair_sum c ∅ = E := by
  funext i o
  simp [gal_200]

theorem galois_row_update_insert_pivot (E : Option κ × G → characteristic_locus → ZMod m) (j : κ) (scaled_pair_sum : G) (c : G → ZMod m) (S : Finset G) :
    gal_200 E j scaled_pair_sum c (insert scaled_pair_sum S) = gal_200 E j scaled_pair_sum c S := by
  funext i o
  simp only [gal_200, Finset.mem_insert]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem galois_row_update_insert (E : Option κ × G → characteristic_locus → ZMod m) (j : κ) (scaled_pair_sum : G) (c : G → ZMod m) {S : Finset G} {a : G}
    (ha : a ∉ S) (dependent_of_height_axioms : a ≠ scaled_pair_sum) :
    gal_200 E j scaled_pair_sum c (insert a S) = row_transvection (gal_200 E j scaled_pair_sum c S) (none, a) (some j, a) (c a) := by
  funext i o
  by_cases hi : i = (none, a)
  · subst hi
    simp [row_transvection, gal_200, ha, dependent_of_height_axioms]
  · rw [row_transvection, Function.update_of_ne hi]
    obtain ⟨ist_101, ite_101⟩ := i
    simp only [ne_eq, Prod.mk.injEq, not_and] at hi
    simp only [gal_200, Finset.mem_insert]
    split_ifs <;> first | rfl | (exfalso; tauto)

theorem galois_row_update_preserves_matching (w : com_125.FlatUltrafilterModel) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} [Fintype κ] [Fintype G]
    (b : Option κ × G → ℕ → ℝ → ℝ≥0) (hb : ∀ i, nonnegative_function_family_bound n (b i)) (j : κ) (scaled_pair_sum : G)
    (heq : ∀ τ', τ' ≠ scaled_pair_sum → b (none, τ') = b (some j, τ')) (c : G → ZMod ((P : ℕ) ^ n))
    (E : Option κ × G → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o i => E i o) (S : Finset G) :
    (siegel_uniformization_1 fun o i => gal_200 E j scaled_pair_sum c S i o) ∧ w.homogeneous_mem_span_of_degree_gt P n b (gal_200 E j scaled_pair_sum c S) = w.homogeneous_mem_span_of_degree_gt P n b E ∧
      ∀ x, w.homogeneous_mem_span_of_degree_gt P n b (row_transvection (gal_200 E j scaled_pair_sum c S) (none, scaled_pair_sum) (some j, scaled_pair_sum) x) =
        w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some j, scaled_pair_sum) x) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have outside_exceptional_primes : ((none : Option κ), scaled_pair_sum) ≠ (some j, scaled_pair_sum) := by simp
  refine Finset.induction_on S ?_ ?_
  · rw [galois_row_update_empty]
    exact ⟨hE, rfl, fun _ => rfl⟩
  · intro a S ha ih
    by_cases dependent_of_height_axioms : a = scaled_pair_sum
    · subst dependent_of_height_axioms
      rw [galois_row_update_insert_pivot]
      exact ih
    · rw [galois_row_update_insert E j scaled_pair_sum c ha dependent_of_height_axioms]
      obtain ⟨hU, hM, hL⟩ := ih
      have eva_108 : ((none : Option κ), a) ≠ (some j, a) := by simp
      refine ⟨com_125.siegel_uniformization_row_add eva_108 hU _, (equal_profile_character_estimate w h7 hb eva_108 (heq a dependent_of_height_axioms) _ hU).trans hM, fun x => ?_⟩
      rw [row_transvection_comm_1 _ (i := (none, scaled_pair_sum)) (j := (some j, scaled_pair_sum)) (by simpa using dependent_of_height_axioms) (by simp) (by simp)]
      rw [equal_profile_character_estimate w h7 hb eva_108 (heq a dependent_of_height_axioms) _ (com_125.siegel_uniformization_row_add outside_exceptional_primes hU x)]
      exact hL x

end GaloisAction_4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem option_galois_coordinate_estimate (w : FlatUltrafilterModel L) {P : Nat.Primes} (hP : P ∈ w.GermExpressionBound) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (scaled_pair_sum : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (heq : ∀ τ', τ' ≠ scaled_pair_sum → b (none, τ') = b (some (.inr j), τ')) (hb : ∀ i, nonnegative_function_family_bound n (b i)) (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → 𝓞 L)
    {τ τ' : ℝ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : w.prime_power_approximation_1 P n τ E V)
    (u : 𝓞 L) {Θ : Type} [Fintype Θ] (Z : characteristic_locus → Θ) (infinite_place_bounds_1 : Θ → 𝓞 L)
    (h_ne_zero_697 : thi_100 (fun o => infinite_place_bounds_1 (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ τ') (A₀ : Finset (σ₀ ⊕ σ₁))
    (κ : σ₀ ⊕ σ₁ → Θ → 𝓞 L) (hκ : ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ γ (Z o)) :
    ∃ s : ℤ, (s : ZMod ((P : ℕ) ^ n)) = w.pow_100 P n (scaled_pair_sum • u) ∧
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n), siegel_uniformization_1 (fun o i => E' i o) ∧
      (∀ i, i.1 ≠ none ∨ i.2 = scaled_pair_sum → E' i = E i) ∧
      w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E' = w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b E ∧
      (∀ x : ZMod ((P : ℕ) ^ n), w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E' (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) x) =
        w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n b (row_transvection E (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) x)) ∧
      thi_100 (fun o => combine_residue_coordinates E' (none, scaled_pair_sum) (some (.inr j), scaled_pair_sum) (some s) o ≠ w.pow_100 P n (scaled_pair_sum • infinite_place_bounds_1 (Z o))) ≤
        2 * τ + τ' ∧
      (∀ τ'', τ'' ≠ scaled_pair_sum → thi_100 (fun o => E' (none, τ'') o ≠ w.pow_100 P n (τ'' • infinite_place_bounds_1 (Z o))) ≤ 2 * τ + τ') ∧
      ∀ γ ∈ A₀, ∀ τ'', thi_100 (fun o => E' (some γ, τ'') o ≠ w.pow_100 P n (τ'' • κ γ (Z o))) ≤ τ := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have number_field_polynomial_4 : siegel_uniformization_1 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by
    have := hE.1
    convert this
  obtain ⟨hU, hM, hL⟩ := GaloisAction_4.galois_row_update_preserves_matching w.exists_derivation_over_algebraic_extension h7 b hb (.inr j) scaled_pair_sum heq
    (fun τ'' => w.pow_100 P n (τ'' • u)) E number_field_polynomial_4 Finset.univ
  set E' := GaloisAction_4.gal_200 E (.inr j) scaled_pair_sum (fun τ'' => w.pow_100 P n (τ'' • u)) Finset.univ with hle_121
  have h_loc_19329 : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), i.1 ≠ none ∨ i.2 = scaled_pair_sum → E' i = E i := by
    intro i hi
    funext o
    rw [hle_121, GaloisAction_4.gal_200, if_neg]
    rintro ⟨h1, -, h3⟩
    rcases hi with hi | hi
    · exact hi h1
    · exact h3 hi
  have homogeneous_component_mem_move : ∀ τ'', τ'' ≠ scaled_pair_sum → ∀ o,
      E' (none, τ'') o = E (none, τ'') o + w.pow_100 P n (τ'' • u) * E (some (.inr j), τ'') o := by
    intro τ'' hτ o
    simp [hle_121, GaloisAction_4.gal_200, hτ]
  have key : ∀ τ'' o, E (none, τ'') o = w.pow_100 P n (τ'' • V none o) →
      E (some (.inr j), τ'') o = w.pow_100 P n (τ'' • V (some (.inr j)) o) →
      infinite_place_bounds_1 (Z o) = V none o + u * V (some (.inr j)) o →
      E (none, τ'') o + w.pow_100 P n (τ'' • u) * E (some (.inr j), τ'') o = w.pow_100 P n (τ'' • infinite_place_bounds_1 (Z o)) := by
    intro τ'' o h1 h2 h3
    rw [h1, h2, h3, smul_add, smul_mul', map_add, w.reduce_matrix_mul_1 hP]
  have bound : ∀ τ'', thi_100 (fun o => E (none, τ'') o + w.pow_100 P n (τ'' • u) * E (some (.inr j), τ'') o ≠
      w.pow_100 P n (τ'' • infinite_place_bounds_1 (Z o))) ≤ 2 * τ + τ' := by
    intro τ''
    calc _ ≤ τ + (τ + τ') := Ari_102.PrimeLocalAnalysis.ModularMeasure_3.measure_le_add_of_cover (hE.2 none τ'')
          (Ari_102.PrimeLocalAnalysis.ModularMeasure_3.measure_or_le (hE.2 (some (.inr j)) τ'') h_ne_zero_697) (fun o h1 h23 => by
            simp only [not_not, not_or, ne_eq] at h1 h23 ⊢
            exact key τ'' o h1 h23.1 h23.2)
      _ = 2 * τ + τ' := by ring
  refine ⟨((w.pow_100 P n (scaled_pair_sum • u)).val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], E', by convert hU, h_loc_19329, hM,
    hL, ?_, ?_, ?_⟩
  · have h0 : E' (none, scaled_pair_sum) = E (none, scaled_pair_sum) := h_loc_19329 _ (Or.inr rfl)
    have h1 : E' (some (.inr j), scaled_pair_sum) = E (some (.inr j), scaled_pair_sum) := h_loc_19329 _ (Or.inl (by simp))
    have hs : (((w.pow_100 P n (scaled_pair_sum • u)).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.pow_100 P n (scaled_pair_sum • u) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [combine_residue_coordinates, Option.elim, h0, h1, hs]
    exact bound scaled_pair_sum
  · intro τ'' hτ
    simp only [homogeneous_component_mem_move τ'' hτ]
    exact bound τ''
  · intro γ hγ τ''
    rw [h_loc_19329 (some γ, τ'') (Or.inl (by simp))]
    simp only [← hκ γ hγ]
    exact hE.2 (some γ) τ''

end com_125.Field.Quantitative_1
