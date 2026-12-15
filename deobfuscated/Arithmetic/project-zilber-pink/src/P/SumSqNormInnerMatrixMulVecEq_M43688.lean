module
public import P.ExistsChainApproximationExponent_M37773
public import P.ConcatenateIntervalsBound_M60849
public import P.DistLeOfApproxMinimizers_M43750

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : FiniteSetWithZeroAndFinset} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

theorem _root_.com_125.Field.Quantitative_1.ProjectiveKobayashiChain.chain_intervals_nonnegative_family (C : ProjectiveKobayashiChain g n R τ₀ τ₁ ϑ) (r : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    nonnegative_function_family_bound n (C.S r τ').concatenate_intervals :=
  (C.S r τ').concatenate_intervals_bound_1 fun i => C.valuation_eval_le_one r τ' i

theorem _root_.com_125.Field.Quantitative_1.ProjectiveKobayashiChain.chain_initial_interval_zero (C : ProjectiveKobayashiChain g n R τ₀ τ₁ ϑ) (τ' : L ≃ₐ[ℚ] L) :
    (C.S 0 τ').concatenate_intervals = 0 := by
  funext m μ
  unfold ValuativeRankOneBounds.concatenate_intervals
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [C.eq_zero_of_ne_nonzero τ' i, if_neg (by omega)]

section IndexedClassPresentation
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

def sum_sq_norm_inner_matrix_mul_vec_eq (r : ℕ) (hr : r < G.n) (j : ℕ) : Option (Fin r ⊕ Fin (G.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < G.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨G.n - r - 1, by omega⟩)

theorem insert_pivot_index_inverse {r : ℕ} (hr : r < G.n) {j : ℕ} (hj : j ≤ G.n) : G.insert_pivot_index r (G.sum_sq_norm_inner_matrix_mul_vec_eq r hr j) = j := by
  unfold sum_sq_norm_inner_matrix_mul_vec_eq
  split_ifs with h1 h2 h3 <;> simp [insert_pivot_index] <;> omega

theorem weight_family_at_factorial (C : ProjectiveKobayashiChain g n G.n τ₀ τ₁ ϑ) {r : ℕ} (hr : r < G.n) (j : ℕ) (τ' : L ≃ₐ[ℚ] L) :
    G.chain_weight_family C r (G.sum_sq_norm_inner_matrix_mul_vec_eq r hr j, τ') = (C.S (G.n - j) τ').concatenate_intervals := by
  unfold chain_weight_family
  by_cases hj : j ≤ G.n
  · rw [G.insert_pivot_index_inverse hr hj]
  · have h : G.insert_pivot_index r (G.sum_sq_norm_inner_matrix_mul_vec_eq r hr j) = G.n := by
      unfold sum_sq_norm_inner_matrix_mul_vec_eq
      split_ifs with h1 h2 h3 <;> simp [insert_pivot_index] <;> omega
    rw [h, Nat.sub_self, show G.n - j = 0 by omega]

theorem factorial_exp_bound_inj {r : ℕ} (hr : r < G.n) {i j : ℕ} (hi : i ≤ G.n) (hj : j ≤ G.n) (h : G.sum_sq_norm_inner_matrix_mul_vec_eq r hr i = G.sum_sq_norm_inner_matrix_mul_vec_eq r hr j) :
    i = j := by
  rw [← G.insert_pivot_index_inverse hr hi, ← G.insert_pivot_index_inverse hr hj, h]

theorem delete_insert_pivot {r : ℕ} (hr : r < G.n) (α : Option (Fin r ⊕ Fin (G.n - r))) (hα : G.insert_pivot_index r α < G.n) :
    G.sum_sq_norm_inner_matrix_mul_vec_eq r hr (G.insert_pivot_index r α) = α := by
  rcases α with _ | a | b
  · simp [insert_pivot_index, sum_sq_norm_inner_matrix_mul_vec_eq]
  · have := a.2
    simp [insert_pivot_index, sum_sq_norm_inner_matrix_mul_vec_eq, a.2]
  · have := b.2
    simp only [insert_pivot_index] at hα ⊢
    unfold sum_sq_norm_inner_matrix_mul_vec_eq
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem siegel_uniformization_coordinate_2 {k : ℕ} (hk : k < G.n) : siegel_uniformization_1 (G.X k) := by
  have h1 := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω))) G.eventually_norm_sub_fderiv_le_second_variable
  exact (joint_iff_marginals_and_independence.1 h1).1 ⟨k, hk⟩

end IndexedClassPresentation

theorem equivariant_approximation_cast {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {m : ℕ}
    {a a' : ℕ → ℝ → ℝ≥0} {R' B e τ ε : ℝ} (h : a = a') (J : w.EquivariantApproximation ω β q m a R' B e τ ε) :
    (cast (congrArg (fun a'' => w.EquivariantApproximation ω β q m a'' R' B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem ultrascale_depth_estimate (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {sc : RationalUltrascale} (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (C : ProjectiveKobayashiChain g sc.n G.n τ₀ τ₁ ϑ)
    {r : ℕ} (hr : r < G.n) (hn : G.n ≤ sc.n + 1)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (lb : ι → L ≃ₐ[ℚ] L) (hcd : ∀ i ∈ s, cd i < G.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → lb i = lb j → i = j)
    (hcov : ∀ j < G.n, ∀ τ' : L ≃ₐ[ℚ] L, ∃ i ∈ s, cd i = j ∧ lb i = τ')
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.EquivariantApproximation sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (hc : w.extension_set_of_finset ≤ sc.T) (hω : w.GeneratedFunctionAlgebra sc.ω)
    (Z : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i)) (int_109 : ∀ i ∈ s, siegel_uniformization_1 (Z i)) (V : Option (Fin r ⊕ Fin (G.n - r)) → characteristic_locus → 𝓞 L)
    (hV : ∀ i ∈ s, V (G.sum_sq_norm_inner_matrix_mul_vec_eq r hr (cd i)) = w.conjugate_integer_family 1 (Z i)) (he₀ : 0 < e₀)
    (hε : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10)
    (he : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_arg_3695 : Real.log (G₀ / e₀) ≤ sc.T) (hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.extension_set_of_finset * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.galois_approximation_condition sc (G.chain_weight_family C r) V (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega) 1
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (int_109 i₀ hi₀))
  have h_loc_19729 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.is_transcendence_basis_sum_elim 1)]
  have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
    have h0 : s.card ≤ (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card :=
      Finset.card_le_card_of_injOn (fun i => (cd i, lb i))
        (fun i hi => Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (hcd i hi), Finset.mem_univ _⟩))
        fun i hi j hj h => hinj i hi j hj (congrArg Prod.fst h) (congrArg Prod.snd h)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, h_loc_19729] at h0
    exact h0.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hs1 : 1 ≤ s.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
  let e : ι → Option (Fin r ⊕ Fin (G.n - r)) × (L ≃ₐ[ℚ] L) := fun i => (G.sum_sq_norm_inner_matrix_mul_vec_eq r hr (cd i), lb i)
  have lie_bracket_eq_zero_of_ne : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj h =>
    hinj i hi j hj (G.factorial_exp_bound_inj hr (hcd i hi).le (hcd j hj).le (congrArg Prod.fst h)) (congrArg Prod.snd h)
  have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → G.chain_weight_family C r α = 0 := by
    intro α hα
    by_cases h : G.insert_pivot_index r α.1 < G.n
    · obtain ⟨i, hi, hci, hli⟩ := hcov _ h α.2
      exact absurd (Prod.ext (by simp only [e]; rw [hci, G.delete_insert_pivot hr α.1 h]) hli) (hα i hi)
    · show (C.S (G.n - G.insert_pivot_index r α.1) α.2).concatenate_intervals = 0
      rw [show G.n - G.insert_pivot_index r α.1 = 0 by omega]
      exact C.chain_initial_interval_zero _
  have ha : ∀ α, nonnegative_function_family_bound sc.n (G.chain_weight_family C r α) := fun α => C.chain_intervals_nonnegative_family _ _
  let J' : ∀ i, w.EquivariantApproximation sc.ω (e i).2 (q i) sc.n (G.chain_weight_family C r (e i)) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun a'' => w.EquivariantApproximation sc.ω (lb i) (q i) sc.n a'' G₀ G₀ e₀ sc.τ ε₀)
      (G.weight_family_at_factorial C hr (cd i) (lb i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => equivariant_approximation_cast (G.weight_family_at_factorial C hr (cd i) (lb i)).symm (J i)
  have key := w.injective_profile_estimate (sc := sc) s hcard (by nlinarith) e lie_bracket_eq_zero_of_ne (G.chain_weight_family C r) ha0 ha J' hω hε₀ Z int_109 V
    hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ h_arg_3695 (by push_cast; linarith)
    (by push_cast; linarith)
  simpa only [hY] using key

end com_125.Field.IntegralBasisPrimeParameters
