module
public import P.AuxiliarySizeBounds_M77306
public import P.DistLeOfApproxMinimizers_M43750
public import P.UniformBasisCoordinates_M00621
public import P.SeparatedBasisCoordinateBound_M95840
public import P.UniformCompInjective_M26784
public import P.SumSqNormInnerMatrixMulVecEq_M43688

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {sc : RationalUltrascale} (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def equivariant_approximation_value (coordinate_relation_set : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (coordinate_relation_set G.n 0 τ').Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M 0) (G.exi_138 0 o)

def equivariant_approximation_vector (coordinate_relation_set : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  prime_power_fiber_scaling_finset_sum ((Finset.range G.n \ {0}) ×ˢ Finset.univ) fun h_arg_3102 =>
    (coordinate_relation_set (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M h_arg_3102.1) (G.exi_138 h_arg_3102.1 o)

theorem equivariant_chain_estimate {g : FiniteSetWithZeroAndFinset} {p₀ : PadicComplexValuation L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : ProjectiveKobayashiChain g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ}
    (hF : G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (form_nonneg_of_mem : 0 < G.n)
    (coordinate_relation_set : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.M k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀) :
    dist (G.galois_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set)
      (G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set ⊞₂ G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set) ≤
      20 * sc.e := by
  classical
  have hω : w.GeneratedFunctionAlgebra sc.ω := hF.log_terms_le_fractional_powers.2.2.1.2.1
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_domain
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have extension_size_le : (1 : ℝ) ≤ w.extension_set_of_finset := exists_normalized_moment_derivative.trans w.card_domain_le_bound
  have hc : w.extension_set_of_finset ≤ sc.T := by
    have hlo_156 : w.extension_set_of_finset ^ 10 ≤ sc.T := hF.log_terms_le_fractional_powers.2.2.2
    have : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 10 := le_self_pow₀ extension_size_le (by norm_num)
    linarith
  have h_loc_19729 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_eq_finrank_1, ← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h_loc_15738 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let AnalyticActionHypotheses : ∀ k, characteristic_locus → mem_of_coordinate_extension w.D (G.M k) := fun k o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.M k) (G.exi_138 k o)
  have h_le_452 : ∀ k, k ≤ G.n → siegel_uniformization_1 (AnalyticActionHypotheses k) := fun k hk => G.uniform_basis_coordinates hk
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((coordinate_relation_set (G.n - 0) 0 1).names (AnalyticActionHypotheses 0) (h_le_452 0 (Nat.zero_le _)))
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).concatenate_intervals
  let V : Fin G.n → characteristic_locus → 𝓞 L := fun α => G.exi_138 α
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun h_arg_3102 => (if h : h_arg_3102.1 < G.n then ⟨h_arg_3102.1, h⟩ else ⟨0, form_nonneg_of_mem⟩, h_arg_3102.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω (e i).2 (G.M i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => coordinate_relation_set (G.n - ((e i).1 : ℕ)) i.1 i.2
  have ha : ∀ α, nonnegative_function_family_bound sc.n (a α) := fun α => C.chain_intervals_nonnegative_family _ _
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.basis_card_pos.ne')
  have h_le_1129 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [h_le_1129, h_loc_15738, has_matrix_derivative_at_ratio]
  have hJ2 : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L),
      (J (k, τ')).Y (AnalyticActionHypotheses k) = (coordinate_relation_set (G.n - k) k τ').Y (AnalyticActionHypotheses k) := by
    intro k hk τ'
    show (coordinate_relation_set (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (AnalyticActionHypotheses k) = _
    rw [he k hk τ']
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.residue_condition_2]
  have h4 : 50 * w.extension_set_of_finset * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.prime_power_condition]
  have trdeg_of_surjective_eval_with_relation : w.galois_approximation_condition sc a V (G.galois_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set) := by
    let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
    have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (prime_power_fiber_scaling_finset_sum s fun i => (J i).Y (AnalyticActionHypotheses i.1)) = G.galois_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set := by
      refine finset_sum_character_congr_1 fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hmem _ hi) τ'
    have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ hα
      refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
      rw [he k k.2]
    have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, h_loc_19729]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hZ' : ∀ i ∈ s, siegel_uniformization_1 (AnalyticActionHypotheses i.1) := fun i hi => h_le_452 i.1 (hmem i hi).le
    have hV' : ∀ i ∈ s, V (e i).1 = w.conjugate_integer_family 1 (AnalyticActionHypotheses i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hmem _ hi)]
      exact (G.reconstruct_basis_coordinates_mod (hmem _ hi).le).symm
    have key := w.injective_profile_estimate (sc := sc) (q := fun i => G.M i.1) s hcard hN1 e hinj a ha0 ha J
      hω hε₀ (fun i => AnalyticActionHypotheses i.1) hZ' V hV' hF.parameter_pos_2 h1 h2 hF.one_le_power hF.prime_residue_compatibility_2 h3 h4
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at key
    exact key
  have trdeg_quotient_ker_of_independent_vars : w.galois_approximation_condition sc a V
      (G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set ⊞₂ G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set) := by
    let s₂ : Finset (ℕ × (L ≃ₐ[ℚ] L)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
    have h_mem_378 : ∀ i ∈ s₂, i.1 < G.n ∧ i.1 ≠ 0 := by
      intro i hi
      have h := (Finset.mem_product.1 hi).1
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at h
      exact h
    let e₁ : (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) := fun τ' => (⟨0, form_nonneg_of_mem⟩, τ')
    let J₁ : ∀ τ' : L ≃ₐ[ℚ] L, w.EquivariantApproximation sc.ω (e₁ τ').2 (G.M 0) sc.n (a (e₁ τ')) G₀ G₀ e₀ sc.τ ε₀ :=
      fun τ' => coordinate_relation_set G.n 0 τ'
    have h_loc_3877 : (prime_power_fiber_scaling_finset_sum s₂ fun i => (J i).Y (AnalyticActionHypotheses i.1)) = G.equivariant_approximation_vector w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set := by
      refine finset_sum_character_congr_1 fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (h_mem_378 _ hi).1 τ'
    have h_loc_4584 : (prime_power_fiber_scaling_finset_sum Finset.univ fun τ' => (J₁ τ').Y (AnalyticActionHypotheses 0)) = G.equivariant_approximation_value w (fun r τ' => (C.S r τ').concatenate_intervals) coordinate_relation_set :=
      rfl
    have he₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        e₁ i = e₁ j → i = j := by
      intro i _ j _ hij
      simp only [e₁, Prod.mk.injEq] at hij
      exact hij.2
    have he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (h_mem_378 _ hi).1, he l (h_mem_378 _ hj).1] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have h_mem_1947 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ s₂, e₁ i ≠ e j := by
      rintro τ' _ ⟨k, τ''⟩ hj hij
      rw [he k (h_mem_378 _ hj).1] at hij
      simp only [e₁, Prod.mk.injEq, Fin.mk.injEq] at hij
      exact (h_mem_378 _ hj).2 hij.1.symm
    have ha0 : ∀ α, (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), e₁ i ≠ α) → (∀ j ∈ s₂, e j ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ h₁ h₂
      by_cases hk : (k : ℕ) = 0
      · refine absurd ?_ (h₁ τ' (Finset.mem_univ _))
        simp only [e₁, Prod.mk.injEq, and_true]
        exact Fin.ext hk.symm
      · refine absurd ?_ (h₂ ((k : ℕ), τ') (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩))
        · rw [he k k.2]
        · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          exact ⟨k.2, hk⟩
    have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card + s₂.card ≤ (G.n + 1) * Fintype.card w.D := by
      have det_eq_weight_two_minor : s₂.card ≤ G.n * Fintype.card w.D := by
        rw [Finset.card_product, Finset.card_univ, h_loc_19729]
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
      rw [Finset.card_univ, h_loc_19729]
      nlinarith
    have hV₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), V (e₁ i).1 = w.conjugate_integer_family 1 (AnalyticActionHypotheses 0) :=
      fun _ _ => (G.reconstruct_basis_coordinates_mod (Nat.zero_le _)).symm
    have hV₂ : ∀ i ∈ s₂, V (e i).1 = w.conjugate_integer_family 1 (AnalyticActionHypotheses i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (h_mem_378 _ hi).1]
      exact (G.reconstruct_basis_coordinates_mod (h_mem_378 _ hi).1.le).symm
    have h2' : 3600 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
      push_cast; linarith [hF.galois_scale_eq]
    have h_loc_2751 : (50 * w.extension_set_of_finset * ((((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G := by
      push_cast; linarith [hF.galois_scale_le_max]
    have key := com_125.Field.Quantitative_1.GaloisRestriction.two_family_card_bound w (sc := sc) (q₁ := fun _ => G.M 0)
      (q₂ := fun i => G.M i.1) Finset.univ s₂ hcard hN1 e₁ e he₁ he₂ h_mem_1947 a ha0 ha J₁ J hω hε₀
      (fun _ => AnalyticActionHypotheses 0) (fun _ _ => h_le_452 0 (Nat.zero_le _)) (fun i => AnalyticActionHypotheses i.1)
      (fun i hi => h_le_452 i.1 (h_mem_378 i hi).1.le) V hV₁ hV₂ hF.parameter_pos_2 h1 h2' hF.one_le_power hF.prime_residue_compatibility_2 h3 h_loc_2751
    rw [h_loc_4584, h_loc_3877] at key
    exact key
  refine com_125.Field.Quantitative_1.FlatUltrafilterModel.galois_approximation_condition.dist_le_of_approx_minimizers w trdeg_of_surjective_eval_with_relation trdeg_quotient_ker_of_independent_vars hω hc (fun α => ?_)
    (com_125.Field.IntegralBasisPrimeParameters.GaloisEmbeddings_2.auxiliary_size_estimate_1 w G hF form_nonneg_of_mem)
  have h0 : thi_100 (fun o => V α o ≠ V α o) = 0 := by
    exact Ari_102.PrimeLocalAnalysis.ResidueSums.measure_eq_zero_of_forall_not_1 fun o h => h rfl
  rw [h0]
  linarith [sc.tau_pos]

end com_125.Field.IntegralBasisPrimeParameters
