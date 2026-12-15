module
public import P.SumSqNormInnerMatrixMulVecEq_M43688

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.IntegralBasisPrimeParameters
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {g : FiniteSetWithZeroAndFinset} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}

section h_arg_363
variable {D : Type} [Fintype D] [DecidableEq D] {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

def indexed_integral_value (v : ℕ → characteristic_locus → 𝓞 L) (h j : ℕ) : characteristic_locus → 𝓞 L := if j < h then fun o => exists_uniform_adjoint_residual_bound b (G.X j o) else v j

def split_augmented_family (v : ℕ → characteristic_locus → 𝓞 L) (r : ℕ) (x : characteristic_locus → 𝓞 L) : Option (Fin r ⊕ Fin (G.n - r)) → characteristic_locus → 𝓞 L :=
  fun α => α.elim x fun β => G.indexed_integral_value v r (G.insert_pivot_index r (some β))

theorem indexed_value_restrict (v : ℕ → characteristic_locus → 𝓞 L) {r : ℕ} (hr : r < G.n) {h : ℕ} (h1 : r ≤ h) (h2 : h ≤ r + 1) {j : ℕ}
    (hj : j ≤ G.n) : G.split_augmented_family v r (G.indexed_integral_value v h r) (G.sum_sq_norm_inner_matrix_mul_vec_eq r hr j) = G.indexed_integral_value v h j := by
  unfold sum_sq_norm_inner_matrix_mul_vec_eq
  split_ifs with a1 a2 a3
  · simp only [split_augmented_family, Option.elim, insert_pivot_index, indexed_integral_value, a1, if_true, show j < h by omega]
  · subst a2
    rfl
  · show G.indexed_integral_value v r (r + 1 + (j - r - 1)) = G.indexed_integral_value v h j
    rw [show r + 1 + (j - r - 1) = j by omega]
    unfold indexed_integral_value
    rw [if_neg (by omega), if_neg (by omega)]
  · omega

end h_arg_363

theorem tower_approximation_of_size_bounds (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {sc : RationalUltrascale} (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset)
    (C : ProjectiveKobayashiChain g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ} {p₀ : PadicComplexValuation L} {G₀ e₀ ε₀ : ℝ}
    (hF : G.AuxiliarySizeBounds w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (v : ℕ → characteristic_locus → 𝓞 L) (coordinate_lift_mul_vec : ℕ → ℕ) [∀ j, NeZero (coordinate_lift_mul_vec j)]
    (ExtendedLieSubalgebraData : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (G.MonotoneOrbitBounds k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (lift_paired_indices : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.EquivariantApproximation sc.ω τ' (coordinate_lift_mul_vec k) sc.n (C.S r τ').concatenate_intervals G₀ G₀ e₀ sc.τ ε₀)
    (hu : ∀ j < G.n, siegel_uniformization_1 fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec j) (v j o))
    (hiv : ∀ j < G.n, w.conjugate_integer_family 1 (fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec j) (v j o)) = v j)
    (h_arg_3960 : ∀ k < G.n, ∀ x x' : w.W.M.F,
      w.galois_approximation_condition sc (G.chain_weight_family C k) (G.split_augmented_family v k (w.conjugate_integer_family 1 (G.X k))) x →
      w.galois_approximation_condition sc (G.chain_weight_family C k) (G.split_augmented_family v k (v k)) x' →
      dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x')) ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • x)) ≤ g.β / sc.T) :
    dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 =>
        (lift_paired_indices (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec h_arg_3102.1) (v h_arg_3102.1 o)))
      ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData)) ≤
      G.n * g.β / sc.T := by
  classical
  have hD : (1 : ℝ) ≤ Fintype.card w.D := by
    haveI := (w.is_transcendence_basis_sum_elim 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hcard := hF.card_le
  have h_loc_4055 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hN : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ Real.exp sc.T := by
    have := Real.add_one_le_exp sc.T
    nlinarith
  have pol_110 : 1 ≤ sc.T := by nlinarith
  have hc : w.extension_set_of_finset ≤ sc.T := by
    by_cases h1 : w.extension_set_of_finset ≤ 1
    · linarith
    · exact (le_self_pow₀ (le_of_lt (not_le.1 h1)) (by norm_num : (10 : ℕ) ≠ 0)).trans hF.log_terms_le_fractional_powers.2.2.2
  have hω : w.GeneratedFunctionAlgebra sc.ω := hF.log_terms_le_fractional_powers.2.2.1.2.1
  rcases Nat.eq_zero_or_pos G.n with form_nonneg_of_mem | hnpos
  · simp [point_x_coord, form_nonneg_of_mem, prime_power_fiber_scaling_finset_sum]
  let q : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim (fun p => G.MonotoneOrbitBounds p.1) (fun p => coordinate_lift_mul_vec p.1)
  haveI : ∀ i, NeZero (q i) := fun i => by
    cases i <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let cd : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → ℕ := Sum.elim Prod.fst Prod.fst
  let lb : (ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L)) → L ≃ₐ[ℚ] L := Sum.elim Prod.snd Prod.snd
  let CommutingMultiplicative : ∀ i, w.EquivariantApproximation sc.ω (lb i) (q i) sc.n (C.S (G.n - cd i) (lb i)).concatenate_intervals G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    match i with
    | .inl p => ExtendedLieSubalgebraData (G.n - p.1) p.1 p.2
    | .inr p => lift_paired_indices (G.n - p.1) p.1 p.2
  let compatible_residues : ∀ i, characteristic_locus → mem_of_coordinate_extension w.D (q i) := fun i =>
    match i with
    | .inl p => G.X p.1
    | .inr p => fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec p.1) (v p.1 o)
  let sh : ℕ → Finset ((ℕ × (L ≃ₐ[ℚ] L)) ⊕ (ℕ × (L ≃ₐ[ℚ] L))) := fun h =>
    (Finset.range h ×ˢ Finset.univ).disjSum (Finset.Ico h G.n ×ˢ Finset.univ)
  let Q : ℕ → w.W.M.F := fun h => prime_power_fiber_scaling_finset_sum (sh h) fun i => (CommutingMultiplicative i).Y (compatible_residues i)
  have h_loc_24803 : ∀ r (hr : r < G.n) h, r ≤ h → h ≤ r + 1 →
      w.galois_approximation_condition sc (G.chain_weight_family C r) (G.split_augmented_family v r (G.indexed_integral_value v h r)) (Q h) := by
    intro r hr h h1 h2
    refine ultrascale_depth_estimate w G C hr hF.scale_error_le_fourth_pow (sh h) cd lb ?_ ?_ ?_ q CommutingMultiplicative hc hω compatible_residues ?_ _ ?_ hF.parameter_pos_2 hF.share
      hF.residue_condition_2 hF.one_le_power hF.prime_residue_compatibility_2 hN hF.prime_power_condition
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, cd, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi ⊢ <;> omega
    · rintro (⟨i, σ⟩ | ⟨i, σ⟩) hi (⟨j, τ⟩ | ⟨j, τ⟩) hj hij hl <;>
        simp [sh, cd, lb, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj hij hl ⊢ <;>
        first | exact ⟨hij, hl⟩ | omega
    · intro j hj τ'
      by_cases h_loc_23651 : j < h
      · exact ⟨.inl (j, τ'), by simp [sh, Finset.inl_mem_disjSum, h_loc_23651], rfl, rfl⟩
      · exact ⟨.inr (j, τ'), by simp [sh, Finset.inr_mem_disjSum]; omega, rfl, rfl⟩
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · exact G.siegel_uniformization_coordinate_2 (by omega)
      · exact hu j (by omega)
    · rintro (⟨j, τ⟩ | ⟨j, τ⟩) hi <;> simp [sh, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
      · rw [show cd (Sum.inl (j, τ)) = j from rfl, G.indexed_value_restrict v hr h1 h2 (by omega)]
        simp only [indexed_integral_value, if_pos (show j < h by omega)]
        rfl
      · rw [show cd (Sum.inr (j, τ)) = j from rfl, G.indexed_value_restrict v hr h1 h2 (by omega)]
        simp only [indexed_integral_value, if_neg (show ¬ j < h by omega)]
        exact (hiv j (by omega)).symm
  have affine_coordinate_relation : w.galois_approximation_condition sc (G.chain_weight_family C (G.n - 1)) (G.split_augmented_family v (G.n - 1) (G.indexed_integral_value v G.n (G.n - 1)))
      (G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData) := by
    have hr : G.n - 1 < G.n := by omega
    exact ultrascale_depth_estimate w G C hr hF.scale_error_le_fourth_pow (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => G.MonotoneOrbitBounds p.1) (fun p => ExtendedLieSubalgebraData (G.n - p.1) p.1 p.2) hc hω (fun p => G.X p.1)
      (fun p hp => G.siegel_uniformization_coordinate_2 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.split_augmented_family v (G.n - 1) (G.indexed_integral_value v G.n (G.n - 1)))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.indexed_value_restrict v hr (by omega) (by omega) hj.le]
        simp only [indexed_integral_value, if_pos hj])
      hF.parameter_pos_2 hF.share hF.residue_condition_2 hF.one_le_power hF.prime_residue_compatibility_2 hN hF.prime_power_condition
  let B : w.W.M.F := prime_power_fiber_scaling_finset_sum (Finset.range G.n ×ˢ Finset.univ) fun h_arg_3102 =>
    (lift_paired_indices (G.n - h_arg_3102.1) h_arg_3102.1 h_arg_3102.2).Y fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec h_arg_3102.1) (v h_arg_3102.1 o)
  have h_loc_13198 : w.galois_approximation_condition sc (G.chain_weight_family C 0) (G.split_augmented_family v 0 (G.indexed_integral_value v 0 0)) B := by
    have hr : 0 < G.n := hnpos
    exact ultrascale_depth_estimate w G C hr hF.scale_error_le_fourth_pow (Finset.range G.n ×ˢ Finset.univ) Prod.fst Prod.snd
      (fun i hi => (Finset.mem_range.1 (Finset.mem_product.1 hi).1))
      (fun i _ j _ h h' => Prod.ext h h') (fun j hj τ' => ⟨(j, τ'), by simp [hj], rfl, rfl⟩)
      (fun p => coordinate_lift_mul_vec p.1) (fun p => lift_paired_indices (G.n - p.1) p.1 p.2) hc hω
      (fun p o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (coordinate_lift_mul_vec p.1) (v p.1 o))
      (fun p hp => hu p.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1))
      (G.split_augmented_family v 0 (G.indexed_integral_value v 0 0))
      (fun p hp => by
        have hj := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        rw [G.indexed_value_restrict v hr le_rfl (by omega) hj.le]
        simp only [indexed_integral_value, if_neg (Nat.not_lt_zero _)]
        exact (hiv p.1 hj).symm)
      hF.parameter_pos_2 hF.share hF.residue_condition_2 hF.one_le_power hF.prime_residue_compatibility_2 hN hF.prime_power_condition
  let P : ℕ → w.W.M.F := fun h =>
    if h = 0 then B else if h = G.n then G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData else Q h
  let f := fun h => (w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • P h)
  have step : ∀ k < G.n, dist (f k) (f (k + 1)) ≤ g.β / sc.T := by
    intro k hk
    have hx : w.galois_approximation_condition sc (G.chain_weight_family C k) (G.split_augmented_family v k (w.conjugate_integer_family 1 (G.X k))) (P (k + 1)) := by
      have e1 : w.conjugate_integer_family 1 (G.X k) = G.indexed_integral_value v (k + 1) k := by
        unfold indexed_integral_value
        rw [if_pos (Nat.lt_succ_self k)]
      rw [e1]
      by_cases analytic_bound_of_normalizer_reduction : k + 1 = G.n
      · have hP : P (k + 1) = G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData := by
          simp only [P]
          rw [if_neg (Nat.succ_ne_zero k), if_pos analytic_bound_of_normalizer_reduction]
        rw [hP]
        have hk' : k = G.n - 1 := by omega
        subst hk'
        rw [analytic_bound_of_normalizer_reduction]
        exact affine_coordinate_relation
      · have hP : P (k + 1) = Q (k + 1) := by simp [P, analytic_bound_of_normalizer_reduction]
        rw [hP]
        exact h_loc_24803 k hk (k + 1) (by omega) le_rfl
    have hx' : w.galois_approximation_condition sc (G.chain_weight_family C k) (G.split_augmented_family v k (v k)) (P k) := by
      have e1 : v k = G.indexed_integral_value v k k := by simp [indexed_integral_value]
      rw [e1]
      by_cases matrix_comparison_of_local_data : k = 0
      · subst matrix_comparison_of_local_data
        have hP : P 0 = B := by simp [P]
        rw [hP]
        exact h_loc_13198
      · have hP : P k = Q k := by simp [P, matrix_comparison_of_local_data, show k ≠ G.n by omega]
        rw [hP]
        exact h_loc_24803 k hk k le_rfl (by omega)
    exact h_arg_3960 k hk (P (k + 1)) (P k) hx hx'
  have valuation_sub_le_of_successive_bounds := dist_le_range_sum_dist f G.n
  have hsum : ∑ i ∈ Finset.range G.n, dist (f i) (f (i + 1)) ≤ G.n * (g.β / sc.T) := by
    calc _ ≤ ∑ _i ∈ Finset.range G.n, g.β / sc.T := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
      _ = G.n * (g.β / sc.T) := by simp
  have h0 : f 0 = (w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • B) := by simp [f, P]
  have hn : f G.n = (w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • G.point_x_coord w (fun r τ' => (C.S r τ').concatenate_intervals) ExtendedLieSubalgebraData) := by
    simp [f, P, show G.n ≠ 0 by omega]
  show dist ((w.exists_alg_closed_valuation_extension p₀).exists_fixed_tripotent_of_idempotent (g.β.toNNReal • B)) _ ≤ _
  rw [← h0, ← hn, mul_div_assoc]
  exact valuation_sub_le_of_successive_bounds.trans hsum

end com_125.Field.IntegralBasisPrimeParameters
