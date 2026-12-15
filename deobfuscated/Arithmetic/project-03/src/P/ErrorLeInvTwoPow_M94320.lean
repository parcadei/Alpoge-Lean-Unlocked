module
public import P.UniformBasisBound_M24525
public import P.RamificationBoundSumEqFourMul_M59774
import all P.RamificationBoundSumEqFourMul_M59774

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

section Size
variable {G : ℕ → ℕ} (hG : Num_100 G) {i b g r m : ℕ}
include hG

private theorem error_le_inv_two_pow (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : r * m + 1 ≤ G^[i + 2] b :=
  hG.step_succ_le_step (hG.mat_101 hr hm)

private theorem pair_bound_le_iterate (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) : four_mul_succ_product_sub_one r m ≤ G^[i + 3] b :=
  hG.functional_sub_le_of_replacement (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i) (by norm_num)) (error_le_inv_two_pow hG hr hm))

private theorem parameter_bound_le_iterate (hm : m ≤ G^[i] b) : degree_cutoff_1 m ≤ G^[i + 4] b :=
  hG.lev_100 (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i) (x := 4) (by norm_num)) (hG.up hm (by omega)))
    (hG.exists_uniform_auxiliary_threshold (i := i + 1) (x := 2) (by norm_num))

private theorem genus_product_le_iterate (hg : g ≤ G^[i] b) (hm : m ≤ G^[i] b) : (8 * g - 8) * m ≤ G^[i + 4] b :=
  hG.mat_101 (eight_mul_genus_sub_eight_le_iterate hG hg) (hG.up hm (by omega))

private theorem triple_bound_le_iterate (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    ramification_genus_product_bound g r m ≤ G^[i + 6] b := by
  have h₃ : 3 * m + 2 ≤ G^[i + 4] b :=
    hG.lev_100 (hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i) (x := 3) (by norm_num)) (hG.up hm (by omega)))
      (hG.exists_uniform_auxiliary_threshold (i := i + 1) (x := 2) (by norm_num))
  have hp : (8 * g - 8) * m * (r * m + 1) ≤ G^[i + 5] b :=
    hG.mat_101 (genus_product_le_iterate hG hg hm) (hG.up (error_le_inv_two_pow hG hr hm) (by omega))
  exact hG.lev_100 (hG.up h₃ (by omega)) hp

private theorem four_mul_triple_bound_le_iterate (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b) :
    4 * ramification_genus_product_bound g r m ≤ G^[i + 7] b :=
  hG.mat_101 (hG.exists_uniform_auxiliary_threshold (i := i + 4) (by norm_num)) (triple_bound_le_iterate hG hg hr hm)

private theorem degree_le_iterate {Γ : Type} (hg : g ≤ G^[i] b) (hr : r ≤ G^[i] b) (hm : m ≤ G^[i] b)
    (t : indexed_lattice_family g Γ r m) : component_bound t ≤ G^[i + 7] b := by
  rcases t with _ | k | _ | _ | _ | ⟨j, l, e⟩
  · show 4 ≤ G^[i + 7] b
    exact hG.exists_uniform_auxiliary_threshold (i := i + 5) (by norm_num)
  · show k.1.1 ≤ G^[i + 7] b
    exact hG.up (exponent_le_sum_exponent_of_injective hG hg k.1) (by omega)
  · show 40 ≤ G^[i + 7] b
    exact hG.exists_uniform_auxiliary_threshold (i := i + 5) (by norm_num)
  · show four_mul_succ_product_sub_one r m ≤ G^[i + 7] b
    exact hG.up (pair_bound_le_iterate hG hr hm) (by omega)
  · show 4 * ramification_genus_product_bound g r m ≤ G^[i + 7] b
    exact four_mul_triple_bound_le_iterate hG hg hr hm
  · have he : e.1 + 1 ≤ G^[i + 4] b := (Nat.succ_le_of_lt e.2).trans (genus_product_le_iterate hG hg hm)
    fin_cases j
    · show degree_cutoff_1 m ≤ G^[i + 7] b
      exact hG.up (parameter_bound_le_iterate hG hm) (by omega)
    · show degree_cutoff_1 m + (e.1 + 1) * four_mul_succ_product_sub_one r m ≤ G^[i + 7] b
      exact hG.up (hG.lev_100 (hG.up (parameter_bound_le_iterate hG hm) (by omega))
        (hG.mat_101 he (hG.up (pair_bound_le_iterate hG hr hm) (by omega)))) (by omega)
    · show genus_ramification_bound g r m e.1 ≤ G^[i + 7] b
      exact hG.functional_sub_le_of_replacement (hG.functional_sub_le_of_replacement (four_mul_triple_bound_le_iterate hG hg hr hm))

private theorem card_family_le_iterate {Γ : Type} (hg : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm : m ≤ G^[i] b) : Nat.card (indexed_lattice_family g Γ r m) ≤ G^[i + 12] b := by
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 2] b := hG.card_fin_le_iterate (hG.exists_uniform_auxiliary_threshold (i := i) (by norm_num))
  have hr' : Nat.card (Fin r) ≤ G^[i + 4] b := hG.card_fin_le_iterate (hG.up hr (by omega))
  have hA : Nat.card (Γ × Fin 3) ≤ G^[i + 3] b := hG.card_prod_finset_le (hG.up hΓ (by omega)) h₃
  have hE : Nat.card (Fin ((8 * g - 8) * m)) ≤ G^[i + 4] b := hG.card_fin_le_iterate (genus_product_le_iterate hG hg hm)
  have hF : Nat.card (Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 6] b :=
    hG.card_prod_finset_le (hG.up h₃ (by omega)) (hG.card_prod_finset_le hr' hE)
  have hC : Nat.card (Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 7] b :=
    hG.card_sum_le_iterate (hG.up hr' (by omega)) hF
  have hU : Nat.card (Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 8] b :=
    hG.card_sum_le_iterate (hG.card_unit_le_iterate (i := i + 6)) hC
  have h₂ : Nat.card (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤ G^[i + 9] b :=
    hG.card_sum_le_iterate (hG.card_fin_le_iterate (hG.exists_uniform_auxiliary_threshold (i := i + 6) (by norm_num))) hU
  have hB : Nat.card (chart_finite_index g ⊕ Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m)) ≤
      G^[i + 11] b :=
    hG.card_sum_le_iterate (card_polynomial_index_le_1 hG hg) (hG.up h₂ (by omega))
  exact hG.card_sum_le_iterate (hG.up hA (by omega)) hB

end Size
theorem exists_filtered_rational_section_1 {G : ℕ → ℕ} (hG : Num_100 G) {i b g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ]
    (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) (hg' : g ≤ G^[i] b) (hΓ : Nat.card Γ ≤ G^[i] b) (hr : r ≤ G^[i] b)
    (hm' : m ≤ G^[i] b) :
    ∃ (FilteredRationalSection : Type) (_ : Fintype FilteredRationalSection) (wt : FilteredRationalSection → ℕ) (local_factor_pos : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → FilteredRationalSection)
      (weight_eq_four : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → FilteredRationalSection) (weight_infinity : ∀ j, wt (inf j) = 40)
      (β : PolynomialDegreeParameters ⟨g, hg, Γ, base, FilteredRationalSection, wt, local_factor_pos, sec, weight_eq_four, inf, weight_infinity⟩) (basis : chart_finite_index g → FilteredRationalSection)
      (weight_basis : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        WeightedBasisData.SeparatedBasisData ⟨⟨g, hg, Γ, base, FilteredRationalSection, wt, local_factor_pos, sec, weight_eq_four, inf, weight_infinity⟩, β, basis, weight_basis⟩ ∧
        WeightedBasisData.UniformBasisBound ⟨⟨g, hg, Γ, base, FilteredRationalSection, wt, local_factor_pos, sec, weight_eq_four, inf, weight_infinity⟩, β, basis, weight_basis⟩
          (G^[i + 30] b) := by
  classical
  let σ : ValuativeRankOneBounds := ⟨g, hg, Γ, base, indexed_lattice_family g Γ r m, component_bound, arithmetic_parameter_pos, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : PolynomialDegreeParameters σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := ramification_genus_product_bound g r m
      eta := .inr (.inr (.inr (.inl ())))
      index_succ := by change four_mul_succ_product_sub_one r m + 1 = _; unfold four_mul_succ_product_sub_one; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      eq_zero_of_weight_gt_bound := fun _ _ => rfl
      fifth_inclusion := fun i => .inr (.inr (.inr (.inr (.inl i))))
      pointwise_refl_eq := fun _ => rfl
      exceptional_index_injection := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      index_bound_eq := fun _ e => (ramification_bound_sum_eq_four_mul e.2).2 }
  have aux : ∀ l, β.exceptional_coordinate_triple l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  have size : WeightedBasisData.UniformBasisBound ⟨σ, β, fun i => .inr (.inl i), fun _ => rfl⟩ (G^[i + 30] b) :=
    ⟨⟨hG.up hg' (by omega), hG.up hΓ (by omega), hG.up (card_family_le_iterate hG hg' hΓ hr hm') (by omega),
        fun t => hG.up (degree_le_iterate hG hg' hr hm' t) (by omega)⟩,
      ⟨hG.up hr (by omega), hG.up hm' (by omega), hG.up (error_le_inv_two_pow hG hr hm') (by omega),
        hG.up (triple_bound_le_iterate hG hg' hr hm') (by omega)⟩⟩
  refine ⟨σ.FilteredRationalSection, σ.h_arg_9789, σ.wt, σ.local_factor_pos, σ.s, σ.weight_eq_four, σ.inf, σ.weight_infinity, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (ramification_bound_sum_eq_four_mul e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩, size⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

end w_arith.scalar_extension_condition_1
