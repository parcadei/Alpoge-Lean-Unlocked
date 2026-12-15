module

public import P.BinaryLatticeIntegralEstimate_M03856
public import P.ExistsUniformEventualBound_M92021
public import P.NonemptyMonotoneSubspacePair_M65924
import P.IsUnitOfSpecializedBlockMatrix_M20905
import P.FlatUltrafilterModel_M93518

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

def tagged_matrix_height {C : Type} (r : FinitelyGeneratedRelAlgClosedBase C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open FiniteMatrixSums in
theorem valuation_extension_multiplicativity {C C' : Type} {r : FinitelyGeneratedRelAlgClosedBase C Unit} {r' : FinitelyGeneratedRelAlgClosedBase C' Unit} {r₂ : FinitelyGeneratedRelAlgClosedBase (C × C') Unit} {c₀ : C} {h_loc_21981 : C'}
    (h₀ : r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ ⟨h_loc_21981, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    tagged_matrix_height r c₀ a v * tagged_matrix_height r' h_loc_21981 a' v' ≤ tagged_matrix_height r₂ (c₀, h_loc_21981) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨ω⟩ := r₂.nonempty_monotone_subspace_pair
  let e : ρ → Tag C := fun _ => ⟨c₀, 0⟩
  let e' : ρ' → Tag C' := fun _ => ⟨h_loc_21981, 0⟩
  let k : Tag Unit := ⟨(), 0⟩
  have he : (r.N (fun _ : ρ => k) e 1 : ℝ) = Fintype.card ρ := by rw [constant_family_norm_eq_card_mul, h₀, mul_one]
  have lie_bracket_eq_zero_of_ne : (r'.N (fun _ : ρ' => k) e' 1 : ℝ) = Fintype.card ρ' := by rw [constant_family_norm_eq_card_mul, h₀', mul_one]
  have len {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : prime_submodule_distance ω.M.toRelativeSubmoduleMeasure (.pow (ρ × ρ') (ω.K k)) (exists_pos_of_local_eval_bounds ω k a v a' v') =
        r.N (fun _ => k) a v * r'.N (fun _ => k) a' v' := by
    rw [exists_pos_of_local_eval_bounds, specialized_block_action_eq, mul, NNReal.coe_mul]
  have fin {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : ω.M.rel (exists_pos_of_local_eval_bounds ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    block_relative_measure_ne_top ω k _ _
  have meet {ι' : Type} [Fintype ι'] (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
      prime_submodule_distance ω.M.toRelativeSubmoduleMeasure (.pow (ρ × ρ') (ω.K k)) (exists_pos_of_local_eval_bounds ω k a v a' v' ⊓ exists_pos_of_local_eval_bounds ω k e 1 a' v') =
        tagged_matrix_height r c₀ a v * r'.N (fun _ => k) a' v' := by
    rw [prime_submodule_distance_lattice_identity (T := exists_pos_of_local_eval_bounds ω k a v a' v' ⊔ exists_pos_of_local_eval_bounds ω k e 1 a' v') (by rw [local_evaluation_from_columns]; exact fin _ _ _ _)
      (product_power_le_eval_bound ..) (product_power_le_eval_bound ..) le_sup_left le_sup_right, local_evaluation_from_columns, len, len, len, he, tagged_matrix_height]
    ring
  have four := prime_submodule_distance_inf_le (product_power_le_eval_bound ω k a v a' v') (product_power_le_eval_bound ω k a v e' 1) (product_power_le_eval_bound ω k e 1 a' v')
    (product_power_le_eval_bound ω k e 1 e' 1) (by rw [local_eval_sup_eq_from_cols, local_eval_sup_eq_from_cols, local_evaluation_from_columns]; exact fin _ _ _ _)
  rw [local_eval_sup_eq_from_cols, local_eval_sup_eq_from_cols, meet, meet, meet, lie_bracket_eq_zero_of_ne] at four
  have unit : exists_pos_of_local_eval_bounds (σ := ρ) (σ' := ρ') ω k e 1 e' 1 =
      is_unit_of_specialized_block_matrix ω k (fun _ : ρ × ρ' => ⟨(c₀, h_loc_21981), 0⟩) (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp only [exists_pos_of_local_eval_bounds, e, e', Tag.mul, add_zero, Matrix.one_kronecker_one]
  have h_loc_15418 := len e 1 e' 1
  rw [unit, specialized_block_action_eq, he, lie_bracket_eq_zero_of_ne] at h_loc_15418
  rw [unit, exists_pos_of_local_eval_bounds, block_rank_inclusion_exclusion, h_loc_15418] at four
  rw [tagged_matrix_height.eq_1 r', tagged_matrix_height.eq_1 r₂, Fintype.card_prod, Nat.cast_mul]
  linarith

section powers
variable {F : Flat} (hF : F.finsupp_integer_weight_compatibility) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem tagged_matrix_transfer (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, Moc_101 (𝒜 σ)}
    {c₀ : C} {r : FinitelyGeneratedRelAlgClosedBase C Unit}, FiniteMatrixSums.FlatUltrafilterModel F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * tagged_matrix_height r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero, pow_one, tagged_matrix_height] using W.tagged_matrix_rank_formula hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, mul⟩ := W.exists_lift_product_submodule hF
    have square := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have rescale_measure_family := mul (fun i => ⟨(a i).c, l * (a i).h⟩) v (fun i => ⟨(a i).c, l * (a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at rescale_measure_family
    simp only [Tag.mul] at square
    rw [rescale_measure_family, NNReal.coe_mul, ← sq] at square
    have configuration_mem_of_cases := valuation_extension_multiplicativity W.gauge_eq_exp_sq_dist W.gauge_eq_exp_sq_dist mul a v a v
    rw [pow_succ' 2, pow_mul, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]

private theorem tagged_matrix_rank_bound {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, Moc_101 (𝒜 σ)} {c₀ : C}
    {r : FinitelyGeneratedRelAlgClosedBase C Unit} (W : FiniteMatrixSums.FlatUltrafilterModel F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    tagged_matrix_height r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  set N : ℝ := ↑(r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v)
  have hN : 0 ≤ N := NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα := hN.trans_lt hlt
  have small : Tendsto (fun k : ℕ => (N / tagged_matrix_height r c₀ a v) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hα _)]
  exact tagged_matrix_transfer hF h0 h1 k W a v
end powers

theorem filter_transfer_of_boundedness {F : Flat} (hF : F.finsupp_integer_weight_compatibility) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, Moc_101 (𝒜 σ)} (hu : transfer_filter_condition (𝒱 : Filter S) u)
    (hb : local_transfer_compatibility F (𝒱 : Filter S) u fun (_ : Unit) σ => Moc_101.finite_family_of_curried_bounds (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).Int_103) {r : FinitelyGeneratedRelAlgClosedBase C Unit}
    (hr : flat_valuation_transfer F (A := fun z : ℕ × S => 𝒜 z.2) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)) 1 (ideal_height_bound_of_extension u)
      (fun _ z => Moc_101.finite_family_of_curried_bounds (𝒜 z.2)) r) (hc : ∀ c, r.regular_function_pair_condition c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : FiniteMatrixSums.FlatUltrafilterModel F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h := FiniteMatrixSums.rational_matrix_norm_bound r ⟨(), 0⟩ hc a v h0
    rw [W.norm_const_shift hF _ a v c, FiniteMatrixSums.constant_family_norm_eq_card_mul, W.gauge_eq_exp_sq_dist] at h
    linarith
  ·
    have bound : tagged_matrix_height r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
      have cont : Continuous fun l : ℝ => Real.exp (l * c) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
        fun_prop
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, Real.exp_zero, one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (tagged_matrix_rank_bound hF hl.1 hl.2 W _ v).trans_eq (W.norm_const_shift hF _ a v (l * c))
    rw [tagged_matrix_height, W.norm_const_shift hF _ a v c] at bound
    linarith

end Ari_102.FiniteConfigurations
