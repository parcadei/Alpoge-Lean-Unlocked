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

def tagged_matrix_height {C : Type} (r : FinitelyGeneratedRelAlgClosedBase C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open FiniteMatrixSums in
theorem valuation_extension_multiplicativity {C C' : Type} {r : FinitelyGeneratedRelAlgClosedBase C Unit} {r' : FinitelyGeneratedRelAlgClosedBase C' Unit} {r₂ : FinitelyGeneratedRelAlgClosedBase (C × C') Unit}
    {c₀ : C} {h_loc_21981 : C'}
    (h₀ : r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ ⟨h_loc_21981, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ']
    [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    tagged_matrix_height r c₀ a v * tagged_matrix_height r' h_loc_21981 a' v' ≤
      tagged_matrix_height r₂ (c₀, h_loc_21981) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨Z⟩ := r₂.nonempty_monotone_subspace_pair
  have hK : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (b : κ → Tag C) w (b' : κ' → Tag C') w',
      prime_submodule_distance Z.M.toRelativeSubmoduleMeasure (int_102.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) (exists_pos_of_local_eval_bounds Z ⟨(), 0⟩ b w b' w') =
        (r.N (fun _ => ⟨(), 0⟩) b w : ℝ) * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ κ' _ _ b w b' w'
    rw [exists_pos_of_local_eval_bounds, specialized_block_action_eq]
    exact_mod_cast mul b w b' w'
  have hL : ∀ {κ' : Type} [Fintype κ'] (b' : κ' → Tag C') (w' : Matrix ρ' κ' ℚ),
      prime_submodule_distance Z.M.toRelativeSubmoduleMeasure (int_102.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩))
        (exists_pos_of_local_eval_bounds Z ⟨(), 0⟩ a v b' w' ⊓
          exists_pos_of_local_eval_bounds Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w') =
        tagged_matrix_height r c₀ a v * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ' _ b' w'
    have hT : Z.M.rel (exists_pos_of_local_eval_bounds Z ⟨(), 0⟩ a v b' w' ⊔
        exists_pos_of_local_eval_bounds Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w')
        (int_102.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) ≠ ∞ := by
      rw [local_evaluation_from_columns]; exact block_relative_measure_ne_top _ _ _ _
    rw [prime_submodule_distance_lattice_identity hT (product_power_le_eval_bound _ _ _ _ _ _) (product_power_le_eval_bound _ _ _ _ _ _) le_sup_left
      le_sup_right, local_evaluation_from_columns, hK, hK, hK, constant_family_norm_eq_card_mul r, h₀, tagged_matrix_height]
    ring
  have hd : exists_pos_of_local_eval_bounds Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨h_loc_21981, 0⟩)
      (1 : Matrix ρ' ρ' ℚ) =
      is_unit_of_specialized_block_matrix Z ⟨(), 0⟩ (fun _ : ρ × ρ' => ⟨(c₀, h_loc_21981), 0⟩)
        (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp [exists_pos_of_local_eval_bounds, Tag.mul, Matrix.one_kronecker_one]
  have h_loc_5274 := hK (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨h_loc_21981, 0⟩)
    (1 : Matrix ρ' ρ' ℚ)
  rw [hd, specialized_block_action_eq, constant_family_norm_eq_card_mul r, constant_family_norm_eq_card_mul r', h₀, h₀'] at h_loc_5274
  have h4 := prime_submodule_distance_inf_le (M := Z.M.toRelativeSubmoduleMeasure) (product_power_le_eval_bound Z ⟨(), 0⟩ a v a' v')
    (product_power_le_eval_bound Z ⟨(), 0⟩ a v (fun _ : ρ' => ⟨h_loc_21981, 0⟩) (1 : Matrix ρ' ρ' ℚ))
    (product_power_le_eval_bound Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) a' v')
    (product_power_le_eval_bound Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨h_loc_21981, 0⟩) 1)
    (by rw [local_eval_sup_eq_from_cols, local_eval_sup_eq_from_cols, local_evaluation_from_columns]; exact block_relative_measure_ne_top _ _ _ _)
  rw [hL, hL, local_eval_sup_eq_from_cols, local_eval_sup_eq_from_cols, hL, hd, exists_pos_of_local_eval_bounds, block_rank_inclusion_exclusion, h_loc_5274, constant_family_norm_eq_card_mul r', h₀'] at h4
  simp only [tagged_matrix_height, Fintype.card_prod, Nat.cast_mul] at h4 ⊢
  linarith

section powers
variable {F : Flat} (hF : F.finsupp_integer_weight_compatibility) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem tagged_matrix_transfer (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, Moc_101 (𝒜 σ)}
    {c₀ : C} {r : FinitelyGeneratedRelAlgClosedBase C Unit}, FiniteMatrixSums.FlatUltrafilterModel F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * tagged_matrix_height r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa [tagged_matrix_height] using W.tagged_matrix_rank_formula hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, hmul⟩ := W.exists_lift_product_submodule hF
    have hα := valuation_extension_multiplicativity W.gauge_eq_exp_sq_dist W.gauge_eq_exp_sq_dist hmul a v a v
    have h := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    rw [pow_succ', pow_mul, pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; exact hα) _)
      h0.le).trans (h.trans_eq ?_)
    rw [sq, ← NNReal.coe_mul, ← hmul]
    congr 3
    ext i <;> simp [Tag.mul, mul_add]

private theorem tagged_matrix_rank_bound {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, Moc_101 (𝒜 σ)} {c₀ : C}
    {r : FinitelyGeneratedRelAlgClosedBase C Unit} (W : FiniteMatrixSums.FlatUltrafilterModel F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    tagged_matrix_height r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  by_contra! hlt
  have hα := (NNReal.coe_nonneg _).trans_lt hlt
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (NNReal.coe_nonneg _) hα.le) ((div_lt_one hα).2 hlt)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).eventually
    (gt_mem_nhds h0)).exists
  simp only [Function.comp_apply, div_pow] at hk
  rw [div_lt_iff₀ (pow_pos hα _)] at hk
  linarith [tagged_matrix_transfer hF h0 h1 k W a v]
end powers

theorem filter_transfer_of_boundedness {F : Flat} (hF : F.finsupp_integer_weight_compatibility) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, Moc_101 (𝒜 σ)}
    (hu : transfer_filter_condition (𝒱 : Filter S) u)
    (hb : local_transfer_compatibility F (𝒱 : Filter S) u fun (_ : Unit) σ => Moc_101.finite_family_of_curried_bounds (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).Int_103) {r : FinitelyGeneratedRelAlgClosedBase C Unit}
    (hr : flat_valuation_transfer F (A := fun z : ℕ × S => 𝒜 z.2) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)) 1 (ideal_height_bound_of_extension u)
      (fun _ z => Moc_101.finite_family_of_curried_bounds (𝒜 z.2)) r) (hc : ∀ c, r.regular_function_pair_condition c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : FiniteMatrixSums.FlatUltrafilterModel F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  have hle := FiniteMatrixSums.rational_matrix_norm_bound r ⟨(), 0⟩ hc a v h0
  have key (l : ℝ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) :=
    tagged_matrix_rank_bound hF hl.1 hl.2 W (fun i => (⟨a i, c⟩ : Tag C)) v
  have hN := W.norm_const_shift hF (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
  generalize (r.N (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) (fun i => (⟨a i, 0⟩ : Tag C)) v : ℝ) = is_compatible_lie_extension
    at hN hle ⊢
  simp only [tagged_matrix_height, hN] at key
  rw [hN, FiniteMatrixSums.constant_family_norm_eq_card_mul, W.gauge_eq_exp_sq_dist, mul_one] at hle
  have hlim : Tendsto (fun l : ℝ => Real.exp (l * c) * is_compatible_lie_extension) (𝓝[>] 0) (𝓝 is_compatible_lie_extension) := by
    simpa using ((by fun_prop : Continuous fun l : ℝ => Real.exp (l * c) * is_compatible_lie_extension).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) key)
  linarith

end Ari_102.FiniteConfigurations
