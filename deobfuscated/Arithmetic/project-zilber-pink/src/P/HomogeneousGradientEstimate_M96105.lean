module

public import P.RationalConfigurationWeight_M66848
public import P.MemAndValuationLtOneOfSpecialization_M43243

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteAverages_2
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {j n : ℕ}
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem theta_pair_index_injective {r r' : ρ} {i i' : κ} {ω ω' : CMFieldProperties_1 I j}
    (h : theta_pair_index_map s I E j r i ω = theta_pair_index_map s I E j r' i' ω') :
    r = r' ∧ i = i' ∧ ω = ω' := by
  have h0 := congrFun h (.inl false)
  have h1 := congrFun h (.inl true)
  simp only [theta_pair_index_map, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h0 h1
  exact ⟨h1.1, h0.1, CMFieldProperties_1.scaled_pair_sum_bot h0.2⟩

theorem centered_value_theta_pair (r : ρ) (i : κ) (ω : CMFieldProperties_1 I j) :
    tendsto_centered_value_log s I E j (theta_pair_index_map s I E j r i ω) = s.v r i := by
  classical
  have key : ∀ r' i' ω', theta_pair_index_map s I E j r i ω = theta_pair_index_map s I E j r' i' ω' ↔
      r = r' ∧ i = i' ∧ ω = ω' :=
    fun _ _ _ => ⟨theta_pair_index_injective, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp [tendsto_centered_value_log, key, ite_and]

theorem exists_theta_index_of_nonzero_value {z : real_matrix_index E → matrix_family_index ρ κ I j} (h : tendsto_centered_value_log s I E j z ≠ 0) :
    ∃ r i ω, z = theta_pair_index_map s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ω, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨r, i, ω, by_contra fun hz => h (if_neg hz), fun e => h (by simp [e])⟩

theorem exponential_interval_indicator_integral : Integral (tendsto_centered_value_log s I E j) := by
  intro z
  by_cases h : tendsto_centered_value_log s I E j z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, rfl, -⟩ := exists_theta_index_of_nonzero_value h
  exact ⟨_, centered_value_theta_pair r i ω⟩

def exists_common_coordinate_indexing (r : ρ) (i : κ) : real_matrix_index E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

def eval2_pderiv_sum_smul_map (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → CMFieldProperties_1 I j)
    (v : real_matrix_index E) (k : Fin n) : matrix_family_index ρ κ I j :=
  theta_pair_index_map s I E j (r k) (i k) (ω k) v

structure ThetaIndexPattern (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (τ : real_matrix_index E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) :
    Prop where
  type : ∀ v, lie_102 (fun a => a) (fun k => exists_common_coordinate_indexing (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem coordinate_index_bound_reindex (ω : Fin n → CMFieldProperties_1 I j) (v : real_matrix_index E) :
    lie_102 (fun a => a.1) (eval2_pderiv_sum_smul_map s E r i ω v) = lie_102 (fun a => a) fun k => exists_common_coordinate_indexing (r k) (i k) v := by
  funext l
  exact disjoint_embedding_bound_congr fun k => by rcases v with (_ | _) | _ <;> exact Iff.rfl

theorem ThetaIndexPattern.configuration_weight_eq_prod (h : ThetaIndexPattern s τ r i) (ω : Fin n → CMFieldProperties_1 I j) :
    rational_configuration_weight_1 s I E j n τ (eval2_pderiv_sum_smul_map s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) :=
  (weighted_sum_on_count_fibre_eq _ _ fun v => (coordinate_index_bound_reindex ω v).trans (h.type v)).trans
    (prod_congr rfl fun k _ => centered_value_theta_pair _ _ _)

theorem ThetaIndexPattern.configuration_weight_ne_zero (h : ThetaIndexPattern s τ r i) (ω : Fin n → CMFieldProperties_1 I j) :
    rational_configuration_weight_1 s I E j n τ (eval2_pderiv_sum_smul_map s E r i ω) ≠ 0 := by
  rw [h.configuration_weight_eq_prod]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem exists_coordinate_factor_of_nonzero {z : real_matrix_index E → Fin n → matrix_family_index ρ κ I j} (h : rational_configuration_weight_1 s I E j n τ z ≠ 0) :
    ∃ r i ω, ThetaIndexPattern s τ r i ∧ z = eval2_pderiv_sum_smul_map s E r i ω := by
  choose r i ω hz wed_100 using fun k =>
    exists_theta_index_of_nonzero_value (prod_ne_zero_iff.1 (nonzero_of_weighted_fibre_sum_ne_zero h) k (mem_univ k))
  obtain rfl : z = eval2_pderiv_sum_smul_map s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (coordinate_index_bound_reindex ω v).symm.trans (counts_eq_of_weighted_sum_ne_zero h v), wed_100⟩, rfl⟩

theorem exists_theta_index_pattern (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → CMFieldProperties_1 I j), ThetaIndexPattern s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := exists_coordinate_factor_of_nonzero hz
  exact ⟨r, i, ω, ho⟩

theorem integral_configuration_weight : Integral (rational_configuration_weight_1 s I E j n τ) := by
  intro z
  by_cases h : rational_configuration_weight_1 s I E j n τ z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, ho, rfl⟩ := exists_coordinate_factor_of_nonzero h
  exact ⟨_, (ho.configuration_weight_eq_prod ω).trans (Int.cast_prod _ _).symm⟩

omit [Fintype ρ] [Fintype κ] in
theorem ThetaIndexPattern.homogeneous_gradient_estimate (h : ThetaIndexPattern s τ r i) : lie_102 (fun a => a) i = left_exponent_1 τ := by
  funext l
  exact (disjoint_embedding_bound_congr fun k => Sum.inl_injective.eq_iff.symm).trans (congrFun (h.type (.inl false)) _)

omit [Fintype ρ] [Fintype κ] in
theorem ThetaIndexPattern.row (h : ThetaIndexPattern s τ r i) : lie_102 (fun a => a) r = right_coordinate_count τ := by
  funext l
  exact (disjoint_embedding_bound_congr fun k => Sum.inr_injective.eq_iff.symm).trans (congrFun (h.type (.inl true)) _)

end Ari_102.FiniteConfigurations.FiniteAverages_2
