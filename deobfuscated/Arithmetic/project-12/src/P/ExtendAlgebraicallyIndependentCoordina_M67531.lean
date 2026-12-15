module

public import P.HomogeneousGradientEstimate_M96105
public import P.ExistsUniformValuationBoundOfIsAlgebra_M87757

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteAverages_2

def coordinate_stabilizer {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def coordinate_perm_hom {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : coordinate_stabilizer T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (coordinate_stabilizer T).subtype

theorem permutation_preserves_configuration {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : weighted_sum_on_count_fibre c T n τ (fun v k => e k v (z v (σ k))) = weighted_sum_on_count_fibre c T n τ z := by
  have h_loc_20465 (v : V) : lie_102 (c v) (fun k => e k v (z v (σ k))) = lie_102 (c v) (z v) := by
    rw [← counts_comp_perm (c v) (z v) σ]
    exact funext fun _ => disjoint_embedding_bound_congr fun k => by rw [hc]
  by_cases h : ∀ v, lie_102 (c v) (z v) = τ v
  · rw [weighted_sum_on_count_fibre_eq _ _ h, weighted_sum_on_count_fibre_eq _ _ fun v => (h_loc_20465 v).trans (h v), exists_uniform_valuation_bound_of_is_algebraic, exists_uniform_valuation_bound_of_is_algebraic,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [weighted_sum_eq_zero_of_count_ne _ _ h, weighted_sum_eq_zero_of_count_ne _ _ fun h' => h fun v => (h_loc_20465 v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {j n : ℕ}
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

def matrix_index_permutation (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (matrix_family_index ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem theta_pair_index_equivariant (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : CMFieldProperties_1 I j) (v : real_matrix_index E) :
    matrix_index_permutation g (theta_pair_index_map s I E j r i ω v) = theta_pair_index_map s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem configuration_value_perm (g : Equiv.Perm (Fin (2 ^ j))) (z : real_matrix_index E → matrix_family_index ρ κ I j) :
    tendsto_centered_value_log s I E j (fun v => matrix_index_permutation g (z v)) = tendsto_centered_value_log s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = theta_pair_index_map s I E j r i ω ↔ (fun v => matrix_index_permutation g (z v)) = theta_pair_index_map s I E j r i (g • ω) := by
    simp only [funext_iff, ← theta_pair_index_equivariant, Equiv.apply_eq_iff_eq]
  by_cases hz : z = theta_pair_index_map s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → matrix_family_index ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => matrix_index_permutation (g k))

theorem move_mem_weight_stabilizer (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ coordinate_stabilizer (rational_configuration_weight_1 s I E j n τ) :=
  permutation_preserves_configuration σ (fun k _ => matrix_index_permutation (g k)) (fun k => configuration_value_perm (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem coordinate_factor_reindex (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → CMFieldProperties_1 I j) (v : real_matrix_index E) : move σ g (eval2_pderiv_sum_smul_map s E r i ω v) =
      eval2_pderiv_sum_smul_map s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => theta_pair_index_equivariant ..

theorem extend_algebraically_independent_coordinates (b : Bool) {x x' : real_matrix_index E → Fin n → matrix_family_index ρ κ I j} (hx : rational_configuration_weight_1 s I E j n τ x ≠ 0)
    (hx' : rational_configuration_weight_1 s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := exists_coordinate_factor_of_nonzero hx
  obtain ⟨r', i', ω', ho', rfl⟩ := exists_coordinate_factor_of_nonzero hx'
  obtain ⟨σ, hσ⟩ := exists_perm_of_counts_eq ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (coordinate_factor_reindex ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [exists_common_coordinate_indexing] at hk <;> simp only [eval2_pderiv_sum_smul_map, theta_pair_index_map, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem coordinate_factor_injective {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties_1 I j}
    (h : eval2_pderiv_sum_smul_map s E r i ω (.inl false) = eval2_pderiv_sum_smul_map s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  simp only [funext_iff, eval2_pderiv_sum_smul_map, theta_pair_index_map, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => CMFieldProperties_1.scaled_pair_sum_bot (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem coordinate_factor_data_injective {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties_1 I j}
    (h : eval2_pderiv_sum_smul_map s E r i ω (.inl true) = eval2_pderiv_sum_smul_map s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  simp only [funext_iff, eval2_pderiv_sum_smul_map, theta_pair_index_map, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => CMFieldProperties_1.scaled_pair_sum_bot (funext (h k).2)⟩

theorem coordinate_weight_pos_1 (j : ℕ) : 0 < det_scaled_evaluations_eq_smul j := Real.sqrt_pos.2 (by positivity)

theorem planar_configuration_eq_axis (E : Finset ℝ) (j : ℕ) (L : ℝ) : planar_configuration E j L = axis_configuration (fun e : E => e * det_scaled_evaluations_eq_smul j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem bounded_configuration_weights (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (first_period_eq : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : rational_configuration_weight_1 s I E j n τ ≠ 0) : BoundedPermutationWeights (rational_configuration_weight_1 s I E j n τ) (fun e : E => e * det_scaled_evaluations_eq_smul j) (M * det_scaled_evaluations_eq_smul j)
      (coordinate_stabilizer (rational_configuration_weight_1 s I E j n τ)) (coordinate_perm_hom _) where
  ne := h
  scale_y_nonneg_1 := mul_nonneg first_period_eq (coordinate_weight_pos_1 j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (coordinate_weight_pos_1 j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (coordinate_weight_pos_1 j).le⟩
  square_corner_bounds_reindex x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_coordinate_factor_of_nonzero hx'
    obtain ⟨rfl, rfl⟩ := coordinate_factor_injective ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_coordinate_factor_of_nonzero hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [eval2_pderiv_sum_smul_map, theta_pair_index_map, ← hi]
    rw [CMFieldProperties_1.scaled_pair_sum_congr (hmono _ (le_of_mul_le_mul_right hee (coordinate_weight_pos_1 j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := extend_algebraically_independent_coordinates b hx hx'
    ⟨⟨_, move_mem_weight_stabilizer σ g⟩, hg⟩

end Ari_102.FiniteConfigurations.FiniteAverages_2
