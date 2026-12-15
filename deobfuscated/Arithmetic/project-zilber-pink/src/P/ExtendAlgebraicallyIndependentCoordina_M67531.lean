module

public import P.HomogeneousGradientEstimate_M96105
public import P.ExistsUniformValuationBoundOfIsAlgebra_M87757

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteAverages_2

def coordinate_stabilizer {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) :
    Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def coordinate_perm_hom {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) :
    coordinate_stabilizer T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (coordinate_stabilizer T).subtype

theorem permutation_preserves_configuration {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ∀ v, X v → X v)
    (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) :
    weighted_sum_on_count_fibre c T n τ (fun v k => e k v (z v (σ k))) = weighted_sum_on_count_fibre c T n τ z := by
  have hn (v) : lie_102 (c v) (fun k => e k v (z v (σ k))) = lie_102 (c v) (z v) :=
    (funext fun _ => disjoint_embedding_bound_congr fun k => by rw [hc]).trans (counts_comp_perm _ (z v) σ)
  by_cases h : ∀ v, lie_102 (c v) (z v) = τ v
  · rw [weighted_sum_on_count_fibre_eq c T fun v => (hn v).trans (h v), weighted_sum_on_count_fibre_eq c T h, exists_uniform_valuation_bound_of_is_algebraic, exists_uniform_valuation_bound_of_is_algebraic]
    simp only [hT]
    exact Equiv.prod_comp σ fun k => T fun v => z v k
  · rw [weighted_sum_eq_zero_of_count_ne c T h, weighted_sum_eq_zero_of_count_ne c T fun h' => h fun v => (hn v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} {j n : ℕ}
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

def matrix_index_permutation (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (matrix_family_index ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem theta_pair_index_equivariant (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : CMFieldProperties_1 I j)
    (v : real_matrix_index E) :
    matrix_index_permutation g (theta_pair_index_map s I E j r i ω v) = theta_pair_index_map s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem configuration_value_perm (g : Equiv.Perm (Fin (2 ^ j))) (z : real_matrix_index E → matrix_family_index ρ κ I j) :
    tendsto_centered_value_log s I E j (fun v => matrix_index_permutation g (z v)) = tendsto_centered_value_log s I E j z := by
  unfold tendsto_centered_value_log
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (MulAction.toPerm (β := CMFieldProperties_1 I j) g)]
  refine sum_congr rfl fun ω _ => ?_
  classical
  simp only [funext_iff, MulAction.toPerm_apply, ← theta_pair_index_equivariant, Equiv.apply_eq_iff_eq]

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    Equiv.Perm (Fin n → matrix_family_index ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => matrix_index_permutation (g k))

theorem move_mem_weight_stabilizer (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ coordinate_stabilizer (rational_configuration_weight_1 s I E j n τ) := fun x =>
  permutation_preserves_configuration σ (fun k _ => matrix_index_permutation (g k)) (fun k => configuration_value_perm (g k)) (fun _ _ _ => rfl) x

theorem extend_algebraically_independent_coordinates (b : Bool) {x x' : real_matrix_index E → Fin n → matrix_family_index ρ κ I j}
    (hx : rational_configuration_weight_1 s I E j n τ x ≠ 0) (hx' : rational_configuration_weight_1 s I E j n τ x' ≠ 0) :
    ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := exists_coordinate_factor_of_nonzero hx
  obtain ⟨r', i', ω', ho', rfl⟩ := exists_coordinate_factor_of_nonzero hx'
  obtain ⟨σ, hσ⟩ := exists_perm_of_counts_eq ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, funext fun k => ?_⟩
  have e := hσ k
  show matrix_index_permutation (g k) (theta_pair_index_map s I E j (r (σ k)) (i (σ k)) (ω (σ k)) (.inl b)) = _
  rw [theta_pair_index_equivariant, hg k]
  cases b <;> simp only [exists_common_coordinate_indexing, eval2_pderiv_sum_smul_map, theta_pair_index_map, Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;> rw [e]

omit [Fintype ρ] [Fintype κ] in
theorem coordinate_factor_injective {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties_1 I j}
    (h : eval2_pderiv_sum_smul_map s E r i ω (.inl false) = eval2_pderiv_sum_smul_map s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [eval2_pderiv_sum_smul_map, theta_pair_index_map, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => CMFieldProperties_1.scaled_pair_sum_bot (h' k).2⟩

omit [Fintype ρ] [Fintype κ] in
theorem coordinate_factor_data_injective {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties_1 I j}
    (h : eval2_pderiv_sum_smul_map s E r i ω (.inl true) = eval2_pderiv_sum_smul_map s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [eval2_pderiv_sum_smul_map, theta_pair_index_map, Prod.mk.injEq, Sum.inr.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => CMFieldProperties_1.scaled_pair_sum_bot (h' k).2⟩

theorem coordinate_weight_pos_1 (j : ℕ) : 0 < det_scaled_evaluations_eq_smul j := Real.sqrt_pos.2 (by positivity)

theorem planar_configuration_eq_axis (E : Finset ℝ) (j : ℕ) (L : ℝ) :
    planar_configuration E j L = axis_configuration (fun e : E => e * det_scaled_evaluations_eq_smul j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem bounded_configuration_weights (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (first_period_eq : 0 ≤ M)
    (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    BoundedPermutationWeights (rational_configuration_weight_1 s I E j n τ) (fun e : E => e * det_scaled_evaluations_eq_smul j) (M * det_scaled_evaluations_eq_smul j)
      (coordinate_stabilizer (rational_configuration_weight_1 s I E j n τ)) (coordinate_perm_hom _) := by
  have hw := (coordinate_weight_pos_1 j).le
  refine ⟨h, mul_nonneg first_period_eq hw, fun e => ⟨mul_nonneg (hM e e.2).1 hw,
    mul_le_mul_of_nonneg_right (hM e e.2).2 hw⟩, ?_, ?_, fun g => g.2, fun b x x' hx hx' => ?_⟩
  · intro x x' hx hx' ho e
    obtain ⟨r, i, ω, -, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_coordinate_factor_of_nonzero hx'
    obtain ⟨rfl, rfl⟩ := coordinate_factor_injective ho
    rfl
  · intro x x' hx hx' e e' hee he
    obtain ⟨r, i, ω, -, rfl⟩ := exists_coordinate_factor_of_nonzero hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_coordinate_factor_of_nonzero hx'
    have hle : (e : ℝ) ≤ e' := le_of_mul_le_mul_right hee (coordinate_weight_pos_1 j)
    funext k
    have h1 := congrFun he k
    simp only [eval2_pderiv_sum_smul_map, theta_pair_index_map, Prod.mk.injEq, Sum.inl.injEq] at h1 ⊢
    obtain ⟨hi, hl⟩ := h1
    rw [hi] at hl ⊢
    exact ⟨rfl, CMFieldProperties_1.scaled_pair_sum_congr (hmono _ hle) hl⟩
  · obtain ⟨σ, g, e⟩ := extend_algebraically_independent_coordinates b hx hx'
    exact ⟨⟨_, move_mem_weight_stabilizer σ g⟩, e⟩

end Ari_102.FiniteConfigurations.FiniteAverages_2
