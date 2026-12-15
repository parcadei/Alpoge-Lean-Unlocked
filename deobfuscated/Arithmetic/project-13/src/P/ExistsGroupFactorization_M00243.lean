module

public import P.DifferenceEqSumSelfPairings_M21843
public import P.ScaleThresholdNonneg_M52437

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace Ari_102

variable {N : Type} [SizedAtLeastTwo N] {Q : configuration_space N → Prop} {J f : prime_measure_space_type N} {Δ : ℕ → prime_measure_space_type N}
  {ρ κ ρ' κ' : Type}

namespace DerivationEmbeddingInvariance
def exists_group_factorization [DecidableEq ρ] (s : DerivationEmbeddingInvariance N ρ κ) (φ : ℝ) : DerivationEmbeddingInvariance N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => configuration_space.exists_bounded_local_ideal_expansion, Sum.elim s.β fun _ => -φ⟩
def exists_rescaled_parameter_bounds (x : configuration_space N) (β : ℝ) (x' : configuration_space N) (β' : ℝ) : DerivationEmbeddingInvariance N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

theorem normalized_gap_basis_of_theta_relations [DecidableEq ρ] {s : DerivationEmbeddingInvariance N ρ κ} (hz : Q configuration_space.exists_bounded_local_ideal_expansion) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.exists_group_factorization φ).theta_value_entry_nonvanishing Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [exists_group_factorization, one_apply]⟩⟩
theorem normalized_gap_basis_of_configurations {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (exists_rescaled_parameter_bounds x β x' β').theta_value_entry_nonvanishing Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
theorem normalized_gap_basis_of_forall [DecidableEq ρ] {x : ρ → configuration_space N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (exists_rational_shift_diagonal x β).theta_value_entry_nonvanishing Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [exists_rational_shift_diagonal, one_apply]⟩⟩
theorem theta_value_entry_nonvanishing.pol_100 [DecidableEq ρ] [DecidableEq ρ'] {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'} (h : s.theta_value_entry_nonvanishing Q)
    (h' : s'.theta_value_entry_nonvanishing Q) : (s.pol_100 s').theta_value_entry_nonvanishing Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [DerivationEmbeddingInvariance.pol_100, bal_100, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [DerivationEmbeddingInvariance.pol_100, bal_100, hi]⟩
theorem theta_value_entry_nonvanishing.bal_100 [DecidableEq ρ] [DecidableEq ρ'] {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'} (h : s.theta_value_entry_nonvanishing Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.bal_100 u s').theta_value_entry_nonvanishing Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [DerivationEmbeddingInvariance.bal_100, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [DerivationEmbeddingInvariance.bal_100, hi, hi']⟩
end DerivationEmbeddingInvariance

namespace EquivariantRadialContraction
variable (h : EquivariantRadialContraction Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem normalized_gap_basis_reindex_1 {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'} (hs : s.theta_value_entry_nonvanishing Q) (hs' : s'.theta_value_entry_nonvanishing Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (wed_100 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  refine h.mono s s' (complexity_select_option ℤ e) (complexity_select_option ℤ e.symm) (complexity_select_option ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [selection_matrix_mul_1, e.symm_comp_self, selection_complexity_id]
  · rw [selection_matrix_mul_1, e.self_comp_symm, selection_complexity_id]
  · classical
    ext j i
    simp [mul_apply, complexity_select_option, wed_100]
  · obtain rfl : i = c i' := by simpa [complexity_select_option] using hq
    exact ⟨(hx i').symm, hβ i'⟩

theorem reindex_coordinate_data {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'} (hs : s.theta_value_entry_nonvanishing Q) (hs' : s'.theta_value_entry_nonvanishing Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (wed_100 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.normalized_gap_basis_reindex_1 hs hs' e c wed_100 hx fun i => (hβ i).le)
    (h.normalized_gap_basis_reindex_1 hs' hs e.symm c.symm (by simp [wed_100]) (by simp [hx]) (by simp [hβ]))

theorem translate_difference_eq {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β') = f (DerivationEmbeddingInvariance.exi_114 x x' (β' - β)) + β := by
  have e := h.raise (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x 0 x' (β' - β)) β (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.reweight_theta_relations]
  congr 2
  funext b
  cases b <;> simp

theorem rescaled_parameter_symmetry {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β') = f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x' β' x β) :=
  h.reindex_coordinate_data (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx' hx _ _) (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem value_duplicate_eq {x : configuration_space N} (hx : Q x) (β : ℝ) : f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x β) = β := by
  have e := h.diag (fun _ : Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ : Unit => hx) fun _ => β
  have ht := DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.normalized_gap_basis_reindex_1 hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.normalized_gap_basis_reindex_1 ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

theorem gap_basis_exchange_le {s : DerivationEmbeddingInvariance N ρ κ} (hs : s.theta_value_entry_nonvanishing Q) [DecidableEq κ] (i : κ) {x' : configuration_space N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (s.x i) (s.β i) x' β') := by
  let a : DerivationEmbeddingInvariance N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax : ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha : a.theta_value_entry_nonvanishing Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d : DerivationEmbeddingInvariance N Unit Unit := DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ => s.x i) fun _ => s.β i
  have hd : d.theta_value_entry_nonvanishing Q := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hs.1 i) _
  have ht := DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations (hs.1 i) hx' (s.β i) β'
  have hb : (d.bal_100 (fromCols 0 1) a).theta_value_entry_nonvanishing Q :=
    hd.bal_100 hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁ : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.normalized_gap_basis_reindex_1 ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.exi_200 d (fromCols 0 1) a hd ha hb
  have h₃ : f (d.bal_100 (fromCols 0 1) a) ≤ f ((DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (s.x i) (s.β i) x' β').pol_100 s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.pol_100 hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, d, a, DerivationEmbeddingInvariance.exists_rational_shift_diagonal, mul_apply, one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, d, a, DerivationEmbeddingInvariance.exists_rational_shift_diagonal, one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith

theorem rescaled_parameter_error {s : DerivationEmbeddingInvariance N ρ κ} (hs : s.theta_value_entry_nonvanishing Q) {x' : κ → configuration_space N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have key : ∀ A : Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA : (⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ : DerivationEmbeddingInvariance N ρ κ).theta_value_entry_nonvanishing Q :=
        ⟨fun k => by by_cases hk : k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.gap_basis_exchange_le hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ

theorem le_factorized_value {s : DerivationEmbeddingInvariance N ρ κ} (hz : Q configuration_space.exists_bounded_local_ideal_expansion) (hs : s.theta_value_entry_nonvanishing Q) (φ : ℝ) : f s ≤ f (s.exists_group_factorization φ) :=
  h.normalized_gap_basis_reindex_1 (DerivationEmbeddingInvariance.normalized_gap_basis_of_theta_relations hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end EquivariantRadialContraction

section Model
variable [DecidableEq N] (hQ : ConfigurationCone Q)
include hQ

theorem ConfigurationCone.bound_of_finite_agreement (hp : ∀ I x x' ϑ, Q x → Q x' → configuration_space.agree_on_finset I x x' →
      f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) ≤ ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ) {x : configuration_space N} (hx : Q x) (ϑ : ℝ) :
    f (DerivationEmbeddingInvariance.exi_114 x configuration_space.exists_bounded_local_ideal_expansion ϑ) - ϑ ≤ scale_threshold_1 x.norm ϑ ∧
      f (DerivationEmbeddingInvariance.exi_114 configuration_space.exists_bounded_local_ideal_expansion x ϑ) - ϑ ≤ scale_threshold_1 x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e : configuration_space.configuration_dist I configuration_space.exists_bounded_local_ideal_expansion x = configuration_space.configuration_dist I x configuration_space.exists_bounded_local_ideal_expansion := by simp only [configuration_space.configuration_dist, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.filtration_agrees_on_finset
  have h₂ := hp I _ x ϑ hQ.zero hx hI.filtration_agrees_on_finset.symm
  rw [e] at h₂
  rw [hI.configuration_dist_zero] at h₁ h₂
  constructor <;> linarith

variable (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f)
include h hf
omit hQ in
theorem DominatedFunctional.gaussian_pair_bound (I : Finset N) (x x' : configuration_space N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : configuration_space.agree_on_finset I x x') :
    f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) ≤ ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ :=
  (hf.le _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le

theorem DominatedFunctional.bound_of_finite_agreement {x : configuration_space N} (hx : Q x) (ϑ : ℝ) :
    f (DerivationEmbeddingInvariance.exi_114 x configuration_space.exists_bounded_local_ideal_expansion ϑ) - ϑ ≤ scale_threshold_1 x.norm ϑ ∧
      f (DerivationEmbeddingInvariance.exi_114 configuration_space.exists_bounded_local_ideal_expansion x ϑ) - ϑ ≤ scale_threshold_1 x.norm ϑ := hQ.bound_of_finite_agreement (hf.gaussian_pair_bound h) hx ϑ

theorem DominatedFunctional.tendsto_factorization_value [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance N ρ κ} (hs : s.theta_value_entry_nonvanishing Q) :
    Tendsto (fun φ => f (s.exists_group_factorization φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs' : s.theta_value_entry_nonvanishing Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d : DerivationEmbeddingInvariance N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd : d.theta_value_entry_nonvanishing Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁ : f d ≤ f s := hf.exists_bihomogeneous_coordinates.normalized_gap_basis_reindex_1 hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂ : ∀ φ, f (s.exists_group_factorization φ) ≤ f s + ∑ j, scale_threshold_1 (s.x (c j)).norm (s.β (c j) + φ) := fun φ => by
    refine (hf.exists_bihomogeneous_coordinates.rescaled_parameter_error hd (DerivationEmbeddingInvariance.normalized_gap_basis_of_theta_relations hQ.zero hs.1 φ).1 (s.exists_group_factorization φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, DerivationEmbeddingInvariance.exists_group_factorization, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.exists_bihomogeneous_coordinates.value_duplicate_eq (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.bound_of_finite_agreement hQ h (hs.1 (c j)) (s.β (c j) + φ)).2
    rw [hf.exists_bihomogeneous_coordinates.rescaled_parameter_symmetry (hs.1 _) hQ.zero, hf.exists_bihomogeneous_coordinates.translate_difference_eq hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.exists_bihomogeneous_coordinates.le_factorized_value hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (tendsto_scale_threshold (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model

end Ari_102
