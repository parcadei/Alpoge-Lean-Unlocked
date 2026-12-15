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

private def extend_even_theta_relations (s : DerivationEmbeddingInvariance N ρ κ) (i : κ) (x' : configuration_space N) (β' : ℝ) : DerivationEmbeddingInvariance N ρ (κ ⊕ Unit) :=
  ⟨fromCols s.v (of fun j _ => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩

theorem normalized_gap_basis_of_theta_relations [DecidableEq ρ] {s : DerivationEmbeddingInvariance N ρ κ} (hz : Q configuration_space.exists_bounded_local_ideal_expansion) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.exists_group_factorization φ).theta_value_entry_nonvanishing Q :=
  ⟨fun i => Sum.rec hx (fun _ => hz) i, fun j => ⟨.inr j, fun j' => by simp [exists_group_factorization, Matrix.one_apply]⟩⟩
theorem normalized_gap_basis_of_configurations {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (exists_rescaled_parameter_bounds x β x' β').theta_value_entry_nonvanishing Q :=
  ⟨fun b => by cases b <;> simp [exists_rescaled_parameter_bounds, hx, hx'], fun _ => ⟨false, fun _ => by simp [exists_rescaled_parameter_bounds]⟩⟩
private theorem normalized_gap_basis_of_mem {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (exi_114 x x' ϑ).theta_value_entry_nonvanishing Q :=
  ⟨fun b => by cases b <;> simp [exi_114, hx, hx'], fun _ => ⟨false, fun _ => by simp [exi_114]⟩⟩
theorem normalized_gap_basis_of_forall [DecidableEq ρ] {x : ρ → configuration_space N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (exists_rational_shift_diagonal x β).theta_value_entry_nonvanishing Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [exists_rational_shift_diagonal, Matrix.one_apply]⟩⟩
theorem theta_value_entry_nonvanishing.bal_100 [DecidableEq ρ] [DecidableEq ρ'] {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'} (h : s.theta_value_entry_nonvanishing Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.bal_100 u s').theta_value_entry_nonvanishing Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact Sum.rec h.1 h' i
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := h.2 j
      exact ⟨.inl i, fun j' => by rcases j' with j' | j' <;> simp [DerivationEmbeddingInvariance.bal_100, hi]⟩
    · obtain ⟨i, hi, hu0⟩ := hu j
      exact ⟨.inr i, fun j' => by rcases j' with j' | j' <;> simp [DerivationEmbeddingInvariance.bal_100, hi, hu0]⟩
theorem theta_value_entry_nonvanishing.pol_100 [DecidableEq ρ] [DecidableEq ρ'] {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'} (h : s.theta_value_entry_nonvanishing Q)
    (h' : s'.theta_value_entry_nonvanishing Q) : (s.pol_100 s').theta_value_entry_nonvanishing Q :=
  h.bal_100 h'.1 fun j => let ⟨i, hi⟩ := h'.2 j; ⟨i, hi, fun _ => rfl⟩
end DerivationEmbeddingInvariance

namespace EquivariantRadialContraction
variable (h : EquivariantRadialContraction Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem normalized_gap_basis_reindex_1 {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'} (hs : s.theta_value_entry_nonvanishing Q) (hs' : s'.theta_value_entry_nonvanishing Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (wed_100 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  classical
  refine h.mono s s' ((1 : Matrix ρ ρ ℤ).submatrix e (Equiv.refl ρ))
    ((1 : Matrix ρ ρ ℤ).submatrix (Equiv.refl ρ) e) (of fun k i => if c i = k then 1 else 0) hs hs'
        ?_ ?_ ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]; exact Matrix.submatrix_one_equiv _
  · ext j i; simp [Matrix.mul_apply, Matrix.one_apply, wed_100]
  · intro k i hq
    obtain rfl : c i = k := by by_contra eva_108; simp [eva_108] at hq
    exact ⟨(hx i).symm, hβ i⟩

theorem reindex_coordinate_data {s : DerivationEmbeddingInvariance N ρ κ} {s' : DerivationEmbeddingInvariance N ρ' κ'} (hs : s.theta_value_entry_nonvanishing Q) (hs' : s'.theta_value_entry_nonvanishing Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (wed_100 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.normalized_gap_basis_reindex_1 hs hs' e c wed_100 hx fun i => (hβ i).le)
    (h.normalized_gap_basis_reindex_1 hs' hs e.symm c.symm (fun j i => by simpa using (wed_100 (e.symm j) (c.symm i)).symm)
      (fun i => by simpa using (hx (c.symm i)).symm) fun i => by simpa using (hβ (c.symm i)).ge)

theorem translate_difference_eq {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β') = f (DerivationEmbeddingInvariance.exi_114 x x' (β' - β)) + β := by
  have e : DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β' = (DerivationEmbeddingInvariance.exi_114 x x' (β' - β)).reweight_theta_relations fun i => (DerivationEmbeddingInvariance.exi_114 x x' (β' - β)).β i
      + β := by
    simp only [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.exi_114, DerivationEmbeddingInvariance.reweight_theta_relations]
    congr 1
    funext b
    cases b <;> simp
  rw [e, h.raise _ β (DerivationEmbeddingInvariance.normalized_gap_basis_of_mem hx hx' _)]
  simp

theorem rescaled_parameter_symmetry {x x' : configuration_space N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x' β') = f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x' β' x β) :=
  h.reindex_coordinate_data (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx' hx β' β) (DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx' β β') (Equiv.refl Unit)
    (Function.Involutive.toPerm _ Bool.not_not) (fun _ _ => rfl) (fun b => by cases b <;> rfl)
    fun b => by cases b <;> rfl

theorem value_duplicate_eq {x : configuration_space N} (hx : Q x) (β : ℝ) : f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds x β x β) = β := by
  have hd : (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : Unit => x) fun _ => β).theta_value_entry_nonvanishing Q := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hx) _
  have ht := DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations hx hx β β
  have h_loc_17015 : f (DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ : Unit => x) fun _ => β) = β := by rw [h.diag _ _ fun _ => hx]; simp
  refine (le_antisymm ?_ ?_).trans h_loc_17015
  · exact h.normalized_gap_basis_reindex_1 hd ht (Equiv.refl Unit) (fun _ => ()) (fun _ _ => by simp [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.exists_rational_shift_diagonal])
      (fun _ => by simp [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.exists_rational_shift_diagonal]) fun _ => by simp [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.exists_rational_shift_diagonal]
  · exact h.normalized_gap_basis_reindex_1 ht hd (Equiv.refl Unit) (fun _ => false) (fun _ _ => by simp [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.exists_rational_shift_diagonal])
      (fun _ => by simp [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.exists_rational_shift_diagonal]) fun _ => by simp [DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.exists_rational_shift_diagonal]

theorem gap_basis_exchange_le {s : DerivationEmbeddingInvariance N ρ κ} (hs : s.theta_value_entry_nonvanishing Q) [DecidableEq κ] (i : κ) {x' : configuration_space N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (s.x i) (s.β i) x' β') := by
  have hS : (s.extend_even_theta_relations i x' β').theta_value_entry_nonvanishing Q :=
    ⟨fun c => Sum.rec hs.1 (fun _ => hx') c, fun j =>
      let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [DerivationEmbeddingInvariance.extend_even_theta_relations] using hk⟩⟩
  have h1 : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f (s.extend_even_theta_relations i x' β') := by
    refine h.normalized_gap_basis_reindex_1 hS ⟨fun c => ?_, hs.2⟩ (Equiv.refl ρ) (fun k => if k = i then .inr () else
        .inl k)
      (fun j k => ?_) (fun k => ?_) (fun k => ?_)
    · by_cases hc : c = i <;> simp [hc, hx', hs.1 c]
    all_goals by_cases hk : k = i <;> simp [DerivationEmbeddingInvariance.extend_even_theta_relations, hk]
  set D : DerivationEmbeddingInvariance N Unit Unit := DerivationEmbeddingInvariance.exists_rational_shift_diagonal (fun _ => s.x i) fun _ => s.β i with hD
  set T := DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (s.x i) (s.β i) x' β' with hT
  set u : Matrix Unit (κ ⊕ Unit) ℤ := of fun _ c => Sum.elim (fun _ => 0) (fun _ => 1) c with hu
  set c0 : Matrix ρ Unit ℤ := of fun j _ => s.v j i with hc0
  set q : Matrix (Bool ⊕ κ) (Unit ⊕ (κ ⊕ Unit)) ℤ := of fun a b => Sum.elim
    (fun _ => (if a = .inl false then 1 else 0) - if a = .inr i then 1 else 0)
    (Sum.elim (fun k => if a = .inr k then 1 else 0) fun _ => if a = .inl true then 1 else 0) b with
        hq
  have h_loc_17076 : D.theta_value_entry_nonvanishing Q := DerivationEmbeddingInvariance.normalized_gap_basis_of_forall (fun _ => hs.1 i) _
  have h_lt_1271 : T.theta_value_entry_nonvanishing Q := DerivationEmbeddingInvariance.normalized_gap_basis_of_configurations (hs.1 i) hx' _ _
  have hB : (D.bal_100 u (s.extend_even_theta_relations i x' β')).theta_value_entry_nonvanishing Q := h_loc_17076.bal_100 hS.1 fun j =>
    let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [DerivationEmbeddingInvariance.extend_even_theta_relations] using hk, fun _ => by simp [hu]⟩
  have h_loc_4093 : f D = s.β i := by rw [hD, h.diag _ _ fun _ => hs.1 i]; simp
  have h2 := h.exi_200 D u _ h_loc_17076 hS hB
  have h3 := h.add D _ h_loc_17076 hS
  have h4 := h.add T s h_lt_1271 hs
  have h5 : f (D.bal_100 u (s.extend_even_theta_relations i x' β')) ≤ f (T.pol_100 s) := by
    refine h.mono (T.pol_100 s) _ (fromBlocks 1 0 c0 1) (fromBlocks 1 0 (-c0) 1) q (h_lt_1271.pol_100 hs) hB
      (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
    · ext r b
      rcases r with r | r <;> rcases b with b | b | b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hq, hc0, hu, hD, hT,
            DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.exists_rational_shift_diagonal,
          DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.extend_even_theta_relations]
    · intro a b hab
      rcases a with (⟨⟩ | ⟨⟩) | k <;> rcases b with ⟨⟩ | k' | ⟨⟩ <;>
        simp [hq, hD, hT, DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, DerivationEmbeddingInvariance.exists_rational_shift_diagonal, DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds, DerivationEmbeddingInvariance.extend_even_theta_relations] at hab ⊢
      all_goals subst hab; simp
  linarith

theorem rescaled_parameter_error {s : DerivationEmbeddingInvariance N ρ κ} (hs : s.theta_value_entry_nonvanishing Q) {x' : κ → configuration_space N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  suffices H : ∀ A : Finset κ, f ⟨s.v, fun i => if i ∈ A then x' i else s.x i,
      fun i => if i ∈ A then β' i else s.β i⟩ ≤ f s + ∑ i ∈ A, (f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (s.x i) (s.β i) (x' i)
          (β' i)) - s.β i) by
    simpa using H Finset.univ
  intro A
  refine Finset.induction_on A ?_ ?_
  · simp
  · intro a A ha ih
    set coordinate_row_pairing : DerivationEmbeddingInvariance N ρ κ := ⟨s.v, fun i => if i ∈ A then x' i else s.x i, fun i => if i ∈ A then β' i
        else s.β i⟩
      with hsA
    have wed_100 : coordinate_row_pairing.theta_value_entry_nonvanishing Q := ⟨fun i => by simp only [hsA]; split_ifs; exacts [hx' i, hs.1 i], hs.2⟩
    have key := h.gap_basis_exchange_le wed_100 a (hx' a) (β' a)
    rw [show coordinate_row_pairing.x a = s.x a by simp [hsA, ha], show coordinate_row_pairing.β a = s.β a by simp [hsA, ha]] at key
    have height_linear_forms_le : (⟨s.v, fun i => if i ∈ insert a A then x' i else s.x i,
        fun i => if i ∈ insert a A then β' i else s.β i⟩ : DerivationEmbeddingInvariance N ρ κ) =
        ⟨coordinate_row_pairing.v, Function.update coordinate_row_pairing.x a (x' a), Function.update coordinate_row_pairing.β a (β' a)⟩ := by
      simp only [hsA, DerivationEmbeddingInvariance.mk.injEq, true_and]
      constructor <;> funext j <;> by_cases hj : j = a <;> simp [hj]
    rw [height_linear_forms_le, Finset.sum_insert ha]
    linarith

theorem le_factorized_value {s : DerivationEmbeddingInvariance N ρ κ} (hz : Q configuration_space.exists_bounded_local_ideal_expansion) (hs : s.theta_value_entry_nonvanishing Q) (φ : ℝ) : f s ≤ f (s.exists_group_factorization φ) :=
  h.normalized_gap_basis_reindex_1 (DerivationEmbeddingInvariance.normalized_gap_basis_of_theta_relations hz hs.1 φ) hs (Equiv.refl ρ) Sum.inl (fun _ _ => by simp [DerivationEmbeddingInvariance.exists_group_factorization])
    (fun _ => rfl) fun _ => le_rfl
end EquivariantRadialContraction

section Model
variable [DecidableEq N] (hQ : ConfigurationCone Q)
include hQ

theorem ConfigurationCone.bound_of_finite_agreement (hp : ∀ I x x' ϑ, Q x → Q x' → configuration_space.agree_on_finset I x x' →
      f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) ≤ ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ) {x : configuration_space N} (hx : Q x) (ϑ : ℝ) :
    f (DerivationEmbeddingInvariance.exi_114 x configuration_space.exists_bounded_local_ideal_expansion ϑ) - ϑ ≤ scale_threshold_1 x.norm ϑ ∧
      f (DerivationEmbeddingInvariance.exi_114 configuration_space.exists_bounded_local_ideal_expansion x ϑ) - ϑ ≤ scale_threshold_1 x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hd : configuration_space.configuration_dist I x configuration_space.exists_bounded_local_ideal_expansion = x.norm := hI.configuration_dist_zero
  have hd' : configuration_space.configuration_dist I configuration_space.exists_bounded_local_ideal_expansion x = x.norm := by
    rw [← hd]; unfold configuration_space.configuration_dist; congr 1
    exact intervalIntegral.integral_congr fun t _ => by ring
  constructor
  · have := hp I x configuration_space.exists_bounded_local_ideal_expansion ϑ hx hQ.zero hI.filtration_agrees_on_finset
    rw [hd] at this; linarith
  · have := hp I configuration_space.exists_bounded_local_ideal_expansion x ϑ hQ.zero hx hI.filtration_agrees_on_finset.symm
    rw [hd'] at this; linarith

variable (h : IntegralProjectiveFamily Q J Δ) (hf : DominatedFunctional Q J f)
include h hf
omit hQ in
theorem DominatedFunctional.gaussian_pair_bound (I : Finset N) (x x' : configuration_space N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : configuration_space.agree_on_finset I x x') :
    f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) ≤ ϑ + scale_threshold_1 (configuration_space.configuration_dist I x x') ϑ :=
  (hf.le _ (DerivationEmbeddingInvariance.normalized_gap_basis_of_mem hx hx' ϑ)).trans_eq (h.pair I x x' ϑ hx hx' hc)

theorem DominatedFunctional.bound_of_finite_agreement {x : configuration_space N} (hx : Q x) (ϑ : ℝ) :
    f (DerivationEmbeddingInvariance.exi_114 x configuration_space.exists_bounded_local_ideal_expansion ϑ) - ϑ ≤ scale_threshold_1 x.norm ϑ ∧
      f (DerivationEmbeddingInvariance.exi_114 configuration_space.exists_bounded_local_ideal_expansion x ϑ) - ϑ ≤ scale_threshold_1 x.norm ϑ :=
  hQ.bound_of_finite_agreement (fun I _ _ ϑ hx hx' hc => DominatedFunctional.gaussian_pair_bound h hf I _ _ ϑ hx hx' hc) hx ϑ

theorem DominatedFunctional.tendsto_factorization_value [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance N ρ κ} (hs : s.theta_value_entry_nonvanishing Q) :
    Tendsto (fun φ => f (s.exists_group_factorization φ)) atTop (𝓝 (f s)) := by
  classical
  choose k hk using hs.2
  set D : DerivationEmbeddingInvariance N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ k), Sum.elim s.β (s.β ∘ k)⟩ with
      hD
  have h_loc_17076 : D.theta_value_entry_nonvanishing Q :=
    ⟨fun c => Sum.rec hs.1 (fun c => hs.1 (k c)) c, fun j => ⟨.inr j, fun j' => by simp [hD, Matrix.one_apply]⟩⟩
  have hDf : f D ≤ f s := hf.exists_bihomogeneous_coordinates.normalized_gap_basis_reindex_1 hs h_loc_17076 (Equiv.refl ρ) (Sum.elim id k)
    (fun j c => by rcases c with c | c <;> simp [hD, hk, Matrix.one_apply])
    (fun c => by rcases c with c | c <;> rfl) fun c => by rcases c with c | c <;> exact le_rfl
  have h_loc_7700 : ∀ φ, f (s.exists_group_factorization φ) ≤ f s + ∑ j, scale_threshold_1 (s.x (k j)).norm (s.β (k j) - -φ) := by
    intro φ
    have hr := hf.exists_bihomogeneous_coordinates.rescaled_parameter_error h_loc_17076 (x' := Sum.elim s.x fun _ => configuration_space.exists_bounded_local_ideal_expansion)
      (fun c => Sum.rec hs.1 (fun _ => hQ.zero) c) (Sum.elim s.β fun _ => -φ)
    have h1 : ∀ j, f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (s.x (k j)) (s.β (k j)) configuration_space.exists_bounded_local_ideal_expansion (-φ)) - s.β (k j) ≤
        scale_threshold_1 (s.x (k j)).norm (s.β (k j) - -φ) := fun j => by
      rw [hf.exists_bihomogeneous_coordinates.rescaled_parameter_symmetry (hs.1 _) hQ.zero, hf.exists_bihomogeneous_coordinates.translate_difference_eq hQ.zero (hs.1 _)]
      have := (DominatedFunctional.bound_of_finite_agreement hQ h hf (hs.1 (k j)) (s.β (k j) - -φ)).2
      linarith
    have hsum : ∑ c : κ ⊕ ρ, (f (DerivationEmbeddingInvariance.exists_rescaled_parameter_bounds (D.x c) (D.β c) (Sum.elim s.x (fun _ => configuration_space.exists_bounded_local_ideal_expansion) c)
        (Sum.elim s.β (fun _ => -φ) c)) - D.β c) ≤ ∑ j, scale_threshold_1 (s.x (k j)).norm (s.β (k j) -
            -φ) := by
      simpa [Fintype.sum_sum_type, hD, hf.exists_bihomogeneous_coordinates.value_duplicate_eq (hs.1 _)] using Finset.sum_le_sum fun j _ => h1 j
    exact hr.trans (by linarith)
  have height_linear_forms_le : Tendsto (fun φ => f s + ∑ j, scale_threshold_1 (s.x (k j)).norm (s.β (k j) - -φ)) atTop
      (𝓝 (f s)) := by
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_scale_threshold _).comp (tendsto_atTop_add_const_left atTop (s.β (k j)) tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds height_linear_forms_le
    (fun φ => hf.exists_bihomogeneous_coordinates.le_factorized_value hQ.zero hs φ) h_loc_7700
end Model

end Ari_102
