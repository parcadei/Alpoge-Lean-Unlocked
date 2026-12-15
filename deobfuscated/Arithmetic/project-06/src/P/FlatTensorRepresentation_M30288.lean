module

public import P.LeUnimodularLiftBound_M75012

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations

instance : model_lifting_principles_1.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in model_lifting_principles_1, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def pair_ultrafilter : Ultrafilter (ℕ × ℕ) := Ultrafilter.of model_lifting_principles_1

structure FlatTensorRepresentation (F : Flat) (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) where
  Φ : ℕ × ℕ → BoundedTensorFunctional (real_matrix_index E)
  kernel_eq_sum : ∀ p, 0 < p.1 → (Φ p).G = Flat.half_support_integral (planar_configuration E p.2 p.1)
  prod_scaled_conjugates_eq_minpoly : ∀ p S, (Φ p).g S = F.g fun v : S => planar_configuration E p.2 p.1 v
  le : ∀ p {X : real_matrix_index E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (is_term_eval_section T (planar_configuration E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ), s.theta_value_entry_nonvanishing (Local_1 I E) →
    ∃ K : ℝ, ∀ᶠ p in model_lifting_principles_1, |theta_tensor_bound (Φ p) s I p.2 p.1| ≤ K

open Classical in
def FlatTensorRepresentation.q {F : Flat} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} (Φ : FlatTensorRepresentation F I E) : prime_measure_space_type indexed_three_by_three_matrix := fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (pair_ultrafilter : Filter (ℕ × ℕ)) fun p => theta_tensor_bound (Φ.Φ p) s I p.2 p.1
  else 0

theorem FlatTensorRepresentation.tendsto_normalized_gap_expression {F : Flat} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ} (Φ : FlatTensorRepresentation F I E) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) :
    Tendsto (fun p => theta_tensor_bound (Φ.Φ p) s I p.2 p.1) pair_ultrafilter (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem : ∀ᶠ p in (pair_ultrafilter : Filter (ℕ × ℕ)), theta_tensor_bound (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (pair_ultrafilter.map _) (le_principal_iff.2 hmem)
  have hfin : Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [FlatTensorRepresentation.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩

section exists_bihomogeneous_coordinates
variable (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) (f : prime_measure_space_type indexed_three_by_three_matrix)

def integral_matrix_criterion : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
  (q : Matrix κ κ' ℤ), s.theta_value_entry_nonvanishing (Local_1 I E) → s'.theta_value_entry_nonvanishing (Local_1 I E) → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def normalized_gap_basis_inequality : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (u : Matrix ρ κ' ℤ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'), s.theta_value_entry_nonvanishing (Local_1 I E) →
  s'.theta_value_entry_nonvanishing (Local_1 I E) → (s.bal_100 u s').theta_value_entry_nonvanishing (Local_1 I E) → f (s.pol_100 s') ≤ f (s.bal_100 u s')

def integral_matrix_level_condition_1 (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (i : κ), s.theta_value_entry_nonvanishing (Local_1 I E) → (s.invariant_of_normalized_gap_basis i ℓ 1).theta_value_entry_nonvanishing (Local_1 I E) → f (s.invariant_of_normalized_gap_basis i ℓ 1) = f s

def theta_pair_renaming_invariance : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (g : Equiv.Perm (local_residue_space indexed_three_by_three_matrix)), s.theta_value_entry_nonvanishing (Local_1 I E) →
  s'.theta_value_entry_nonvanishing (Local_1 I E) → Renaming g I → f ((s.transform_theta_relations (configuration_space.move g)).pol_100 s') = f (s.pol_100 s')

def theta_pair_translation_invariance : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (I₁ I₂ : Finset indexed_three_by_three_matrix) (x' : configuration_space indexed_three_by_three_matrix),
  s.theta_value_entry_nonvanishing (Local_1 I E) → s'.theta_value_entry_nonvanishing (Local_1 I E) → s.power_series_evaluation_condition I₁ → Local_1 I E x' → x'.FiniteLeftContinuousFiltration I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.transform_theta_relations fun x => x.add x').pol_100 s') = f (s.pol_100 s')

def matrix_integrability_hypothesis : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (c : ℝ), s.theta_value_entry_nonvanishing (Local_1 I E) → s'.theta_value_entry_nonvanishing (Local_1 I E) →
  f ((s.reweight_theta_relations fun i => s.β i + c).pol_100 s') = f (s.pol_100 s') + Fintype.card ρ * c

def matrix_integral_condition : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'), s.theta_value_entry_nonvanishing (Local_1 I E) → s'.theta_value_entry_nonvanishing (Local_1 I E) →
  f (s.pol_100 s') ≤ f s + f s'

def theta_self_pair_eq_twice : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ),
  s.theta_value_entry_nonvanishing (Local_1 I E) → f (s.pol_100 s) = 2 * f s

def normalized_gap_basis_additivity : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'), s.theta_value_entry_nonvanishing (Local_1 I E) → s'.theta_value_entry_nonvanishing (Local_1 I E) →
  f (s.pol_100 s') = f s + f s'

def tensor_representation_integral_matrix_condition : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → configuration_space indexed_three_by_three_matrix) (β : ρ → ℝ),
  (∀ j, Local_1 I E (x j)) → f (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β) = ∑ j, β j

def matrix_family_integrability (J : prime_measure_space_type indexed_three_by_three_matrix) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ),
  s.theta_value_entry_nonvanishing (Local_1 I E) → f s ≤ J s

def prime_matrix_family_condition (J : prime_measure_space_type indexed_three_by_three_matrix) (P : Finset ℕ) (Δ : ℕ → prime_measure_space_type indexed_three_by_three_matrix) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ), s.theta_value_entry_nonvanishing (Local_1 I E) →
    ∀ ε > 0, ∃ sh w, shifted_theta_relation_condition J s sh ∧ SupportedStochasticMatrix s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ int_real_matrix_pairing s.v w + ε

structure IntegralMatrixBounds (J : prime_measure_space_type indexed_three_by_three_matrix) (ℓ : ℕ) : Prop where
  mono : integral_matrix_criterion I E f
  exi_200 : normalized_gap_basis_inequality I E f
  prime : integral_matrix_level_condition_1 I E f ℓ
  move : theta_pair_renaming_invariance I E f
  context : theta_pair_translation_invariance I E f
  raise : matrix_integrability_hypothesis I E f
  le : matrix_family_integrability I E f J
end exists_bihomogeneous_coordinates

end Ari_102.FiniteConfigurations
