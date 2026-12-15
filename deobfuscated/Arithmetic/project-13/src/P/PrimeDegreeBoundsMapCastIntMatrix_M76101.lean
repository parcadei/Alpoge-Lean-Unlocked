module

public import P.HomogeneousTestFactorization_M50156

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamily

variable {P : Type} [Fintype P]

def derivation_family_bound (a : FiniteVariableFamily) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, exists_bounded_eliminant_of_invariant_family (x = n p) * c p

theorem derivation_family_bound.prime_degree_bounds_map_cast_int_matrix {a b : FiniteVariableFamily} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ} (ha : derivation_family_bound a n c)
    (hb : derivation_family_bound b n' c) (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.norm_sum_le_homogeneous_card (n p) ≤ b.norm_sum_le_homogeneous_card (n' p)) : a.labelled_configuration_relation b := by
  let R (v : a.V) (x : ∀ v, a.X v) (x' : ∀ v, b.X v) : Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p) : (∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (FiniteVariableFamily.siegel_step_of_norm_le (block_kernel_compatible_forall a.y R (fun v _ _ _ _ h₁ h₂ => propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).prime_degree_bounds_map_cast_int_matrix
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (exists_bounded_eliminant_of_invariant_family (∀ v, R v x _)), sum_indicator_eq, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := indicator_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (indicator_ne_zero_iff.1 hK)
    exact hw p

theorem derivation_family_bound.variable_condition_extend {a : FiniteVariableFamily} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : derivation_family_bound a n c) {M Q : Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → double_block_equiv) :
    derivation_family_bound (a.variable_condition_extend v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (ite_eq_indicator_mul _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((indicator_and _ _).symm.trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem initial_term_indicator_eq {a : ι → Moc_101 A} {ψ : ∀ i, A → ∀ l, (a i).X l} (h : ∀ i ω x, (a i).T ω x = exists_bounded_eliminant_of_invariant_family (x = ψ i ω))
    (α : ι × A) (z) : (Moc_101.eval_sum_elim_eq_algebra_map_mul a).T α z = exists_bounded_eliminant_of_invariant_family (z = Moc_101.exists_map_of_aeval_eq_zero_iff a α.1 (ψ α.1 α.2)) := by
  simp only [Moc_101.transfer_sum_apply, h, mul_comm (exists_bounded_eliminant_of_invariant_family (z = _)), sum_indicator_eq]

theorem matrix_transfer_of_point_masses (s : ℝ) {b : κ → Moc_101 A} {a : ι → Moc_101 A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = exists_bounded_eliminant_of_invariant_family (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = exists_bounded_eliminant_of_invariant_family (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    derivation_family_bound (homogeneous_zero_of_linear_tests s b a m)
      (fun p : κ × ι × A => Sum.rec (Moc_101.exists_map_of_aeval_eq_zero_iff b p.1 (φ p.1 p.2.2)) (Moc_101.exists_map_of_aeval_eq_zero_iff a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω) : exists_bounded_eliminant_of_invariant_family (z = Sum.rec (Moc_101.exists_map_of_aeval_eq_zero_iff b k (φ k ω)) (Moc_101.exists_map_of_aeval_eq_zero_iff a i (ψ i ω))) =
      (Moc_101.eval_sum_elim_eq_algebra_map_mul b).T (k, ω) (fun l => z (.inl l)) * (Moc_101.eval_sum_elim_eq_algebra_map_mul a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((indicator_and _ _).trans (congrArg₂ (· * ·) (initial_term_indicator_eq hb _ _) (initial_term_indicator_eq ha _ _)).symm)
    refine congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [homogeneous_zero_of_linear_tests, FiniteVariableFamily.up, matrix_relation_of_modular_compatibility, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))

end Ari_102.FiniteConfigurations.FiniteMatrixFamily
