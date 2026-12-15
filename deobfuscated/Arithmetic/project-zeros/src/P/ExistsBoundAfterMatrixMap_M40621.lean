module

public import P.PowMulMemOfSpanMulLe_M72934

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.Moc_101
variable {A B : Type}

def Loc (e e' : Moc_101 A) : Prop :=
  ∃ K ∈ block_function_submonoid e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.norm_sum_le_homogeneous_card x ≤ e'.norm_sum_le_homogeneous_card x'

def ReductionAndAtlasHypotheses (e : Moc_101 A) (e' : Moc_101 B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem generator_step_iff {e e' : Moc_101 A} : e.SiegelGeneratorStep e' ↔ e.ReductionAndAtlasHypotheses e' ∧ e.Loc e' :=
  and_congr Iff.rfl (exists_common_placement e.T e'.T fun x x' => e.norm_sum_le_homogeneous_card x ≤ e'.norm_sum_le_homogeneous_card x')

theorem Loc.prime_degree_bounds_map_cast_int_matrix {e e' : Moc_101 A} (h : e.Loc e') (h' : e.ReductionAndAtlasHypotheses e') : e.labelled_configuration_relation e' :=
  .single (generator_step_iff.2 ⟨h', h⟩)

theorem Loc.block_function_transfer {e e' : Moc_101 A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l')
    (f : (∀ l, e.X l) → ℚ) (hf : (fun x _ => f x) ∈ block_function_submonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.norm_sum_le_homogeneous_card x ≤ e'.norm_sum_le_homogeneous_card (ψ x)) : e.Loc e' := by
  have hc : (fun x x' => exists_bounded_eliminant_of_invariant_family (x' = ψ x)) ∈ block_function_submonoid e.X e'.X e.d e'.d :=
    block_kernel_compatible_forall e'.d (fun l x x' => x' l = ψ x l)
      (fun l _ _ _ _ h h' => by dsimp only; rw [h' l rfl, hψ l _ _ h]) fun _ _ => funext_iff
  refine ⟨_, block_function_mul_mem hf hc, fun ω x => ?_, fun ω x x' _ hK => ?_⟩
  · rw [hT, ← sum_indicator_eq (ψ x) fun x' => f x * e'.T ω x']
    exact sum_congr rfl fun _ _ => by ring
  · obtain rfl := indicator_ne_zero_iff.1 (right_ne_zero_of_mul hK)
    exact hw ω x (hT ω x ▸ mul_ne_zero (left_ne_zero_of_mul hK) ‹_›)

theorem Loc.transfer_of_finite_expansion {e e' : Moc_101 A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ)
    (hT' : ∀ ω x', e'.T ω x' = ∑ p, exists_bounded_eliminant_of_invariant_family (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ block_function_submonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.norm_sum_le_homogeneous_card x ≤ e'.norm_sum_le_homogeneous_card (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · simp_rw [hT, hT', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_indicator_eq (n ω p) fun x' => K x x' * c ω p]
    exact sum_congr rfl fun _ _ => by ring
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h0)
    obtain rfl := indicator_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) hK0

theorem Loc.exists_root_reflection_matrix (e : Moc_101 A) : e.Loc e :=
  Loc.block_function_transfer id (fun l' _ _ h => h l' rfl) (fun _ => 1) (constant_mem_block_submonoid 1)
    (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem ReductionAndAtlasHypotheses.exists_root_reflection_matrix (e : Moc_101 A) : e.ReductionAndAtlasHypotheses e := fun l => .inr ⟨l, rfl⟩

theorem SiegelGeneratorStep.exists_root_reflection_matrix (e : Moc_101 A) : e.SiegelGeneratorStep e := generator_step_iff.2 ⟨ReductionAndAtlasHypotheses.exists_root_reflection_matrix e, Loc.exists_root_reflection_matrix e⟩

def polynomial_expression_bound_map_of_monomials (e : Moc_101 A) [Fintype A] (q : B → A → ℚ) : Moc_101 B :=
  { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.polynomial_expression_bound_map_of_monomials [Fintype A] {e e' : Moc_101 A} (h : e.Loc e') (q : B → A → ℚ) :
    (e.polynomial_expression_bound_map_of_monomials q).Loc (e'.polynomial_expression_bound_map_of_monomials q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β (x : ∀ l, e.X l) => ?_, fun β x x' h0 hK0 => ?_⟩
  · show ∑ α, q β α * e.T α x = ∑ x', K x x' * ∑ α, q β α * e'.T α x'
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h0
    exact hw α x x' (right_ne_zero_of_mul hα) hK0

theorem Loc.exi_108 {e e' : Moc_101 A} (h : e.Loc e') (f : B → A) : (e.exi_108 f).Loc (e'.exi_108 f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun b => hT (f b), fun b => hw (f b)⟩

theorem up_apply (e : Moc_101 A) (c : ℝ) (x) : (e.up c).norm_sum_le_homogeneous_card x = e.norm_sum_le_homogeneous_card x + c :=
  (add_assoc _ _ _).symm

theorem Loc.up {e e' : Moc_101 A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') :
    (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h0 hK0 => by
    rw [up_apply, up_apply]; exact add_le_add (hw ω x x' h0 hK0) hc⟩

theorem Loc.flat_condition_transpose {e e' : Moc_101 A} (h : e.Loc e') : e.flat_condition_transpose.Loc e'.flat_condition_transpose :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, local_coordinate_map_compatibility hK dual_block id id (fun v _ _ h => h v rfl) fun v _ _ h => h v rfl, hT, hw⟩

theorem homogeneous_norm_scale (e : Moc_101 A) (t : ℝ) (x : ∀ l, e.X l) : (e.eval_weighted_homogeneous_scale t).norm_sum_le_homogeneous_card x = t * e.norm_sum_le_homogeneous_card x := by
  change ∑ l, t * e.wt l (x l) + t * e.wei_121 = _
  rw [norm_sum_le_homogeneous_card, mul_add, mul_sum]

theorem Loc.eval_weighted_homogeneous_scale {e e' : Moc_101 A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) :
    (e.eval_weighted_homogeneous_scale t).Loc (e'.eval_weighted_homogeneous_scale t) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, local_coordinate_map_compatibility hK (t • ·) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT,
    fun ω x x' h0 hK0 => by
      exact (homogeneous_norm_scale e t x).trans_le <|
        (mul_le_mul_of_nonneg_left (hw ω x x' h0 hK0) ht).trans_eq (homogeneous_norm_scale e' t x').symm⟩

theorem product_family_value (e : Moc_101 A) (f : Moc_101 B) (x) :
    (e.mul f).norm_sum_le_homogeneous_card x = e.norm_sum_le_homogeneous_card (fun l => x (.inl l)) + f.norm_sum_le_homogeneous_card fun l => x (.inr l) := by
  change ∑ l : e.L ⊕ f.L, _ + (e.wei_121 + f.wei_121) = _
  rw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem sum_pi_sum_type_mul {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)}
    {_ : Fintype (∀ l, X (.inl l))} {_ : Fintype (∀ l, X (.inr l))}
    (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨_, block_function_mul_mem (local_coordinate_map_compatibility hK id (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inl l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inl l)) (fun v _ _ h => h (Sum.inl v) rfl)
      fun v _ _ h => h (Sum.inl v) rfl) (local_coordinate_map_compatibility hK' id
      (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inr l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inr l))
      (fun v _ _ h => h (Sum.inr v) rfl) fun v _ _ h => h (Sum.inr v) rfl),
    fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · refine (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ?_
    refine (sum_pi_sum_type_mul (X := (e'.mul f').X) _ _).symm.trans (sum_congr rfl fun _ _ => ?_)
    change _ = _ * (_ * _); ring
  · refine (product_family_value e f x).trans_le (le_of_le_of_eq ?_ (product_family_value e' f' x').symm)
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul hK0))
      (hw' _ _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul hK0))

theorem product_norm_sum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, Moc_101 (A p)) (x) :
    (wei_100 e).norm_sum_le_homogeneous_card x = ∑ p, (e p).norm_sum_le_homogeneous_card fun l => x ⟨p, l⟩ := by
  change ∑ l : (p : P) × (e p).L, _ + ∑ p, (e p).wei_121 = _
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem ReductionAndAtlasHypotheses.mul {A' B' : Type} {e : Moc_101 A} {e' : Moc_101 A'} {f : Moc_101 B} {f' : Moc_101 B'}
    (h : e.ReductionAndAtlasHypotheses e') (h' : f.ReductionAndAtlasHypotheses f') : (e.mul f).ReductionAndAtlasHypotheses (e'.mul f') := fun
  | .inl l => (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  | .inr l => (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem dual_block_zero : dual_block 0 = 0 := by
  ext i; fin_cases i <;> simp [dual_block]

theorem dual_block_involutive (p : double_block_equiv) : dual_block (dual_block p) = p := by
  ext i; fin_cases i <;> simp [dual_block]

theorem edge_swap_involutive (e : Moc_101 A) : e.flat_condition_transpose.flat_condition_transpose = e := by
  simp [flat_condition_transpose, dual_block_involutive]

theorem labelled_configuration_relation.lift {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') (Φ : Moc_101 A → Moc_101 B)
    (hΦ : ∀ e e', e.ReductionAndAtlasHypotheses e' → e.Loc e' → (Φ e).ReductionAndAtlasHypotheses (Φ e') ∧ (Φ e).Loc (Φ e')) :
    (Φ e).labelled_configuration_relation (Φ e') := by
  unfold labelled_configuration_relation at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (generator_step_iff.2 ((generator_step_iff.1 hs).elim (hΦ _ _)))

end Ari_102.FiniteConfigurations.Moc_101
