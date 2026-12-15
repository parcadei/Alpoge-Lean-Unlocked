module

public import P.EventuallyAndOfFieldExtensions_M12343
public import P.ControlledDifferential_M72641

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteModularConfigurations
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {ι X PrimeAdicLiftingHypotheses parity_subring : Type} [Fintype X]

def reindex_sigma_of_admissible (z : X) : ℕ := Fintype.equivFin X z
lemma injective_sigma_reindex : (reindex_sigma_of_admissible : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma reindex_lt_card (z : X) : reindex_sigma_of_admissible z < card X := Fin.is_lt _

def orbit_triple_indices (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (a (ρ y)) (a y)

lemma orbit_indices_same_cycle (ρ : Equiv.Perm X) : (∀ y i, orbit_triple_indices ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (b (ρ y)) (b y)) ↔ b = orbit_triple_indices ρ) ∧
    ∀ y z, orbit_triple_indices ρ y 0 = orbit_triple_indices ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := exists_unique_controlled_labelling ρ⁻¹ reindex_sigma_of_admissible injective_sigma_reindex reindex_lt_card
  have le_one_sub_inv_mul : ∀ b : X → Fin 3 → ℕ, (∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => ControlledDifferential (reindex_sigma_of_admissible (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (le_one_sub_inv_mul a).2 rfl
  obtain rfl : orbit_triple_indices ρ = a := (le_one_sub_inv_mul _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, ControlledDifferential (reindex_sigma_of_admissible y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, orbit_triple_indices ρ y 1 = n → ∃ u, orbit_triple_indices ρ u 1 = 0 ∧ orbit_triple_indices ρ u 0 = orbit_triple_indices ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold ControlledDifferential at this
      obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, triple_sub_one_mul_eq_zero.of_apply_right⟩
  refine ⟨a1, le_one_sub_inv_mul, fun y z h => ?_⟩
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact triple_sub_one_mul_eq_zero.symm.trans v3

omit [Fintype X] in
lemma iterate_comp_ne_first {μ σ : X → X} (hμ : μ.Involutive) (h_arg_14235 : ∀ z, μ z ≠ z) (hlo_116 : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => h_arg_14235 z h.symm
  | one => exact fun z h => hlo_116 z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def max_101 (μ σ : X → X) (z : X) : F := algebraic_independent_of_adjoin_eq_top (orbit_triple_indices (μ ∘ σ) z 0 < orbit_triple_indices (μ ∘ σ) (μ z) 0)

lemma involution_index_succ {μ σ : X → X} (hμ : μ.Involutive) (h_arg_14235 : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (hlo_116 : ∀ z, σ z ≠ z)
    (z : X) : max_101 μ σ (μ z) = max_101 μ σ z + 1 ∧ max_101 μ σ (σ z) = max_101 μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := orbit_indices_same_cycle (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, orbit_triple_indices (μ ∘ σ) (μ (σ y)) 0 = orbit_triple_indices (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : orbit_triple_indices (μ ∘ σ) z 0 ≠ orbit_triple_indices (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact iterate_comp_ne_first hμ h_arg_14235 hlo_116 hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [max_101, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma functional_eq_residual_of_approximation [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, depends_on_one_coordinate (a · i))
    (hb : ∀ i, depends_on_one_coordinate (b · i)) : differential_data_joint_weight_filtration (400 * (w + 1)) fun x =>
      algebraic_independent_of_adjoin_eq_top (ControlledDifferential e (fun i => integral_field_realization_norm_of_coords fun t => b x (i, t)) fun i => integral_field_realization_norm_of_coords fun t => a x (i, t)) := by
  have v : depends_on_one_coordinate fun z : ι ⊕ Unit → F => z (.inr ()) := .exists_complex_lattice_realization _
  have z : ∀ i : Fin w, depends_on_one_coordinate fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, depends_on_one_coordinate fun _ : ι ⊕ Unit → F => valuation_nat_cast_eq_one_of_ne_zero w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).exists_polynomial_lift_with_support (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).exists_polynomial_lift_with_support (κ := ι ⊕ Unit) Sum.inl
  have test := joint_weight_filtration_ite v (joint_weight_filtration_and (joint_weight_coordinate_test w (B 1) z (A 1) (.const 1)) (joint_weight_coordinate_test w (A 2) z (B 2) (.const 1)))
    (joint_weight_filtration_and (joint_weight_coordinate_test w c z (A 0) (.const 0)) (joint_weight_filtration_and (joint_weight_coordinate_test w z z (A 1) (.const 0)) (joint_weight_coordinate_test w z z (B 2) (.const 0))))
  simp only [conditional_residual_eq] at test
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and (joint_weight_coordinate_test w (B 0) z (A 0) (.const 0)) (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound w (A 0) c (.const 0) v)) test)
    (fun x _ => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : integral_field_realization_norm_of_coords (0 : Fin w → F) = 0 := by simp [binary_encoding_eq_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, decode_encode_of_lt_two_pow he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, eq_indicator_iff_1, ControlledDifferential]
  eta_reduce
  generalize (integral_field_realization_norm_of_coords fun t => a x (0, t)) = a0, (integral_field_realization_norm_of_coords fun t => a x (1, t)) = a1, (integral_field_realization_norm_of_coords fun t => a x (2, t)) = a2,
    (integral_field_realization_norm_of_coords fun t => b x (0, t)) = exi_122, (integral_field_realization_norm_of_coords fun t => b x (1, t)) = evr_100, (integral_field_realization_norm_of_coords fun t => b x (2, t)) = blm_100, (u () = 1) = g
  clear test
  grind

lemma single_coordinate_dependence_comparison [Fintype PrimeAdicLiftingHypotheses] [Fintype parity_subring] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → PrimeAdicLiftingHypotheses → F}
    {S : (ι → F) → X → parity_subring → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, depends_on_one_coordinate (T · z k)) (hS : ∀ z k, depends_on_one_coordinate (S · z k))
    (hr : ∀ z, depends_on_one_coordinate (r · z)) (hr' : ∀ z, depends_on_one_coordinate (r' · z)) (ho : ∀ z, depends_on_one_coordinate (o · z)) (μ σ : (ι → F) → X → X) :
    int_102 (fun x => transform_compatible (T x) (r x) (μ x) ∧ transform_compatible (S x) (r' x) (σ x))
      (20000 * card X * (card PrimeAdicLiftingHypotheses + card parity_subring + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = max_101 (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, joint_weight_filtration_one, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, depends_on_one_coordinate (U n · z i) := fun _ _ _ => .exists_complex_lattice_realization _
  have f1 := coordinate_dependence_reduction hX.le (fun z k => (hT z k).exists_polynomial_lift_with_support Sum.inl) (fun z => (hr z).exists_polynomial_lift_with_support Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := coordinate_dependence_reduction hX.le (fun z k => (hS z k).exists_polynomial_lift_with_support Sum.inl) (fun z => (hr' z).exists_polynomial_lift_with_support Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have map_ring_bifiltration_exp_mul_exp := joint_weight_filtration_forall fun z => joint_weight_filtration_and (functional_eq_residual_of_approximation ((reindex_lt_card z).trans hX) (u 0 z) (u 2 z))
    (PolynomialEliminationData.h_arg_4220.carry_predicate_weight_bound w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).exists_polynomial_lift_with_support Sum.inl))
  refine (int_102.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).eve_100 ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).eve_100 (int_102.reindex_bounded_family map_ring_bifiltration_exp_mul_exp fun _ _ => .rfl))) (fun x t => valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card PrimeAdicLiftingHypotheses = k, card parity_subring = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := orbit_indices_same_cycle (Function.Involutive.toPerm _ h.1.exists_weight_parity_involution * Function.Involutive.toPerm _ h.2.exists_weight_parity_involution)
  have h_loc_12126 : ∀ y i, integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero w (orbit_triple_indices (μ x ∘ σ x) y i)) = orbit_triple_indices (μ x ∘ σ x) y i := fun y i => decode_encode_of_lt_two_pow ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, max_101, eq_indicator_iff_1]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, integral_field_realization_norm_of_coords (fun t => b (0, z, i, t)) = orbit_triple_indices (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => integral_field_realization_norm_of_coords fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (tuple_eq_of_code (e0 z i)) t, (e1 ..).trans (congrFun (tuple_eq_of_code (e0 _ i)) t),
      (e2 ..).trans (congrFun (tuple_eq_of_code (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, h_loc_12126]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end Ari_102.PolynomialEliminationData.FiniteModularConfigurations
