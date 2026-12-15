import P.ComputableFactorial_M70091
import P.IntegralFieldCondition_M92319
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField

def number_field_submodule_condition : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), linear_forms_subspace_condition L U → subspace_height U ≤ (4 : ℝ) ^ n * n * (listHeight_1 L + n)

def submodule_bound_spec (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (h_loc_6440 : InfinitePlace K → Fin n → Fin R) (arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin
               R), Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T h_loc_6440 arithmetic_parameter_bound_3 x ≤ relativeLogHeight_1 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t :
          ℝ) * transfer_derivation_bounds L T < affineHeight_1 x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), linear_forms_subspace_condition L U ∧ x ∈ U

def number_field_submodule_condition_1 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_arg_10363 : ℕ → ℕ), exists_adelic_basis_of_local_frames →
    uniform_absolute_bound_condition C₃ → uniform_ternary_bound_spec C₇ → uniform_height_bound_1 Cₛ →
        admissible_height_bound h_arg_10363 → absolute_value_bound_spec G →
    submodule_bound_spec (kappa38_1 G C₃ C₇ Cₛ h_arg_10363)

def submodule_rank_bound_1 (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

theorem independence_bound_of_finset_condition {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : submodule_bound_spec A)
    (h_loc_1282 : number_field_submodule_condition) (hN : local_absolute_value_condition_1) (h_loc_9366 : integral_field_condition_1) :
    uniform_effective_subspace_bounds A submodule_rank_bound_1 := by
  intro n R d t hn K _ _ hd L T h_loc_6440 arithmetic_parameter_bound_3 hF x hx hl hA
  have h7 : 0 ≤ listHeight_1 L := (h_loc_9366.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (submodule_rank_bound_1 n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold submodule_rank_bound_1
    push_cast
    ring
  have h_le_2643 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T h_loc_6440 arithmetic_parameter_bound_3 hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := h_loc_9366.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := h_loc_1282 n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (listHeight_1 L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + listHeight_1 L) := by
      nlinarith [mul_nonneg (mul_nonneg form_nonneg_of_mem form_nonneg_of_mem) h7, mul_nonneg form_nonneg_of_mem h7]
    calc affineHeight_1 y ≤ subspace_height U := hyh
      _ ≤ 4 ^ n * n * (listHeight_1 L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (listHeight_1 L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + listHeight_1 L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + listHeight_1 L) := by ring

theorem complex_transform_matrix_estimate {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {h_arg_10363 : ℕ → ℕ} (hH : complex_transform_bound_condition complex_transform_condition) (h_le_527 : absolute_bound_of_complex_transform_spec) (h_arg_12345 : number_field_submodule_condition_1) (h₁ :
             exists_adelic_basis_of_local_frames)
    (h₃ : uniform_absolute_bound_condition C₃) (h₄ : uniform_height_estimate_1 h_arg_1109) (hCB : absolute_value_condition_8) (h_loc_17611 :
        archimedean_bound_hypothesis)
    (h_loc_16229 : absolute_value_bound_condition_7) (h_le_6042 : absolute_value_extension_condition_3) (h₇ : uniform_ternary_bound_spec C₇) (h_loc_1282 :
        number_field_submodule_condition)
    (hN : local_absolute_value_condition_1) (hS : uniform_height_bound_1 Cₛ) (hP : admissible_height_bound
        h_arg_10363) (h_loc_9366 : integral_field_condition_1) :
    uniform_effective_subspace_bounds (combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363) submodule_rank_bound_1 :=
  independence_bound_of_finset_condition (h_arg_12345 _ C₃ C₇ Cₛ h_arg_10363 h₁ h₃ h₇ hS hP (h_le_527 complex_transform_condition C₃ h_arg_1109 hH h₃ h₄ hCB h_loc_17611 h_loc_16229 h_le_6042))
    h_loc_1282 hN h_loc_9366

theorem computable_submodule_bound {complex_transform_condition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_arg_1109 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {h_arg_10363 : ℕ → ℕ}
    (h_arg_918 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => complex_transform_condition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_arg_6314 : Computable fun p : ℕ × ℕ × ℕ => h_arg_1109 p.1 p.2.1 p.2.2)
    (h_loc_2858 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_arg_2838 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_arg_7516 : Computable h_arg_10363)
    (hH : complex_transform_bound_condition complex_transform_condition) (h_le_527 : absolute_bound_of_complex_transform_spec) (h_arg_12345 : number_field_submodule_condition_1) (h₁ : exists_adelic_basis_of_local_frames)
    (h₃ : uniform_absolute_bound_condition C₃) (h₄ : uniform_height_estimate_1 h_arg_1109) (hCB : absolute_value_condition_8) (h_loc_17611 :
        archimedean_bound_hypothesis)
    (h_loc_16229 : absolute_value_bound_condition_7) (h_le_6042 : absolute_value_extension_condition_3) (h₇ : uniform_ternary_bound_spec C₇) (h_loc_1282 :
        number_field_submodule_condition)
    (hN : local_absolute_value_condition_1) (hS : uniform_height_bound_1 Cₛ) (hP : admissible_height_bound
        h_arg_10363) (h_loc_9366 : integral_field_condition_1) :
    effective_subspace_theorem :=
  ⟨fun p => combined_effective_bound complex_transform_condition C₃ h_arg_1109 C₇ Cₛ h_arg_10363 p.1 p.2.1 p.2.2.1 p.2.2.2, submodule_rank_bound_1,
    computable_of_computable_components h_arg_918 c₃ h_arg_6314 h_loc_2858 h_arg_2838 h_arg_7516 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow (computable_const_nat 4) Computable.id) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.id (computable_const_nat 1)) (computable_const_nat 2))).of_eq
      fun _ => rfl,
    complex_transform_matrix_estimate hH h_le_527 h_arg_12345 h₁ h₃ h₄ hCB h_loc_17611 h_loc_16229 h_le_6042 h₇ h_loc_1282 hN hS hP h_loc_9366⟩

end ExplicitBounds_1.EffectiveSubspace_1
