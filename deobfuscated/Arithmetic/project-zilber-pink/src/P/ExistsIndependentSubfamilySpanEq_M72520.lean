import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData)

namespace DisjointPrimeBlocks

structure ScaleStepHypotheses (A : MaskedCoefficientBounds) (n : ℕ) where
  V : Type
  R : Type
  vertex_fintype : Fintype V
  vertex_decidable_eq : DecidableEq V
  relation_fintype : Fintype R
  decidable_eq : DecidableEq R
  Z : V → augmented_index_sum
  z : V → ℝ
  w : R → V → A.Pol_101
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] ScaleStepHypotheses.vertex_fintype ScaleStepHypotheses.vertex_decidable_eq ScaleStepHypotheses.relation_fintype ScaleStepHypotheses.decidable_eq

variable {A : MaskedCoefficientBounds} {n : ℕ}

def prime_label_admissibility (K : BlockMatrixModel A n) (s : ScaleStepHypotheses A n) (p : configuration_permutation_subgroup × (s.V → augmented_index_sum)) : Prop :=
  CharZeroCoordinateData (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.LieRepresentationData (Sum.elim s.Z p.2) (block_sum_weights s.w s.w) (sum_weights s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    g_of_lefschetz_and_symmetric_operators K.S (sum_weights s.a s.a) 0 = √2 * g_of_lefschetz_and_symmetric_operators K.S s.a 0

open Classical in
def exists_independent_subfamily_span_eq (K : BlockMatrixModel A n) (s : ScaleStepHypotheses A n) : configuration_permutation_subgroup × (s.V → augmented_index_sum) :=
  if h : ∃ p, prime_label_admissibility K s p then h.choose else (1, s.Z)

theorem independent_subfamily_spec {K : BlockMatrixModel A n} {s : ScaleStepHypotheses A n} (h : ∃ p, prime_label_admissibility K s p) :
    prime_label_admissibility K s (exists_independent_subfamily_span_eq K s) := by
  unfold exists_independent_subfamily_span_eq
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : BlockMatrixModel A n) (s : ScaleStepHypotheses A n) : ScaleStepHypotheses A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  vertex_fintype := inferInstance
  vertex_decidable_eq := inferInstance
  relation_fintype := inferInstance
  decidable_eq := inferInstance
  Z := Sum.elim s.Z (exists_independent_subfamily_span_eq K s).2
  z := Sum.elim s.z s.z
  w := block_sum_weights s.w s.w
  a := sum_weights s.a s.a
  y := s.y ⊞₂ (exists_independent_subfamily_span_eq K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def exp_bound_of_based_comparison (K : BlockMatrixModel A n) (s₀ : ScaleStepHypotheses A n) : ℕ → ScaleStepHypotheses A n
  | 0 => s₀
  | l + 1 => next K (exp_bound_of_based_comparison K s₀ l)

structure ScaleExtensionConditions (K : BlockMatrixModel A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : ScaleStepHypotheses A n) : Prop where
  finite_index_condition_3 : CharZeroCoordinateData s.Z s.z 0
  size : ∀ α, K.prime_parameter_2 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.LieRepresentationData s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.eval_append_rename_right 60 + 1)
  lie_102 : s.c + 1 = 2 ^ (l + 1)
  gram : g_of_lefschetz_and_symmetric_operators K.S s.a 0 = √2 ^ l * g

theorem two_pow_succ_le_of_scale_separation {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem scale_extension_step {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (hD : prime_exponent_bound) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : ScaleStepHypotheses A n} (hl : l < K.j₀) (I : ScaleExtensionConditions K N g l s) :
    ScaleExtensionConditions K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := two_pow_succ_le_of_scale_separation hK hl
    have h₂ := hK.mul_pow_le_geometric_moment (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.lie_102]
  obtain ⟨g', Z', h_loc_16461, hrep, h_loc_3952⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.finite_index_condition_3 I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := independent_subfamily_spec ⟨(g', Z'), h_loc_16461, hrep, h_loc_3952⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.eval_append_rename_right 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.lie_102]
  · change g_of_lefschetz_and_symmetric_operators K.S (sum_weights s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem comparison_induction {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (hD : prime_exponent_bound) {N : ℕ} {g : ℝ} {s₀ : ScaleStepHypotheses A n}
    (h₀ : ScaleExtensionConditions K N g 0 s₀) : ∀ l ≤ K.j₀, ScaleExtensionConditions K N g l (exp_bound_of_based_comparison K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => scale_extension_step hK hD hl (comparison_induction hK hD h₀ l (Nat.le_of_succ_le hl))

theorem sequence_level_of_scale_extension {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (hM : prime_index_condition) (hB : separated_scale_invariance_and_permutation) (hR : lie_representation_approximation_bounds)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : ScaleStepHypotheses A n} (hl : l ≤ K.j₀)
    (I : ScaleExtensionConditions K N g l s) :
    K.sequence_level_condition (K.Q ^ 43) s.y ∧ isi_100 s.y.exists_maximal_ideal_of_valuation ≤ √2 ^ l * g + 2 ^ l * (2 * K.eval_append_rename_right 60) := by
  have h₄ := two_pow_succ_le_of_scale_separation hK hl
  have h_loc_4449 := hK.mul_pow_le_geometric_moment (i := 42) (j := 43) (by norm_num)
  have h_loc_20529 := hK.mul_pow_le_geometric_moment (i := 42) (j := 59) (by norm_num)
  have h_loc_5989 := hK.mul_pow_le_geometric_moment (i := 57) (j := 60) (by norm_num)
  have h_loc_20465 := I.lie_102
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have extended_function_family := ((hB K hK).1 s.Z s.z 10 I.finite_index_condition_3 I.size hcard (by norm_num)).1
  have h_loc_6445 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c extended_function_family I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have torsion_points_modular_matrix_property := hK.one_le_eval_append_rename_right_of_le_sixty (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left torsion_points_modular_matrix_property h2
  have hlo_101 := I.err
  rw [I.gram] at h_loc_6445
  linarith [(abs_sub_le_iff.1 h_loc_6445).1]

end DisjointPrimeBlocks

open DisjointPrimeBlocks in
theorem disjoint_index_blocks : DisjointIndexBlocks := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y h_loc_16461 hsize hcard hrep
  let s₀ : ScaleStepHypotheses A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.eval_append_rename_right 60, 1⟩
  have h₀ : ScaleExtensionConditions K (K.Q ^ 15 * 2 ^ K.r) (g_of_lefschetz_and_symmetric_operators K.S a 0) 0 s₀ :=
    ⟨h_loc_16461, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (exp_bound_of_based_comparison K s₀ l).y, fun l => (exists_independent_subfamily_span_eq K (exp_bound_of_based_comparison K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact sequence_level_of_scale_extension hK hM hB hR le_rfl hl (comparison_induction hK hD h₀ l hl)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
