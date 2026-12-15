import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.FiniteMeasureSpec_M51753

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace DisjointPrimeBlocks

structure ScaleStepHypotheses (A : MaskedCoefficientBounds) (n : ℕ) (𝒮 : Type) where
  V : Type
  R : Type
  vertex_fintype : Fintype V
  vertex_decidable_eq : DecidableEq V
  relation_fintype : Fintype R
  decidable_eq : DecidableEq R
  Z : V → augmented_index_sum
  z : V → ℝ
  w : R → 𝒮 ⊕ V → A.Pol_101
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
  I : Finset prime_measure_index

attribute [local instance] ScaleStepHypotheses.vertex_fintype ScaleStepHypotheses.vertex_decidable_eq ScaleStepHypotheses.relation_fintype ScaleStepHypotheses.decidable_eq

variable {A : MaskedCoefficientBounds} {n : ℕ} {𝒮 : Type} [Fintype 𝒮] [DecidableEq 𝒮]

def prime_label_admissibility (K : BlockMatrixModel A n) (Z₀ : 𝒮 → augmented_index_sum) (z₀ : 𝒮 → ℝ) (I₀ : Finset prime_measure_index) (s : ScaleStepHypotheses A n 𝒮)
    (p : configuration_permutation_subgroup × (s.V → augmented_index_sum) × Finset prime_measure_index) : Prop :=
  weighted_witt_matrix_condition I₀ p.1 ∧ Disjoint I₀ p.2.2 ∧ (∀ α, DependsOn (Sum.elim s.Z p.2.1 α) (p.2.2 : Set prime_measure_index)) ∧
    (∀ P, projective_direction_relation P fun α => split_weights s.w α ∘ Sum.inr) ∧
    CharZeroCoordinateData (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (Sum.elim z₀ (Sum.elim s.z s.z)) 0 ∧
    K.LieRepresentationData (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (split_weights s.w) (sum_weights s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    g_of_lefschetz_and_symmetric_operators K.S (sum_weights s.a s.a) 0 = √2 * g_of_lefschetz_and_symmetric_operators K.S s.a 0

open Classical in
def exists_independent_subfamily_span_eq (K : BlockMatrixModel A n) (Z₀ : 𝒮 → augmented_index_sum) (z₀ : 𝒮 → ℝ) (I₀ : Finset prime_measure_index) (s : ScaleStepHypotheses A n 𝒮) :
    configuration_permutation_subgroup × (s.V → augmented_index_sum) × Finset prime_measure_index :=
  if h : ∃ p, prime_label_admissibility K Z₀ z₀ I₀ s p then h.choose else (1, s.Z, s.I)

theorem independent_subfamily_spec {K : BlockMatrixModel A n} {Z₀ : 𝒮 → augmented_index_sum} {z₀ : 𝒮 → ℝ} {I₀ : Finset prime_measure_index}
    {s : ScaleStepHypotheses A n 𝒮} (h : ∃ p, prime_label_admissibility K Z₀ z₀ I₀ s p) :
    prime_label_admissibility K Z₀ z₀ I₀ s (exists_independent_subfamily_span_eq K Z₀ z₀ I₀ s) := by
  unfold exists_independent_subfamily_span_eq
  split
  · next h' => exact h'.choose_spec
  · contradiction

theorem wem_100 (I₀ : Finset prime_measure_index) : weighted_witt_matrix_condition I₀ 1 := by
  unfold weighted_witt_matrix_condition
  exact PrimeLocalAnalysis.reindex_eq_self_iff_mem_stabilizer.mpr (one_mem _)

theorem weighted_matrix_independent_subfamily (K : BlockMatrixModel A n) (Z₀ : 𝒮 → augmented_index_sum) (z₀ : 𝒮 → ℝ) (I₀ : Finset prime_measure_index)
    (s : ScaleStepHypotheses A n 𝒮) : weighted_witt_matrix_condition I₀ (exists_independent_subfamily_span_eq K Z₀ z₀ I₀ s).1 := by
  unfold exists_independent_subfamily_span_eq
  split
  · next h => exact h.choose_spec.1
  · exact wem_100 I₀

def next (K : BlockMatrixModel A n) (Z₀ : 𝒮 → augmented_index_sum) (z₀ : 𝒮 → ℝ) (I₀ : Finset prime_measure_index) (s : ScaleStepHypotheses A n 𝒮) :
    ScaleStepHypotheses A n 𝒮 where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  vertex_fintype := inferInstance
  vertex_decidable_eq := inferInstance
  relation_fintype := inferInstance
  decidable_eq := inferInstance
  Z := Sum.elim s.Z (exists_independent_subfamily_span_eq K Z₀ z₀ I₀ s).2.1
  z := Sum.elim s.z s.z
  w := split_weights s.w
  a := sum_weights s.a s.a
  y := s.y ⊞₂ (exists_independent_subfamily_span_eq K Z₀ z₀ I₀ s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1
  I := (exists_independent_subfamily_span_eq K Z₀ z₀ I₀ s).2.2

def exp_bound_of_based_comparison (K : BlockMatrixModel A n) (Z₀ : 𝒮 → augmented_index_sum) (z₀ : 𝒮 → ℝ) (I₀ : Finset prime_measure_index) (s₀ : ScaleStepHypotheses A n 𝒮) :
    ℕ → ScaleStepHypotheses A n 𝒮
  | 0 => s₀
  | l + 1 => next K Z₀ z₀ I₀ (exp_bound_of_based_comparison K Z₀ z₀ I₀ s₀ l)

structure ScaleExtensionConditions (K : BlockMatrixModel A n) (Z₀ : 𝒮 → augmented_index_sum) (z₀ : 𝒮 → ℝ) (I₀ : Finset prime_measure_index) (N : ℕ)
    (g : ℝ) (l : ℕ) (s : ScaleStepHypotheses A n 𝒮) : Prop where
  finite_index_condition_3 : CharZeroCoordinateData (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 0
  size : ∀ α, K.prime_parameter_2 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  disjoint_span_image_1 : Disjoint I₀ s.I
  dep : ∀ α, DependsOn (s.Z α) (s.I : Set prime_measure_index)
  frame : ∀ P, projective_direction_relation P fun α => s.w α ∘ Sum.inr
  rep : K.LieRepresentationData (Sum.elim Z₀ s.Z) s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.eval_append_rename_right 60 + 1)
  lie_102 : s.c + 1 = 2 ^ (l + 1)
  gram : g_of_lefschetz_and_symmetric_operators K.S s.a 0 = √2 ^ l * g

theorem two_pow_succ_le_of_scale_separation {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem scale_extension_step {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (hD : prime_exponent_bound) {Z₀ : 𝒮 → augmented_index_sum} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset prime_measure_index} (h_le_8020 : ∀ s, DependsOn (Z₀ s) (I₀ : Set prime_measure_index)) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : ScaleStepHypotheses A n 𝒮} (hl : l < K.j₀) (I : ScaleExtensionConditions K Z₀ z₀ I₀ N g l s) :
    ScaleExtensionConditions K Z₀ z₀ I₀ N g (l + 1) (next K Z₀ z₀ I₀ s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := two_pow_succ_le_of_scale_separation hK hl
    have h₂ := hK.mul_pow_le_geometric_moment (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.lie_102]
  obtain ⟨g', Z', I', hk, hdisj, h_linIndep_45, hframe, h_loc_16461, hrep, h_loc_3952⟩ :=
    hD K hK Z₀ s.Z z₀ s.z I₀ s.I s.w s.a s.y s.e 100 s.c I.finite_index_condition_3 I.disjoint_span_image_1 h_le_8020 I.dep I.frame I.rep hc
  obtain ⟨_, d₁, e₁, f₁, c₁, r₁, g₁⟩ :=
    independent_subfamily_spec ⟨(g', Z', I'), hk, hdisj, h_linIndep_45, hframe, h_loc_16461, hrep, h_loc_3952⟩
  refine ⟨c₁, ?_, ?_, d₁, e₁, f₁, r₁, ?_, ?_, ?_⟩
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
    rw [g₁, I.gram, pow_succ]
    ring

theorem comparison_induction {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (hD : prime_exponent_bound) {Z₀ : 𝒮 → augmented_index_sum} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset prime_measure_index} (h_le_8020 : ∀ s, DependsOn (Z₀ s) (I₀ : Set prime_measure_index)) {N : ℕ} {g : ℝ}
    {s₀ : ScaleStepHypotheses A n 𝒮} (h₀ : ScaleExtensionConditions K Z₀ z₀ I₀ N g 0 s₀) :
    ∀ l ≤ K.j₀, ScaleExtensionConditions K Z₀ z₀ I₀ N g l (exp_bound_of_based_comparison K Z₀ z₀ I₀ s₀ l)
  | 0, _ => h₀
  | l + 1, hl => scale_extension_step hK hD h_le_8020 hl (comparison_induction hK hD h_le_8020 h₀ l (Nat.le_of_succ_le hl))

theorem sequence_level_of_scale_extension {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) (hM : prime_index_condition) (hB : separated_scale_invariance_and_permutation) (hR : lie_representation_approximation_bounds)
    {Z₀ : 𝒮 → augmented_index_sum} {z₀ : 𝒮 → ℝ} {I₀ : Finset prime_measure_index} (hz₀ : ∀ s, K.prime_parameter_2 ≤ z₀ s)
    (hS : Fintype.card 𝒮 ≤ K.Q ^ 15 * 2 ^ K.r) {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ}
    {l : ℕ} {s : ScaleStepHypotheses A n 𝒮} (hl : l ≤ K.j₀) (I : ScaleExtensionConditions K Z₀ z₀ I₀ N g l s) :
    K.sequence_level_condition (K.Q ^ 43) s.y ∧ isi_100 s.y.exists_maximal_ideal_of_valuation ≤ √2 ^ l * g + 2 ^ l * (2 * K.eval_append_rename_right 60) := by
  have h₄ := two_pow_succ_le_of_scale_separation hK hl
  have h_loc_4449 := hK.mul_pow_le_geometric_moment (i := 42) (j := 43) (by norm_num)
  have h_loc_20529 := hK.mul_pow_le_geometric_moment (i := 42) (j := 59) (by norm_num)
  have h_loc_5989 := hK.mul_pow_le_geometric_moment (i := 57) (j := 60) (by norm_num)
  have h_loc_20465 := I.lie_102
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card (𝒮 ⊕ s.V) ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h_le_1103 : Fintype.card s.V ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      I.card.trans (Nat.mul_le_mul_left _ hN)
    have bounded_field_representation_one : K.Q ^ 15 * 2 ^ K.r ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    calc Fintype.card (𝒮 ⊕ s.V) = Fintype.card 𝒮 + Fintype.card s.V := Fintype.card_sum
      _ ≤ 2 ^ (l + 1) * (K.Q ^ 15 * 2 ^ K.r) := by rw [pow_succ]; nlinarith
      _ ≤ 4 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ h₄
      _ = 4 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r :=
        Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)] : 4 * K.Q ^ 57 ≤ K.Q ^ 60)
  have hsize : ∀ α, K.prime_parameter_2 ≤ Sum.elim z₀ s.z α := by
    rintro (α | α)
    · exact hz₀ α
    · exact I.size α
  have extended_function_family := ((hB K hK).1 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 10 I.finite_index_condition_3 hsize hcard
    (by norm_num)).1
  have h_loc_6445 := (hR K hK (Sum.elim Z₀ s.Z) s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c extended_function_family I.rep
    I.rep (by norm_num) (by norm_num) (by linarith)).2.2.1
  have torsion_points_modular_matrix_property := hK.one_le_eval_append_rename_right_of_le_sixty (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left torsion_points_modular_matrix_property h2
  have hlo_101 := I.err
  rw [I.gram] at h_loc_6445
  linarith [(abs_sub_le_iff.1 h_loc_6445).1]

section Split
variable {K : BlockMatrixModel A n} {σ : Type} [Fintype σ] [DecidableEq σ] [exponent_vector_bound σ]

def split (K : BlockMatrixModel A n) (σ : Type) :
    {l : σ × K.C // l.2 ≠ ∅} ⊕ {l : σ × K.C // ¬l.2 ≠ ∅} ≃ σ × K.C :=
  Equiv.sumCompl fun l : σ × K.C => l.2 ≠ ∅

theorem card_subtype_le_card_mul_pow (p : σ × K.C → Prop) [DecidablePred p] :
    Fintype.card {l // p l} ≤ Fintype.card σ * 2 ^ K.r := by
  refine (Fintype.card_subtype_le p).trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_finset]

theorem minor_empty_restriction (P : A.IntegralFieldRealization) :
    projective_direction_relation P fun (α : σ) (x : {l : σ × K.C // ¬l.2 ≠ ∅}) => K.exists_complementary_rank_minor σ α x.1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg α => ?_
  have h := congrFun hg ⟨(α, ∅), by simp⟩
  have hr : ∀ β, K.exists_complementary_rank_minor σ β (α, ∅) = if α = β then 1 else 0 := fun β => by
    simp only [BlockMatrixModel.exists_complementary_rank_minor, BlockMatrixModel.row]
    split_ifs <;> simp_all [K.mon_empty]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, hr] at h
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)] at h
  simpa using h

theorem weighted_matrix_reindex_zero {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) (Z : σ × K.C → augmented_index_sum) :
    uniform_polynomial_criterion (permute_configuration 1 Z) (cont_diff_at_complex_linear_apply (fun v => v ∘ e.symm) (Z ∘ e)) ((0 : ℕ) * K.π) := by
  have h : ∀ ω, ¬∃ x, permute_configuration 1 Z x ω ≠ cont_diff_at_complex_linear_apply (fun v => v ∘ e.symm) (Z ∘ e) x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [permute_configuration, cont_diff_at_complex_linear_apply, PrimeLocalAnalysis.reindex_eq_self_iff_mem_stabilizer.mpr (one_mem _), Function.comp_apply,
      Equiv.apply_symm_apply]
    first | rfl | simp
  simp only [uniform_polynomial_criterion, Nat.cast_zero, zero_mul]
  exact (PrimeLocalAnalysis.FiniteMeasureModels.measure_eq_zero_of_forall_not h).le

theorem complementary_minor_reindex {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) :
    weight_map_compatible (fun v => v ∘ e.symm) (K.exists_complementary_rank_minor σ) (fun α => K.exists_complementary_rank_minor σ α ∘ e) := by
  refine ⟨⟨fun _ _ => rfl, fun u => ⟨u ∘ e, by funext l; simp⟩⟩, fun α v => ?_⟩
  simp only [gram_form_eq_quadratic_of_sum]
  rw [← Equiv.sum_comp e]
  simp

end Split

end DisjointPrimeBlocks

open DisjointPrimeBlocks in
theorem disjoint_index_blocks : DisjointIndexBlocks := by
  intro hM hRK hB hR hD A n K hK σ _ _ _ Z z I₀ I a y h_loc_16461 hcard hdisj h_arg_10334 h_linIndep_45 hrep
  let e := split K σ
  let Z₀ : {l : σ × K.C // l.2 ≠ ∅} → augmented_index_sum := fun s => Z s.1
  let z₀ : {l : σ × K.C // l.2 ≠ ∅} → ℝ := fun s => K.image_kernel_factorizations z s.1
  let s₀ : ScaleStepHypotheses A n {l : σ × K.C // l.2 ≠ ∅} :=
    ⟨{l : σ × K.C // ¬l.2 ≠ ∅}, σ, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => Z x.1, fun x => K.image_kernel_factorizations z x.1, fun α => K.exists_complementary_rank_minor σ α ∘ e, a, y, K.eval_append_rename_right 60, 1, I⟩
  have h_loc_22377 : Sum.elim Z₀ s₀.Z = Z ∘ e := by
    funext x
    cases x <;> rfl
  have h_le_5623 : Sum.elim z₀ s₀.z = K.image_kernel_factorizations z ∘ e := by
    funext x
    cases x <;> rfl
  have h_loc_3537 : Fintype.card σ * 2 ^ K.r ≤ K.Q ^ 15 * 2 ^ K.r := Nat.mul_le_mul_right _ hcard
  have h_le_8020 : ∀ s, DependsOn (Z₀ s) (I₀ : Set prime_measure_index) := by
    rintro ⟨⟨α, c⟩, hc⟩
    exact h_arg_10334 α c hc
  have h_loc_3692 : CharZeroCoordinateData (Sum.elim Z₀ s₀.Z) (Sum.elim z₀ s₀.z) 0 := by
    rw [h_loc_22377, h_le_5623]
    exact w_arith.E.RelationTerm.finite_measure_spec Z (K.image_kernel_factorizations z) 0 h_loc_16461 e.toEmbedding
  have h_loc_1029 : K.LieRepresentationData (Sum.elim Z₀ s₀.Z) s₀.w a y (K.eval_append_rename_right 60) 100 1 := by
    rw [h_loc_22377]
    have h := (hRK K hK Z (K.exists_complementary_rank_minor σ)).carry (Z ∘ e) (fun v => v ∘ e.symm)
      (fun α => K.exists_complementary_rank_minor σ α ∘ e) 1 a y (K.eval_append_rename_right 60) 100 0 1 h_loc_16461.1 (weighted_matrix_reindex_zero e Z) (complementary_minor_reindex e)
      (by simpa using hrep)
    simpa using h
  have h₀ : ScaleExtensionConditions K Z₀ z₀ I₀ (K.Q ^ 15 * 2 ^ K.r) (g_of_lefschetz_and_symmetric_operators K.S a 0) 0 s₀ :=
    { finite_index_condition_3 := h_loc_3692
      size := fun _ => le_max_left _ _
      card := by
        show Fintype.card {l : σ × K.C // ¬l.2 ≠ ∅} ≤ 2 ^ 0 * (K.Q ^ 15 * 2 ^ K.r)
        rw [_root_.pow_zero, one_mul]
        exact (card_subtype_le_card_mul_pow (K := K) (fun l : σ × K.C => ¬l.2 ≠ ∅)).trans h_loc_3537
      disjoint_span_image_1 := hdisj
      dep := by
        rintro ⟨⟨α, c⟩, hc⟩
        simp only [not_not] at hc
        subst hc
        exact h_linIndep_45 α
      frame := minor_empty_restriction
      rep := h_loc_1029
      err := by simp [s₀]
      lie_102 := by simp [s₀]
      gram := by simp [s₀] }
  refine ⟨fun l => (exp_bound_of_based_comparison K Z₀ z₀ I₀ s₀ l).y, fun l => (exists_independent_subfamily_span_eq K Z₀ z₀ I₀ (exp_bound_of_based_comparison K Z₀ z₀ I₀ s₀ l)).1,
    fun l => weighted_matrix_independent_subfamily K Z₀ z₀ I₀ _, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact sequence_level_of_scale_extension hK hM hB hR (fun _ => le_max_left _ _)
    ((card_subtype_le_card_mul_pow (K := K) (fun l : σ × K.C => l.2 ≠ ∅)).trans h_loc_3537) le_rfl hl
    (comparison_induction hK hD h_le_8020 h₀ l hl)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
