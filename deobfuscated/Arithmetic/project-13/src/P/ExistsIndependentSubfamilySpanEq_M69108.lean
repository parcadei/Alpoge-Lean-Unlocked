import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.AlgebraicIndependentOfAdjoinEqTop_M78089
import P.ExistsBoundedLocalIdealExpansion_M19127
import P.RepresentsUltralimitScalarAction_M69696
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188
import P.NormKroneckerEqMul_M07387
import P.FiltrationSumProjection_M65838
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.MatrixFamilyPairingComm_M10674
import P.LogQuadraticBound_M82282
import P.IntegralBoundLeOne_M09622
import P.ResidueMeasureTheorem_M77512
import P.ExistsBoundedCounterexampleCondition_M60024

section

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

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (weighted_monomial_index cont_diff_at_complex_linear_apply)
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open Ari_102 MetricCone

private theorem convolution_valuation_eq {L : Type*} [CompleteValuedLattice L] (u v : Mri_100 L) : u.exists_maximal_ideal_of_valuation ⊞₂ v.exists_maximal_ideal_of_valuation = (u ⊞₂ v).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

private theorem quadratic_error_le {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (com_109 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (polynomial_span_condition_holds : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have galois_compatibility_of_surjective_hom : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs com_109
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have wei_121 : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg com_109 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have pullback_vector_eq : k * e ≤ k := mul_le_of_le_one_right com_109 e1
  have intertwine_transformed_operator : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_le_4695 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem core_hypotheses_hold : core_hypotheses_1 := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp blo_104 hδ hdist hb hX hY
  show (k : ℝ) * A.projective_residue_value q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + (k : ℝ) ^ 2 / 2 + δ * (2 * isi_100 x.exists_maximal_ideal_of_valuation + k))
  have hX' : -A.prime_local_weight_1 q Λ (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ X := hX
  have hY' : A.prime_local_weight_1 q Λ x ≤ Y := hY
  have h_le_5361 : Real.log q * dist p Λ ≤ J * (isi_100 x.exists_maximal_ideal_of_valuation + δ) := hdist
  have hb' : Real.log q * (A.exi_101 q).b x Λ + J * isi_100 x.exists_maximal_ideal_of_valuation ^ 2 - δ * J * isi_100 x.exists_maximal_ideal_of_valuation ≤
      Real.log q * (A.exi_101 q).b x p := by
    rw [← pairing_self_eq_norm_sq]; exact hb
  have hI : A.type_a_weight_parity_condition ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) := (MaskedCoefficientBounds.type_a_weight_parity_condition.algebraic_independent_of_adjoin_eq_top hT).smul _
  have hIR : weighted_atlas_transform.is_bounded_integral_filtration ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) R :=
    ((number_field_zeta_condition.PrimeDistributions_1.subspace_filtration_bound T).smul k).mono (by simpa using hk)
  have hind : A.prime_local_weight_1 q p ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) = -((k : ℝ) * A.projective_residue_value q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have height_bound_scaled_monomial : A.prime_local_weight_1 q p (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤
      A.prime_local_weight_1 q p x + A.prime_local_weight_1 q p ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) R hp hR hx hI hxR hIR
  have hlip : |A.prime_local_weight_1 q p (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) - A.prime_local_weight_1 q Λ (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T)| ≤
      Real.log q * (isi_100 (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation * dist p Λ) :=
    (hB.exists_eval_growth_lipschitz q p Λ hp hΛ).2.1 _
  have h_loc_19254 := (abs_le.1 hlip).1
  have hxp : A.prime_local_weight_1 q p x = A.prime_local_weight_1 q Λ x + Real.log q * ((A.exi_101 q).b x Λ - (A.exi_101 q).b x p) := by
    unfold MaskedCoefficientBounds.prime_local_weight_1; ring
  have e1 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ≤ 1 := by
    have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
    have exists_computable_growth_exponent := (number_field_zeta_condition.PrimeDistributions_1.subspace_filtration_bound (M := A.M) T).exists_computable_growth_exponent.exists_uniform_weight_power_bound
        (Nat.cast_nonneg _) hm.le
    exact (Mri_100.size_le_of_bounded_filtration hm _).trans (by simpa using exists_computable_growth_exponent)
  have hV : (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation ⊞₂ (k : ℝ≥0) • (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation := by
    rw [← convolution_valuation_eq, Mri_100.filtration_value_smul]
  have polynomial_span_condition_holds : isi_100 (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ^ 2 =
      isi_100 x.exists_maximal_ideal_of_valuation ^ 2 + (k : ℝ) ^ 2 * isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation ^ 2 + 2 *
              ((k : ℝ) * matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation) := by
    rw [hV, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm x.exists_maximal_ideal_of_valuation, NNReal.coe_natCast, mul_pow]
  have hcs : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ≤ isi_100 x.exists_maximal_ideal_of_valuation * isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation :=
    (le_abs_self _).trans ((abs_bilinear_form_le_1 _ _).trans_eq (mul_comm _ _))
  set a := isi_100 x.exists_maximal_ideal_of_valuation
  set v := isi_100 (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation
  set e := isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation
  set s := matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation
  have a0 : 0 ≤ a := matrix_norm_nonneg _
  have v0 : 0 ≤ v := matrix_norm_nonneg _
  have e0 : 0 ≤ e := matrix_norm_nonneg _
  have com_109 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := quadratic_error_le a0 v0 e0 e1 com_109 hδ polynomial_span_condition_holds (by rw [mul_comm]; exact hcs)
  have h_loc_14705 := mul_le_mul_of_nonneg_left key blo_104
  have h_loc_17015 := mul_le_mul_of_nonneg_left h_le_5361 v0
  have h_le_8727 : A.prime_local_weight_1 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have h_loc_13353 : -A.prime_local_weight_1 q p (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) ≤ X + v * (J * (a + δ)) := by linarith
  have h_loc_7879 : (k : ℝ) * A.projective_residue_value q p T ≤
      A.prime_local_weight_1 q p x - A.prime_local_weight_1 q p (x ⊞₂ (k : ℝ≥0) • Mri_100.algebraic_independent_of_adjoin_eq_top T) + C * R * Real.log (2 * R) := by
        linarith
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (weighted_monomial_index cont_diff_at_complex_linear_apply)
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem bounded_metric_extension_property {A : MaskedCoefficientBounds} (g : configuration_permutation_subgroup) (T : A.M.Sub Unit) :
    A.toNormalizedMeasureAction.aeval_preserves_congruence g (Mri_100.algebraic_independent_of_adjoin_eq_top T) = Mri_100.algebraic_independent_of_adjoin_eq_top (A.exists_bounded_metric_extension g T) := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [A.toNormalizedMeasureAction.action_step]
  simp only [Mri_100.single_step_apply]
  split_ifs <;> simp [MaskedCoefficientBounds.exists_bounded_metric_extension]

private theorem valuation_aeval_congr {A : MaskedCoefficientBounds} (g : configuration_permutation_subgroup) (y : A.M.F) :
    A.toNormalizedMeasureAction.aeval_preserves_congruence g y.exists_maximal_ideal_of_valuation = (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation := by
  show A.toNormalizedMeasureAction.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)) =
    (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).represents_ultralimit_scalar_action (-(A.toNormalizedMeasureAction.aeval_preserves_congruence g y).mul_volume_ball_le_lintegral_of_circle_average)
  rw [A.toNormalizedMeasureAction.permutation_scalar_action, A.toNormalizedMeasureAction.projection_coloring_invariant]

private theorem permute_subspace_inv_cancel {A : MaskedCoefficientBounds} (g : configuration_permutation_subgroup) (S : A.M.Sub Unit) : A.exists_bounded_metric_extension g (A.exists_bounded_metric_extension g⁻¹ S) = S := by
  simp only [MaskedCoefficientBounds.exists_bounded_metric_extension]
  rw [← A.arithmeticAction_1.mul g g⁻¹ Unit S, mul_inv_cancel, A.arithmeticAction_1.one]

theorem core_estimate_holds : core_estimate_2 := by
  intro A C J c log_104 eL eg q Λ p g x x' S K exists_ring_maps_with_nilpotent_images hS hK hp blo_104 hc hx' hU hL hg
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have analytic_condition_12 : A.exists_bounded_metric_extension g (A.exists_bounded_metric_extension g⁻¹ S) = S := permute_subspace_inv_cancel g S
  have h_loc_14079 : A.GeneratedSublattice (A.exists_bounded_metric_extension g⁻¹ S) := hS.arithmeticAction_1 g⁻¹
  have integral_base_of_positive_level := (exists_ring_maps_with_nilpotent_images.configuration_mem_of_cases q p S K hS hK).2
  have h_loc_6244 := hU (S ⊔ K) (Or.inl rfl)
  have h_loc_22622 := hU (S ⊓ K) (Or.inr rfl)
  have h_loc_24946 := hL K
  have h_loc_23631 := hL (A.exists_bounded_metric_extension g⁻¹ S)
  have h_loc_10597 := (exists_ring_maps_with_nilpotent_images.inv q g p).1 _ h_loc_14079
  have h_loc_2942 := (exists_ring_maps_with_nilpotent_images.inv q g Λ).1 _ h_loc_14079
  rw [analytic_condition_12] at h_loc_10597 h_loc_2942
  have hgp : (A.exi_101 q).compact_chart_density_gluing (g • p) = 0 := by rw [(A.density_smul q g p).1]; exact hp
  have t2 := (exists_ring_maps_with_nilpotent_images.exists_eval_growth_lipschitz q (g • p) p hgp hp).1 S
  have h_loc_18714 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) x - val T * x.mul_volume_ball_le_lintegral_of_circle_average :=
      fun T => by
    rw [Mri_100.bilinear_form_centered hm, Mri_100.residual_total_eq_val]
  have h_loc_13389 : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A.exists_bounded_metric_extension g⁻¹ S)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (g • x) - val S * x.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [← A.toNormalizedMeasureAction.pairing_permutation_invariant g, valuation_aeval_congr, valuation_aeval_congr, bounded_metric_extension_property, analytic_condition_12, Mri_100.bilinear_form_centered hm,
        Mri_100.residual_total_eq_val,
      A.toNormalizedMeasureAction.projection_coloring_invariant]
    rfl
  have derivation_of_vanishing_relations := Mri_100.bilinear_difference_le_value_gap (le_sup_right : K ≤ S ⊔ K) hc
  have exists_natural_matrix_embedding := Mri_100.bilinear_difference_lower_bound (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top S) x' x
  have power_growth_estimate_of_le_pow := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ K)) x x'
  have polynomial_bound_by_sixth_power := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top S) x (g • x)
  have evr_100 := Ari_102.PrimeLocalAnalysis.AverageEstimates.integral_bound_le_one hm S
  have blm_100 := Ari_102.PrimeLocalAnalysis.AverageEstimates.integral_bound_le_one hm (S ⊓ K)
  have d1 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg evr_100
  have d2 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg blm_100
  have d3 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg evr_100
  have orbit_height : val (S ⊔ K) * x.mul_volume_ball_le_lintegral_of_circle_average + val (S ⊓ K) * x.mul_volume_ball_le_lintegral_of_circle_average = val S * x.mul_volume_ball_le_lintegral_of_circle_average + val K * x.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [← add_mul, ← add_mul, Con_101.sym_101]
  have hrel := Con_101.rel_eq_val_sup_sub S K
  have hB : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊔ K)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ K)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - matrix_family_bilinear_form
      (Mri_100.algebraic_independent_of_adjoin_eq_top K).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation -
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A.exists_bounded_metric_extension g⁻¹ S)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ≤
               c * Con_101.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, h_loc_13389, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB blo_104
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum CharZeroCoordinateData DisjointConjugateSupports)
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

private theorem coordinate_data_zero {β : Type} [Fintype β] {V : β → augmented_index_sum} {w : β → ℝ} {I : Finset prime_measure_index}
    (h : DisjointConjugateSupports V w I) : CharZeroCoordinateData V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, weighted_family_self])⟩

private theorem prime_parameter_le_kernel_factor {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.prime_parameter_2 ≤ z α) (l : σ × K.C) : K.prime_parameter_2 ≤ K.image_kernel_factorizations z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ subset_parameter K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.bounded_complexity_polynomial_locus.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem finite_compatibility : core_finiteness := by
  intro finite_family_eq finite_index_spec_1 natural_number_bound_2 weighted_product_bound_2 A n ι _ _ K dep τ h_loc_15005 h_loc_8965
  obtain ⟨finite_measure_spec, -, -, -, -, -, -, finite_measure_condition_holds, finite_set_condition_holds, -⟩ := w_arith.E.residue_measure_theorem
  have exists_bihomogeneous_coordinates := finite_family_eq K dep τ h_loc_15005.num h_loc_8965
  obtain ⟨h_arg_7383, I₁, -, h_le_924⟩ := finite_measure_condition_holds (∅ : Finset prime_measure_index) (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inl))
  obtain ⟨h_arg_10352, I₂, hdisj, h_le_7201⟩ := finite_measure_condition_holds I₁ (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inr))
  have h_loc_3692 := finite_set_condition_holds h_arg_7383 (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inl)) 0 0 h_arg_10352 (fun _ _ => 0)
    (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ h_le_7201 hdisj (by intro b x y h; rfl) h_le_924.1
    (coordinate_data_zero h_le_924) (fun _ => le_rfl) (by simp [Ari_102.PrimeLocalAnalysis.thi_100])
  set Z : FiniteRelationWitnesses K dep × K.C → augmented_index_sum := Sum.elim h_arg_7383 h_arg_10352 ∘ Equiv.sumProdDistrib _ _ _ with int_109
  have h_loc_16461 : CharZeroCoordinateData Z (K.image_kernel_factorizations (hom_100 K dep)) 0 := by
    have := finite_measure_spec _ _ _ h_loc_3692 (Equiv.sumProdDistrib (prime_place_data K dep) (NormalizedWeightCoordinates dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [int_109]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have h_loc_23306 : CharZeroCoordinateData (Z ∘ Prod.map Sum.inl id) (K.image_kernel_factorizations (hom_100 K dep ∘ Sum.inl)) 0 :=
    finite_measure_spec _ _ _ h_loc_16461 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have h_loc_996 : CharZeroCoordinateData (Z ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) (K.image_kernel_factorizations (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ)) 0 :=
    finite_measure_spec _ _ _ h_loc_16461 ⟨Prod.map (exists_valuation_adapted_coordinates K dep τ) id, exists_bihomogeneous_coordinates.zero_one_two_injective.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := finite_index_spec_1 K h_loc_15005 (Z ∘ Prod.map Sum.inl id) (hom_100 K dep ∘ Sum.inl) (coordinate_local_weight K dep τ)
    h_loc_23306 (fun x => (exists_bihomogeneous_coordinates.size (.inl x)).1) exists_bihomogeneous_coordinates.card.2.1 exists_bihomogeneous_coordinates.sum.1
  obtain ⟨yp, h_loc_4630, hyp, -⟩ := finite_index_spec_1 K h_loc_15005 Z (hom_100 K dep) (relation_witness_weight K dep τ) h_loc_16461
    (fun x => (exists_bihomogeneous_coordinates.size x).1) exists_bihomogeneous_coordinates.card.1 exists_bihomogeneous_coordinates.sum.2.1
  have h_loc_9773 : ∀ α : NormalizedWeightCoordinates dep, K.Pol_100 (exponent_vector_bound.int α) ((hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ) α) := fun α => by
    rw [← exists_bihomogeneous_coordinates.kind.2 α]
    exact (exists_bihomogeneous_coordinates.size _).1
  choose Θ hΘ using fun ω => finite_index_spec_1 K h_loc_15005 (Z ∘ Prod.map (exists_valuation_adapted_coordinates K dep τ) id) (hom_100 K dep ∘ exists_valuation_adapted_coordinates K dep τ)
    (exists_rational_intertwiner_of_weight_vanishing K dep τ ω) h_loc_996 h_loc_9773 exists_bihomogeneous_coordinates.card.2.2 (exists_bihomogeneous_coordinates.sum.2.2 ω)
  have ha0 : ∀ x : FiniteRelationWitnesses K dep × Fin n, x.1 ∉ Set.range Sum.inl → exists_polynomial_circuit_coefficients K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have h_loc_15600 : K.LieRepresentationData Z (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) y₀ (K.eval_append_rename_right 60) 100 1 :=
    natural_number_bound_2 K h_loc_15005.num Sum.inl Z _ _ _ _ _ _ h_loc_16461.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (FiniteRelationWitnesses K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ exists_bihomogeneous_coordinates.card.1
  obtain ⟨U, h, hU⟩ := weighted_product_bound_2 K h_loc_15005.num Z (K.image_kernel_factorizations (hom_100 K dep)) (K.exists_complementary_rank_minor _) (exists_polynomial_circuit_coefficients K dep τ) y₀ h_loc_16461
    (prime_parameter_le_kernel_factor h_loc_15005.num fun x => (exists_bihomogeneous_coordinates.size x).2) hcard h_loc_15600
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjoint_span_image_1 := hdisj
    left_depends_on_primes := fun x c => h_le_924.1 (x, c)
    depends_on_right := fun x c => h_le_7201.1 (x, c)
    finite_index_condition_3 := h_loc_16461
    adapted_coordinate_data := h_loc_996
    left_representation := hy₀
    representation_data := h_loc_15600
    local_section_value_2 := ⟨h_loc_4630, hyp⟩
    lie_representation_data := fun ω => (hΘ ω).2.1
    lie_representation := fun ω => natural_number_bound_2 K h_loc_15005.num (exists_valuation_adapted_coordinates K dep τ) Z _ _ _ _ _ _ h_loc_16461.1 exists_bihomogeneous_coordinates.zero_one_two_injective
      exists_bihomogeneous_coordinates.kind.2 (exists_bihomogeneous_coordinates.adapted_coordinate_eq ω).1 (exists_bihomogeneous_coordinates.adapted_coordinate_eq ω).2 (hΘ ω).2.1
    weighted_product_bound_2 := hU }⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
