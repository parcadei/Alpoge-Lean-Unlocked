import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

namespace prime_bound_of_matrix_estimate

theorem div_le_of_triple_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem neg_le_div_of_triple_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem div_le_of_triple_product_le {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem div_le_add_div_of_pos {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_le_sum_div_of_pos {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem sum_div_le_add_error {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem div_scale_le_of_mul_bound {l lm g r σ J : ℝ} (hσ : 0 < σ) (blo_104 : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ blo_104)]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem normalized_error_estimate {Γ X io Ψ₁ h_loc_7115 e σ J ε : ℝ} (hσ : 0 < σ) (blo_104 : 0 < J) (h_loc_3846 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - h_loc_7115 + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - h_loc_7115 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ blo_104
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have projection_relations_vanish : σ * J * (0 - Ψ₁ / (σ * J) - h_loc_7115 / (σ * J) + ε) = -Ψ₁ - h_loc_7115 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, projection_relations_vanish]
  linarith

theorem residue_polynomial_scale_bound {h_arg_13991 g σ J GradedFractionGenerators residue_polynomial_1 h_loc_18743 len io X Γ Ψ₁ h_loc_7115 e e' ε : ℝ} (hσ : 0 < σ) (blo_104 : 0 < J)
    (h_loc_24386 : 0 ≤ X) (hX1 : X ≤ 1) (h_loc_4062 : 0 ≤ h_arg_13991) (hG : 0 ≤ GradedFractionGenerators) (h_loc_11775 : 0 ≤ residue_polynomial_1) (hx : g * σ ≤ GradedFractionGenerators + 1)
    (h_loc_20222 : GradedFractionGenerators * (h_arg_13991 - residue_polynomial_1) ≤ h_loc_18743) (hix : h_loc_18743 * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - h_loc_7115 + e)
    (h_le_3117 : GradedFractionGenerators * residue_polynomial_1 + h_arg_13991 ≤ e') (hlo_101 : e + e' ≤ ε * (σ * J)) :
    (h_arg_13991 / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - h_loc_7115 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ blo_104
  have h1 : h_arg_13991 * (g * σ) * X ≤ h_arg_13991 * (GradedFractionGenerators + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx h_loc_4062) h_loc_24386
  have h2 : GradedFractionGenerators * (h_arg_13991 - residue_polynomial_1) * X ≤ h_loc_18743 * X := mul_le_mul_of_nonneg_right h_loc_20222 h_loc_24386
  have h3 : (GradedFractionGenerators * residue_polynomial_1 + h_arg_13991) * X ≤ GradedFractionGenerators * residue_polynomial_1 + h_arg_13991 :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG h_loc_11775) h_loc_4062) hX1
  have e1 : h_arg_13991 * (GradedFractionGenerators + 1) * X = GradedFractionGenerators * (h_arg_13991 - residue_polynomial_1) * X + (GradedFractionGenerators * residue_polynomial_1 + h_arg_13991) * X := by ring
  have key : h_arg_13991 * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - h_loc_7115 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((h_arg_13991 / J * g - Γ) * X) = h_arg_13991 * (g * σ) * X - Γ * σ * J * X := by field_simp
  have projection_relations_vanish : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - h_loc_7115 / (σ * J) + ε) =
      len - Ψ₁ - h_loc_7115 + ε * (σ * J) := by field_simp
  rw [eL, projection_relations_vanish]
  exact key

section RankLevelSizeBounds
variable {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n}

theorem normalized_eval_le_two_div_sq (h : K.ScaleSeparationBounds_1) : K.eval_append_rename_right 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sigma_bounds_in_terms_of_lambda.1
  have hl := h.eventually_lambda_pos
  have hQ := h.prime_pow_pos 2
  have e : K.eval_append_rename_right 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.one_le_signature hQ, e]
  linarith

theorem four_div_scale_product_le (h : K.ScaleSeparationBounds_1) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sigma_bounds_in_terms_of_lambda.1
  have hl := h.eventually_one_le_scale_1
  have hQ := h.prime_pow_pos 2
  have blo_104 : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.mul_pow_le_of_mul_le (by norm_num : 2 < 60)).trans h.scale_power_mul_succ_le
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have h_le_3401 : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.scale_j_pos.le
  rw [div_le_div_iff₀ (mul_pos h.one_le_signature h.scale_j_pos) hQ]
  linarith

theorem triple_scale_error_le {m : ℕ} (h : K.ScaleSeparationBounds_1) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.hundred_le_Q
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have h_loc_16921 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have abv_100 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [h_loc_16921, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem scaled_parameter_lower_bounds {m : ℕ} (h : K.ScaleSeparationBounds_1) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.eval_append_rename_right 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := normalized_eval_le_two_div_sq h
  have a2 := four_div_scale_product_le h
  have a3 := triple_scale_error_le h hQ
  have hσ := h.one_le_signature
  have blo_104 := h.scale_j_pos
  have hc : 0 < K.sig * K.J := mul_pos hσ blo_104
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have evr_100 : K.eval_append_rename_right 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have blm_100 : K.eval_append_rename_right 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right evr_100 blo_104.le
    have def_100 : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have evr_100 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have blm_100 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

theorem residue_polynomial_half_bound (h : K.ScaleSeparationBounds_1) : K.Q * K.sig * K.S.residue_polynomial_1 + K.J / 2 ≤ 2 * (K.eval_append_rename_right 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.sigma_bounds_in_terms_of_lambda.2, h.eventually_lambda_pos]
  have h_loc_11775 := h.bounded_complexity_polynomial_locus.2.1
  have h_le_5126 : K.S.residue_polynomial_1 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.bounded_complexity_polynomial_locus.1, h.bounded_complexity_polynomial_locus.2.2.1]
  have hQ := h.re_quadratic_form_pos
  have a1 : K.Q * K.sig * K.S.residue_polynomial_1 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) h_le_5126 h_loc_11775 (mul_nonneg hQ.le h.eventually_lambda_pos.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.eval_append_rename_right 60 * K.J := by
    rw [BlockMatrixModel.ScaleSeparationBounds_1.scale_eq_div_pow]
    ring
  have a2 : K.Q * K.eval_append_rename_right 60 = K.eval_append_rename_right 59 := h.scale_mul_successor 59
  have a3 : K.eval_append_rename_right 59 ≤ K.eval_append_rename_right 2 := h.weighted_valuation_bound (by norm_num)
  have le_one_sub_inv_mul : 1 ≤ K.eval_append_rename_right 2 := h.one_le_eval_append_rename_right_of_le_sixty (by norm_num)
  have blo_104 := h.scale_j_pos
  have iterate_two_pow_le_ack : K.eval_append_rename_right 59 * K.J ≤ K.eval_append_rename_right 2 * K.J := mul_le_mul_of_nonneg_right a3 blo_104.le
  have iterate_ack_le_higher_ack : K.J ≤ K.eval_append_rename_right 2 * K.J := le_mul_of_one_le_left blo_104.le le_one_sub_inv_mul
  rw [e, a2] at a1
  linarith

end RankLevelSizeBounds

section CMFieldProperties_1
variable {A : MaskedCoefficientBounds} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : PrimeTestData K dep τ}

theorem representative_mem_generated_sublattice (V : a.WeightedRepresentativeFamily) (x : G.WeightedResidueData dep (ι → K.C → ℤ)) : A.GeneratedSublattice (V.val x) :=
  MaskedCoefficientBounds.generated_sublattice_act _ ((V.fin _ _).2 _)

theorem residue_degree_bound {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.GeneratedSublattice (f i)) (x : BoundedLatticePairs α) :
    A.GeneratedSublattice (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact MaskedCoefficientBounds.generated_sublattice_sup ih ih'
  | inf x y ih ih' => exact MaskedCoefficientBounds.generated_sublattice_inf ih ih'

theorem projective_coordinate_bound (S S' : A.M.Sub Unit) : 0 ≤ Con_101.rel S S' ∧ Con_101.rel S S' ≤ 1 := by
  have h1 : Con_101.val (S ⊓ S') ≤ Con_101.val S := Con_101.strict.monotone inf_le_left
  have h2 : Con_101.val S ≤ Con_101.val (⊤ : A.M.Sub Unit) := Con_101.strict.monotone le_top
  have h3 : Con_101.val (⊥ : A.M.Sub Unit) ≤ Con_101.val (S ⊓ S') := Con_101.strict.monotone bot_le
  have h4 : Con_101.val (⊥ : A.M.Sub Unit) = 0 := CompleteValuedLattice.val_bot
  have h5 : Con_101.val (⊤ : A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  unfold Con_101.rel
  constructor <;> linarith

end CMFieldProperties_1

section FiniteVariableData
variable {A : MaskedCoefficientBounds} {T : FiniteVariableData} {K : BlockMatrixModel A T.n} {a : PrimeTestData K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)

def solution_residue_data (x : E.PrimeListAlgorithms.EtaleSolution T) : G.WeightedResidueData T.dep (T.ι → K.C → ℤ) :=
  G.WeightedResidueData.map (fun v : E.PrimeListAlgorithms.WittCoordinateLift T => c v.1) x

def optional_vertex_coordinates (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c

variable {c}

theorem generated_eval_solution_residues (V : a.WeightedRepresentativeFamily) (x : BoundedLatticePairs (E.PrimeListAlgorithms.EtaleSolution T)) :
    A.GeneratedSublattice (x.eval fun b => V.val (solution_residue_data c b)) :=
  residue_degree_bound (fun _ => representative_mem_generated_sublattice V _) x

theorem residue_data_zero (hz : c T.o = 0) (s t : FilteredNilpotentGenerators T.dep → ℝ≥0) (β : ℝ) :
    solution_residue_data c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.WeightedResidueData T.dep (T.ι → K.C → ℤ))) hz

theorem residue_data_singleton_formula (hz : c T.o = 0) (s : Pri_101.RationalUltrascale) (ϖ : T.ι) (g θ : ℝ) :
    solution_residue_data c (G.RationalUltrascale.mab_100 T.dep s (0 : E.PrimeListAlgorithms.WittCoordinateLift T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.o097893 T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.o097893 T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.WeightedResidueData T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem zero_mem_coordinate_box (hadm : ∀ v, a.SmallRangeSequence (c v)) : ∀ o, a.SmallRangeSequence (optional_vertex_coordinates c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem residue_data_preserves_relation {m : ℕ} (hadm : ∀ v, a.SmallRangeSequence (c v)) {b : E.PrimeListAlgorithms.EtaleSolution T}
    (hb : E.PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m b) : a.AffineRelationSystem (solution_residue_data c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem box_parametrization_solution_residue {m : ℕ} (hadm : ∀ v, a.SmallRangeSequence (c v)) {x : BoundedLatticePairs (E.PrimeListAlgorithms.EtaleSolution T)}
    (hx : x.box_parametrization_principle (E.PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m)) : (x.map (solution_residue_data c)).box_parametrization_principle a.AffineRelationSystem :=
  BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (q' := a.AffineRelationSystem) (g := fun b => BoundedLatticePairs.atom (solution_residue_data c b))
    (fun _ hb => residue_data_preserves_relation hadm hb) hx

theorem solution_residue_coordinate_eq {m : ℕ} (hz : c T.o = 0) (h_loc_18716 : ∀ v ∈ T.small, norm_condition_at K a.q a.InvolutionPreservingRepresentation (c v)) :
    ∀ (o : Option T.V) (b : E.PrimeListAlgorithms.EtaleSolution T), E.PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m b → E.PrimeListAlgorithms.EtaleSolution.solution_matches_option T o b →
      (solution_residue_data c b).y = optional_vertex_coordinates c o ∨ ((solution_residue_data c b).y = 0 ∧ (solution_residue_data c b).s ≤ (solution_residue_data c b).t) ∨
        (optional_vertex_coordinates c o = 0 ∧ norm_condition_at K a.q a.InvolutionPreservingRepresentation (solution_residue_data c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, h_loc_18716 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.PrimeListAlgorithms.EtaleSolution.FunctionFieldFrameBounds T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz

theorem mapped_solution_product_bound {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : BoundedLatticePairs (E.PrimeListAlgorithms.EtaleSolution T)}
    (hw : matrix_list_prod_bound x ≤ 35 * m ^ 3) :
    matrix_list_prod_bound (x.map (solution_residue_data c)) ≤ K.Q := by
  rw [Pri_101.prime_power_bound_condition.list_prod_bound_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem sum_mapped_solution_product_bound {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : BoundedLatticePairs (E.PrimeListAlgorithms.EtaleSolution T)}
    (hw : matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ 35 * m ^ 3) :
    matrix_list_prod_bound (x.map (solution_residue_data c)) + matrix_list_prod_bound (x'.map (solution_residue_data c)) ≤ K.Q := by
  rw [Pri_101.prime_power_bound_condition.list_prod_bound_map, Pri_101.prime_power_bound_condition.list_prod_bound_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

end FiniteVariableData


section MarkedSubalgebraFamily
variable {A : MaskedCoefficientBounds} {T : FiniteVariableData} {K : BlockMatrixModel A T.n} {a : PrimeTestData K T.dep T.τ} {Q' : ℕ} {M : A.Pol_101}
  {y : T.V → T.ι → A.Pol_101} {e : T.V → T.ι → ℕ}

def frobenius_lift_index (s : Pri_101.RationalUltrascale) (K : BlockMatrixModel A T.n) (f : w_arith.Pad_200 T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊

def polynomial_atlas_of_frobenius (y : T.V → T.ι → A.Pol_101) (s : Pri_101.RationalUltrascale) (K : BlockMatrixModel A T.n) (r : w_arith.WeightedFiniteSupport T.ι T.V)
    (f : w_arith.Pad_200 T.ι T.V) : A.Pol_101 :=
  y r.z f.ϖ ^ frobenius_lift_index s K f

theorem rule_value_dvd (wed_100 : AdmissibleVertexLabels T Q' K.J a.q M y e) {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules)
    {f : w_arith.Pad_200 T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((wed_100.height_data_reindex r hr) f hf).1

theorem uniformizer_value_ne_zero (hM : M ≠ 0) (wed_100 : AdmissibleVertexLabels T Q' K.J a.q M y e) {r : w_arith.WeightedFiniteSupport T.ι T.V}
    (hr : r ∈ T.rules) {f : w_arith.Pad_200 T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ rule_value_dvd wed_100 hr hf))

theorem frobenius_value_ne_zero {s : Pri_101.RationalUltrascale} (hM : M ≠ 0) (wed_100 : AdmissibleVertexLabels T Q' K.J a.q M y e)
    {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) {f : w_arith.Pad_200 T.ι T.V} (hf : f ∈ r.pl) :
    polynomial_atlas_of_frobenius y s K r f ≠ 0 :=
  pow_ne_zero _ (uniformizer_value_ne_zero hM wed_100 hr hf)

theorem frobenius_lift_rule_bound {s : Pri_101.RationalUltrascale} {m : ℕ} (hK : K.ScaleSeparationBounds_1) (hT : E.PrimeListAlgorithms.CubicSplittingHeightData T s m)
    (wed_100 : AdmissibleVertexLabels T Q' K.J a.q M y e) {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules)
    {f : w_arith.Pad_200 T.ι T.V} (hf : f ∈ r.pl) : log_residue_norm (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((wed_100.height_data_reindex r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have blo_104 := hK.scale_j_pos
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left blo_104.le (by linarith)
  linarith

theorem scaled_degree_floor_bounds (s : Pri_101.RationalUltrascale) (K : BlockMatrixModel A T.n) (f : w_arith.Pad_200 T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (frobenius_lift_index s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ frobenius_lift_index s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩

variable {m₀ : A.Pol_101} {select_player_value : List T.V} {c : T.V → T.ι → K.C → ℤ}

theorem local_coeff_zero (wed_100 : AdmissibleVertexLabels T Q' K.J a.q M y e) (hc : PrimeTestNondegeneracy a select_player_value y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun wed_100.zero l)

theorem label_eq_zero_of_rule_mismatch (wed_100 : AdmissibleVertexLabels T Q' K.J a.q M y e) (hc : PrimeTestNondegeneracy a select_player_value y e m₀ c)
    {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases wed_100.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0

theorem frobenius_lift_value_bound (hM : M ≠ 0) (wed_100 : AdmissibleVertexLabels T Q' K.J a.q M y e) (hc : PrimeTestNondegeneracy a select_player_value y e m₀ c)
    {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ select_player_value) {f : w_arith.Pad_200 T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (uniformizer_value_ne_zero hM wed_100 hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero

end MarkedSubalgebraFamily

section Laws
variable {A : MaskedCoefficientBounds} {T : FiniteVariableData} {K : BlockMatrixModel A T.n} {a : PrimeTestData K T.dep T.τ} {Q' : ℕ} {M m₀ : A.Pol_101}
  {select_player_value : List T.V} {y : T.V → T.ι → A.Pol_101} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}

theorem admissible_representative_estimate (V : a.WeightedRepresentativeFamily) (s : Pri_101.RationalUltrascale) (m : ℕ) (hK : K.ScaleSeparationBounds_1)
    (hT : E.PrimeListAlgorithms.CubicSplittingHeightData T s m) (bounded_field_representation_one : finite_variable_condition T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (h_loc_20222 : prime_atlas_condition K a.q M)
    (wed_100 : AdmissibleVertexLabels T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ select_player_value ∧ a.admissible_prime_weights r.ω)
    (hc : PrimeTestNondegeneracy a select_player_value y e m₀ c) (h_loc_19072 : number_field_matrix_condition_8 V) (exh_100 : ∀ x : A.Pol_101, 0 ≤ log_residue_norm x)
    (h_le_3337 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) (x x' : BoundedLatticePairs (E.PrimeListAlgorithms.EtaleSolution T))
    (hx : x.box_parametrization_principle (E.PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m)) (hx' : x'.box_parametrization_principle (E.PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m))
    (hw : matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (solution_residue_data c b)) ≤
      V.val (solution_residue_data c ⟨0, 0, Pi.single β 1, 0⟩))
    (h_loc_11894 : ((x.eval fun b => V.val (solution_residue_data c b)) ⊔ (x'.eval fun b => V.val (solution_residue_data c b))) ⊓
      V.val (solution_residue_data c (G.RationalUltrascale.mat_100 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (solution_residue_data c b))) :
    ((r.pl.map fun f => log_residue_norm (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        Con_101.rel (x.eval fun b => V.val (solution_residue_data c b)) (x'.eval fun b => V.val (solution_residue_data c b)) ≤
      (r.pl.map fun f => A.B.prime_pair_weight_2 a.q (polynomial_atlas_of_frobenius y s K r f) (x.eval fun b => V.val (solution_residue_data c b))
          (x'.eval fun b => V.val (solution_residue_data c b)) / (K.sig * K.J)).sum -
        a.relation_witness_row (c r.z) (x.eval fun b => V.val (solution_residue_data c b)) / (K.sig * K.J) -
        a.relation_witness_row 0 (x'.eval fun b => V.val (solution_residue_data c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := local_coeff_zero wed_100 hc
  have hβ' : ∀ β, (x.map (solution_residue_data c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [BoundedLatticePairs.ring_expr_eval_map, ← residue_data_zero hz]
    exact hβ β
  have h_loc_22479 : ((x.map (solution_residue_data c)).eval V.val ⊔ (x'.map (solution_residue_data c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), r.γ * s.N⟩ ≤ (x'.map (solution_residue_data c)).eval V.val := by
    rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map, ← residue_data_zero hz]
    exact h_loc_11894
  have hL := h_loc_19072 (c r.z) r.ω (r.γ * s.N) (x.map (solution_residue_data c)) (x'.map (solution_residue_data c)) (hc.adm r.z)
    (hS r hr).2 (h_le_3337 r hr).1 (label_eq_zero_of_rule_mismatch wed_100 hc hr) (box_parametrization_solution_residue hc.adm hx)
    (box_parametrization_solution_residue hc.adm hx') (sum_mapped_solution_product_bound hQ hw) hβ' h_loc_22479
  rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map] at hL
  have hW := generated_eval_solution_residues (c := c) V x
  have hW' := generated_eval_solution_residues (c := c) V x'
  have h_loc_3846 := (K.S.exists_bihomogeneous_coordinates.twist.configuration_mem_of_cases a.q a.Λ _ _ hW hW').1
  have hlo_101 := (scaled_parameter_lower_bounds hK hQ).1
  have torsion_points_modular_matrix_property := mul_nonneg (hK.scale_function_pos 2).le hK.scale_j_pos.le
  have hlen := bounded_field_representation_one r hr
  rcases mat_106 : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact normalized_error_estimate hK.one_le_signature hK.scale_j_pos h_loc_3846 hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [mat_106]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, h_loc_7537⟩ := (h_le_3337 r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.one_le_signature.le
    obtain ⟨continuous_matrix_eq, differential_eq⟩ := scaled_degree_floor_bounds s K f hx0
    have hne_106 : (0 : ℝ) ≤ frobenius_lift_index s K f := Nat.cast_nonneg _
    have h_loc_11775 := hK.bounded_complexity_polynomial_locus.2.1
    have h_loc_20991 := (h_loc_20222 _ (frobenius_lift_index s K f) (rule_value_dvd wed_100 hr hf)).2
    have hix := (K.S.exists_bihomogeneous_coordinates.len.index a.q (polynomial_atlas_of_frobenius y s K r f) _ _ ⊥
      (frobenius_value_ne_zero hM wed_100 hr hf) hW hW').2.2
    have h_loc_4062 := frobenius_lift_rule_bound hK hT wed_100 hr hf
    have h_loc_5163 : (frobenius_lift_index s K f : ℝ) * K.S.residue_polynomial_1 ≤ K.Q * K.sig * K.S.residue_polynomial_1 :=
      mul_le_mul_of_nonneg_right (continuous_matrix_eq.trans (mul_le_mul_of_nonneg_right h_loc_7537 hK.one_le_signature.le)) h_loc_11775
    have h_le_3117 := residue_polynomial_half_bound hK
    obtain ⟨h_loc_24386, hX1⟩ := projective_coordinate_bound (x.eval fun b => V.val (solution_residue_data c b))
      (x'.eval fun b => V.val (solution_residue_data c b))
    exact residue_polynomial_scale_bound hK.one_le_signature hK.scale_j_pos h_loc_24386 hX1 (exh_100 _) hne_106 h_loc_11775 differential_eq h_loc_20991 hix hL
      (e' := 2 * (K.eval_append_rename_right 2 * K.J)) (by linarith) (by linarith)
  · rw [mat_106] at hlen
    simp at hlen

def vertex_label_construction (V : a.WeightedRepresentativeFamily) (s : Pri_101.RationalUltrascale) (m : ℕ) (hK : K.ScaleSeparationBounds_1)
    (hT : E.PrimeListAlgorithms.CubicSplittingHeightData T s m) (bounded_field_representation_one : finite_variable_condition T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (h_loc_20222 : prime_atlas_condition K a.q M)
    (wed_100 : AdmissibleVertexLabels T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ select_player_value ∧ a.admissible_prime_weights r.ω)
    (hc : PrimeTestNondegeneracy a select_player_value y e m₀ c) (htop : relation_witness_row_upper_bound V) (h_le_8740 : relation_witness_row_lower_bound V) (hcon : prime_pair_weight_upper_bound V)
    (h_loc_19072 : number_field_matrix_condition_8 V) (exh_100 : ∀ x : A.Pol_101, 0 ≤ log_residue_norm x)
    (h_le_3337 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.PrimeListAlgorithms.ValuedLatticeRealization T s m (fun v l => log_residue_norm (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (solution_residue_data c b)
  Ψ o S := a.relation_witness_row (optional_vertex_coordinates c o) S / (K.sig * K.J)
  io S S' := A.B.prime_local_pairing a.q S S' / (K.sig * K.J)
  reindex_sigma_of_admissible r f S S' := A.B.prime_pair_weight_2 a.q (polynomial_atlas_of_frobenius y s K r f) S S' / (K.sig * K.J)
  pairing_eval_nonneg x x' := div_nonneg (K.S.exists_bihomogeneous_coordinates.twist.configuration_mem_of_cases a.q a.Λ _ _ (generated_eval_solution_residues V x)
      (generated_eval_solution_residues V x')).1 (mul_pos hK.one_le_signature hK.scale_j_pos).le
  reindexed_sum_le_depth_mul_rel r hr f hf S S' := by
    have hle := (K.S.exists_bihomogeneous_coordinates.len.le a.q (polynomial_atlas_of_frobenius y s K r f) S S' (frobenius_value_ne_zero hM wed_100 hr hf)).2
    rw [polynomial_atlas_of_frobenius, (h_loc_20222 _ _ (rule_value_dvd wed_100 hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((h_le_3337 r hr).2 f hf).2.1 hK.one_le_signature.le
    refine div_scale_le_of_mul_bound hK.one_le_signature hK.scale_j_pos
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (projective_coordinate_bound S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (scaled_degree_floor_bounds s K f hx0).1 (exh_100 _)
  reindexed_sum_triangle r hr f hf S S' S'' := div_le_add_div_of_pos (mul_pos hK.one_le_signature hK.scale_j_pos)
      (K.S.exists_bihomogeneous_coordinates.len.exi_200 a.q _ S S' S'' (frobenius_value_ne_zero hM wed_100 hr hf))
  sup_le_add r hr f hf x x' S := div_le_sum_div_of_pos (mul_pos hK.one_le_signature hK.scale_j_pos)
      (K.S.exists_bihomogeneous_coordinates.len.index a.q _ _ _ S (frobenius_value_ne_zero hM wed_100 hr hf) (generated_eval_solution_residues V x)
        (generated_eval_solution_residues V x')).1
  inf_le_add r hr f hf x x' S := div_le_sum_div_of_pos (mul_pos hK.one_le_signature hK.scale_j_pos)
      (K.S.exists_bihomogeneous_coordinates.len.index a.q _ _ _ S (frobenius_value_ne_zero hM wed_100 hr hf) (generated_eval_solution_residues V x)
        (generated_eval_solution_residues V x')).2.1
  top o x hx hw := by
    have h := htop (optional_vertex_coordinates c o) (x.map (solution_residue_data c)) (zero_mem_coordinate_box hc.adm o)
      (box_parametrization_solution_residue hc.adm hx) (mapped_solution_product_bound hQ hw)
    rw [BoundedLatticePairs.ring_expr_eval_map] at h
    exact div_le_of_triple_le (mul_pos hK.one_le_signature hK.scale_j_pos)
      (mul_nonneg (hK.scale_function_pos 2).le hK.scale_j_pos.le) h (scaled_parameter_lower_bounds hK hQ).1
  configuration_mem_of_cases o x x' := sum_div_le_add_error (mul_pos hK.one_le_signature hK.scale_j_pos)
      (K.S.exists_bihomogeneous_coordinates.twist.configuration_mem_of_cases a.q (a.mv (optional_vertex_coordinates c o) • a.Λ) _ _ (generated_eval_solution_residues V x)
        (generated_eval_solution_residues V x')).2 (scaled_parameter_lower_bounds hK hQ).2
  eq_zero_of_mem_kernel o b hb hf := neg_le_div_of_triple_le (mul_pos hK.one_le_signature hK.scale_j_pos)
      (mul_nonneg (hK.scale_function_pos 2).le hK.scale_j_pos.le)
      (h_le_8740 (optional_vertex_coordinates c o) (solution_residue_data c b) (zero_mem_coordinate_box hc.adm o) (residue_data_preserves_relation hc.adm hb)
        (solution_residue_coordinate_eq (local_coeff_zero wed_100 hc) hc.small o b hb hf)) (scaled_parameter_lower_bounds hK hQ).1
  con r hr f hf := by
    obtain ⟨-, mat_106⟩ := h_le_3337 r hr
    obtain ⟨h_linIndep_45, hg0, h_loc_7537⟩ := mat_106 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.one_le_signature.le
    obtain ⟨eva_108, hdvd⟩ := frobenius_lift_value_bound hM wed_100 hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (frobenius_lift_index s K f) (f.g * s.N)
      (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) h_linIndep_45 eva_108 hdvd (h_loc_20222 _ _ (rule_value_dvd wed_100 hr hf)).1 h_loc_7537 (scaled_degree_floor_bounds s K f hx0).1
      (scaled_degree_floor_bounds s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← residue_data_singleton_formula (local_coeff_zero wed_100 hc) s f.ϖ f.g r.θ] at h
    exact div_le_of_triple_product_le (mul_pos hK.one_le_signature hK.scale_j_pos) h (scaled_parameter_lower_bounds hK hQ).1
  bound_le_norm_mul_pow r hr x x' hx hx' _ _ hw hβ h_loc_11894 :=
    admissible_representative_estimate V s m hK hT bounded_field_representation_one hQ hM h_loc_20222 wed_100 hS hc h_loc_19072 exh_100 h_le_3337 hr x x' hx hx' hw hβ h_loc_11894

end Laws

end prime_bound_of_matrix_estimate

open prime_bound_of_matrix_estimate in
theorem core_valuation_condition_holds : core_valuation_condition := by
  intro h_loc_2879 h_loc_8965 A T K a V s m Q' M m₀ select_player_value y e c hK hT bounded_field_representation_one hQ hM h_loc_20222 wed_100 hS hc htop h_le_8740 hcon
    h_loc_19072
  obtain ⟨-, -, -, h_le_3337, -⟩ := h_loc_8965 T K s m hT hQ
  exact ⟨vertex_label_construction V s m hK hT bounded_field_representation_one hQ hM h_loc_20222 wed_100 hS hc htop h_le_8740 hcon h_loc_19072
      (fun x => (h_loc_2879 x x).1) h_le_3337,
    fun x => congrArg Con_101.val (BoundedLatticePairs.ring_expr_eval_map V.val (solution_residue_data c) x).symm⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
