import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem prime_factor_sum_eq_log_nat_abs (x : ℤ) : w_arith.derivation_finset_prod x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w_arith.derivation_finset_prod]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [w_arith.derivation_finset_prod, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

theorem sum_fin_eq_list_map_sum {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_eq_list_map_sum F l]
    simp

theorem div_le_of_triple_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b) (hε : 3 * b ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem neg_le_div_of_triple_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a) (hε : 3 * b ≤ ε * c) :
    -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem div_le_of_triple_product_le {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J) (hε : 3 * (b * J) ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem div_le_add_div_of_pos {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') : a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_le_sum_div_of_pos {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem sum_div_le_add_error {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4) (hε : 4 ≤ ε * c) :
    p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem scaled_ratio_le_product {l lm lp g r σ J : ℝ} (hσ : 0 < σ) (blo_104 : 0 < J) (h : l ≤ lm * (g * σ) * r) (e : lp = lm) :
    l / (σ * J) ≤ lp / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ blo_104), e]
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff blo_104.ne']
  ring

theorem log_sum_error_bound {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ h_loc_7115 E ε : ℝ} (hσ : 0 < σ) (blo_104 : 0 < J)
    (abv_100 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I) (hL : I ≤ γ * σ * J * R - Ψ₁ - h_loc_7115 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤ ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_loc_7115 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ blo_104
  have eA : ∑ i, lm i * (g i * σ) * R = (σ * J) * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff blo_104.ne']
    ring
  have eB : ∑ i, ln i = (σ * J) * ∑ i, ln i / (σ * J) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (ln i) hc.ne').symm
  have h := abv_100.trans hL
  rw [Finset.sum_sub_distrib, eA, eB] at h
  refine le_of_mul_le_mul_left ?_ hc
  have e₁ : σ * J * (Ψ₁ / (σ * J)) = Ψ₁ := mul_div_cancel₀ _ hc.ne'
  have e₀ : σ * J * (h_loc_7115 / (σ * J)) = h_loc_7115 := mul_div_cancel₀ _ hc.ne'
  have projection_relations_vanish : σ * J * (∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_loc_7115 / (σ * J) + ε) =
      σ * J * ∑ i, ln i / (σ * J) - σ * J * (Ψ₁ / (σ * J)) - σ * J * (h_loc_7115 / (σ * J)) + σ * J * ε := by ring
  have eL : σ * J * (((∑ i, lm i / J * g i) - γ) * R) = σ * J * ((∑ i, lm i / J * g i) * R) - γ * σ * J * R := by
    ring
  rw [projection_relations_vanish, e₁, e₀, eL]
  linarith

theorem indexed_log_sum_error_bound {α : Type} (l : List α) (lm ln g : α → ℝ) {σ J γ R I Ψ₁ h_loc_7115 E ε : ℝ} (hσ : 0 < σ)
    (blo_104 : 0 < J) (abv_100 : ∑ i : Fin l.length, (lm l[i] * (g l[i] * σ) * R - ln l[i]) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - h_loc_7115 + E) (hE : E ≤ ε * (σ * J)) :
    ((l.map fun f => lm f / J * g f).sum - γ) * R ≤
      (l.map fun f => ln f / (σ * J)).sum - Ψ₁ / (σ * J) - h_loc_7115 / (σ * J) + ε := by
  rw [← sum_fin_eq_list_map_sum, ← sum_fin_eq_list_map_sum]
  exact log_sum_error_bound (fun i => lm l[i]) (fun i => ln l[i]) (fun i => g l[i]) hσ blo_104 abv_100 hL hE

section RankLevelSizeBounds
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : BlockMatrixModel d n}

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
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by ring
    linarith
  · have evr_100 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have blm_100 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

end RankLevelSizeBounds

section CMFieldProperties_1
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : BlockMatrixModel d n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : PrimeTestData K dep τ}

theorem PrimeTestData.WeightedRepresentativeFamily.representative_mem_generated_sublattice (V : a.WeightedRepresentativeFamily) (x : G.WeightedResidueData dep (ι → ℤ)) : A.GeneratedSublattice (V.val x) :=
  DenseRationalPlaceSystem.generated_sublattice_act _ ((V.fin _ _).2 _)

theorem residue_degree_bound {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.GeneratedSublattice (f i)) (x : BoundedLatticePairs α) : A.GeneratedSublattice (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact DenseRationalPlaceSystem.generated_sublattice_sup ih ih'
  | inf x y ih ih' => exact DenseRationalPlaceSystem.generated_sublattice_inf ih ih'

end CMFieldProperties_1

section FiniteVariableData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (T : FiniteVariableData) {K : BlockMatrixModel d T.n} (a : PrimeTestData K T.dep T.τ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)

def weighted_residue_data_of_etale_solution (x : PrimeListAlgorithms.EtaleSolution T) : G.WeightedResidueData T.dep (T.ι → ℤ) :=
  G.WeightedResidueData.map (fun v : PrimeListAlgorithms.WittCoordinateLift T => auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v.1) x

def optional_vertex_coordinates (o : Option T.V) : T.ι → ℤ := o.elim 0 (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e)

variable {T a y e}

theorem weighted_residue_eval_mem_sublattice (V : a.WeightedRepresentativeFamily) (x : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T)) :
    A.GeneratedSublattice (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) :=
  residue_degree_bound (fun _ => V.representative_mem_generated_sublattice _) x

theorem residue_transform_zero_1 (hz : auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e T.o = 0) (s t : FilteredNilpotentGenerators T.dep → ℝ≥0) (β : ℝ) :
    weighted_residue_data_of_etale_solution T a y e ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.WeightedResidueData T.dep (T.ι → ℤ))) hz

theorem residue_data_singleton_formula (hz : auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e T.o = 0) (s : Pri_101.RationalUltrascale) (ϖ : T.ι) (g θ : ℝ) :
    weighted_residue_data_of_etale_solution T a y e (G.RationalUltrascale.mab_100 T.dep s (0 : PrimeListAlgorithms.WittCoordinateLift T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0, G.o097893 T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  show (⟨auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e T.o, fun β => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.o097893 T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.WeightedResidueData T.dep (T.ι → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem zero_mem_coordinate_box (hadm : ∀ v, a.SmallRangeSequence (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v)) : ∀ o, a.SmallRangeSequence (optional_vertex_coordinates T a y e o)
  | none => fun l => by
    show |(((0 : T.ι → ℤ) l : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem affine_relation_residue_transform {m : ℕ} (hadm : ∀ v, a.SmallRangeSequence (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v)) {b : PrimeListAlgorithms.EtaleSolution T}
    (hb : PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m b) : a.AffineRelationSystem (weighted_residue_data_of_etale_solution T a y e b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem etale_solution_box_parametrization {m : ℕ} (hadm : ∀ v, a.SmallRangeSequence (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v)) {x : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T)}
    (hx : x.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m)) : (x.map (weighted_residue_data_of_etale_solution T a y e)).box_parametrization_principle a.AffineRelationSystem :=
  BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (q' := a.AffineRelationSystem) (g := fun b => BoundedLatticePairs.atom (weighted_residue_data_of_etale_solution T a y e b)) (fun _ hb => affine_relation_residue_transform hadm hb) hx

theorem solution_residue_coordinate_eq {m : ℕ} (hz : auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e T.o = 0)
    (h_loc_18716 : ∀ v ∈ T.small, norm_condition_at K a.q a.InvolutionPreservingRepresentation (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v)) :
    ∀ (o : Option T.V) (b : PrimeListAlgorithms.EtaleSolution T), PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m b → PrimeListAlgorithms.EtaleSolution.solution_matches_option T o b →
      (weighted_residue_data_of_etale_solution T a y e b).y = optional_vertex_coordinates T a y e o ∨
        ((weighted_residue_data_of_etale_solution T a y e b).y = 0 ∧ (weighted_residue_data_of_etale_solution T a y e b).s ≤ (weighted_residue_data_of_etale_solution T a y e b).t) ∨
        (optional_vertex_coordinates T a y e o = 0 ∧ norm_condition_at K a.q a.InvolutionPreservingRepresentation (weighted_residue_data_of_etale_solution T a y e b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, h_loc_18716 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ PrimeListAlgorithms.EtaleSolution.FunctionFieldFrameBounds T b) with h | ⟨h0, hst⟩
    · left
      show auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e b.y.1 = auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      show auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e b.y.1 = 0
      rw [h0]
      exact hz

theorem mapped_solution_product_bound {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T)} (hw : matrix_list_prod_bound x ≤ 35 * m ^ 3) :
    matrix_list_prod_bound (x.map (weighted_residue_data_of_etale_solution T a y e)) ≤ K.Q := by
  rw [Pri_101.prime_power_bound_condition.list_prod_bound_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem sum_mapped_solution_product_bound {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T)}
    (hw : matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ 35 * m ^ 3) : matrix_list_prod_bound (x.map (weighted_residue_data_of_etale_solution T a y e)) + matrix_list_prod_bound (x'.map (weighted_residue_data_of_etale_solution T a y e)) ≤ K.Q := by
  rw [Pri_101.prime_power_bound_condition.list_prod_bound_map, Pri_101.prime_power_bound_condition.list_prod_bound_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem auxiliary_transform_pos {v : T.V} {l : T.ι} (h : 0 < y v l) : 0 < auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v l :=
  mul_pos h (pow_pos (by exact_mod_cast a.q.2.pos) _)

theorem abs_dvd_auxiliary_transform (v : T.V) (l : T.ι) : ((y v l).natAbs : ℤ) ∣ auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v l :=
  dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _

end FiniteVariableData

section MarkedSubalgebraFamily
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {T : FiniteVariableData} {K : BlockMatrixModel d T.n} {a : PrimeTestData K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem ultrascale_product_nonneg {s : Pri_101.RationalUltrascale} {m : ℕ} (hT : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hK : K.ScaleSeparationBounds_1)
    {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) {f : w_arith.Pad_200 T.ι T.V} (hf : f ∈ r.pl) : 0 ≤ f.g * s.N * K.sig :=
  mul_nonneg (mul_nonneg ((hT.wf.rule r hr).2.2 f hf).2 s.period_index_pos.le) hK.one_le_signature.le

theorem prime_not_dvd_uniformizer_coordinate (wed_100 : AdmissibleExponentData T Q' K.J a.q y e) {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules)
    {f : w_arith.Pad_200 T.ι T.V} (hf : f ∈ r.pl) : ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
  fun h => ((wed_100.height_data_reindex r hr).1 f hf).2.1 (Int.natCast_dvd.2 h)

theorem uniformizer_values_pairwise_coprime (wed_100 : AdmissibleExponentData T Q' K.J a.q y e) {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) :
    Pairwise fun i j : Fin r.pl.length => Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
  intro i j hij
  have hlo_148 := (wed_100.height_data_reindex r hr).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hlo_148 i j i.2 j.2 h)
  · exact Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hlo_148 j i j.2 i.2 h))

theorem label_eq_zero_of_rule_mismatch (wed_100 : AdmissibleExponentData T Q' K.J a.q y e) {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) :
    ∀ l, r.ω l ≠ T.τ l → auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e r.z l = 0 := by
  intro l hl
  rcases wed_100.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · simp only [auxiliary_variable_polynomial_transform, h0, zero_mul]

end MarkedSubalgebraFamily

section Laws
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {T : FiniteVariableData} {K : BlockMatrixModel d T.n} {a : PrimeTestData K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem weighted_representative_transform_bound (V : a.WeightedRepresentativeFamily) (s : Pri_101.RationalUltrascale) (m : ℕ) (hQ : K.Q = 100 * m ^ 3) (wed_100 : AdmissibleExponentData T Q' K.J a.q y e)
    (hS : ∀ r ∈ T.rules, a.admissible_prime_weights r.ω) (h_loc_19072 : number_field_matrix_condition_8 V) (hadm : ∀ v, a.SmallRangeSequence (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v))
    (hz : auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e T.o = 0) {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1)
    (x x' : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T)) (hx : x.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m)) (hx' : x'.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m))
    (hw : matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) ≤
      V.val (weighted_residue_data_of_etale_solution T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (h_loc_11894 : ((x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) ⊔ (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b))) ⊓
      V.val (weighted_residue_data_of_etale_solution T a y e (G.RationalUltrascale.mat_100 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b))) :
    prime_local_pairing A a.q (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) ≤
      r.γ * s.N * K.sig * K.J * Con_101.rel (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) -
        a.relation_witness_row (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e r.z) (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) - a.relation_witness_row 0 (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) + K.eval_append_rename_right 2 * K.J := by
  have hβ' : ∀ β, (x.map (weighted_residue_data_of_etale_solution T a y e)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [BoundedLatticePairs.ring_expr_eval_map, ← residue_transform_zero_1 hz]
    exact hβ β
  have h_loc_22479 : ((x.map (weighted_residue_data_of_etale_solution T a y e)).eval V.val ⊔ (x'.map (weighted_residue_data_of_etale_solution T a y e)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β), r.γ * s.N⟩ ≤ (x'.map (weighted_residue_data_of_etale_solution T a y e)).eval V.val := by
    rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map, ← residue_transform_zero_1 hz]
    exact h_loc_11894
  have hL := h_loc_19072 (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e r.z) r.ω (r.γ * s.N) (x.map (weighted_residue_data_of_etale_solution T a y e))
    (x'.map (weighted_residue_data_of_etale_solution T a y e)) (hadm r.z) (hS r hr) hω (label_eq_zero_of_rule_mismatch wed_100 hr) (etale_solution_box_parametrization hadm hx)
    (etale_solution_box_parametrization hadm hx') (sum_mapped_solution_product_bound hQ hw) hβ' h_loc_22479
  rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map] at hL
  exact hL

theorem weighted_rule_lattice_comparison (V : a.WeightedRepresentativeFamily) (s : Pri_101.RationalUltrascale) (m : ℕ) (logarithmic_bound_data : SubmoduleLimitHypotheses) (hK : K.ScaleSeparationBounds_1) (hT : PrimeListAlgorithms.CubicSplittingHeightData T s m)
    (wed_100 : AdmissibleExponentData T Q' K.J a.q y e) {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) (x x' : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T)) :
    ∑ i : Fin r.pl.length, (w_arith.derivation_finset_prod (y r.z r.pl[i].ϖ) * (r.pl[i].g * s.N * K.sig) *
        Con_101.rel (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) -
      ArithmeticHypotheses.subobject_comparison_value A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sig) (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b))
        (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b))) ≤
      prime_local_pairing A a.q (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) := by
  have h := (logarithmic_bound_data.exact.polynomial_criterion_of_valuation_reduction A d a.q _ _ (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x)
    (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x')).2.2 (Fin r.pl.length)
    (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sig)
    (fun i => ultrascale_product_nonneg hT hK hr (List.getElem_mem i.2)) (fun i => prime_not_dvd_uniformizer_coordinate wed_100 hr (List.getElem_mem i.2))
    (uniformizer_values_pairwise_coprime wed_100 hr)
  simp only [← prime_factor_sum_eq_log_nat_abs] at h
  exact h

theorem admissible_representative_estimate (V : a.WeightedRepresentativeFamily) (s : Pri_101.RationalUltrascale) (m : ℕ) (logarithmic_bound_data : SubmoduleLimitHypotheses) (hK : K.ScaleSeparationBounds_1) (hT : PrimeListAlgorithms.CubicSplittingHeightData T s m)
    (hQ : K.Q = 100 * m ^ 3) (wed_100 : AdmissibleExponentData T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.admissible_prime_weights r.ω) (h_loc_19072 : number_field_matrix_condition_8 V)
    (hadm : ∀ v, a.SmallRangeSequence (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v)) (hz : auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e T.o = 0)
    {r : w_arith.WeightedFiniteSupport T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1) (x x' : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T))
    (hx : x.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m)) (hx' : x'.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m)) (hw : matrix_list_prod_bound x + matrix_list_prod_bound x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) ≤
      V.val (weighted_residue_data_of_etale_solution T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (h_loc_11894 : ((x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) ⊔ (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b))) ⊓
      V.val (weighted_residue_data_of_etale_solution T a y e (G.RationalUltrascale.mat_100 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b))) :
    ((r.pl.map fun f => w_arith.derivation_finset_prod (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        Con_101.rel (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) ≤
      (r.pl.map fun f => ArithmeticHypotheses.subobject_comparison_value A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b))
        (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) / (K.sig * K.J)).sum -
        a.relation_witness_row (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e r.z) (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) / (K.sig * K.J) -
        a.relation_witness_row 0 (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hL := weighted_representative_transform_bound V s m hQ wed_100 hS h_loc_19072 hadm hz hr hω x x' hx hx' hw hβ h_loc_11894
  have abv_100 := weighted_rule_lattice_comparison V s m logarithmic_bound_data hK hT wed_100 hr x x'
  have hlo_101 : K.eval_append_rename_right 2 * K.J ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
    have h3 := (scaled_parameter_lower_bounds hK hQ).1
    have h0 : 0 ≤ K.eval_append_rename_right 2 * K.J := mul_nonneg (hK.scale_function_pos 2).le hK.scale_j_pos.le
    linarith
  exact indexed_log_sum_error_bound r.pl (fun f => w_arith.derivation_finset_prod (y r.z f.ϖ))
    (fun f => ArithmeticHypotheses.subobject_comparison_value A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b))
      (x'.eval fun b => V.val (weighted_residue_data_of_etale_solution T a y e b)))
    (fun f => f.g * s.N) hK.one_le_signature hK.scale_j_pos abv_100 hL hlo_101

def vertex_label_construction (V : a.WeightedRepresentativeFamily) (s : Pri_101.RationalUltrascale) (m : ℕ) (logarithmic_bound_data : SubmoduleLimitHypotheses) (hK : K.ScaleSeparationBounds_1) (hT : PrimeListAlgorithms.CubicSplittingHeightData T s m)
    (hQ : K.Q = 100 * m ^ 3) (wed_100 : AdmissibleExponentData T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.admissible_prime_weights r.ω) (htop : relation_witness_row_upper_bound V)
    (h_le_8740 : relation_witness_row_lower_bound V) (hcon : prime_pair_weight_upper_bound V) (h_loc_19072 : number_field_matrix_condition_8 V) (hadm : ∀ v, a.SmallRangeSequence (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v))
    (hz : auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e T.o = 0) (h_loc_18716 : ∀ v ∈ T.small, norm_condition_at K a.q a.InvolutionPreservingRepresentation (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v))
    (h_loc_8965 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    PrimeListAlgorithms.ValuedLatticeRealization T s m (fun v l => w_arith.derivation_finset_prod (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (weighted_residue_data_of_etale_solution T a y e b)
  Ψ o S := a.relation_witness_row (optional_vertex_coordinates T a y e o) S / (K.sig * K.J)
  io S S' := prime_local_pairing A a.q S S' / (K.sig * K.J)
  reindex_sigma_of_admissible r f S S' := ArithmeticHypotheses.subobject_comparison_value A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) S S' / (K.sig * K.J)
  pairing_eval_nonneg x x' := div_nonneg (logarithmic_bound_data.exact.integral_base_of_positive_level A d a.q a.Λ _ _ (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x)
      (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x')).1 (mul_pos hK.one_le_signature hK.scale_j_pos).le
  reindexed_sum_le_depth_mul_rel r hr f hf S S' := scaled_ratio_le_product hK.one_le_signature hK.scale_j_pos
      (logarithmic_bound_data.steps.1 A (y r.z f.ϖ).natAbs _ S S' (ultrascale_product_nonneg hT hK hr hf)).2 (prime_factor_sum_eq_log_nat_abs _)
  reindexed_sum_triangle r hr f hf S S' S'' := div_le_add_div_of_pos (mul_pos hK.one_le_signature hK.scale_j_pos)
      (logarithmic_bound_data.steps.2.1 A (y r.z f.ϖ).natAbs _ S S' S'' (ultrascale_product_nonneg hT hK hr hf))
  sup_le_add r hr f hf x x' S := div_le_sum_div_of_pos (mul_pos hK.one_le_signature hK.scale_j_pos)
      ((logarithmic_bound_data.exact.polynomial_criterion_of_valuation_reduction A d a.q _ _ (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x) (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x')).2.1
        _ _ S (ultrascale_product_nonneg hT hK hr hf) (prime_not_dvd_uniformizer_coordinate wed_100 hr hf)).1
  inf_le_add r hr f hf x x' S := div_le_sum_div_of_pos (mul_pos hK.one_le_signature hK.scale_j_pos)
      ((logarithmic_bound_data.exact.polynomial_criterion_of_valuation_reduction A d a.q _ _ (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x) (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x')).2.1
        _ _ S (ultrascale_product_nonneg hT hK hr hf) (prime_not_dvd_uniformizer_coordinate wed_100 hr hf)).2
  top o x hx hw := by
    have h := htop (optional_vertex_coordinates T a y e o) (x.map (weighted_residue_data_of_etale_solution T a y e)) (zero_mem_coordinate_box hadm o) (etale_solution_box_parametrization hadm hx)
      (mapped_solution_product_bound hQ hw)
    rw [BoundedLatticePairs.ring_expr_eval_map] at h
    exact div_le_of_triple_le (mul_pos hK.one_le_signature hK.scale_j_pos) (mul_nonneg (hK.scale_function_pos 2).le hK.scale_j_pos.le) h
      (scaled_parameter_lower_bounds hK hQ).1
  configuration_mem_of_cases o x x' := sum_div_le_add_error (mul_pos hK.one_le_signature hK.scale_j_pos)
      (logarithmic_bound_data.exact.integral_base_of_positive_level A d a.q (a.mv (optional_vertex_coordinates T a y e o) • a.Λ) _ _ (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x)
        (weighted_residue_eval_mem_sublattice (y := y) (e := e) V x')).2 (scaled_parameter_lower_bounds hK hQ).2
  eq_zero_of_mem_kernel o b hb hf := neg_le_div_of_triple_le (mul_pos hK.one_le_signature hK.scale_j_pos)
      (mul_nonneg (hK.scale_function_pos 2).le hK.scale_j_pos.le)
      (h_le_8740 (optional_vertex_coordinates T a y e o) (weighted_residue_data_of_etale_solution T a y e b) (zero_mem_coordinate_box hadm o) (affine_relation_residue_transform hadm hb)
        (solution_residue_coordinate_eq hz h_loc_18716 o b hb hf)) (scaled_parameter_lower_bounds hK hQ).1
  con r hr f hf := by
    obtain ⟨-, mat_106⟩ := h_loc_8965 r hr
    obtain ⟨h_linIndep_45, hg0, h_loc_7537⟩ := mat_106 f hf
    have h := hcon (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e r.z) f.ϖ (y r.z f.ϖ).natAbs (f.g * s.N)
      (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N) (fun β => if G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hadm r.z) h_linIndep_45 (auxiliary_transform_pos ((wed_100.height_data_reindex r hr).1 f hf).1) (abs_dvd_auxiliary_transform r.z f.ϖ) hg0 h_loc_7537
      (fun β => by simp only [Finset.mem_singleton])
    rw [← residue_data_singleton_formula hz s f.ϖ f.g r.θ] at h
    exact div_le_of_triple_product_le (mul_pos hK.one_le_signature hK.scale_j_pos) h (scaled_parameter_lower_bounds hK hQ).1
  bound_le_norm_mul_pow r hr x x' hx hx' _ _ hw hβ h_loc_11894 :=
    admissible_representative_estimate V s m logarithmic_bound_data hK hT hQ wed_100 hS h_loc_19072 hadm hz hr (h_loc_8965 r hr).1 x x' hx hx' hw hβ h_loc_11894

end Laws

theorem core_valuation_condition_holds : core_valuation_condition := by
  intro logarithmic_bound_data h_loc_8965 hnum A d T K a V s m Q' y e hK hT hQ hQ' wed_100 hS htop h_le_8740 hcon h_loc_19072
  obtain ⟨-, hadm, hz, h_loc_18716⟩ := hnum T a Q' y e hK hQ' wed_100
  obtain ⟨-, -, h_le_3337⟩ := h_loc_8965 T K s m hT hQ
  exact ⟨vertex_label_construction V s m logarithmic_bound_data hK hT hQ wed_100 hS htop h_le_8740 hcon h_loc_19072 hadm hz h_loc_18716 h_le_3337,
    fun x => congrArg Con_101.val (BoundedLatticePairs.ring_expr_eval_map V.val (weighted_residue_data_of_etale_solution T a y e) x).symm⟩

end w_arith.E.RationalUltrascale
