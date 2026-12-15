import P.LocalLogBounds_M67108

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.number_field_zeta_condition E
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound list_prod_bound_map)

section CMFieldProperties_1
variable {ι V : Type} {e : ℝ}

def adjust_weights (e : ℝ) (r : WeightedFiniteSupport ι V) : WeightedFiniteSupport ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (perturb_constraint e)⟩ }

theorem perturbed_constraints_eq_map (o : V) (r : WeightedFiniteSupport ι V) : (adjust_weights e r).K o = (r.K o).map (perturb_constraint e) := by
  unfold WeightedFiniteSupport.K BoundedLatticePairs.map
  rw [BoundedLatticePairs.bind_bihomogeneous_fold, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ BoundedLatticePairs.atom (SevenIndexConstraint.t o {f.ϖ} ((1 - e) * f.g + ((1 - e) * r.θ - e))) =
    _ ⊓ BoundedLatticePairs.atom (SevenIndexConstraint.t o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
  rw [mul_add, add_sub_assoc]
  rfl

theorem adjusted_weight_mem_interval {θ k : ℝ} (he : 0 ≤ e) (lie_bracket_eq_zero_of_ne : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

theorem box_parametrization_map_perturbation {k : ℕ} {A : Set V} (he : 0 ≤ e) (lie_bracket_eq_zero_of_ne : e ≤ 1 / 4) (hk : 1 ≤ k) {x : BoundedLatticePairs (SevenIndexConstraint ι V)}
    (h : x.box_parametrization_principle fun a => a.AffineRelationSystem k ∧ a.GeneratedFunctionAlgebra A) (h' : x.box_parametrization_principle (threshold_constraint (2 * e))) :
    (x.map (perturb_constraint e)).box_parametrization_principle fun a => a.AffineRelationSystem k ∧ a.GeneratedFunctionAlgebra A := by
  induction x with
  | atom a =>
    cases a with
    | t z T θ => exact ⟨⟨h.1.1, adjusted_weight_mem_interval he lie_bracket_eq_zero_of_ne h' h.1.2.2⟩, h.2⟩
    | c ω γ =>
      have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end CMFieldProperties_1

@[reducible] def rescale_variable_data (e : ℝ) (T : FiniteVariableData) : FiniteVariableData := { T with rules := T.rules.map (adjust_weights e) }

variable {T : FiniteVariableData} {field_tower_polynomial_criterion : T.V → ℝ} {e : ℝ}

theorem perturbation_preserves_height_parameters (wf : T.AdmissibleHeightParameters) (he : 0 ≤ e) (lie_bracket_eq_zero_of_ne : e ≤ 1 / 4) (sp : residue_error_condition T field_tower_polynomial_criterion e) : (rescale_variable_data e T).AdmissibleHeightParameters := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg matrix_list_prod_bound (perturbed_constraints_eq_map T.o r)).trans (list_prod_bound_map _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, adjusted_weight_mem_interval he lie_bracket_eq_zero_of_ne s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [perturbed_constraints_eq_map]
      exact box_parametrization_map_perturbation he lie_bracket_eq_zero_of_ne wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

theorem perturbation_preserves_exponent_data {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : AdmissibleExponentData T Q J q y a) :
    AdmissibleExponentData (rescale_variable_data e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.height_data_reindex r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.height_data_reindex r hr).1 f hf

theorem perturbed_length_estimate {len : BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → BoundedLatticePairs (SevenIndexConstraint T.ι T.V) → ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (lie_bracket_eq_zero_of_ne : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (BoundedLatticePairs.map (perturb_constraint e) x) (BoundedLatticePairs.map (perturb_constraint e) x'))
    (h : lattice_pair_length_condition (rescale_variable_data e T) (fun v => (1 - e) * field_tower_polynomial_criterion v - e) len dp 0 η) :
    lattice_pair_length_condition T field_tower_polynomial_criterion (fun x x' => F * len (x.map (perturb_constraint e)) (x'.map (perturb_constraint e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [perturbed_constraints_eq_map] at h₀
  have h₁ : ((adjust_weights e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((adjust_weights e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((exists_common_source_indices field_tower_polynomial_criterion r).map (perturb_constraint e)) f.P +
      len ((exists_common_source_indices field_tower_polynomial_criterion r).map (perturb_constraint e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((exists_common_source_indices field_tower_polynomial_criterion r).map (perturb_constraint e)) (f.P.map (perturb_constraint e)) +
        F * len ((exists_common_source_indices field_tower_polynomial_criterion r).map (perturb_constraint e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (exists_common_source_indices field_tower_polynomial_criterion r) (r.K T.o)
  change F * ((((adjust_weights e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((exists_common_source_indices field_tower_polynomial_criterion r).map (perturb_constraint e)) ((r.K T.o).map (perturb_constraint e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄

theorem finite_log_bound_holds_2 : finite_log_bound_2 := by
  intro hD L hL T field_tower_polynomial_criterion c E wf hτ hc hE sp J blo_104 M hM h_loc_9014
  obtain ⟨s, coordinate_row_pairing, h_arg_1582, finite_sequence_average, sF, exists_bihomogeneous_coordinates⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have dedekind_weierstrass_of_integrality : 4 ≤ prime_power_bound_1 c T.n E := by
    have pos : 0 < prime_power_bound_1 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold prime_power_level_bound at blo_104 ⊢
  generalize prime_power_bound_1 c T.n E = F at *
  have finitary_prime_condition : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have lie_bracket_eq_zero_of_ne : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) finitary_prime_condition
  generalize (1 : ℝ) / E = e at *
  have com_109 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h_loc_17112 : (4 : ℝ) ≤ F := by exact_mod_cast dedekind_weierstrass_of_integrality
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have fintype_matrix_fiber : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have OrthogonalTripotentDecomposition : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have complex_block_matrix : 0 ≤ J := (Nat.cast_nonneg _).trans blo_104
  obtain ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, hy⟩ := hL (rescale_variable_data e T) (fun v => (1 - e) * field_tower_polynomial_criterion v - e) s ((T.k + 1) * F ^ 2) J
    ⟨perturbation_preserves_height_parameters wf he lie_bracket_eq_zero_of_ne sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), coordinate_row_pairing.trans OrthogonalTripotentDecomposition, h_arg_1582, finite_sequence_average,
      sF.trans (mul_le_mul_of_nonneg_right OrthogonalTripotentDecomposition s.period_index_pos.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact adjusted_weight_mem_interval he lie_bracket_eq_zero_of_ne (sp r hr).1 (sp r hr).2.1)
    blo_104 M hM (h_loc_9014.trans (mul_le_mul_of_nonneg_right (by linarith) complex_block_matrix))
  refine ⟨q, hq, h_loc_19743, rat_norm_inv_two_le_one, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_loc_18412, ex, un, h_arg_7422, h_arg_11408, rules⟩ := hy y a (perturbation_preserves_exponent_data hV)
  have σ1 : 1 ≤ σ := by linarith
  have is_compatible_lie_extension := s.period_index_pos
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_arg_7422) is_compatible_lie_extension.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) finite_sequence_average
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_loc_18412, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_arg_7422).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_arg_11408)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_arg_11408
  · have law := exists_bihomogeneous_coordinates p W ζ σ X y' T.k wf.card.2.2 ex un h_arg_7422 h_arg_11408
    refine ⟨_, law, perturbed_length_estimate he lie_bracket_eq_zero_of_ne (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) com_109, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

end w_arith.PrimeSumEstimates
