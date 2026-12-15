import P.CutoffDistLeOfRowBounds_M60317

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Function

section Extend

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {σ σ' : Type} [Fintype σ] [Fintype σ']

private theorem sum_extend_mul_1 {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0)
    (F : σ' → ℝ) : ∑ x, ((extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · simp [extend_apply' _ _ _ hx]
  · rw [hf.extend_apply]

private theorem weighted_inner_product_sum [DecidableEq σ'] (S : PrimeCutoffData d n) {f : σ → σ'} (hf : Injective
    f)
    (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    meromorphic_valuation_condition_2.paired_residue_bound S (fun x => ((extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, sum_100 σ' n S.κ (Prod.map f id p) y * b y := by
  simp_rw [meromorphic_valuation_condition_2.paired_residue_bound, mul_assoc, ← Finset.mul_sum]
  exact sum_extend_mul_1 (hf.prodMap injective_id) w _

private theorem prime_pairing_extend_zero [DecidableEq σ] [DecidableEq σ'] (S : PrimeCutoffData d n) {f : σ → σ'}
    (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    meromorphic_valuation_condition_2.prime_cutoff_pairing S (extend (Prod.map f id) w 0) 0 = meromorphic_valuation_condition_2.prime_cutoff_pairing S w 0 := by
  simp only [meromorphic_valuation_condition_2.prime_cutoff_pairing, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [weighted_inner_product_sum S hf, meromorphic_valuation_condition_2.paired_residue_bound]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp_rw [mul_comm (sum_100 σ' n S.κ _ _), sum_extend_mul_1 (hf.prodMap injective_id),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [sum_100, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
  ring

end Extend

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] [DecidableEq ι] in
private theorem weighted_coordinate_sum_eq {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.weighted_coordinate_sum z a = ∑ p, (a p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * z p.1) := by
  simp only [LevelParameters.weighted_coordinate_sum, number_field_zeta_condition.paired_integrals_eq_diagonal, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem scaled_level_product_bound (h : K.LargeParameterBounds) {m z : ℝ} (hm : m ≤ K.Q)
    (h_loc_8439 : 0 ≤ z) (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.level.κ * z ≤ K.prime_sum_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11) := by
  have h_loc_8506 := K.level.parameter_nonneg_4
  have hκ : K.level.κ ≤ 2 / 5 * K.prime_sum_constant ^ 2 := h.int_to_lex_product.2.1.trans h.int_to_lex_product.2.2
  have hQ := h.re_quadratic_form_pos
  calc m * K.level.κ * z
      ≤ K.Q * (2 / 5 * K.prime_sum_constant ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by gcongr
    _ = K.prime_sum_constant ^ 2 * ((K.Q : ℝ) ^ 1 * (K.J / (K.Q : ℝ) ^ 12)) := by ring
    _ = _ := by rw [h.cancel_scale_powers K.J (a := 1) (i := 11) (j := 12) rfl]

private theorem tagged_coordinate_weight_mul (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) {ℓ : ℝ}
    (hℓ : K.prime_sum_constant_3 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : FilteredNilpotentGenerators dep → ℝ≥0) (p : NormalizedWeightCoordinates dep × Fin n) :
    (G.wt dep s t p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * tagged_coordinate_weight K dep (lift_weight_coordinate K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) * ∑ y, sum_100 (residue_data K dep) n K.level.κ
          (Prod.map (lift_weight_coordinate K dep τ) id p) y * (extend_weight_by_zero K dep τ y : ℝ)) +
        (G.wt dep s t p : ℝ) * (K.prime_sum_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11)) := by
  obtain ⟨⟨β, b⟩, j⟩ := p
  set S := ∑ y, sum_100 (residue_data K dep) n K.level.κ
    (Prod.map (lift_weight_coordinate K dep τ) id ((β, b), j)) y * (extend_weight_by_zero K dep τ y : ℝ)
  have hκ := K.level.parameter_nonneg_4
  have blo_104 := h.scale_j_pos.le
  have h_loc_3952 : ∀ x y, 0 ≤ sum_100 (residue_data K dep) n K.level.κ x y := fun x y => by
    unfold sum_100; split_ifs <;> positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (h_loc_3952 _ _) (extend_weight_by_zero K dep τ y).2
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.prime_sum_constant_3 :=
    div_le_div_of_nonneg_left blo_104 (h.q_pow_pos 13) (h.scale_pow_mono (by norm_num))
  have h_ne_zero_134 : 0 ≤ ℓ := by linarith
  by_cases hj : (j : ℕ) = G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β
  swap
  · simp [G.wt, hj]
  suffices key : (((j : ℕ) : ℝ) + 1) * K.level.κ * tagged_coordinate_weight K dep (lift_weight_coordinate K dep τ (β, b)) ≤
      ℓ * S + K.prime_sum_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11) by
    exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := le_trans (by exact_mod_cast j.isLt) h.nat_cast_le_parameter
  obtain ⟨h_loc_24386, hP0, h_le_8345, h_ne_zero_699, hW⟩ := h.degree_cost_le_iterate
  cases b with
  | true =>
    have hc := scaled_level_product_bound h hm h_loc_24386 (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg h_ne_zero_134 hS) hc
  | false =>
    obtain ⟨-, hr, -⟩ := residue_index_bounds hs (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)
    have hr' : (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
    set r : ℝ := (residue_index_1 K τ (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have h_loc_5629 : (((j : ℕ) : ℝ) + 1) * K.level.κ * r ≤ S := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (h_loc_3952 _ y)
        (extend_weight_by_zero K dep τ y).2) (Finset.mem_univ (lift_weight_coordinate K dep τ (β, false), j)))
      simp [generator_matrix_coordinate_formula hs, sum_100, coordinate_pair_weight, hj, r]
    have hz : K.scale_parameter + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have rea_104 : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        linarith [h.one_le_scale_pow_1 13]
      have h_loc_5405 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        rw [← h.cancel_scale_powers K.J (a := 13) (i := 47) (j := 60) rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right rea_104 (div_nonneg blo_104 (h.q_pow_pos 60).le)
      linarith [h.geometric_scale_separation blo_104 (i := 12) (j := 47) (by norm_num)]
    have h_le_415 : 0 ≤ K.scale_parameter := by linarith [div_nonneg blo_104 (h.q_pow_pos 12).le]
    have hc := scaled_level_product_bound h hm (by positivity) hz
    have h_mem_1121 := mul_le_mul hℓ h_loc_5629 (by positivity) h_ne_zero_134
    rw [show tagged_coordinate_weight K dep (lift_weight_coordinate K dep τ (β, false)) = K.scale_parameter + r * K.prime_sum_constant_3 from
      tagged_coordinate_weight_eq β hr]
    nlinarith

theorem exists_lifted_coordinate_weights (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (N : ℕ)
    (s t : FilteredNilpotentGenerators dep → ℝ≥0) (ℓ : ℝ) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hℓ : K.prime_sum_constant_3 - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) :
    ∃ a : residue_data K dep × Fin n → ℝ≥0,
      (∀ α j, a (lift_weight_coordinate K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
      (∀ x, x.1 ∉ Set.range (lift_weight_coordinate K dep τ) → a x = 0) ∧
      meromorphic_valuation_condition_2.prime_cutoff_pairing K.level a 0 ≤ N * (K.Q * K.prime_sum_constant) ∧
      N * (K.weighted_coordinate_sum (tagged_coordinate_weight K dep ∘ lift_weight_coordinate K dep τ) (G.wt dep s t) -
          2 * K.number_field_rank_parameter 10 * K.prime_sum_constant * K.J) ≤
        ℓ * meromorphic_valuation_condition_2.paired_residue_bound K.level
            (fun x => (a x : ℝ)) fun x => (extend_weight_by_zero K dep τ x : ℝ) := by
  have hf := lift_weight_coordinate_injective hs
  obtain ⟨hgd, hsum⟩ := prime_cutoff_weight_bounds h hs N s t hst
  refine ⟨extend (Prod.map (lift_weight_coordinate K dep τ) id) ((N : ℝ≥0) • G.wt dep s t)
    (0 : residue_data K dep × Fin n → ℝ≥0),
    fun α j => (hf.prodMap injective_id).extend_apply _ _ (α, j),
    fun x hx => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩, ?_, ?_⟩
  · rw [prime_pairing_extend_zero K.level hf]
    refine hgd.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [mul_pos h.re_quadratic_form_pos h.prime_constant_pos]
  · rw [weighted_inner_product_sum K.level hf, weighted_coordinate_sum_eq]
    have hc : K.prime_sum_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11) * (2 * K.Q) =
        2 * K.number_field_rank_parameter 10 * K.prime_sum_constant * K.J := by
      have := h.re_quadratic_form_pos.ne'
      rw [K.log_bound_eq_prime_sum_div_pow]
      field_simp
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => tagged_coordinate_weight_mul h hs hℓ s t p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have h_loc_18941 := mul_le_mul_of_nonneg_left hsum (by have := h.scale_j_pos; positivity :
      0 ≤ K.prime_sum_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11))
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, comp_apply,
      mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left h_loc_18941 N.cast_nonneg]

end ExplicitBounds_1.RationalUltrascale
