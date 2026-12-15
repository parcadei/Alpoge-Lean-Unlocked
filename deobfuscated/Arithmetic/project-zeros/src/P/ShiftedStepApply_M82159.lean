module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ScaledCoordinateMeasure_M95856
public import P.ResidueFrobeniusPowSmul_M13864

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisAction_2.sieve_count_bound

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem short_interval_bound_of_no_triples_1 (u s a l : ℝ) (hs : 0 < s) (K : ℕ) :
    ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card ≤ ⌈l / s⌉₊ := by
  classical
  rcases ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).eq_empty_or_nonempty
    with h | h
  · rw [h]; simp
  · have hi₀ := Finset.min'_mem _ h
    have hsub : (Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l) ⊆
        Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊) := by
      intro i hi
      have h1 := Finset.min'_le _ i hi
      have hi' := (Finset.mem_filter.1 hi).2
      have h_loc_23187 := (Finset.mem_filter.1 hi₀).2
      rw [Finset.mem_Ico]
      refine ⟨h1, ?_⟩
      have he : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s = (u + i * s) - (u + (Finset.min' _ h : ℕ) * s) := by ring
      have h2 : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s < l := by rw [he]; linarith [hi'.2, h_loc_23187.1]
      have h3 : (i : ℝ) - (Finset.min' _ h : ℕ) < l / s := by rw [lt_div_iff₀ hs]; linarith
      have h4 : (i : ℝ) < (Finset.min' _ h : ℕ) + (⌈l / s⌉₊ : ℕ) := by linarith [Nat.le_ceil (l / s)]
      exact_mod_cast h4
    calc _ ≤ (Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊)).card := Finset.card_le_card hsub
      _ = ⌈l / s⌉₊ := by simp

theorem sum_grid_interval_le (u s a l M : ℝ) (hs : 0 < s) (K : ℕ) (f : ℕ → ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, f i ≤ M) (hz : ∀ i : ℕ, ¬ (a ≤ u + i * s ∧ u + i * s < a + l) → f i = 0) :
    ∑ i ∈ Finset.range K, f i ≤ ⌈l / s⌉₊ * M := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)
    (fun i _ hi => by by_contra h; exact hi (hz i h))]
  calc _ ≤ ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card • M :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)
    _ ≤ ⌈l / s⌉₊ * M := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast short_interval_bound_of_no_triples_1 u s a l hs K) hM

theorem sum_le_of_unique_nonzero {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ i ∈ s, f i ≤ M) (bounded_field_representation_one : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j = 0) : ∑ i ∈ s, f i ≤ M := by
  classical
  by_cases szp_100 : ∀ i ∈ s, f i = 0
  · rw [Finset.sum_eq_zero szp_100]; exact hM
  · push_neg at szp_100
    obtain ⟨i, hi, eva_108⟩ := szp_100
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => bounded_field_representation_one i hi j hj (Ne.symm hji) eva_108)]
    exact hle i hi

theorem shifted_step_apply_2 (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) (v : ℝ) :
    distance_sq_extrapolation_bound η ψ s v = if ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ then
      ψ ((⌊v / (η / M₀)⌋.toNat - s * M₀) / M₀) else 0 := by
  have hM' : (0 : ℝ) < M₀ := by exact_mod_cast hM
  have h_loc_20351 : v / (η / M₀) = v * M₀ / η := by field_simp
  unfold distance_sq_extrapolation_bound
  have hiff : (s : ℝ) * η ≤ v ↔ ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ := by
    rw [Int.le_floor, h_loc_20351, le_div_iff₀ hη]; push_cast
    constructor <;> intro h <;> nlinarith
  by_cases h : (s : ℝ) * η ≤ v
  · rw [if_pos h, if_pos (hiff.1 h)]
    congr 1
    have h1 : (v - s * η) / η = (v / (η / M₀) - ((s * M₀ : ℕ) : ℝ)) / (M₀ : ℝ) := by
      push_cast; field_simp
    rw [h1, Nat.floor_div_natCast, ← Int.floor_toNat, Int.floor_sub_natCast]
    congr 1
    generalize s * M₀ = k
    omega
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

theorem compatible_reduction_extrapolation (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) :
    compatible_reduction_step (η / M₀) (distance_sq_extrapolation_bound η ψ s) := by
  intro u
  have he : 0 < η / M₀ := div_pos hη (by exact_mod_cast hM)
  rw [shifted_step_apply_2 η ψ s M₀ hη hM u, shifted_step_apply_2 η ψ s M₀ hη hM, mul_div_cancel_left₀ _ he.ne',
    Int.floor_intCast]

theorem support_extrapolation_bound (η β₀ : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (hη : 0 < η)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) (u : ℝ) (h : distance_sq_extrapolation_bound η ψ s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  unfold distance_sq_extrapolation_bound at h
  split_ifs at h with hs
  swap
  · exact absurd rfl h
  refine ⟨hs, ?_, ⟨_, h⟩⟩
  have h1 : ¬ β₀ < ((⌊(u - s * η) / η⌋₊ : ℕ) + 1) * η := fun h' => h (hz _ h')
  have h2 := Nat.lt_floor_add_one ((u - s * η) / η)
  rw [div_lt_iff₀ hη] at h2
  push_neg at h1
  linarith

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}

theorem controlled_fibre_nonneg (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ GeneratedFunctionAlgebra.ControlledFiberMap b τ u := by
  unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold distance_sq_extrapolation_bound; split_ifs <;> positivity

theorem controlled_fiber_map_eq_zero_of_outside (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (hη : 0 < GeneratedFunctionAlgebra.η) (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) {u : ℝ}
    (hu : u < 0 ∨ Real.log GeneratedFunctionAlgebra.x ≤ u) : GeneratedFunctionAlgebra.ControlledFiberMap b τ u = 0 := by
  unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_contra h
  obtain ⟨h1, h2, -⟩ := support_extrapolation_bound GeneratedFunctionAlgebra.η β₀ _ _ hη (fun j hj => by simp [GeneratedFunctionAlgebra.ψ_zero ν τ j hj]) u h
  have h3 := GeneratedFunctionAlgebra.action_bound_le ν
  have h4 : (0 : ℝ) ≤ (GeneratedFunctionAlgebra.start ν : ℝ) * GeneratedFunctionAlgebra.η := by positivity
  rcases hu with hu | hu <;> linarith

theorem controlled_fiber_map_le_self (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (hη : 0 < GeneratedFunctionAlgebra.η) (hx : 0 ≤ GeneratedFunctionAlgebra.x) (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L)
    (u : ℝ) : GeneratedFunctionAlgebra.ControlledFiberMap b τ u ≤ GeneratedFunctionAlgebra.x := by
  unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
  refine sum_le_of_unique_nonzero _ _ _ hx (fun ν _ => ?_) (fun ν hν ν' hν' eva_108 h0 => ?_)
  · unfold distance_sq_extrapolation_bound; split_ifs
    · exact le_trans (Nat.cast_le.2 (GeneratedFunctionAlgebra.psi_le_num ν τ _)) (GeneratedFunctionAlgebra.num_le ν)
    · exact hx
  · by_contra h1
    obtain ⟨a1, a2, a3⟩ := support_extrapolation_bound GeneratedFunctionAlgebra.η β₀ _ _ hη (fun j hj => by simp [GeneratedFunctionAlgebra.ψ_zero ν τ j hj]) u h0
    obtain ⟨evr_100, blm_100, def_100⟩ := support_extrapolation_bound GeneratedFunctionAlgebra.η β₀ _ _ hη (fun j hj => by simp [GeneratedFunctionAlgebra.ψ_zero ν' τ j hj]) u h1
    have hb : GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν' := by rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 hν').2]
    obtain ⟨j, hj⟩ := a3
    obtain ⟨j', hj'⟩ := def_100
    rcases GeneratedFunctionAlgebra.exists_uniform_weight_relation ν ν' eva_108 hb τ ⟨j, fun h => hj (by simp [h])⟩ ⟨j', fun h => hj' (by simp [h])⟩ with h | h <;>
      linarith

theorem compatible_reduction_fiber_map (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (hη : 0 < GeneratedFunctionAlgebra.η) (M₀ : ℕ) (hM : 0 < M₀) (b : Fin GeneratedFunctionAlgebra.I)
    (τ : L ≃ₐ[ℚ] L) : compatible_reduction_step (GeneratedFunctionAlgebra.η / M₀) (GeneratedFunctionAlgebra.ControlledFiberMap b τ) := by
  intro u
  unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
  exact Finset.sum_congr rfl fun ν _ => compatible_reduction_extrapolation GeneratedFunctionAlgebra.η _ _ M₀ hη hM u

theorem galois_section_estimate {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)
    (hη : 0 < R.exists_integral_tuple_of_valuation_bound) (h_le_3447 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 10) (hL : 0 ≤ R.section_induced_morphism) (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (v : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b), R.S k τ v =
      GeneratedFunctionAlgebra.ControlledFiberMap b τ v + generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) τ v := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold ArithmeticEstimateData.ControlledFiberMap galois_block_weight
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν = b <;> simp [h, AuxiliaryParameterBounds.differential_coordinate_index, AuxiliaryParameterBounds.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [AuxiliaryParameterBounds.differential_coordinate_index, hb'])
      (by simp)]
    simp only [AuxiliaryParameterBounds.differential_coordinate_index, AuxiliaryParameterBounds.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) i τ v) R.exists_denominator_dual_derivation_basis]
    exact localized_piece_eq_profile hη h_le_3447 hL τ v

end Block

section specialization_growth_condition_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}
  {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B}

theorem forall_of_card_ratio_eq_one {X : Type*} (S T : X → Prop)
    (h : (Nat.card {x // S x ∧ T x} : ℝ) / Nat.card {x // S x} = 1) (x : X) (hx : S x) : T x := by
  have hden : Nat.card {x // S x} ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have heq : Nat.card {x // S x ∧ T x} = Nat.card {x // S x} := by
    have h1 := (div_eq_one_iff_eq (by exact_mod_cast hden)).1 h
    exact_mod_cast h1
  haveI : Finite {x // S x} := Nat.finite_of_card_ne_zero hden
  have hinj : Function.Injective (fun y : {x // S x ∧ T x} => (⟨y.1, y.2.1⟩ : {x // S x})) :=
    fun y z hyz => Subtype.ext (congrArg (fun w : {x // S x} => w.1) hyz)
  obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le heq.ge).2 ⟨x, hx⟩
  have : y.1 = x := congrArg Subtype.val hy
  exact this ▸ y.2.2

theorem generating_system_eq_one (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) :
    (R.L' p).DifferentialGeneratingSystem = 1 := by
  have : Fact ((p.1.1.P : ℕ)).Prime := ⟨p.1.1.P.2⟩
  have hs := R.ideal_factor_eq_one
  rw [← hp] at hs
  unfold galois_prime_weight at hs
  split_ifs at hs with hc
  swap
  · norm_num at hs
  have exists_det_difference_representation := ker_maximal_and_lies_over (p.1.1.P : ℕ) p.1.1.ι
  have h_loc_8988 := forall_of_card_ratio_eq_one _ _ hs (RingHom.ker p.1.1.ι) ⟨exists_det_difference_representation.1.isPrime, exists_det_difference_representation.2⟩
  have h1 := (map_eq_pow_iff_arith_frob (p.1.1.P : ℕ) p.1.1.ι 1).2 h_loc_8988
  obtain ⟨σ, -, huniq⟩ := exists_unique_frobenius (L := L) (p.1.1.P : ℕ) hc.2 p.1.1.ι
  rw [huniq _ (R.L' p).frob, huniq 1 h1]

theorem support_polynomial_sum (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ GeneratedFunctionAlgebra.x)
    (p : R.supp) (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
      R.S k ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by
  set E' := (|a| + 12) * (cH : ℝ) + 10 * (|a| + 8) with hle_121
  have h_le_126 : 0 ≤ E' := by positivity
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have ht : 12 + 4 * E' ≤ Real.log GeneratedFunctionAlgebra.x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.initial_bound_pos_1
  have h_cont_47 : 0 < R.exists_integral_tuple_of_valuation_bound := div_pos hη (by linarith)
  have h_le_2373 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 10 := by
    have : R.exists_integral_tuple_of_valuation_bound ≤ GeneratedFunctionAlgebra.η := div_le_self hη.le hM
    linarith [GeneratedFunctionAlgebra.scale_eq_4]
  have hq₀ : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.two_le
  have h_loc_20222 : 0 ≤ R.section_induced_morphism := Real.log_nonneg (by linarith)
  have h_loc_11658 : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (R.pl p.1 p.2).five_le_of_matrix_bound
  have h_mem_945 : 1 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  set s := Real.log ((R.L' p).P : ℝ) with hs
  have hs1 : 1 < s := lt_of_lt_of_le h_mem_945 (Real.log_le_log (by norm_num) h_loc_11658)
  have hs0 : 0 < s := by linarith
  rw [Finset.sum_congr rfl (fun i _ => galois_section_estimate R h_cont_47 h_le_2373 h_loc_20222 b _ _), Finset.sum_add_distrib]
  have hA := sum_grid_interval_le u s 0 (Real.log GeneratedFunctionAlgebra.x) GeneratedFunctionAlgebra.x hs0 ((R.L' p).preserves_product_and_polynomial + 1)
    (fun i => GeneratedFunctionAlgebra.ControlledFiberMap b ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * s)) hx0.le
    (fun i => controlled_fiber_map_le_self GeneratedFunctionAlgebra hη hx0.le b _ _)
    (fun i hi => controlled_fiber_map_eq_zero_of_outside GeneratedFunctionAlgebra hη b _ (by
      by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩))
  have hB := sum_grid_interval_le u s R.section_induced_morphism R.section_induced_morphism (GeneratedFunctionAlgebra.sc.n : ℝ) hs0 ((R.L' p).preserves_product_and_polynomial + 1)
    (fun i => generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * s)) (by positivity)
    (fun i => degree_comparison_le (fun τ u => controlled_fibre_nonneg GeneratedFunctionAlgebra b τ u) _ _)
    (fun i hi => degree_comparison_eq_zero h_cont_47 _ (by
      by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩))
  have hceil : ∀ l : ℝ, 0 ≤ l → (⌈l / s⌉₊ : ℝ) ≤ l + 1 := fun l hl => by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hl hs0.le)).le
    have h2 : l / s ≤ l := div_le_self hl hs1.le
    linarith
  have h_le_3480 : R.section_induced_morphism ≤ 1 + E' * Real.log GeneratedFunctionAlgebra.x := by
    unfold AuxiliaryParameterBounds.section_induced_morphism
    have h1 := R.modulus_le_two_mul_pow
    have hE : (a + 12) * cH + 10 * (a + 8) ≤ E' := by
      have : a ≤ |a| := le_abs_self a
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 : GeneratedFunctionAlgebra.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ GeneratedFunctionAlgebra.x ^ E' := Real.rpow_le_rpow_of_exponent_le hx1 hE
    have h3 : Real.log R.q₀ ≤ Real.log (2 * GeneratedFunctionAlgebra.x ^ E') := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at h3
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hn : (GeneratedFunctionAlgebra.sc.n : ℝ) ≤ GeneratedFunctionAlgebra.x + 1 := by rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have form_nonneg_of_mem : (0 : ℝ) ≤ GeneratedFunctionAlgebra.sc.n := Nat.cast_nonneg _
  have hm : GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) := Nat.le_ceil _
  have h_loc_24499 := hceil (Real.log GeneratedFunctionAlgebra.x) (by linarith)
  have h_loc_13642 := hceil R.section_induced_morphism h_loc_20222
  have exc_101 : 0 ≤ Real.log GeneratedFunctionAlgebra.x := by linarith
  have key : Real.log GeneratedFunctionAlgebra.x + 1 + 2 * (2 + E' * Real.log GeneratedFunctionAlgebra.x) ≤ Real.log GeneratedFunctionAlgebra.x ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) exc_101, mul_nonneg h_le_126 exc_101]
  calc _ ≤ (⌈Real.log GeneratedFunctionAlgebra.x / s⌉₊ : ℝ) * GeneratedFunctionAlgebra.x + ⌈R.section_induced_morphism / s⌉₊ * (GeneratedFunctionAlgebra.sc.n : ℝ) := by
        simpa using add_le_add hA hB
    _ ≤ (Real.log GeneratedFunctionAlgebra.x + 1) * GeneratedFunctionAlgebra.x + (2 + E' * Real.log GeneratedFunctionAlgebra.x) * (2 * GeneratedFunctionAlgebra.x) := by
        refine add_le_add (mul_le_mul_of_nonneg_right h_loc_24499 hx0.le) ?_
        exact mul_le_mul (by linarith) (by linarith) form_nonneg_of_mem (by positivity)
    _ ≤ GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left key hx0.le]
    _ ≤ _ := by linarith

theorem support_polynomial_sum_at_base (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ GeneratedFunctionAlgebra.x)
    (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) (b : Fin GeneratedFunctionAlgebra.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b),
      R.S k ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ GeneratedFunctionAlgebra.sc.n := by
  have hx1 : 1 ≤ GeneratedFunctionAlgebra.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < GeneratedFunctionAlgebra.x := by linarith
  have hη : 0 < GeneratedFunctionAlgebra.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) GeneratedFunctionAlgebra.log_bound_6
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.initial_bound_pos_1
  have h_cont_47 : 0 < R.exists_integral_tuple_of_valuation_bound := div_pos hη (by linarith)
  have h_le_2373 : R.exists_integral_tuple_of_valuation_bound ≤ 1 / 10 := by
    have : R.exists_integral_tuple_of_valuation_bound ≤ GeneratedFunctionAlgebra.η := div_le_self hη.le hM
    linarith [GeneratedFunctionAlgebra.scale_eq_4]
  have hq₀ : (1 : ℝ) < R.q₀ := by exact_mod_cast R.base_prime.one_lt
  have h_loc_20222 : 0 ≤ R.section_induced_morphism := Real.log_nonneg hq₀.le
  have h_loc_11313 : 0 < R.section_induced_morphism := Real.log_pos hq₀
  have hxq : GeneratedFunctionAlgebra.x ≤ R.q₀ := by
    have ha := R.parameter_nonneg
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 := Real.rpow_le_rpow_of_exponent_le hx1 hE
    rw [Real.rpow_one] at h2
    exact h2.trans R.generator_pow_le_threshold
  have h_loc_23286 : Real.log GeneratedFunctionAlgebra.x ≤ R.section_induced_morphism := Real.log_le_log hx0 hxq
  have hxn : GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.sc.n := by rw [GeneratedFunctionAlgebra.exists_normal_closure_valuations.n_eq]; exact Nat.le_ceil _
  have hFn : ∀ τ u, GeneratedFunctionAlgebra.ControlledFiberMap b τ u ≤ GeneratedFunctionAlgebra.sc.n := fun τ u => (controlled_fiber_map_le_self GeneratedFunctionAlgebra hη hx0.le b τ u).trans hxn
  have h_le_5518 := generating_system_eq_one R p hp
  have hPL : Real.log ((R.L' p).P : ℝ) = R.section_induced_morphism := by
    rw [show (R.L' p).P = R.q₀ from hp]; rfl
  rw [h_le_5518, hPL]
  simp only [one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun i _ => galois_section_estimate R h_cont_47 h_le_2373 h_loc_20222 b _ _), Finset.sum_add_distrib]
  have hg := sum_grid_interval_le (u - R.section_induced_morphism) R.section_induced_morphism 0 R.section_induced_morphism (GeneratedFunctionAlgebra.sc.n : ℝ) h_loc_11313 ((R.L' p).preserves_product_and_polynomial + 2)
    (fun i => GeneratedFunctionAlgebra.ControlledFiberMap b τ (u - R.section_induced_morphism + i * R.section_induced_morphism) +
      generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) τ (u - R.section_induced_morphism + i * R.section_induced_morphism + R.section_induced_morphism)) (by positivity)
    (fun i => degree_comparison_add_le h_cont_47 hFn (fun τ => compatible_reduction_fiber_map GeneratedFunctionAlgebra hη R.M₀ R.initial_bound_pos_1 b τ) τ _)
    (fun i hi => by
      have h1 : GeneratedFunctionAlgebra.ControlledFiberMap b τ (u - R.section_induced_morphism + i * R.section_induced_morphism) = 0 := controlled_fiber_map_eq_zero_of_outside GeneratedFunctionAlgebra hη b τ (by
        by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩)
      have h2 : generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) τ (u - R.section_induced_morphism + i * R.section_induced_morphism + R.section_induced_morphism) = 0 :=
        degree_comparison_eq_zero h_cont_47 τ (by
          by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩)
      simp only [h1, h2, add_zero])
  rw [div_self h_loc_11313.ne', Nat.ceil_one, Nat.cast_one, one_mul, Finset.sum_add_distrib] at hg
  have hA : ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), GeneratedFunctionAlgebra.ControlledFiberMap b τ (u + i * R.section_induced_morphism) ≤
      ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 2), GeneratedFunctionAlgebra.ControlledFiberMap b τ (u - R.section_induced_morphism + i * R.section_induced_morphism) := by
    rw [Finset.sum_range_succ' (fun i : ℕ => GeneratedFunctionAlgebra.ControlledFiberMap b τ (u - R.section_induced_morphism + i * R.section_induced_morphism))]
    have e : ∀ i : ℕ, u - R.section_induced_morphism + ((i + 1 : ℕ) : ℝ) * R.section_induced_morphism = u + i * R.section_induced_morphism := fun i => by push_cast; ring
    simp only [e]
    linarith [controlled_fibre_nonneg GeneratedFunctionAlgebra b τ (u - R.section_induced_morphism + ((0 : ℕ) : ℝ) * R.section_induced_morphism)]
  have hB : ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1), generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) τ (u + i * R.section_induced_morphism) ≤
      ∑ i ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 2),
        generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b) τ (u - R.section_induced_morphism + i * R.section_induced_morphism + R.section_induced_morphism) := by
    rw [Finset.sum_range_succ _ ((R.L' p).preserves_product_and_polynomial + 1)]
    have e : ∀ i : ℕ, u - R.section_induced_morphism + (i : ℝ) * R.section_induced_morphism + R.section_induced_morphism = u + i * R.section_induced_morphism := fun i => by ring
    simp only [e]
    linarith [degree_comparison_nonneg (η' := R.exists_integral_tuple_of_valuation_bound) (L := R.section_induced_morphism) hFn τ (u + (((R.L' p).preserves_product_and_polynomial + 1 : ℕ) : ℝ) * R.section_induced_morphism)]
  linarith

end specialization_growth_condition_1

end ExtendedRiemannHypothesis_1.GaloisAction_2.sieve_count_bound
