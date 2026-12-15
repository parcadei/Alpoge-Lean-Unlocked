module

public import P.ExpansionSumOverChoices_M60486
public import P.ExistsEventualAffineExponent_M69735

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2.NaturalScalarFamilyCondition

section RankLevelSizeBounds
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem sum_fixed_twos_eq_product (S : Finset P) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) = ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := by
    intro p
    by_cases h : p ∈ S <;> simp [h, Fin.sum_univ_three]
  simp only [hp, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  simp [Finset.ext_iff]

theorem sum_many_twos_mem_zmultiples (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n) (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose m hm using hs
  choose n hn using h2
  have h_loc_18572 : ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) =
      ∑ S : Finset P, if A ≤ #S then ∏ p, (if p ∈ S then f p 2 else f p 0 + f p 1) else 0 := by
    rw [← sum_fiberwise univ fun w : P → Fin 3 => ({p | w p = 2} : Finset P)]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_fixed_twos_eq_product, sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_filter]
    split_ifs <;> simp
  rw [h_loc_18572]
  refine sum_mem fun S _ => ?_
  split_ifs with hS
  · refine ⟨2 ^ (#S - A) * ∏ p, if p ∈ S then n p else m p - 2 * n p, ?_⟩
    have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
        (if p ∈ S then 2 else 1) * ((if p ∈ S then n p else m p - 2 * n p : ℤ) : ℚ) := by
      intro p
      split_ifs
      · exact hn p
      · push_cast; linarith [hm p, hn p]
    simp only [hp, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, zsmul_eq_mul]
    rw [← pow_sub_mul_pow (2 : ℚ) hS]
    push_cast
    ring
  · exact zero_mem _

end RankLevelSizeBounds

theorem exists_agreeing_functional (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, 0 ≤ (t : ℝ) / 2 ^ A ∧ (t : ℝ) / 2 ^ A ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have hp : (0 : ℝ) < 2 ^ A := by positivity
  have h0 := Int.fract_nonneg θ
  have h1 := Int.fract_lt_one θ
  have h2 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, by positivity, ?_, ?_⟩
  · rw [div_le_one hp]; nlinarith
  · rw [Int.self_sub_floor, sub_div' hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg (by linarith)]
    gcongr
    linarith

abbrev GeneratedSublattice (g k j : ℕ) := Fin j → EquivariantResidueModel g → Fin k → Fin 3

abbrev AlgebraicCoordinateData (g k j : ℕ) := Fin j × EquivariantResidueModel g × Fin k

variable {g k j : ℕ} {Q : Type}

theorem basis_card_pos : Fintype.card (AlgebraicCoordinateData g k j) = j * k * g ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  ring

def flat : GeneratedSublattice g k j ≃ (AlgebraicCoordinateData g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def exists_exponential_counting_parameters (ω : GeneratedSublattice g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem count_eq_sum_card (ω : GeneratedSublattice g k j) (c : Fin 3) : exists_exponential_counting_parameters ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [exists_exponential_counting_parameters, card_filter, Fintype.sum_prod_type]
  rfl

def exists_arithmetic_estimate_threshold (ω : GeneratedSublattice g k j) (i : Fin j) : IntegralityAndDegreeGrowthBounds g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem mem_filtered_labels_iff (ω : GeneratedSublattice g k j) (A A' : ℕ) :
    exists_arithmetic_estimate_threshold ω ∈ local_derivation_defect_le g k j A A' ↔ exists_exponential_counting_parameters ω 2 < A ∧ exists_exponential_counting_parameters ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s => by
    rw [← card_eq_sum_card_fiberwise (t := univ) fun _ _ => mem_univ _, card_univ, Fintype.card_fin]
  simp [local_derivation_defect_le, exists_arithmetic_estimate_threshold, count_eq_sum_card, h]

variable [Fintype Q] [DecidableEq Q] (L : Fin 3 → (MarkedLabel → Q) → ℚ)

def value_1 (ω : GeneratedSublattice g k j) (x : Moc_101 g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, exists_biquadratic_expansion (fun s => exists_eventual_affine_exponent L (ω i s)) fun e => x e i

theorem coordinate_value_eq_sum_labels (h : L 0 + L 1 + L 2 = marked_label_weight_1 Q) (x : Moc_101 g → Fin j → Fin k → Q) :
    exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime g (Fin k → Q)) x = ∑ ω : GeneratedSublattice g k j, value_1 L ω x := by
  rw [← constant_weight_eq_coordinate_weight, marked_weight_eq_sum_words L h, expansion_sum_over_choices]
  simp only [exists_uniform_valuation_bound_of_is_algebraic, Finset.sum_apply, Fintype.prod_sum, value_1]

theorem marked_label_estimate (τ : IntegralityAndDegreeGrowthBounds g k) : bal_100 L τ = ∑ w : EquivariantResidueModel g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then exists_biquadratic_expansion fun s => exists_eventual_affine_exponent L (w s) else 0 := by
  simp only [bal_100, prime_combination_eq_sum]
  rw [expansion_sum_over_choices]
  refine sum_congr rfl fun w _ => ?_
  rw [expansion_ite_eq_ite_forall]

theorem family_comparison_expansion (τ : Fin j → IntegralityAndDegreeGrowthBounds g k) (x : Moc_101 g → Fin j → Fin k → Q) :
    family_comparison_of_pointwise (X := fun _ _ => Fin k → Q) (fun i => bal_100 L (τ i)) x =
      ∑ ω : GeneratedSublattice g k j, if exists_arithmetic_estimate_threshold ω = τ then value_1 L ω x else 0 := by
  simp only [family_comparison_of_pointwise, marked_label_estimate, Finset.sum_apply, Fintype.prod_sum, ite_apply, Pi.zero_apply,
    Fintype.prod_ite_zero, value_1]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [funext_iff, exists_arithmetic_estimate_threshold, Fin.ext_iff]

theorem sum_filtered_family_comparisons (A A' : ℕ) (x : Moc_101 g → Fin j → Fin k → Q) :
    ∑ τ ∈ local_derivation_defect_le g k j A A', family_comparison_of_pointwise (X := fun _ _ => Fin k → Q) (fun i => bal_100 L (τ i)) x =
      ∑ ω : GeneratedSublattice g k j, if exists_exponential_counting_parameters ω 2 < A ∧ exists_exponential_counting_parameters ω 1 < A' then value_1 L ω x else 0 := by
  simp only [family_comparison_expansion]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_filtered_labels_iff]

theorem value_eq_sum_over_extensions (ω : GeneratedSublattice g k j) (x : Moc_101 g → Fin j → Fin k → Q) :
    value_1 L ω x = ∑ E : Fin j → PairedFrameCondition g → Fin k → Q, if ∀ i p, E i (measure_condition_of_local_transfer p) = x p i then
      ∏ p : AlgebraicCoordinateData g k j, L (flat ω p) (fun l => E p.1 (marked_residue_condition p.2.1 l) p.2.2) else 0 := by
  simp only [value_1, exists_biquadratic_expansion, Fintype.prod_sum, Fintype.prod_ite_zero, Fintype.prod_prod_type, exists_eventual_affine_exponent]
  refine sum_congr rfl fun E _ => ?_
  congr

variable {L} {e b : ℝ}

theorem exists_integer_multiple_of_many_twos (h : MatrixSplittingConditions L e b) (A : ℕ) (x : Moc_101 g → Fin j → Fin k → Q) :
    ∃ n : ℤ, ∑ ω : GeneratedSublattice g k j, (if A ≤ exists_exponential_counting_parameters ω 2 then value_1 L ω x else 0) = 2 ^ A * n := by
  have hs : ∀ z, ∃ n : ℤ, L 0 z + L 1 z + L 2 z = n := fun z => by
    refine ⟨if ∀ i, z (i, true) = z (i, false) then 1 else 0, (congrFun h.sum z).trans ?_⟩
    rw [marked_label_weight_1]
    split_ifs <;> simp
  suffices H : ∑ ω : GeneratedSublattice g k j, (if A ≤ exists_exponential_counting_parameters ω 2 then value_1 L ω x else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) by
    obtain ⟨n, hn⟩ := H
    exact ⟨n, by rw [← hn, mul_comm]; exact zsmul_eq_mul ..⟩
  have hswap : ∑ ω : GeneratedSublattice g k j, (if A ≤ exists_exponential_counting_parameters ω 2 then value_1 L ω x else 0) =
      ∑ E : Fin j → PairedFrameCondition g → Fin k → Q, if ∀ i p, E i (measure_condition_of_local_transfer p) = x p i then
        ∑ w : AlgebraicCoordinateData g k j → Fin 3, (if A ≤ #{p | w p = 2} then
          ∏ p : AlgebraicCoordinateData g k j, L (w p) (fun l => E p.1 (marked_residue_condition p.2.1 l) p.2.2) else 0) else 0 := by
    simp only [value_eq_sum_over_extensions, ← flat.sum_comp, Finset.ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun ω _ => ?_
    rw [exists_exponential_counting_parameters, ← ite_and, ← ite_and]
    exact if_congr and_comm rfl rfl
  rw [hswap]
  refine sum_mem fun E _ => ?_
  split_ifs
  · exact sum_many_twos_mem_zmultiples (fun (p : AlgebraicCoordinateData g k j) c => L c fun l => E p.1 (marked_residue_condition p.2.1 l) p.2.2) (fun _ => hs _)
      (fun _ => h.even _) A
  · exact zero_mem _

theorem MatrixSplittingConditions.nonneg_of_invariant_approximation (h : MatrixSplittingConditions L e b) : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans h.small

theorem abs_label_value_le (h : MatrixSplittingConditions L e b) {A' : ℕ} {ω : GeneratedSublattice g k j} (hω : A' ≤ exists_exponential_counting_parameters ω 1)
    (x : Moc_101 g → Fin j → Fin k → Q) : |(value_1 L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := MatrixSplittingConditions.nonneg_of_invariant_approximation h
  have hb := h.one_le
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hω
  have hnorm : ∀ p, ∑ z, |(L (flat ω p) z : ℝ)| ≤ if p ∈ S then e else b := by
    intro p
    split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h.small
    · generalize flat ω p = c
      fin_cases c
      exacts [h.first, h.small.trans (h.le_one.trans hb), h.last]
  calc |(value_1 L ω x : ℝ)| ≤ ∏ i, ∏ s, ∑ z, |(exists_eventual_affine_exponent L (ω i s) z : ℝ)| := by
        rw [value_1, Rat.cast_prod, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_expansion_le_prod_sum_abs _ _
    _ = ∏ p, ∑ z, |(L (flat ω p) z : ℝ)| := by
        simp only [sum_abs_word_weight_eq_product, Fintype.prod_prod_type]
        rfl
    _ ≤ ∏ p, if p ∈ S then e else b := prod_le_prod₀ (fun _ _ => by positivity) fun p _ => hnorm p
    _ = e ^ #S * b ^ (j * k * g ^ 2 - #S) := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, ← basis_card_pos, ← card_compl]
        congr 3
        ext p
        simp

theorem abs_filtered_sum_le (h : MatrixSplittingConditions L e b) (A A' : ℕ) (x : Moc_101 g → Fin j → Fin k → Q) :
    |((∑ ω : GeneratedSublattice g k j, if exists_exponential_counting_parameters ω 2 < A ∧ A' ≤ exists_exponential_counting_parameters ω 1 then value_1 L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := MatrixSplittingConditions.nonneg_of_invariant_approximation h
  have hb := zero_le_one.trans h.one_le
  have hcard : Fintype.card (GeneratedSublattice g k j) = 3 ^ (j * k * g ^ 2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, Fintype.card_fin, basis_card_pos]
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) ?_).trans_eq ?_)
  · intro ω _
    split_ifs with hω
    · exact abs_label_value_le h hω.2 x
    · rw [Rat.cast_zero, abs_zero]; positivity
  · rw [card_univ, hcard, nsmul_eq_mul, ← mul_assoc]
    norm_cast

theorem exists_dual_tangent_expansion (h : MatrixSplittingConditions L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (Moc_101 g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ local_derivation_defect_le g k j A A', (family_comparison_of_pointwise (X := fun _ _ => Fin k → Q) (fun i => bal_100 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, exc_101, mem_base_of_mem_dvr_localizations, hθ⟩ := exists_agreeing_functional θ A
  choose n hn using fun x : Moc_101 g → Fin j → Fin k → Q => exists_integer_multiple_of_many_twos h A x
  have hu : ∀ x : Moc_101 g → Fin j → Fin k → Q, ∃ u : ℤ, exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime g (Fin k → Q)) x = u ∧ |(u : ℝ)| ≤ 1 := by
    intro x
    rw [eval_eq_coordinate_agreement_indicator]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose u hu hu1 using hu
  refine ⟨t / 2 ^ A, fun x => m * u x + t * n x, fun x => ?_⟩
  have h_loc_14014 := abs_filtered_sum_le h A A' x
  rw [← Rat.cast_sum, sum_filtered_family_comparisons]
  set valuation_specialization_of_integral_generator := ∑ ω : GeneratedSublattice g k j, if exists_exponential_counting_parameters ω 2 < A ∧ exists_exponential_counting_parameters ω 1 < A' then value_1 L ω x else 0 with hkp
  set bounded_complexity_of_uniform_implication := ∑ ω : GeneratedSublattice g k j, if exists_exponential_counting_parameters ω 2 < A ∧ A' ≤ exists_exponential_counting_parameters ω 1 then value_1 L ω x else 0 with hdr
  have szp_100 : (u x : ℚ) = 2 ^ A * n x + valuation_specialization_of_integral_generator + bounded_complexity_of_uniform_implication := by
    rw [← hu, coordinate_value_eq_sum_labels L h.sum, ← hn, hkp, hdr, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h2 : A ≤ exists_exponential_counting_parameters ω 2 <;> by_cases h1 : A' ≤ exists_exponential_counting_parameters ω 1 <;> simp only [← not_le, h1, h2] <;> simp
  have h_mem_2285 : (valuation_specialization_of_integral_generator : ℝ) = u x - 2 ^ A * n x - bounded_complexity_of_uniform_implication := by
    have : ((u x : ℚ) : ℝ) = ((2 ^ A * n x + valuation_specialization_of_integral_generator + bounded_complexity_of_uniform_implication : ℚ) : ℝ) := congrArg _ szp_100
    push_cast at this
    linarith
  have local_valuation_transfer_of_variable_family : θ * ((exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime g (Fin k → Q)) x : ℚ) : ℝ) - t / 2 ^ A * (valuation_specialization_of_integral_generator : ℝ) - ((m * u x + t * n x : ℤ) : ℝ) =
      (θ - m - t / 2 ^ A) * u x + t / 2 ^ A * bounded_complexity_of_uniform_implication := by
    rw [hu, h_mem_2285]
    push_cast
    field_simp
    ring
  rw [local_valuation_transfer_of_variable_family]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu1 x)).trans hθ
  · rw [abs_mul, abs_of_nonneg exc_101]
    exact (mul_le_of_le_one_left (abs_nonneg _) mem_base_of_mem_dvr_localizations).trans h_loc_14014

end finite_index_family_2.NaturalScalarFamilyCondition

end Ari_102
