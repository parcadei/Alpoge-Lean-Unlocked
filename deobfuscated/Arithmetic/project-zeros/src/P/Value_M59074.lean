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
  have h : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
      ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := fun p => by
    by_cases hp : p ∈ S <;> simp [hp, Fin.sum_univ_three]
  simp_rw [h, Fintype.prod_sum, prod_ite_zero]
  exact sum_congr rfl fun w _ => by simp [Finset.ext_iff]

theorem sum_many_twos_mem_zmultiples (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n)
    (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈
      AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose n hn using hs
  choose m hm using h2
  rw [← sum_fiberwise univ fun w : P → Fin 3 => ({p | w p = 2} : Finset P)]
  refine sum_mem fun S _ => ?_
  simp +contextual only [sum_filter]
  by_cases h : A ≤ #S
  · simp only [if_pos h]
    rw [sum_fixed_twos_eq_product]
    have e1 : ∏ p ∈ S, (if p ∈ S then f p 2 else f p 0 + f p 1) = ∏ p ∈ S, (2 * (m p : ℚ)) :=
      prod_congr rfl fun p hp => by rw [if_pos hp, hm]
    have e2 : ∏ p ∈ Sᶜ, (if p ∈ S then f p 2 else f p 0 + f p 1) =
        ∏ p ∈ Sᶜ, ((n p : ℚ) - 2 * m p) :=
      prod_congr rfl fun p hp => by rw [if_neg (mem_compl.1 hp), ← hm p, ← hn p]; ring
    refine AddSubgroup.mem_zmultiples_iff.2
      ⟨2 ^ (#S - A) * (∏ p ∈ S, m p) * ∏ p ∈ Sᶜ, (n p - 2 * m p), ?_⟩
    rw [← prod_mul_prod_compl S, e1, e2, prod_mul_distrib, prod_const, zsmul_eq_mul]
    push_cast
    rw [← pow_sub_mul_pow (2 : ℚ) h]
    ring
  · simp only [if_neg h, ite_self, sum_const_zero]; exact zero_mem _

end RankLevelSizeBounds

theorem exists_agreeing_functional (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, 0 ≤ (t : ℝ) / 2 ^ A ∧ (t : ℝ) / 2 ^ A ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have h2 : (0 : ℝ) < 2 ^ A := by positivity
  have h1 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  have h4 := Int.fract_nonneg θ
  have h5 := Int.fract_lt_one θ
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, div_nonneg (Int.cast_nonneg (Int.floor_nonneg.2
    (by positivity))) h2.le, (div_le_one h2).2 (h1.trans (mul_le_of_le_one_left h2.le h5.le)), ?_⟩
  rw [Int.self_sub_floor, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]; linarith
  · have : (⌊Int.fract θ * 2 ^ A⌋ : ℝ) / 2 ^ A ≤ Int.fract θ := (div_le_iff₀ h2).2 h1
    have : 0 ≤ 1 / (2 : ℝ) ^ A := by positivity
    linarith

abbrev GeneratedSublattice (g k j : ℕ) := Fin j → EquivariantResidueModel g → Fin k → Fin 3

abbrev AlgebraicCoordinateData (g k j : ℕ) := Fin j × EquivariantResidueModel g × Fin k

variable {g k j : ℕ} {Q : Type}

theorem basis_card_pos : Fintype.card (AlgebraicCoordinateData g k j) = j * k * g ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; ring

def flat : GeneratedSublattice g k j ≃ (AlgebraicCoordinateData g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def exists_exponential_counting_parameters (ω : GeneratedSublattice g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem count_eq_sum_card (ω : GeneratedSublattice g k j) (c : Fin 3) : exists_exponential_counting_parameters ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [exists_exponential_counting_parameters, card_filter, Fintype.sum_prod_type]; rfl

def exists_arithmetic_estimate_threshold (ω : GeneratedSublattice g k j) (i : Fin j) : IntegralityAndDegreeGrowthBounds g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem mem_filtered_labels_iff (ω : GeneratedSublattice g k j) (A A' : ℕ) :
    exists_arithmetic_estimate_threshold ω ∈ local_derivation_defect_le g k j A A' ↔ exists_exponential_counting_parameters ω 2 < A ∧ exists_exponential_counting_parameters ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s =>
    (card_eq_sum_card_fiberwise (f := ω i s) (s := univ) (t := univ)
      fun _ _ => mem_univ _).symm.trans (by simp)
  simp [local_derivation_defect_le, exists_arithmetic_estimate_threshold, count_eq_sum_card, h]

variable [Fintype Q] [DecidableEq Q] (L : Fin 3 → (MarkedLabel → Q) → ℚ)

def value_1 (ω : GeneratedSublattice g k j) (x : Moc_101 g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, exists_biquadratic_expansion (fun s => exists_eventual_affine_exponent L (ω i s)) fun e => x e i

theorem coordinate_value_eq_sum_labels (h : L 0 + L 1 + L 2 = marked_label_weight_1 Q) (x : Moc_101 g → Fin j → Fin k → Q) :
    exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime g (Fin k → Q)) x = ∑ ω : GeneratedSublattice g k j, value_1 L ω x := by
  rw [← constant_weight_eq_coordinate_weight, marked_weight_eq_sum_words L h, expansion_sum_over_choices]
  simp only [exists_uniform_valuation_bound_of_is_algebraic, Finset.sum_apply, value_1]
  rw [Fintype.prod_sum]

theorem marked_label_estimate (τ : IntegralityAndDegreeGrowthBounds g k) : bal_100 L τ = ∑ w : EquivariantResidueModel g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then exists_biquadratic_expansion fun s => exists_eventual_affine_exponent L (w s) else 0 := by
  have h : ∀ s, prime_bound_finset_combination L k (fun c => (τ s c : ℕ)) = ∑ w : Fin k → Fin 3,
      if ∀ c, #{l | w l = c} = (τ s c : ℕ) then exists_eventual_affine_exponent L w else 0 := fun s => by
    funext z; simp [prime_bound_finset_combination, exists_eventual_affine_exponent, Finset.sum_apply, ite_apply]
  simp only [bal_100, h, expansion_sum_over_choices, expansion_ite_eq_ite_forall]

theorem family_comparison_expansion (τ : Fin j → IntegralityAndDegreeGrowthBounds g k) (x : Moc_101 g → Fin j → Fin k → Q) :
    family_comparison_of_pointwise (X := fun _ _ => Fin k → Q) (fun i => bal_100 L (τ i)) x =
      ∑ ω : GeneratedSublattice g k j, if exists_arithmetic_estimate_threshold ω = τ then value_1 L ω x else 0 := by
  simp only [family_comparison_of_pointwise, marked_label_estimate, Finset.sum_apply, ite_apply, Pi.zero_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [prod_ite_zero]
  simp [funext_iff, Fin.ext_iff, exists_arithmetic_estimate_threshold, value_1]

theorem sum_filtered_family_comparisons (A A' : ℕ) (x : Moc_101 g → Fin j → Fin k → Q) :
    ∑ τ ∈ local_derivation_defect_le g k j A A', family_comparison_of_pointwise (X := fun _ _ => Fin k → Q) (fun i => bal_100 L (τ i)) x =
      ∑ ω : GeneratedSublattice g k j, if exists_exponential_counting_parameters ω 2 < A ∧ exists_exponential_counting_parameters ω 1 < A' then value_1 L ω x else 0 := by
  simp only [family_comparison_expansion]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_filtered_labels_iff]

theorem value_eq_sum_over_extensions (ω : GeneratedSublattice g k j) (x : Moc_101 g → Fin j → Fin k → Q) :
    value_1 L ω x = ∑ E : Fin j → PairedFrameCondition g → Fin k → Q, if ∀ i p, E i (measure_condition_of_local_transfer p) = x p i then
      ∏ p : AlgebraicCoordinateData g k j, L (flat ω p) (fun l => E p.1 (marked_residue_condition p.2.1 l) p.2.2) else 0 := by
  simp only [value_1, exists_biquadratic_expansion, exists_eventual_affine_exponent]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [prod_ite_zero]
  simp [Fintype.prod_prod_type, flat]

variable {L} {e b : ℝ}

theorem exists_integer_multiple_of_many_twos (h : MatrixSplittingConditions L e b) (A : ℕ) (x : Moc_101 g → Fin j → Fin k → Q) :
    ∃ n : ℤ, ∑ ω : GeneratedSublattice g k j, (if A ≤ exists_exponential_counting_parameters ω 2 then value_1 L ω x else 0) = 2 ^ A * n := by
  have key : ∑ ω : GeneratedSublattice g k j, (if A ≤ exists_exponential_counting_parameters ω 2 then value_1 L ω x else 0) ∈
      AddSubgroup.zmultiples (2 ^ A : ℚ) := by
    simp only [← sum_filter, value_eq_sum_over_extensions]
    rw [sum_comm]
    refine sum_mem fun E _ => ?_
    have hm := sum_many_twos_mem_zmultiples (fun (p : AlgebraicCoordinateData g k j) c => L c fun l => E p.1 (marked_residue_condition p.2.1 l) p.2.2)
      (fun p => by
        have := congrFun h.sum fun l => E p.1 (marked_residue_condition p.2.1 l) p.2.2
        simp only [Pi.add_apply, marked_label_weight_1] at this
        split_ifs at this
        exacts [⟨1, by rw [Int.cast_one]; exact this⟩, ⟨0, by rw [Int.cast_zero]; exact this⟩])
      (fun p => h.even _) A
    rw [← flat.sum_comp, ← sum_filter] at hm
    exact hm
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 key
  exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_comm]⟩

theorem MatrixSplittingConditions.nonneg_of_invariant_approximation (h : MatrixSplittingConditions L e b) : 0 ≤ e := by
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans h.small

theorem abs_label_value_le (h : MatrixSplittingConditions L e b) {A' : ℕ} {ω : GeneratedSublattice g k j} (hω : A' ≤ exists_exponential_counting_parameters ω 1)
    (x : Moc_101 g → Fin j → Fin k → Q) : |(value_1 L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := {p | flat ω p = 1}) hω
  rcases h with ⟨-, -, h1, h2, h3, h4, h5⟩
  refine le_trans (b := ∏ p : AlgebraicCoordinateData g k j, ∑ z, |(L (flat ω p) z : ℝ)|) ?_
    ((prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      fun p _ => (?_ : _ ≤ if p ∈ S then e else b)).trans_eq ?_)
  · simp only [value_1, Rat.cast_prod, abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_expansion_le_prod_sum_abs _ _).trans_eq ?_
    simp only [sum_abs_word_weight_eq_product, Fintype.prod_prod_type]
    rfl
  · split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h1
    · rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) (flat ω p) with hc | hc | hc <;>
        rw [hc] <;> linarith
  · rw [prod_ite, prod_const, prod_const]
    simp [filter_mem_eq_inter, filter_not, card_univ_diff, hcard]
    left; ring_nf

theorem abs_filtered_sum_le (h : MatrixSplittingConditions L e b) (A A' : ℕ) (x : Moc_101 g → Fin j → Fin k → Q) :
    |((∑ ω : GeneratedSublattice g k j, if exists_exponential_counting_parameters ω 2 < A ∧ A' ≤ exists_exponential_counting_parameters ω 1 then value_1 L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have hB : 0 ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') :=
    mul_nonneg (pow_nonneg (MatrixSplittingConditions.nonneg_of_invariant_approximation h) _) (pow_nonneg (zero_le_one.trans h.one_le) _)
  have hc : Fintype.card (GeneratedSublattice g k j) = 3 ^ (j * k * g ^ 2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, basis_card_pos, Fintype.card_fin]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) fun ω _ => ?_).trans ?_)
  · split_ifs with hω
    exacts [abs_label_value_le h hω.2 x, by simpa using hB]
  · rw [card_univ, hc, nsmul_eq_mul]; push_cast; exact le_of_eq (by ring)

theorem exists_dual_tangent_expansion (h : MatrixSplittingConditions L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (Moc_101 g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ local_derivation_defect_le g k j A A',
          (family_comparison_of_pointwise (X := fun _ _ => Fin k → Q) (fun i => bal_100 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, exc_101, mem_base_of_mem_dvr_localizations, hθ⟩ := exists_agreeing_functional θ A
  choose n hn using fun x : Moc_101 g → Fin j → Fin k → Q => exists_integer_multiple_of_many_twos h A x
  obtain ⟨ι, hι⟩ : ∃ ι : _ → ℤ, ∀ x, ((exists_uniform_valuation_bound_of_is_algebraic j (exists_finite_coordinates_of_rel_prime g (Fin k → Q)) x : ℚ) : ℝ) = ι x ∧
      |(ι x : ℝ)| ≤ 1 :=
    ⟨fun x => if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0,
      fun x => by beta_reduce; rw [eval_eq_coordinate_agreement_indicator]; split_ifs <;> simp⟩
  refine ⟨t / 2 ^ A, fun x => m * ι x + t * n x, fun x => ?_⟩
  have hP := (coordinate_value_eq_sum_labels L h.sum x).trans (sum_congr rfl fun ω _ =>
    (by split_ifs <;> first | (simp; done) | (exfalso; omega) : value_1 L ω x =
      (if A ≤ exists_exponential_counting_parameters ω 2 then value_1 L ω x else 0) + (if exists_exponential_counting_parameters ω 2 < A ∧ exists_exponential_counting_parameters ω 1 < A' then value_1 L ω x
        else 0) + if exists_exponential_counting_parameters ω 2 < A ∧ A' ≤ exists_exponential_counting_parameters ω 1 then value_1 L ω x else 0))
  rw [sum_add_distrib, sum_add_distrib, hn] at hP
  have hP' := congrArg (Rat.cast : ℚ → ℝ) hP
  have hD := abs_filtered_sum_le h A A' x
  rw [← Rat.cast_sum, sum_filtered_family_comparisons]
  push_cast at hP' hD ⊢
  have h_le_5931 : |(t : ℝ) / 2 ^ A| ≤ 1 := abs_le.2 ⟨by linarith, mem_base_of_mem_dvr_localizations⟩
  have h1 := mul_le_mul hθ (hι x).2 (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul h_le_5931 hD (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h1 h2
  convert (abs_add_le _ _).trans (add_le_add h1 h2) using 2
  have hc : (t : ℝ) / 2 ^ A * 2 ^ A = t := div_mul_cancel₀ _ (by positivity)
  all_goals first | ring1 |
    linear_combination (θ - t / 2 ^ A) * (hι x).1 + t / 2 ^ A * hP' + n x * hc

end finite_index_family_2.NaturalScalarFamilyCondition

end Ari_102
