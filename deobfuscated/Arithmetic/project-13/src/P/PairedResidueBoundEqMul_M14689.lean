import P.ModularPrimeCondition_M01848
import P.WittMatrixResidueComparison_M56778
import P.LiftedBasisRowTransform_M24598

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace modular_prime_condition_8

section Weights

variable {n : ℕ} {σ : Type} [DecidableEq σ]

def bool_coordinate_weight (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

def paired_residue_bound [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * sum_100 σ n κ x y * b y

def coordinate_radius_bound (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)

theorem paired_residue_add_right [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    paired_residue_bound κ a (b + b') = paired_residue_bound κ a b + paired_residue_bound κ a b' := by
  simp only [paired_residue_bound, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem paired_residue_bound_smul_add [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    paired_residue_bound κ (θ • b + r) e = θ * paired_residue_bound κ b e + paired_residue_bound κ r e := by
  simp only [paired_residue_bound, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem paired_residue_bound_eq_mul [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    paired_residue_bound κ r (bool_coordinate_weight q) = κ * coordinate_radius_bound r q.1 q.2 := by
  simp only [paired_residue_bound, bool_coordinate_weight, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [coordinate_radius_bound, number_field_zeta_condition.sum_100, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [number_field_zeta_condition.sum_100, hρ]
  · simp

omit [DecidableEq σ] in
theorem partial_weight_zero (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    coordinate_radius_bound r ρ 0 = (norm_kronecker_eq_mul (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [coordinate_radius_bound, norm_kronecker_eq_mul]

omit [DecidableEq σ] in
theorem partial_weight_succ (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    coordinate_radius_bound r ρ (k + 1) = coordinate_radius_bound r ρ k + (norm_kronecker_eq_mul (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [coordinate_radius_bound, norm_kronecker_eq_mul, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1),
        min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring

theorem coordinate_pair_weight_zero (α γ : σ) (h : 0 < n) :
    coordinate_pair_weight α γ (⟨0, h⟩ : Fin n) = bool_coordinate_weight (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [coordinate_pair_weight, bool_coordinate_weight, Fin.ext_iff]

theorem coordinate_pair_weight_succ {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    coordinate_pair_weight α γ (⟨k + 1, h⟩ : Fin n) =
        bool_coordinate_weight (α, ⟨k + 1, h⟩) + bool_coordinate_weight (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [coordinate_pair_weight, bool_coordinate_weight, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [coordinate_pair_weight, bool_coordinate_weight, Fin.ext_iff, hl]
    · simp [coordinate_pair_weight, bool_coordinate_weight, hl, hl']

theorem paired_residue_bound_swap [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ)
    (j : Fin n)
    (hj : norm_kronecker_eq_mul (fun i => r (α, i)) j = norm_kronecker_eq_mul (fun i => r (γ, i)) j) :
    paired_residue_bound κ r (coordinate_pair_weight α γ j) = paired_residue_bound κ r (coordinate_pair_weight γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [coordinate_pair_weight_zero, coordinate_pair_weight_zero, paired_residue_bound_eq_mul, paired_residue_bound_eq_mul]
    simp only [partial_weight_zero]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [coordinate_pair_weight_succ hαγ, coordinate_pair_weight_succ hαγ.symm, paired_residue_add_right, paired_residue_add_right,
      paired_residue_bound_eq_mul, paired_residue_bound_eq_mul, paired_residue_bound_eq_mul, paired_residue_bound_eq_mul]
    simp only [partial_weight_succ]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring

theorem first_coordinate_weight_eq_indicator {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    norm_kronecker_eq_mul (fun i => coordinate_pair_weight α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold norm_kronecker_eq_mul
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [coordinate_pair_weight, hαγ, hi]) (by simp)]
  simp [coordinate_pair_weight]

theorem second_coordinate_weight_eq_indicator {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    norm_kronecker_eq_mul (fun i => coordinate_pair_weight α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold norm_kronecker_eq_mul
  cases k with
  | zero => simp [coordinate_pair_weight, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [coordinate_pair_weight, hαγ.symm]
      omega) (by simp)]
    simp [coordinate_pair_weight, hαγ.symm]

theorem coordinate_weight_mul_add (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    norm_kronecker_eq_mul (fun i => θ * f i + g i) m = θ * norm_kronecker_eq_mul f m + norm_kronecker_eq_mul g m := by
  simp only [norm_kronecker_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem tail_sum_recursion (f : Fin n → ℝ≥0) (i : Fin n) : norm_kronecker_eq_mul f i = f i + norm_kronecker_eq_mul f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have wed_100 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [norm_kronecker_eq_mul, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem exists_pair_weight_decomposition {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : weight_vector_condition (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • coordinate_pair_weight X Y j + r ∧
      (∀ m, norm_kronecker_eq_mul (fun i => r (Y, i)) m ≤ norm_kronecker_eq_mul (fun i => r (X, i)) m) ∧
      norm_kronecker_eq_mul (fun i => r (X, i)) j = norm_kronecker_eq_mul (fun i => r (Y, i)) j := by
  set e := coordinate_pair_weight X Y j with he
  set θ : ℝ≥0 := norm_kronecker_eq_mul (fun i => a (X, i)) j - norm_kronecker_eq_mul (fun i => a (Y, i)) j with hθ
  have h_le_2273 : (θ : ℝ) = norm_kronecker_eq_mul (fun i => a (X, i)) j - norm_kronecker_eq_mul (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, coordinate_pair_weight]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := tail_sum_recursion (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have abv_100 := NNReal.coe_le_coe.2 h4
      push_cast at h5 abv_100 ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := tail_sum_recursion (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have abv_100 := NNReal.coe_le_coe.2 h4
      push_cast at h5 abv_100 ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have h_loc_9611 : ∀ ρ m, (norm_kronecker_eq_mul (fun i => a (ρ, i)) m : ℝ) =
      θ * norm_kronecker_eq_mul (fun i => e (ρ, i)) m + norm_kronecker_eq_mul (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := coordinate_weight_mul_add θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) :=
        funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := h_loc_9611 X m
    have h2 := h_loc_9611 Y m
    rw [he, first_coordinate_weight_eq_indicator hXY] at h1
    rw [he, second_coordinate_weight_eq_indicator hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases h_le_2117 : m ≤ (j : ℕ)
      · have h_loc_9377 : m = j := by omega
        rw [ite_eq_left h_le_2117] at h1
        subst h_loc_9377
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right h_le_2117] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := h_loc_9611 X j
    have h2 := h_loc_9611 Y j
    rw [he, first_coordinate_weight_eq_indicator hXY, ite_eq_left le_rfl] at h1
    rw [he, second_coordinate_weight_eq_indicator hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith

end Weights

section Frames

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
  {ξ : local_measure_index W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
  {Z : A → characteristic_locus → ZMod (p ^ n)}

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
theorem lifted_basis_unit_row_scale {M : Matrix σ A (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) (v : σ → witt_vector_ring p)
    (wed_100 : ∀ α, IsUnit (v α)) :
    IntegralDifferentialBasis (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (wed_100 α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0)
        (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold IntegralDifferentialBasis
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
theorem row_update_matrix_product {M : Matrix σ A (witt_vector_ring p)} {X Y : σ} (hXY : X ≠ Y) (d : witt_vector_ring p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : witt_vector_ring p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : witt_vector_ring p)) Y d α * M α l) Y +
          ((p : witt_vector_ring p) ^ 0 * 1) • (Matrix.of fun α l =>
              Function.update (fun _ => (1 : witt_vector_ring p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]

omit [NeZero p] [Fintype σ] in
theorem is_unit_update_one {Y : σ} {d : witt_vector_ring p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : witt_vector_ring p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]

omit [NeZero p] [Fintype A] [DecidableEq A] in
theorem lifted_basis_update_row {M : Matrix σ A (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) {X Y : σ} (hXY : X ≠ Y)
    {d : witt_vector_ring p}
    (hd : IsUnit d) : IntegralDifferentialBasis (M.updateRow Y (d • M Y + M X)) := by
  rw [row_update_matrix_product hXY d]
  exact NumberFieldPrimeSets.number_field_prime_condition_7.lifted_basis_update_row (lifted_basis_unit_row_scale hM _ (is_unit_update_one hd)) (Ne.symm hXY) _

theorem kronecker_weight_bound_of_unit (hr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    {M : Matrix σ A (witt_vector_ring p)}
    (hM : IntegralDifferentialBasis M) {X Y : σ} (hXY : X ≠ Y) {d : witt_vector_ring p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, norm_kronecker_eq_mul (fun i => b (Y, i)) m ≤ norm_kronecker_eq_mul (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [row_update_matrix_product hXY d, hr.finite_polynomial_system_estimate Z _ b Y X 0 1 (Ne.symm hXY) int_109
      (lifted_basis_unit_row_scale hM _ (is_unit_update_one hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ int_109 hM (is_unit_update_one hd)

theorem unit_residue_bound_of_coordinate_weights (hr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    {M : Matrix σ A (witt_vector_ring p)}
    (hM : IntegralDifferentialBasis M) {X Y : σ} (hXY : X ≠ Y) {d : witt_vector_ring p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, norm_kronecker_eq_mul (fun i => b (Y, i)) m ≤ norm_kronecker_eq_mul (fun i => b (X, i)) m) :
    ξ Z (witt_row_operation X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q =>
        b (Equiv.swap X Y q.1, q.2) := by
  have hH : IntegralDifferentialBasis (witt_row_operation X Y d M) :=
      NumberFieldPrimeSets.prime_ramification_condition_2.lifted_basis_row_transform (prime_congruence_condition.injective_sum_elim_of_ne hXY) d hM
  rw [← kronecker_weight_bound_of_unit hr int_109 hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ int_109 (lifted_basis_update_row hM hXY hd) fun q hq =>
        absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, witt_row_operation, paired_row_transform, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, witt_row_operation, paired_row_transform, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, witt_row_operation, paired_row_transform, h1, Equiv.swap_apply_of_ne_of_ne h2 h1,
            Ne.symm h2]
  · funext q
    simp

theorem unit_residue_bound_of_remainder (hr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω))
    {M : Matrix σ A (witt_vector_ring p)}
    (hM : IntegralDifferentialBasis M) {X Y : σ} (hXY : X ≠ Y) {d : witt_vector_ring p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, norm_kronecker_eq_mul (fun i => r (Y, i)) m ≤ norm_kronecker_eq_mul (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : norm_kronecker_eq_mul (fun i => r (X, i)) j = norm_kronecker_eq_mul (fun i => r (Y, i)) j) :
    matrix_family_bilinear_form (ξ Z M r) (ξ Z (witt_row_operation X Y d M) (coordinate_pair_weight X Y j)) =
             paired_residue_bound κ r (coordinate_pair_weight X Y j) := by
  have he : ∀ m, norm_kronecker_eq_mul (fun i => coordinate_pair_weight X Y j (Y, i)) m ≤
      norm_kronecker_eq_mul (fun i => coordinate_pair_weight X Y j (X, i)) m := by
    intro m
    rw [first_coordinate_weight_eq_indicator hXY, second_coordinate_weight_eq_indicator hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => coordinate_pair_weight X Y j (Equiv.swap X Y q.1, q.2)) =
      coordinate_pair_weight Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [coordinate_pair_weight, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [coordinate_pair_weight, hXY, Ne.symm hXY]
      · simp [coordinate_pair_weight, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [unit_residue_bound_of_coordinate_weights hr int_109 hM hXY hd he, hswap, ← kronecker_weight_bound_of_unit hr int_109 hM hXY hd hr₁,
    hr.gram Z _ r _ int_109 (lifted_basis_update_row hM hXY hd)]
  exact (paired_residue_bound_swap κ r hXY j hr₂).symm

end Frames

end modular_prime_condition_8

open Classical in
theorem modular_prime_condition_holds_2 : modular_prime_condition_8 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c int_109 hw hinj hI hP
  obtain ⟨B₀, automorphic_norm_condition_holds, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ :=
      fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, IntegralDifferentialBasis (paired_row_transform top bot t w) :=
      fun t => NumberFieldPrimeSets.prime_ramification_condition_2.lifted_basis_row_transform hinj t hw
  have h_loc_16204 : ∀ (t : witt_vector_ring p) {M : Matrix σ A (witt_vector_ring p)}, IntegralDifferentialBasis M →
      IntegralDifferentialBasis (witt_row_operation (top β) (bot β) t M) :=
    fun t _ hM => NumberFieldPrimeSets.prime_ramification_condition_2.lifted_basis_row_transform (prime_congruence_condition.injective_sum_elim_of_ne hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := coordinate_pair_weight (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, coordinate_pair_weight]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have h_loc_20923 : ∀ t, ξ Z (paired_row_transform top bot t w) e = ξ Z (witt_row_operation (top β) (bot β) t w) e :=
      fun t =>
    prime_congruence_condition.lifted_basis_congr hr int_109 S (hframe t) (h_loc_16204 t hw)
        (prime_congruence_condition.paired_row_transform_eq_operation hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 automorphic_norm_condition_holds h (Finset.mem_insert_self _ _)
  have aeval_smul_of_homogeneous_2 : ∀ t, ξ Z (paired_row_transform top bot t w) (θ • e) = θ • ξ Z (paired_row_transform top bot t w) e :=
      fun t =>
    hr.smul Z _ θ e int_109 (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [weighted_atlas_transform.TranscendentalParameter.polynomial_criterion_smul, aeval_smul_of_homogeneous_2]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (h_loc_20923 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra h_loc_9423
    apply ht
    rw [weighted_atlas_transform.TranscendentalParameter.polynomial_criterion_smul, aeval_smul_of_homogeneous_2]
    exact congrArg (θ • ·) ((hB t h_loc_9423 _ (WittVector.teichmuller_coeff_zero p t)).1.trans
        (h_loc_20923 _).symm)
  have con_105 : (θ • c).coefficient_bound_of_algebraic_independence ≤ θ * (paired_integrals_eq_diagonal n κ (fun i => e (top β, i)) - paired_integrals_eq_diagonal n κ fun i =>
      e (bot β, i)) := by
    have h : (θ • c).coefficient_bound_of_algebraic_independence = θ * c.coefficient_bound_of_algebraic_independence := by
      simp [weighted_atlas_transform.TranscendentalParameter.coefficient_bound_of_algebraic_independence, weighted_atlas_transform.TranscendentalParameter.differential_operator_smul, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have projection_intertwines_matrix : weighted_edge_functional κ top bot (θ • e) =
      θ * (paired_integrals_eq_diagonal n κ (fun i => e (top β, i)) - paired_integrals_eq_diagonal n κ fun i => e (bot β, i)) := by
    unfold weighted_edge_functional
    rw [Finset.sum_eq_single β]
    · simp only [number_field_zeta_condition.paired_integrals_eq_diagonal, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ eva_108
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact eva_108 (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact eva_108 (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [number_field_zeta_condition.paired_integrals_eq_diagonal, h1, h2]
    · simp
  have wed_100 : ∀ v, matrix_family_bilinear_form (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a)
      (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) e) ≤
      c.estimate_of_single_depth_weight (residue_point_over_closure (N v : ZMod p)) (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) := by
    intro v
    set u : witt_vector_ring p := (N v : witt_vector_ring p) with hu
    set M := paired_row_transform top bot u w with hM
    obtain ⟨measure_parameter, r, hθ₁, hsplit, hr₁, hr₂⟩ := modular_prime_condition_8.exists_pair_weight_decomposition hXY (hI β) j
    have exists_ad_nilpotent_eigenvector_of_row_pairings : residue_point_over_closure (N v : ZMod p) = ((u.coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p) : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
      simp only [residue_point_over_closure, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 automorphic_norm_condition_holds h (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hlo_133 := hB _ huB u rfl
    have h_loc_6445 : isi_100 (ξ Z M e) ^ 2 = modular_prime_condition_8.paired_residue_bound κ e e := by
      rw [← pairing_self_eq_norm_sq]
      exact hr.gram Z M e e int_109 (hframe u)
    have h_le_8256 : isi_100 (ξ Z w e) ^ 2 = modular_prime_condition_8.paired_residue_bound κ e e := by
      rw [← pairing_self_eq_norm_sq]
      exact hr.gram Z w e e int_109 hw
    have h_loc_13032 : isi_100 c = isi_100 (ξ Z M e) := by
      rw [← weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1 c ((u.coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p) : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)), hlo_133.1,
          hM, h_loc_20923]
    have hcon : modular_prime_condition_8.paired_residue_bound κ e e ≤ c.estimate_of_single_depth_weight (residue_point_over_closure (N v : ZMod p)) (ξ Z M e) := by
      rw [← h_le_8256, exists_ad_nilpotent_eigenvector_of_row_pairings, hM, h_loc_20923]
      exact hlo_133.2
    have hlip := weighted_atlas_transform.TranscendentalParameter.weight_sub_le_dist_mul_sqrt c (residue_point_over_closure (N v : ZMod p)) (ξ Z M e) (measure_parameter • ξ Z M e)
    have hdist : dist (ξ Z M e) (measure_parameter • ξ Z M e) = (1 - measure_parameter) * isi_100 (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - measure_parameter := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (measure_parameter • ξ Z M e) ^ 2 = ((1 - measure_parameter) * isi_100 (ξ Z M e)) ^ 2 := by
        rw [dist_sq_eq_symm_integral, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (matrix_norm_nonneg _)) two_ne_zero).1 h2
    have hcst : matrix_family_bilinear_form (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) (ξ Z M r)) c =
        modular_prime_condition_8.paired_residue_bound κ r e := by
      refine tendsto_nhds_unique (weighted_atlas_transform.TranscendentalParameter.tendsto_specialized_pairing _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
          ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : PrimeLocalAnalysis.padic_matrix_set_transform p => (t : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra h_loc_9423
        apply hx
        have h_loc_10791 : t ∉ B₀ := fun h => h_loc_9423 (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => h_loc_9423 (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := prime_congruence_condition.lifted_basis_congr hr int_109 S (h_loc_16204 (t' - u) (hframe u))
            (h_loc_16204 t' hw)
          (prime_congruence_condition.row_operation_sub_after_transform hinj β t' u w) he0
        beta_reduce
        rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, (hB t h_loc_10791 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (modular_prime_condition_8.unit_residue_bound_of_remainder hr int_109 (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = measure_parameter • ξ Z M e ⊞₂ ξ Z M r := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r int_109 (hframe u), hr.smul Z _ measure_parameter e int_109 (hframe u)]
    have height_bound_scaled_monomial := weighted_atlas_transform.TranscendentalParameter.estimate_add_limit_le_translate c (residue_point_over_closure (N v : ZMod p)) (measure_parameter • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at height_bound_scaled_monomial
    have hip : matrix_family_bilinear_form (ξ Z M a) (ξ Z M e) = measure_parameter * modular_prime_condition_8.paired_residue_bound κ e e + modular_prime_condition_8.paired_residue_bound κ
        r e := by
      rw [hr.gram Z M a e int_109 (hframe u)]
      conv_lhs => rw [hsplit]
      exact modular_prime_condition_8.paired_residue_bound_smul_add κ measure_parameter e r e
    have hsq : (1 - (measure_parameter : ℝ)) * isi_100 (ξ Z M e) * isi_100 (ξ Z M e) =
        (1 - measure_parameter) * modular_prime_condition_8.paired_residue_bound κ e e := by
      rw [mul_assoc, ← sq, h_loc_6445]
    rw [hdist, h_loc_13032, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, matrix_family_bilinear_form (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a)
      (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) (θ • e)) ≤
      (θ • c).estimate_of_single_depth_weight (residue_point_over_closure (N v : ZMod p)) (ξ Z (paired_row_transform top bot (N v : witt_vector_ring p) w) a) := by
    intro v
    rw [aeval_smul_of_homogeneous_2, matrix_family_bilinear_form_smul_right, weighted_atlas_transform.TranscendentalParameter.single_depth_weight_smul]
    exact mul_le_mul_of_nonneg_left (wed_100 v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
