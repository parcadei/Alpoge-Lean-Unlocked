import P.DisjointIndexBlocks_M18618
import P.PrimePowPos_M84837
import P.ResidueMeasureTheorem_M77512

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition BasedComparisonFamily residue_measure_bound residue_measure_concentration_1 residue_measure_condition_1 residue_measure_approximation_1)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

namespace number_field_prime_condition_13

variable {𝒜 : Type}

def update_augmented_indices [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → augmented_index_sum) (t : Finset 𝒜) : 𝒜 → augmented_index_sum :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem update_augmented_indices_empty [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → augmented_index_sum) : update_augmented_indices f Z ∅ = Z := by
  funext α ω
  simp [update_augmented_indices]

theorem update_augmented_indices_univ [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → augmented_index_sum) :
    update_augmented_indices f Z Finset.univ = cont_diff_at_complex_linear_apply (fun v => v + f v) Z := by
  funext α ω
  simp [update_augmented_indices, cont_diff_at_complex_linear_apply]

theorem update_augmented_indices_of_not_mem [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (eq_zero_of_rat_mul_integral : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → augmented_index_sum) (t : Finset 𝒜) (ω : characteristic_locus) {β : 𝒜} (hβ : β ∉ s) : update_augmented_indices f Z t β ω = Z β ω := by
  simp [update_augmented_indices, eq_zero_of_rat_mul_integral _ β hβ]

theorem update_augmented_indices_insert [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (pairing_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (eq_zero_of_rat_mul_integral : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → augmented_index_sum) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    update_augmented_indices f Z (insert a t) = Function.update (update_augmented_indices f Z t) a
      (fun ω => update_augmented_indices f Z t a ω + f (fun β => update_augmented_indices f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => update_augmented_indices f Z t β ω) a = f (fun β => Z β ω) a :=
    pairing_sub_left a fun β hβ => update_augmented_indices_of_not_mem eq_zero_of_rat_mul_integral Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [update_augmented_indices, ha]
  · simp [update_augmented_indices, h]

theorem depends_on_complement_singleton {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (pairing_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (eq_zero_of_rat_mul_integral : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (pairing_sub_left a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [eq_zero_of_rat_mul_integral v a ha, eq_zero_of_rat_mul_integral w a ha]

theorem supported_update_preserves_dependence [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : residue_measure_condition_1) {Z : 𝒜 → augmented_index_sum} {z : 𝒜 → ℝ} {x : ℝ}
    (int_109 : CharZeroCoordinateData Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (pairing_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (eq_zero_of_rat_mul_integral : ∀ v, ∀ α ∉ s, f v α = 0)
    (height_bound_scaled_monomial : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : CharZeroCoordinateData (update_augmented_indices f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [update_augmented_indices_empty] using int_109
  | insert a t ha ih =>
    have h := hAdd (update_augmented_indices f Z t) z _ ih a (fun v => f v a)
      (depends_on_complement_singleton pairing_sub_left eq_zero_of_rat_mul_integral a) (Real.exp (z a - x)) fun v wed_100 => height_bound_scaled_monomial v wed_100 a
    rw [← update_augmented_indices_insert pairing_sub_left eq_zero_of_rat_mul_integral Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem auxiliary_product_pow_le_exp {p : ℕ} (hp : 0 < p) {residue_polynomial_1 : ℝ} (h : Real.log p ≤ residue_polynomial_1) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * residue_polynomial_1) := by
  have h1 : (p : ℝ) ≤ Real.exp residue_polynomial_1 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem sum_exp_ratio_le [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end number_field_prime_condition_13

open number_field_prime_condition_13 in
theorem number_field_prime_compatibility : number_field_prime_compatibility_1 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, h_loc_5310, h_loc_15135, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h_arg_2756⟩ := w_arith.E.residue_measure_theorem
  intro 𝒜 _ _ Z z x int_109
  refine ⟨fun {A} {n} S hx => ?_, fun s f pairing_sub_left eq_zero_of_rat_mul_integral height_bound_scaled_monomial => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := h_loc_5310 Z z 0 int_109 (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : BasedComparisonFamily Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.residue_polynomial_1 - x)) := by
      unfold BasedComparisonFamily at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact sum_exp_ratio_le hx (auxiliary_product_pow_le_exp hp (S.hP P hP).2 n)
    exact h_loc_15135 _ Z _ int_109.1 hR'
  · obtain ⟨g, hg⟩ := h_arg_2756 Z _ z 0 _ int_109 (supported_update_preserves_dependence hAdd int_109 pairing_sub_left eq_zero_of_rat_mul_integral height_bound_scaled_monomial Finset.univ)
    refine ⟨g, ?_⟩
    rw [update_augmented_indices_univ] at hg
    unfold uniform_polynomial_criterion at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
