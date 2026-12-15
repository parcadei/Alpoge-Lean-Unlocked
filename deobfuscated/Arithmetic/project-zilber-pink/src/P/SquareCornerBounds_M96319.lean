module

public import P.HalfSupportIntegralEqRange_M85615

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegralPrimeSums
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι]
  [DecidableEq ι]

def rational_array_evaluation (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def iterated_derivation_value {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) :
    ℚ :=
  deriv_eq_sum_of_weighted_sum (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem iterated_derivation_sigma_apply (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι)
    (x : ∀ s, Fin n → X s) : iterated_derivation_value B (fun s k => ⟨w k, x s k⟩) = B w x :=
  dependent_family_evaluation B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem exists_annihilating_relation (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, iterated_derivation_value B z = 0) ∧
        ∀ a : ι → (∀ s, X s) → ℚ, exists_uniform_valuation_bound_of_is_algebraic n (deriv_eq_sum_of_weighted_sum (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => ?_, fun a => ?_⟩ <;> by_contra h <;> apply hz
  · obtain ⟨w, x, e⟩ := exists_common_index_of_ne_zero h
    simp only [funext_iff, Sigma.mk.inj_iff, heq_eq_eq] at e
    exact ⟨w, x, funext fun s => funext fun k => Sigma.ext ((e s).1 k) (heq_of_eq ((e s).2 k))⟩
  · choose w x e using fun k => exists_common_index_of_ne_zero (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (e k) s⟩

omit [∀ s, Fintype (X s)] in
theorem derivation_expansion_sigma_bound (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    exists_uniform_valuation_bound_of_is_algebraic n (deriv_eq_sum_of_weighted_sum (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = rational_array_evaluation a w x :=
  prod_congr rfl fun k _ => dependent_family_evaluation a (w k) fun s => x s k

omit [Nonempty P] in
theorem evaluation_section_valuation_bound {Q : Type} (F : MonotoneTensorFunctional Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ)
    (p : P → Q) {s : ℝ} (hB : ∀ w, B w ≠ 0 → F.val (is_term_eval_section (B w) p) ≤ s) (h0 : iterated_derivation_value B ≠ 0) :
    F.val (is_term_eval_section (iterated_derivation_value B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := not_lt.1 fun hs => h0 (funext fun z => by
    simp [iterated_derivation_value, deriv_eq_sum_of_weighted_sum, fun w => not_ne_iff.1 fun hw => hs.not_ge ((F.nonneg_of_invariant_approximation _).trans (hB w hw))])
  have hr : BasedComparisonFamily (iterated_derivation_value B) (deriv_eq_sum_of_weighted_sum B) :=
    BasedComparisonFamily.sub' (fun s z => ⟨fun k => (z k).1, fun k => (z k).2⟩) fun _ => rfl
  refine (F.exists_residue_specialization hr p).trans ((F.evaluation_sum_bound _ p hs fun w => ?_).trans_eq ?_)
  · exact (eq_or_ne (B w) 0).elim (fun hw => by rw [hw, F.zero]; exact hs) (hB w)
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

def SquareCornerBounds (F : Flat) (p : P → double_block_equiv) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧
    (B ≠ 0 → F.val (is_term_eval_section B p) ≤ s)

theorem square_corner_bounds_of_expansion {F : Flat} {p : P → double_block_equiv} {a : ι → (∀ s, X s) → ℚ}
    {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ} {N : ℚ} {E s : ℝ}
    (h : ∀ w, SquareCornerBounds F p (rational_array_evaluation a w) (B w) N E s) :
    SquareCornerBounds F p (exists_uniform_valuation_bound_of_is_algebraic n (deriv_eq_sum_of_weighted_sum (X := fun _ => X) a)) (iterated_derivation_value B) N E
      (s + Flat.half_support_integral p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => Integral.deriv_eq_sum_of_weighted_sum (fun w => (h w).1) _, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · rcases exists_annihilating_relation z with ⟨w, x, rfl⟩ | h0
    · rw [iterated_derivation_sigma_apply]; exact (h w).2.1 x
    · simp [h0.1 B, Real.exp_nonneg]
  · rcases exists_annihilating_relation z with ⟨w, x, rfl⟩ | h0
    · rw [derivation_expansion_sigma_bound, iterated_derivation_sigma_apply]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [h0.1 B, h0.2 a]⟩
  · rw [← F.eval_eq_half_support_integral p]; exact evaluation_section_valuation_bound F.toMonotoneTensorFunctional B p (fun w => (h w).2.2.2) h0

theorem exists_square_corner_bounds {F : Flat} (hF : F.finsupp_integer_weight_compatibility) (p : P → double_block_equiv) (a : ι → (∀ s, X s) → ℚ) {t : ℝ}
    (ht : 0 ≤ t) (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (h_loc_19040 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι,
      ∃ B, SquareCornerBounds F p (rational_array_evaluation a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (orbit_height : ∀ n > 0, ∀ (w : Fin n → ι) z,
      |(rational_array_evaluation a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.flat_support_bound (is_term_eval_section (deriv_eq_sum_of_weighted_sum (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.half_support_integral p * Real.log (Fintype.card ι))) H c := by
  choose! B hB using h_loc_19040
  refine ((eventually_gt_atTop 0).mono fun m hm => ?_).frequently
  refine ⟨b m, fun ℓ => iterated_derivation_value (B m ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · have h := square_corner_bounds_of_expansion (hB m hm ℓ hℓ)
    exact ⟨h.1, h.2.1, h.2.2.1, fun h0 => (hF (is_term_eval_section (iterated_derivation_value (B m ℓ)) p) t ht).trans_le
      ((mul_le_mul_of_nonneg_left (h.2.2.2 h0) ht).trans_eq (by ring))⟩
  · rcases exists_annihilating_relation z with ⟨w, x, rfl⟩ | h0
    · simp only [is_term_eval_section, derivation_expansion_sigma_bound]; exact orbit_height m hm w x
    · simp only [is_term_eval_section, h0.2 a, Rat.cast_zero, abs_zero, zero_mul]
      exact prod_nonneg fun _ _ => by positivity

end Ari_102.FiniteConfigurations.IntegralPrimeSums
