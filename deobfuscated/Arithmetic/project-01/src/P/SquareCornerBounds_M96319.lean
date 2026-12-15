module

public import P.HalfSupportIntegralEqRange_M85615

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegralPrimeSums
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι] [DecidableEq ι]

def rational_array_evaluation (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def iterated_derivation_value {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) : ℚ :=
  deriv_eq_sum_of_weighted_sum (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem iterated_derivation_sigma_apply (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    iterated_derivation_value B (fun s k => ⟨w k, x s k⟩) = B w x :=
  dependent_family_evaluation (W := fun _ s => Fin n → X s) B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem exists_annihilating_relation (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, iterated_derivation_value B z = 0) ∧ ∀ a : ι → (∀ s, X s) → ℚ, exists_uniform_valuation_bound_of_is_algebraic n (deriv_eq_sum_of_weighted_sum (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => by_contra fun h => hz ?_, fun a => by_contra fun h => hz ?_⟩
  · obtain ⟨w, x, hx⟩ := exists_common_index_of_ne_zero h
    refine ⟨w, fun s k => (z s k).2, funext fun s => funext fun k => ?_⟩
    rw [← show (z s k).1 = w k from congrFun (congrArg Sigma.fst (congrFun hx s)) k]
  · choose w x hx using fun k => exists_common_index_of_ne_zero (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (hx k) s⟩

omit [∀ s, Fintype (X s)] in
theorem derivation_expansion_sigma_bound (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    exists_uniform_valuation_bound_of_is_algebraic n (deriv_eq_sum_of_weighted_sum (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = rational_array_evaluation a w x :=
  prod_congr rfl fun k _ => dependent_family_evaluation (W := fun _ => X) a (w k) fun s => x s k

omit [Nonempty P] in
theorem evaluation_section_valuation_bound {Q : Type} (F : MonotoneTensorFunctional Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (p : P → Q) {s : ℝ}
    (hB : ∀ w, B w ≠ 0 → F.val (is_term_eval_section (B w) p) ≤ s) (h0 : iterated_derivation_value B ≠ 0) :
    F.val (is_term_eval_section (iterated_derivation_value B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := by
    by_contra hs
    obtain rfl : B = 0 := funext fun w => by_contra fun hw => hs ((F.nonneg_of_invariant_approximation _).trans (hB w hw))
    exact h0 (funext fun z => by simp [iterated_derivation_value, deriv_eq_sum_of_weighted_sum])
  have h := F.evaluation_sum_bound (W := fun _ s => Fin n → X s) B p hs fun w => by
    by_cases hw : B w = 0
    · rwa [hw, F.zero]
    · exact hB w hw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  refine (F.exists_residue_specialization (BasedComparisonFamily.sub' (S := iterated_derivation_value B) ?_ fun _ => ?_) p).trans h
  · exact fun _ z => ⟨fun k => (z k).1, fun k => (z k).2⟩
  · rfl

def SquareCornerBounds (F : Flat) (p : P → double_block_equiv) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧ (B ≠ 0 → F.val (is_term_eval_section B p) ≤ s)

theorem square_corner_bounds_of_expansion {F : Flat} {p : P → double_block_equiv} {a : ι → (∀ s, X s) → ℚ} {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ}
    {N : ℚ} {E s : ℝ} (h : ∀ w, SquareCornerBounds F p (rational_array_evaluation a w) (B w) N E s) :
    SquareCornerBounds F p (exists_uniform_valuation_bound_of_is_algebraic n (deriv_eq_sum_of_weighted_sum (X := fun _ => X) a)) (iterated_derivation_value B) N E
      (s + Flat.half_support_integral p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · exact Integral.deriv_eq_sum_of_weighted_sum (W := fun _ s => Fin n → X s) (fun w => (h w).1) _
  · obtain ⟨w, x, rfl⟩ | ⟨hz, -⟩ := exists_annihilating_relation z
    · rw [iterated_derivation_sigma_apply]; exact (h w).2.1 x
    · rw [hz, Rat.cast_zero, abs_zero]; exact (Real.exp_pos E).le
  · obtain ⟨w, x, rfl⟩ | ⟨hz, hz'⟩ := exists_annihilating_relation z
    · rw [iterated_derivation_sigma_apply, derivation_expansion_sigma_bound]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [hz, hz']⟩
  · rw [← F.eval_eq_half_support_integral]
    exact evaluation_section_valuation_bound F.toMonotoneTensorFunctional B p (fun w => (h w).2.2.2) h0

theorem exists_square_corner_bounds {F : Flat} (hF : F.finsupp_integer_weight_compatibility) (p : P → double_block_equiv) (a : ι → (∀ s, X s) → ℚ) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (h_loc_19040 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι, ∃ B, SquareCornerBounds F p (rational_array_evaluation a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (orbit_height : ∀ n > 0, ∀ (w : Fin n → ι) z, |(rational_array_evaluation a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.flat_support_bound (is_term_eval_section (deriv_eq_sum_of_weighted_sum (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.half_support_integral p * Real.log (Fintype.card ι))) H c := by
  refine ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
  choose! B hB using h_loc_19040 n hn
  refine ⟨b n, fun ℓ => iterated_derivation_value (B ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := square_corner_bounds_of_expansion (hB ℓ hℓ)
    refine ⟨h1, h2, h3, fun h0 => (hF (is_term_eval_section (iterated_derivation_value (B ℓ)) p) t ht).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (h4 h0) ht).trans_eq (by ring)
  · obtain ⟨w, x, rfl⟩ | ⟨-, hz⟩ := exists_annihilating_relation (X := X) (ι := ι) z
    · exact (derivation_expansion_sigma_bound a w x).symm ▸ orbit_height n hn w x
    · rw [show exists_uniform_valuation_bound_of_is_algebraic n _ z = 0 from hz a, Rat.cast_zero, abs_zero, zero_mul]
      positivity

end Ari_102.FiniteConfigurations.IntegralPrimeSums
