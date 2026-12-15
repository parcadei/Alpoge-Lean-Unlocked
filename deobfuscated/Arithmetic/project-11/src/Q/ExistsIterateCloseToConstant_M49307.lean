module
public import Q.IndicatorEqZeroOfNot_M67946

@[expose] public section

namespace FiniteModularCombinatorics
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : HomogeneousDerivationPolynomial K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

lemma GermExpressionBound.ext' (h : GermExpressionBound φ) (f : V → W) (σ : W → V) (hσ : ∀ v, σ (f v) = v) (B : HomogeneousDerivationPolynomial K W → ℝ)
    (vector_submodule_of_matrix : B 1 = 1) (pair_indexed_matrix : ∀ S T, B (S * T) = B S * B T)
    (block_fractional_action : ∀ (T : HomogeneousDerivationPolynomial K V) S, BasedComparisonFamily (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ' : HomogeneousDerivationPolynomial K W → ℝ, GermExpressionBound φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T : HomogeneousDerivationPolynomial K V, φ T ≤ φ' (first_factor_relation_of_product (up f T.f)) := by
  let E : HomogeneousDerivationPolynomial K W → Set ℝ := fun U =>
    {r | ∃ (T : HomogeneousDerivationPolynomial K V) (S : HomogeneousDerivationPolynomial K W), 0 < B S ∧ BasedComparisonFamily (up f T.f) (exists_bounded_integer_kernel_generators U.f S.f) ∧ r = φ T / B S}
  have hi : ∀ U (T : HomogeneousDerivationPolynomial K V) S, 0 < B S → BasedComparisonFamily (up f T.f) (exists_bounded_integer_kernel_generators U.f S.f) → φ T ≤ sSup (E U) * B S :=
    fun U T S hS R => by
      rw [← div_le_iff₀ hS]
      refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, R, rfl⟩
      rintro _ ⟨T, S, hS, R, rfl⟩
      rw [div_le_iff₀ hS, ← pair_indexed_matrix]; exact block_fractional_action T (U * S) R
  have z0 : ∀ U : HomogeneousDerivationPolynomial K W, BasedComparisonFamily (up f (0 : (V → Empty) → K)) (exists_bounded_integer_kernel_generators U.f (1 : HomogeneousDerivationPolynomial K W).f) := fun U =>
    ⟨0, fun x => (x default).elim⟩
  have lo : ∀ U b, (∀ (T : HomogeneousDerivationPolynomial K V) S, 0 < B S → BasedComparisonFamily (up f T.f) (exists_bounded_integer_kernel_generators U.f S.f) → φ T ≤ b * B S) →
      sSup (E U) ≤ b := fun U b H => csSup_le ⟨_, first_factor_relation_of_product _, 1, by simp [vector_submodule_of_matrix], z0 U, rfl⟩ (by
    rintro _ ⟨T, S, hS, R, rfl⟩; rw [div_le_iff₀ hS]; exact H T S hS R)
  have nn : ∀ U, 0 ≤ sSup (E U) := fun U => by
    simpa [vector_submodule_of_matrix, h.zero] using hi U (first_factor_relation_of_product _) 1 (by simp [vector_submodule_of_matrix]) (z0 U)
  have hψ : WeightedRingFiltration fun U => sSup (E U) := ⟨fun S T H => lo _ _ fun T' S' hS R =>
      hi T T' S' hS (R.trans (H.mul (BasedComparisonFamily.exists_root_reflection_matrix _))),
    fun X _ F G => lo _ _ fun T S hS ⟨A, hA⟩ => by
      rcases isEmpty_or_nonempty T.X with e | ⟨⟨x0⟩⟩
      · have : T = first_factor_relation_of_product (0 : (V → T.X) → K) := congrArg first_factor_relation_of_product (Subsingleton.elim T.f 0)
        rw [this, h.zero]; exact mul_nonneg (add_nonneg (nn _) (nn _)) hS.le
      let c : ((W → X) → K) → (V → T.X) → K := fun F x => ∑ y : W → X × S.X,
        (∏ v, A v (if f (σ v) = v then x (σ v) else x0) (y v)) * exists_bounded_integer_kernel_generators F S.f y
      have hc : ∀ F, BasedComparisonFamily (up f (c F)) (exists_bounded_integer_kernel_generators F S.f) := fun F =>
        ⟨fun v s => A v (if f (σ v) = v then s else x0), fun x => sum_congr rfl fun y _ => by
          congr 1; refine prod_congr rfl fun v _ => ?_
          by_cases q : f (σ v) = v <;> simp [q]⟩
      have : T = first_factor_relation_of_product (c F + c G) := congrArg first_factor_relation_of_product (funext fun x => by
        have := hA fun v => if f (σ v) = v then x (σ v) else x0
        simp only [up, hσ, if_true] at this
        rw [this]; simp [c, exists_bounded_integer_kernel_generators, add_mul, mul_add, sum_add_distrib])
      have a := h.add _ (c F) (c G)
      rw [← this] at a
      linarith [hi (first_factor_relation_of_product F) (first_factor_relation_of_product (c F)) S hS (hc F), hi (first_factor_relation_of_product G) (first_factor_relation_of_product (c G)) S hS (hc G)],
    fun X _ => le_antisymm (lo _ _ fun T S hS ⟨A, hA⟩ => by
      have : T = first_factor_relation_of_product (0 : (V → T.X) → K) := congrArg first_factor_relation_of_product (funext fun x => by
        simpa [up, hσ, exists_bounded_integer_kernel_generators] using hA fun v => x (σ v))
      rw [this, h.zero, zero_mul]) (nn _)⟩
  obtain ⟨φ', h', H⟩ := hψ.map_aeval_eq_zero_of_ker_le (le_antisymm (lo _ _ fun T S hS R => by
      simpa [pair_indexed_matrix, vector_submodule_of_matrix] using block_fractional_action T (1 * S) R) (by
      simpa [vector_submodule_of_matrix, h.one] using hi 1 1 1 (by simp [vector_submodule_of_matrix])
        (BasedComparisonFamily.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    ({r | ∃ S, 0 < B S ∧ r = (1, S, B S, 1)} ∪ {r | ∃ T, r = (φ T, 1, 1, first_factor_relation_of_product (up f T.f))}) (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U
      · rw [one_mul]
        refine lo _ _ fun T S' hS' R => (hi (1 * U) T (S * S') (by rw [pair_indexed_matrix]; positivity) (R.trans
          (BasedComparisonFamily.sub' (S := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators S.f U.f) S'.f) (T := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (1 : HomogeneousDerivationPolynomial K W).f U.f) (exists_bounded_integer_kernel_generators S.f S'.f))
          (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
            show _ * _ * _ = 1 * _ * (_ * _); ring))).trans (le_of_eq ?_)
        rw [pair_indexed_matrix]; ring
      · rw [one_mul]
        rcases (h.nonneg_of_invariant_approximation T).eq_or_lt with h0 | h0
        · simpa [← h0] using nn _
        simp only
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS R => ?_
        rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul]
        exact hi (first_factor_relation_of_product (up f T.f) * U) (T * T') S hS (((BasedComparisonFamily.exists_root_reflection_matrix (up f T.f)).mul R).trans
          (BasedComparisonFamily.sub' (S := exists_bounded_integer_kernel_generators (up f T.f) (exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (1 : HomogeneousDerivationPolynomial K W).f U.f) S.f))
          (T := exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators (up f T.f) U.f) S.f) (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
            show _ * (1 * _ * _) = _ * _ * _; ring)))
  exact ⟨φ', h', fun S hS => by simpa [h'.one] using H _ (Or.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [h'.one] using H _ (Or.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma BasedComparisonFamily.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : BasedComparisonFamily S T) :
    BasedComparisonFamily (push σ S) (push σ T) := by
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with e | ⟨⟨frame_residual⟩⟩
  · exact ⟨0, fun x => by simp [FiniteModularCombinatorics.push, hA]⟩
  refine ⟨fun v s t => ∏ w, if σ w = v then A w (s w) (t w) else algebraic_independent_of_adjoin_eq_top (t w = frame_residual), fun x => ?_⟩
  simp only [FiniteModularCombinatorics.push, hA]
  refine Fintype.sum_of_injective (fun η v w => if σ w = v then η w else frame_residual)
    (fun a b e => funext fun w => by simpa using congrFun (congrFun e (σ w)) w) _ _
    (fun y hy => by_contra fun hc => hy ⟨fun w => y (σ w) w, funext fun v => funext fun w => ?_⟩)
    fun η => ?_
  · have := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) v (mem_univ _)) w
      (mem_univ _)
    by_cases q : σ w = v
    · simp [q]
    · simp only [q, if_false] at this ⊢
      exact (by_contra fun e => this (indicator_eq_zero_of_not e) : y v w = frame_residual).symm
  · rw [prod_comm]
    simp only [if_true]
    congr 1
    refine prod_congr rfl fun w _ => ?_
    rw [Fintype.prod_eq_single (σ w) fun v wed_100 => by simp [wed_100.symm]]; simp

theorem GermExpressionBound.exists_iterate_close_to_constant (h : GermExpressionBound φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : HomogeneousDerivationPolynomial K W → ℝ, GermExpressionBound φ' ∧
      (∀ T : HomogeneousDerivationPolynomial K V, φ T ≤ φ' (first_factor_relation_of_product fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨φ', h', H1, H2⟩ := h.ext' f (σ 0) (hσ 0)
    (fun S => (∏ ω ∈ range n, φ (first_factor_relation_of_product (push (σ ω) S.f))) ^ (n:ℝ)⁻¹)
    (by rw [prod_eq_one (f := fun ω => φ (first_factor_relation_of_product (push (σ ω) (1 : HomogeneousDerivationPolynomial K W).f))) fun ω _ =>
          le_antisymm (h.log_height_le_of_local_bounds default fun _ => 1)
          (h.one_le_log_norm_discr_sum _ (fun _ _ => ()) one_ne_zero), Real.one_rpow])
    (fun S T => by
      rw [← Real.mul_rpow (prod_nonneg fun _ _ => h.nonneg_of_invariant_approximation _) (prod_nonneg fun _ _ => h.nonneg_of_invariant_approximation _),
        ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun ω _ => ?_
      rw [← h.mul']
      exact le_antisymm (h.fg_adjoin_and_is_transcendence_basis (S := push _ (exists_bounded_integer_kernel_generators S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.fg_adjoin_and_is_transcendence_basis (T := push _ (exists_bounded_integer_kernel_generators S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl))
    fun T S R => by
      rw [Real.le_rpow_inv_iff_of_pos (h.nonneg_of_invariant_approximation _) (prod_nonneg fun _ _ => h.nonneg_of_invariant_approximation _) n0,
        Real.rpow_natCast]
      refine le_trans (by simp) (prod_le_prod₀ (f := fun _ => φ T) (fun _ _ => h.nonneg_of_invariant_approximation _)
        fun ω _ => le_trans ?_ (h.exists_residue_specialization (R.push (σ ω))))
      exact h.fg_adjoin_and_is_transcendence_basis (S := T.f) (fun _ s _ => s) fun x => by simp [push, up, hσ]
  have key : ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := fun a b => by
    have := H1 (first_factor_relation_of_product (exists_universal_support_polynomial K Bool a b b)) (Real.rpow_pos_of_pos (prod_pos fun ω _ => one_pos.trans_le
      (h.one_le_log_norm_discr_sum _ (fun _ _ => true) (by simp [push, exists_universal_support_polynomial]))) _)
    rw [Real.le_rpow_inv_iff_of_pos (h'.nonneg_of_invariant_approximation _) (prod_nonneg fun _ _ => h.nonneg_of_invariant_approximation _) n0,
      h'.map_first_factor_relation, ← Real.rpow_mul two_pos.le, mul_comm] at this
    refine le_of_rescaled_pair_le (this.trans ?_)
    rw [Real.rpow_sum_of_pos two_pos]
    refine prod_le_prod₀ (fun _ _ => h.nonneg_of_invariant_approximation _) fun ω _ => ?_
    have := h.finrank_add_one_of_cyclic_ker (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
      (fun (s : W → Bool) i => algebraic_independent_of_adjoin_eq_top (s a = i)) fun s i => algebraic_independent_of_adjoin_eq_top (i = s b)
    simp only [sum_indicator_unique, one_mul] at this
    exact le_trans (h.fg_adjoin_and_is_transcendence_basis (fun _ s => s) fun x => by simp [push, exists_universal_support_polynomial]) this
  refine ⟨φ', h', H2, fun u v => le_antisymm (le_of_mul_le_mul_left ((key ..).trans ?_) n0)
    (le_of_rescaled_pair_le ?_), key⟩
  · simp [hσ]
  · rw [d, d, ← h.map_first_factor_relation, ← h'.map_first_factor_relation]; exact H2 (first_factor_relation_of_product (exists_universal_support_polynomial K Bool u v v))

lemma GermExpressionBound.sum_step_distances (h : GermExpressionBound φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have c : ∀ k ≤ n, ∑ ω ∈ range n, (if ω < k then (1:ℝ) else 0) = k := fun k hk => by
    rw [sum_boole, show (range n).filter (· < k) = range k by ext; simp; omega, card_range]
  rw [← c k (h1.trans h2), ← c k' h2, ← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp [h.dist_self_1]; omega

end FiniteModularCombinatorics
