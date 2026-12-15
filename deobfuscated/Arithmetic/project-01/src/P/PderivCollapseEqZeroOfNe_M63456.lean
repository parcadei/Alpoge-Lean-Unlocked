import P.QuadraticGrowthSequence_M47429

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Height w_arith.V.EffectiveForm_1
open Fintype (card)

namespace specialization_height_bound

variable {σ ν μ F : Type}

theorem pderiv_collapse_eq_zero_of_ne [DecidableEq σ] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ) {l l' : ν} (h : l' ≠ l) :
    pderiv (.inr l') (collapse_dual_numbers R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
  cases o <;> simp_all

theorem rename_collapse_dual_numbers (R : ν → MvPolynomial (Option σ) ℤ) (k : μ → ν) (l : μ) :
    rename (Sum.map id k) (collapse_dual_numbers (R ∘ k) l) = collapse_dual_numbers R (k l) := by
  simp only [collapse_dual_numbers, rename_rename, Function.comp_apply]
  rw [show (Sum.map id k ∘ fun o : Option σ => o.elim (.inr l) .inl) = fun o => o.elim (.inr (k l)) .inl from
    funext fun o => by cases o <;> rfl]

theorem aeval_pderiv_collapse_reindex [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) (m : σ ⊕ μ) (l : μ) :
    aeval (x ∘ Sum.map id k) (pderiv m (collapse_dual_numbers (R ∘ k) l)) =
      aeval x (pderiv (Sum.map id k m) (collapse_dual_numbers R (k l))) := by
  rw [← rename_collapse_dual_numbers R k l, pderiv_rename (Function.injective_id.sumMap hk), aeval_rename]

theorem jacobian_reindex_1 [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) :
    Matrix.of (fun i j => aeval (x ∘ Sum.map id k) (pderiv (.inr j) (collapse_dual_numbers (R ∘ k) i))) =
      Matrix.diagonal fun i => aeval x (pderiv (.inr (k i)) (collapse_dual_numbers R (k i))) := by
  ext i j
  rw [Matrix.of_apply, aeval_pderiv_collapse_reindex R hk]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij, Sum.map_inr, pderiv_collapse_eq_zero_of_ne R (hk.ne (Ne.symm hij)), map_zero]

theorem tangent_reindex_of_injective [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν} (hk : Function.Injective k)
    (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (h : Tangent_1 (collapse_dual_numbers R) x v) :
    Tangent_1 (collapse_dual_numbers (R ∘ k)) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
  obtain ⟨h0, dif_105, wed_100, hsum⟩ := h
  have hdiag : ∀ l, aeval x (pderiv (.inr l) (collapse_dual_numbers R l)) ≠ 0 := by
    have := jacobian_reindex_1 R Function.injective_id x
    simp only [Function.comp_id, Sum.map_id_id] at this
    rw [show (Matrix.of fun i j => aeval x (pderiv (.inr j) (collapse_dual_numbers R i))) = _ from this,
      Matrix.det_diagonal] at dif_105
    exact fun l => Finset.prod_ne_zero_iff.1 dif_105 l (Finset.mem_univ l)
  refine ⟨fun l => ?_, ?_, fun s t => wed_100 s t, fun s l => ?_⟩
  · rw [← aeval_rename, rename_collapse_dual_numbers]
    exact h0 (k l)
  · rw [jacobian_reindex_1 R hk, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag (k i)
  · rw [← hsum s (k l)]
    refine Fintype.sum_of_injective (Sum.map id k) (Function.injective_id.sumMap hk) _ _ ?_ ?_
    · rintro (t | l') hl'
      · exact absurd ⟨.inl t, rfl⟩ hl'
      · have eva_108 : l' ≠ k l := fun h => hl' ⟨.inr l, by rw [h]; rfl⟩
        rw [pderiv_collapse_eq_zero_of_ne R eva_108, map_zero, mul_zero]
    · intro m
      exact congrArg (v s (Sum.map id k m) * ·) (aeval_pderiv_collapse_reindex R hk x m l)

theorem coordinate_ne_zero_of_minor_ne_zero [Fintype σ] [DecidableEq σ] [Field F] {ι : Type} (x : ι → F) (v : σ → ι → F) (I : σ → ι)
    (h : coordinate_minor x v I ≠ 0) (s : σ) : x (I s) ≠ 0 := by
  intro hs
  exact h (Matrix.det_eq_zero_of_column_eq_zero s fun t => by simp [hs])

theorem directional_valuation_reindex [Fintype σ] [DecidableEq σ] [Field F] [NumberField F] {k : μ → ν} (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k) (c : ℝ)
    (h : directional_valuation_estimate (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) c) : directional_valuation_estimate x v c := by
  have hrange : ∀ (I : σ → σ ⊕ ν), coordinate_minor x v I ≠ 0 → ∀ s, ∃ m, Sum.map id k m = I s := by
    intro I hI s
    have hs := coordinate_ne_zero_of_minor_ne_zero x v I hI s
    rcases hIs : I s with t | l
    · exact ⟨.inl t, rfl⟩
    · obtain ⟨m, rfl⟩ := hx l (hIs ▸ hs)
      exact ⟨.inr m, rfl⟩
  intro a b ha hb
  choose a' ha' using fun w => hrange (a w) (ha w)
  choose b' hb' using fun w => hrange (b w) (hb w)
  obtain rfl : a = fun w => Sum.map id k ∘ a' w := funext fun w => funext fun s => (ha' w s).symm
  obtain rfl : b = fun w => Sum.map id k ∘ b' w := funext fun w => funext fun s => (hb' w s).symm
  exact h a' b' ha hb

end specialization_height_bound

open specialization_height_bound in
theorem specialization_height_bound_holds : specialization_height_bound := by
  intro h_loc_693 h_arg_6914 h_arg_5825 n β σ ν _ _ _ _ R hσ hν hR F _ _ x v hT
  dsimp only
  set m := n + finrank ℚ F
  set J := ∑ i, logHeight₁ (x (.inl i)) with blo_104
  have h_loc_16021 : 0 ≤ J := Finset.sum_nonneg fun i _ => Real.log_nonneg (one_le_mulHeight₁ _)
  have scaled_root_bound : 0 < polynomial_size_bound_4 m β := by unfold polynomial_size_bound_4; positivity
  have hE : 2 ^ size (coefficient_degree_bound_1 m β) ≤ degree_growth_bound m β :=
    (Nat.le_add_left _ 1).trans ((Nat.le_mul_of_pos_left _ scaled_root_bound).trans (h_arg_5825 m β))
  by_cases hme_109 : ∃ i, x (.inl i) = 0
  · left
    obtain ⟨i, hi⟩ := hme_109
    refine ⟨X i, X_ne_zero i, ⟨?_, ?_⟩, by simp [hi]⟩
    · rw [totalDegree_X]
      exact Nat.one_le_two_pow.trans hE
    · simp [support_X, Nat.one_le_two_pow]
  simp only [not_exists] at hme_109
  have : DecidablePred fun l : ν => x (.inr l) ≠ 0 := Classical.decPred _
  set e := (Fintype.equivFin {l : ν // x (.inr l) ≠ 0}).symm
  set k : Fin (card {l : ν // x (.inr l) ≠ 0}) → ν := fun j => (e j).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k := fun l hl => ⟨e.symm ⟨l, hl⟩, by simp [k]⟩
  have hP : polynomial_coordinate_lift_1 m β (R ∘ k) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
    refine ⟨Nat.add_le_add_right hσ _, (Fintype.card_subtype_le _).trans hν, fun l => hR (k l), ?_,
      tangent_reindex_of_injective R hk x v hT⟩
    rintro (i | j)
    · exact hme_109 i
    · exact (e j).2
  have hN : (polynomial_size_bound_4 m β : ℝ) * (1 + ((2 ^ size (coefficient_degree_bound_1 m β) : ℕ) : ℝ)) ≤ degree_growth_bound m β := by
    exact_mod_cast h_arg_5825 m β
  have eval_weighted_homogeneous_smul_1 : 0 ≤ (1 / 2 ^ β : ℝ) * J := by positivity
  by_cases h_loc_15676 : ((2 ^ size (coefficient_degree_bound_1 m β) : ℕ) : ℝ) ≤ J
  · rcases h_loc_693 F σ m β _ (R ∘ k) _ _ hP h_loc_15676 with hex | hfb
    · left
      obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := hex
      exact ⟨H, hH, ⟨hd.trans hE, hc.trans (Nat.pow_le_pow_right two_pos hE)⟩, h0⟩
    · right
      intro a b ha hb
      have h1 := directional_valuation_reindex x v hx _ hfb a b ha hb
      have h2 : (0 : ℝ) ≤ degree_growth_bound m β := Nat.cast_nonneg _
      have h3 : J / 2 ^ β = (1 / 2 ^ β : ℝ) * J := by ring
      change _ ≤ _ + J / 2 ^ β at h1
      linarith
  · right
    intro a b ha hb
    have h1 := directional_valuation_reindex x v hx _ (h_arg_6914 F σ m β _ (R ∘ k) _ _ hP) a b ha hb
    change _ ≤ _ + (polynomial_size_bound_4 m β : ℝ) * (1 + J) at h1
    have h2 : (polynomial_size_bound_4 m β : ℝ) * (1 + J) ≤ polynomial_size_bound_4 m β * (1 + ((2 ^ size (coefficient_degree_bound_1 m β) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end w_arith.V.number_field_polynomial_2
