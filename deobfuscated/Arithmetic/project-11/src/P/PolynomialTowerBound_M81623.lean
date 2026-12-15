import P.MemIffSupportWeightLe_M28137
import P.FiniteFamilyBoundOfListBound_M74175

noncomputable section

namespace ExplicitBounds_1.IntegralPolynomialModel

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

def finite_polynomial_parameter_condition (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) :
    Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, w_arith.derivation_finset_prod (z l) ≤ τ l * J ∧ τ l ≤
        k) →
    (∀ i, w_arith.has_negligible_height k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, w_arith.has_negligible_height k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        w_arith.derivation_finset_prod (eval z (u j f)) ≤ k * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (w_arith.derivation_finset_prod (eval z (u j f)) / J)) →
    M ≠ 0 → w_arith.derivation_finset_prod M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ w_arith.null p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k
          (fun i => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)) τ γ
          (fun j f => disjoint_average_norm_dist_bounds p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) F = 0

theorem polynomial_tower_bound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') {c : ℝ} (hc : 0 < c) (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 K fun _ : ι => n) (j : ℕ) :
    w_arith.null p K n k r τ γ U j ≤
      w_arith.null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, weight_filtration_1 p (fun _ : ν => n) K 1 k ≤ weight_filtration_1 p (fun _ : ν => n) K 1 k' :=
    fun h => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ,
      weight_filtration_1 p (fun _ : ι => n) K τ x ≤ weight_filtration_1 p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine mem_iff_support_weight_le.2 fun a ha => ?_
    have e : finrank_adjoin_le_card_of_galois_labels p (fun l => τ l / c) a = finrank_adjoin_le_card_of_galois_labels p τ a / c := by
      simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mem_iff_support_weight_le.1 h a ha) hc.le
  have base : w_arith.associated_submodule_2 p K n k r ≤ w_arith.associated_submodule_2 p K n k' r := Submodule.map_mono
      (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left base _) ih) one))

theorem polynomial_data_of_differential_hypotheses {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q : ℕ} (hk : 0 < k) (h : w_arith.DifferentialHypotheses ι κ φ n s (4 * k ^ 2) J₀ Q) :
    finite_polynomial_parameter_condition ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M blo_104 hz hρ hu hM h_loc_9014
  have hc : (0 : ℝ) < 4 * k := by positivity
  have complex_block_matrix : 0 ≤ J := (Nat.cast_nonneg J₀).trans blo_104
  have h_le_515 : k ≤ 4 * k ^ 2 := by nlinarith
  have h_le_2654 : J ≤ 4 * k * J := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hk]
  have negligible_height_of_weight_bound {F : MvPolynomial ι ℤ} (hF : w_arith.has_negligible_height k Q J F) : w_arith.has_negligible_height (4 * k ^ 2)
      Q (4 * k * J) F :=
    ⟨hF.1.trans h_le_515, fun a => (hF.2 a).trans h_le_2654⟩
  obtain ⟨p, hp, h_loc_18412, hkp, hF⟩ :=
    h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M (blo_104.trans h_le_2654)
      (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
      (fun i => ⟨negligible_height_of_weight_bound (hρ i).1, (hρ i).2⟩)
      (fun j hj => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
        refine ⟨fun f => ⟨negligible_height_of_weight_bound (h₁ f).1, (h₁ f).2.1.trans h_le_515, (h₁ f).2.2.1,
          by linarith [(h₁ f).2.2.2]⟩, h₂, div_nonneg h₃ hc.le, ?_⟩
        have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
          push_cast
          field_simp
        have e₂ : ∑ f, (g j f : ℝ) * (w_arith.derivation_finset_prod (eval z (u j f)) / (4 * k * J)) =
            (∑ f, (g j f : ℝ) * (w_arith.derivation_finset_prod (eval z (u j f)) / J)) / (4 * k) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ => by
            rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right h₄ hc.le)
      hM (h_loc_9014.trans (mul_le_mul (Nat.cast_le.2 h_le_515) h_le_2654 complex_block_matrix (Nat.cast_nonneg _)))
  exact ⟨p, hp, h_loc_18412, h_le_515.trans_lt hkp,
    fun F hF' => hF F (polynomial_tower_bound p _ n h_le_515 hc _ τ γ _ s hF')⟩

end ExplicitBounds_1.IntegralPolynomialModel
