module
public import P.ResidueDegreeIndependenceBound_M54001
public import P.DegreeConstantLeIterate_M65490
public import P.FinitePlaceValuationNatCastLeOne_M68946
import all P.FinitePlaceValuationNatCastLeOne_M68946

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement_1
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem dedekind_bound_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {i b m n D B : ℕ} (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (h_le_3980 : n * D ≤ B) : factorial_scaled_degree_bound m n D B ≤ G^[i + 25] b := by
  unfold factorial_scaled_degree_bound
  have hn1 : n + 1 ≤ G^[i + 1] b := hG.step_succ_le_step hn
  have h2 : n.factorial ^ (n + 1) ≤ G^[i + 2] b := hG.pow_le_span_bounded_monomials (hG.factorial_mul_exp_pow_le hn) hn1
  have hc : ⌈degree_constant_1 B⌉₊ + 1 ≤ G^[i + 11] b := hG.step_succ_le_step (hG.ceil_size_bounds (degree_constant_le_iterate hG hB))
  have h3 : (m + 1) * (⌈degree_constant_1 B⌉₊ + 1) * (n + 1) ≤ G^[i + 13] b :=
    hG.mat_101 (hG.mat_101 (hG.up (hG.step_succ_le_step hm) (by omega)) hc) (hG.up hn1 (by omega))
  have hsq : n ^ 2 ≤ G^[i + 1] b := by rw [sq]; exact hG.mat_101 hn hn
  have h4 : n ^ 2 * 2 ^ n * (n * D + 1) + 1 ≤ G^[i + 4] b :=
    hG.step_succ_le_step (hG.mat_101 (hG.mat_101 hsq (hG.two_pow_succ_le_of_scale_separation hn)) (hG.up (hG.step_succ_le_step (h_le_3980.trans hB)) (by omega)))
  have h5 : (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1) ≤ G^[i + 5] b := hG.pow_le_span_bounded_monomials h4 (hG.up hn1 (by omega))
  exact hG.up (hG.mat_101 (hG.up h2 (by omega)) (hG.mat_101 h3 (hG.up h5 (by omega)))) (by omega)

theorem LocalFrameFamily.iterated_local_frame_bound {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : LocalFrameFamily F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ G^[i] b) (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (hd : finrank ℚ F ≤ G^[i] b) (h_le_3980 : n * D ≤ B) (hE : S.BoundedSectionFrames E k n D)
    (hu : LinearIndependent F u) (hlo_136 : Submodule.span F (Set.range u) = E)
    (trace_bound_of_entry_bounds : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ j, (field_weight_filtration F J).size
      (((S.frame c).polynomial_of_adjoin_element (∏ a, (S.frame c).triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ M : ℕ, Real.log M ≤ (G^[i + 40] b : ℕ) * max 1 J ∧ ScaledSubspaceBasis E (S.dis_101 E k) (S.norm B k) M u := by
  classical
  have := Fintype.ofFinite Φ
  have h_loc_16184 : ∀ a, u a ∈ E := fun a => hlo_136 ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, (field_weight_filtration F J).size (P a r) ≤ G^[i + 5] b) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).frame_monomial_coefficient k u (γ r) (I r) (∑ e, x e • u e) :=
    fun c => Frame.residue_degree_independence_bound hG hm (hE.degree_le c) hu (fun a => hE.isBounded c _ (h_loc_16184 a)) (trace_bound_of_entry_bounds c)
  choose γ I P hγ hP hx using hex
  have ten_101 : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (u a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (u a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have house_zero_2 : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).polynomial_of_adjoin_element ((S.frame c).triv k (u a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (h_loc_16184 a)).pow (j + 1)).adjoin_polynomial_degree_le).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  have h_le_5321 : Nat.card (Φ × Fin m × Fin n × Fin (n * D + 1)) ≤ G^[i + 4] b :=
    hG.card_prod_finset_le (hG.up hΦ (by omega)) (hG.card_prod_finset_le (hG.up (hG.card_fin_le_iterate hm) (by omega))
      (hG.card_prod_finset_le (hG.up (hG.card_fin_le_iterate hn) (by omega)) (hG.card_fin_le_iterate (hG.step_succ_le_step (h_le_3980.trans hB)))))
  have h_le_4304 : Nat.card (Φ × Fin m × Fin m) ≤ G^[i + 5] b :=
    hG.up (hG.card_prod_finset_le (hG.up hΦ (by omega)) (hG.card_prod_finset_le (hG.card_fin_le_iterate hm) (hG.card_fin_le_iterate hm))) (by omega)
  obtain ⟨N₁, hN₁, h_loc_21928, hval₁, h_arg_12625⟩ := exists_bounded_common_denominator (i := i + 4) hG
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).polynomial_of_adjoin_element ((S.frame q.1).triv k (u q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2)
    (hG.up hd (by omega)) h_le_5321 fun q => by
    have := trace_bound_of_entry_bounds q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rw [ten_101] at this
    exact hG.up this (by omega)
  obtain ⟨N₂, hN₂, h_loc_15614, hval₂, h_arg_10692⟩ := exists_bounded_common_denominator (i := i + 5) hG
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (hG.up hd (by omega)) h_le_4304 fun q => hP q.1 q.2.1 q.2.2
  refine ⟨factorial_scaled_degree_bound m n D B * N₁ ^ (n + 1) * N₂, ?_, bounded_frame_coordinates h_le_3980 hE hu hlo_136 hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => h_arg_10692 v (c, a, r)⟩
  · have hT : G^[i + 25] b + (n + 1) * G^[i + 4 + 5] b + G^[i + 5 + 5] b ≤ G^[i + 40] b :=
      hG.up (hG.lev_100 (hG.lev_100 le_rfl (hG.up (hG.mat_101 (hG.up (hG.step_succ_le_step hn) (by omega)) le_rfl) (by omega)))
        (hG.up le_rfl (by omega))) (by omega)
    have hT' : ((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ) ≤
        (G^[i + 40] b : ℕ) := by exact_mod_cast hT
    have hL : (1 : ℝ) ≤ max 1 J := le_max_left _ _
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < factorial_scaled_degree_bound m n D B := by
      exact_mod_cast (show 0 < factorial_scaled_degree_bound m n D B by unfold factorial_scaled_degree_bound; positivity)
    have finite_place_sum_of_projective_image : Real.log (factorial_scaled_degree_bound m n D B) ≤ (G^[i + 25] b : ℕ) * max 1 J :=
      ((Real.log_le_self hs.le).trans (by exact_mod_cast dedekind_bound_le_iterate hG hm hn hB h_le_3980)).trans
        (le_mul_of_one_le_right (by positivity) hL)
    have h1 := mul_le_mul_of_nonneg_left h_loc_21928 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    calc _ ≤ (G^[i + 25] b : ℕ) * max 1 J + (n + 1) * ((G^[i + 4 + 5] b : ℕ) * max 1 J) +
          (G^[i + 5 + 5] b : ℕ) * max 1 J := add_le_add (add_le_add finite_place_sum_of_projective_image h1) h_loc_15614
      _ = (((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ)) * max 1 J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT' (by linarith)
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [house_zero_2 c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact h_arg_12625 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [house_zero_2 c a j i hj (by omega), map_zero]; positivity

end w_arith.scalar_extension_condition_1
