module
public import P.NoetherianSetSystem_M91757
public import P.ExistsSimultaneousValuationDecompositi_M04182
public import P.ExistsFractionOfAdjoinEq_M79079
public import P.EntropyLeEnergyAddLogPartition_M30983

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags

def integer_matrix_weight (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (κ : ℕ) (s : ℝ)
    (a : Fin κ → Fin (i + 1) → ℤ) : ℝ :=
  ∑ k, (∑ m, (exists_fraction_of_adjoin_eq r v h *ᵥ fun l => (a k l : ℝ)) m ^ 2) / (2 * s ^ 2)

theorem sd_pos_1 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : 0 < sd r v l :=
  lt_of_lt_of_le (by positivity) (third_pow_le_sd r v l)

theorem weighted_sum_comm_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (a : α → ℝ)
    (f : α → β → γ → ℝ) :
    ∑ x, a x * ∑ y, ∑ z, f x y z = ∑ z, ∑ x, a x * ∑ y, f x y z := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem log_mul_add_one_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Real.log (N * x + 1) ≤ Real.log N + Real.log x + 1 / x := by
  have lie_103 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 := hx.ne'
  have h_le_3333 : 0 ≤ (N : ℝ) * x := mul_nonneg (by linarith) hx.le
  have h1 : Real.log (N * x + 1) ≤ Real.log (N * (x + 1)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have h2 : Real.log (N * (x + 1)) = Real.log N + Real.log (x + 1) :=
    Real.log_mul (by positivity) (by linarith)
  have h3 : Real.log ((x + 1) / x) ≤ (x + 1) / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) hx)
  rw [Real.log_div (by linarith) hx0] at h3
  have h4 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  linarith

theorem exceptional_fiber_estimate {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r κ : ℕ}
    (T : Ω → Fin κ → Fin (r + 1) → ℤ) {s : ℝ} (hs : 0 < s) (v : Fin 3) {i : ℕ}
    (h : i + 1 ≤ r + 1) :
    Ari_102.complex_function_condition_2.H (fun ω => fun (k : Fin κ) (m : Fin (i + 1)) => bilinear_map_mem_of_compatible v (T ω k) (Fin.castLE h m)) ≤
      (∑ ω, ∑ k, (∑ m : Fin (i + 1),
        ((fin_100 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE h m) ^ 2) / (2 * s ^ 2)) /
        Fintype.card Ω +
      κ * ∑ m : Fin (i + 1),
        Real.log (s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1) := by
  classical
  set Y : Ω → Fin κ → Fin (i + 1) → ℤ :=
    fun ω => fun (k : Fin κ) (m : Fin (i + 1)) => bilinear_map_mem_of_compatible v (T ω k) (Fin.castLE h m) with hY
  have hΦ : ∀ ω, integer_matrix_weight r v h κ s (Y ω) = ∑ k, (∑ m : Fin (i + 1),
      ((fin_100 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE h m) ^ 2) / (2 * s ^ 2) := by
    intro ω
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : (fun l => ((Y ω k l : ℤ) : ℝ)) =
        fun l => bilinear_map_mem_of_compatible v (fun j => (T ω k j : ℝ)) (Fin.castLE h l) := by
      funext l
      exact cast_bilinear_coordinate v (T ω k) (Fin.castLE h l)
    rw [e, inverse_matrix_mul_vec_cast]
  have hdiag : ∀ m, exists_fraction_of_adjoin_eq r v h m m ≠ 0 := fun m => by
    rw [diagonal_entry_eq_inv]
    exact one_div_ne_zero (sd_pos_1 r v _).ne'
  have hfac : ∀ m : Fin (i + 1), s / |exists_fraction_of_adjoin_eq r v h m m| * Real.sqrt (2 * Real.pi) + 1 =
      s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1 := by
    intro m
    rw [diagonal_entry_eq_inv, abs_of_pos (one_div_pos.2 (sd_pos_1 r v _)), div_div_eq_mul_div, div_one]
  have h_le_6572 : ∀ m : Fin (i + 1), 0 < s / |exists_fraction_of_adjoin_eq r v h m m| * Real.sqrt (2 * Real.pi) + 1 := by
    intro m
    have : 0 ≤ s / |exists_fraction_of_adjoin_eq r v h m m| * Real.sqrt (2 * Real.pi) :=
      mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  set S := Finset.univ.image Y with h_loc_17124
  have hS : ∀ ω, Y ω ∈ S := fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hG := entropy_le_energy_add_log_partition Y S hS (integer_matrix_weight r v h κ s)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a, Real.exp (-integer_matrix_weight r v h κ s a) = ∏ k, exists_simultaneous_valuation_decomposition (exists_fraction_of_adjoin_eq r v h) s (a k) := by
    intro a
    unfold integer_matrix_weight exists_simultaneous_valuation_decomposition
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [neg_div]
  set B := ∏ m, (s / |exists_fraction_of_adjoin_eq r v h m m| * Real.sqrt (2 * Real.pi) + 1) with hB
  have hsum : ∑ a ∈ S, Real.exp (-integer_matrix_weight r v h κ s a) ≤ B ^ κ := by
    calc ∑ a ∈ S, Real.exp (-integer_matrix_weight r v h κ s a) = ∑ a ∈ S, ∏ k, exists_simultaneous_valuation_decomposition (exists_fraction_of_adjoin_eq r v h) s (a k) :=
          Finset.sum_congr rfl fun a _ => parabolic_lie_automorphism_exp_of_nilpotent_ad a
      _ ≤ ∑ a ∈ Fintype.piFinset (fun k => S.image (fun a => a k)),
            ∏ k, exists_simultaneous_valuation_decomposition (exists_fraction_of_adjoin_eq r v h) s (a k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            rw [Fintype.mem_piFinset]
            exact fun k => Finset.mem_image_of_mem _ ha
          · intro a _ _
            exact Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
      _ = ∏ k, ∑ b ∈ S.image (fun a => a k), exists_simultaneous_valuation_decomposition (exists_fraction_of_adjoin_eq r v h) s b :=
          (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _k : Fin κ, B :=
          Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun b _ => (Real.exp_pos _).le)
            fun k _ => lower_triangular_gaussian_bound (exists_fraction_of_adjoin_eq r v h) (fun k l exists_compatible_local_transform => fraction_eq_zero_of_lt r v h exists_compatible_local_transform) hdiag hs _
      _ = B ^ κ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < ∑ a ∈ S, Real.exp (-integer_matrix_weight r v h κ s a) := by
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    exact Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y ω, hS ω⟩
  have exh_100 : Real.log (∑ a ∈ S, Real.exp (-integer_matrix_weight r v h κ s a)) ≤
      κ * ∑ m : Fin (i + 1),
        Real.log (s * sd r v (Fin.castLE h m) * Real.sqrt (2 * Real.pi) + 1) := by
    calc Real.log (∑ a ∈ S, Real.exp (-integer_matrix_weight r v h κ s a)) ≤ Real.log (B ^ κ) :=
          Real.log_le_log hpos hsum
      _ = κ * Real.log B := Real.log_pow _ _
      _ = _ := by
          rw [hB, Real.log_prod fun m _ => (h_le_6572 m).ne']
          congr 1
          exact Finset.sum_congr rfl fun m _ => by rw [hfac m]
  rw [Finset.sum_congr rfl fun ω _ => hΦ ω] at hG
  linarith

theorem bilinear_array_entropy_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r κ : ℕ}
    (T : Ω → Fin κ → Fin (r + 1) → ℤ) {s : ℝ} (hs : 0 < s) :
    ∑ v, exists_bounded_projective_scaling v * ∑ i : Fin r, Ari_102.complex_function_condition_2.H (fun ω => fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
        bilinear_map_mem_of_compatible v (T ω k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
      r * ((∑ ω, NoetherianSetSystem r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) / Fintype.card Ω) +
      κ * ∑ v, exists_bounded_projective_scaling v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
        Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1) := by
  set c : ℝ := (Fintype.card Ω : ℝ) with hc
  let X : Fin 3 → Fin r → Ω → ℝ := fun v i ω => ∑ k, (∑ m : Fin ((i : ℕ) + 1),
      ((fin_100 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE (Nat.succ_le_succ i.2.le) m) ^ 2) /
        (2 * s ^ 2)
  have exists_square_parameter_configuration : ∀ v, exists_bounded_projective_scaling v * ∑ i : Fin r, Ari_102.complex_function_condition_2.H (fun ω => fun (k : Fin κ)
      (l : Fin ((i : ℕ) + 1)) => bilinear_map_mem_of_compatible v (T ω k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
      exists_bounded_projective_scaling v * ∑ i : Fin r, ((∑ ω, X v i ω) / c + κ * ∑ m : Fin ((i : ℕ) + 1),
        Real.log (s * sd r v (Fin.castLE (Nat.succ_le_succ i.2.le) m) *
          Real.sqrt (2 * Real.pi) + 1)) := by
    intro v
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => exceptional_fiber_estimate T hs v (Nat.succ_le_succ i.2.le)) (projective_scaling_pos v).le
  refine (Finset.sum_le_sum fun v _ => exists_square_parameter_configuration v).trans (le_of_eq ?_)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ ω, ∑ v, exists_bounded_projective_scaling v * ∑ i : Fin r, X v i ω =
      r * (NoetherianSetSystem r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) := by
    intro ω
    simp only [X]
    rw [weighted_sum_comm_right]
    unfold NoetherianSetSystem
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ v, exists_bounded_projective_scaling v * ∑ i : Fin r, (∑ m : Fin ((i : ℕ) + 1),
        ((fin_100 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) (Fin.castLE (Nat.succ_le_succ i.2.le) m) ^ 2) /
          (2 * s ^ 2) = exists_bounded_projective_scaling v * (∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) *
            ((fin_100 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) l ^ 2) / (2 * s ^ 2) := by
      intro v
      rw [← Finset.sum_div,
        sum_partial_sums_eq_weighted_sum_2 r (fun l => ((fin_100 r v)⁻¹ *ᵥ fun l => (T ω k l : ℝ)) l ^ 2), mul_div_assoc]
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, inverse_matrix_sum_sq]
    ring
  have h_loc_21451 : ∑ v, exists_bounded_projective_scaling v * ∑ i : Fin r, (∑ ω, X v i ω) / c =
      r * ((∑ ω, NoetherianSetSystem r κ (fun k l => (T ω k l : ℝ)) / (2 * s ^ 2)) / c) := by
    have e : ∀ v, exists_bounded_projective_scaling v * ∑ i : Fin r, (∑ ω, X v i ω) / c =
        (exists_bounded_projective_scaling v * ∑ i : Fin r, ∑ ω, X v i ω) / c := by
      intro v
      rw [← Finset.sum_div, mul_div_assoc]
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, weighted_sum_comm_right exists_bounded_projective_scaling X,
      Finset.sum_congr rfl fun ω _ => exists_ad_nilpotent_eigenvector_of_row_pairings ω, ← Finset.mul_sum, mul_div_assoc]
  have e2 : ∀ v, exists_bounded_projective_scaling v * ∑ i : Fin r, ((∑ ω, X v i ω) / c + κ * ∑ m : Fin ((i : ℕ) + 1),
      Real.log (s * sd r v (Fin.castLE (Nat.succ_le_succ i.2.le) m) *
        Real.sqrt (2 * Real.pi) + 1)) =
      exists_bounded_projective_scaling v * ∑ i : Fin r, (∑ ω, X v i ω) / c + κ * (exists_bounded_projective_scaling v * ∑ l : Fin (r + 1),
        ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1)) := by
    intro v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_partial_sums_eq_weighted_sum_2 r (fun l => Real.log (s * sd r v l * Real.sqrt (2 * Real.pi) + 1))]
    ring
  rw [Finset.sum_congr rfl fun v _ => e2 v, Finset.sum_add_distrib, h_loc_21451, ← Finset.mul_sum]

end ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags
