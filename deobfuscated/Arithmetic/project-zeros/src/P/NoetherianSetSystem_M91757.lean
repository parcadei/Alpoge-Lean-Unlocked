module
public import P.LinearFractionNatDegreeLeOne_M46889

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags

def NoetherianSetSystem (r κ : ℕ) (y : Fin κ → Fin (r + 1) → ℝ) : ℝ := ∑ k, ApproximateQuadraticForm r (y k)

theorem quadratic_energy_eq_sum_sq (r κ : ℕ) (v : Fin 3) (y : Fin κ → Fin (r + 1) → ℝ) :
    NoetherianSetSystem r κ y = ∑ k, ∑ l, ((fin_100 r v)⁻¹ *ᵥ y k) l ^ 2 :=
  Finset.sum_congr rfl fun k _ => (sum_sq_inverse_mul_vec r v (y k)).symm

theorem noetherian_set_system_nonneg (r κ : ℕ) (y : Fin κ → Fin (r + 1) → ℝ) : 0 ≤ NoetherianSetSystem r κ y := by
  rw [quadratic_energy_eq_sum_sq r κ 0]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _

theorem quadratic_form_add_expansion_1 (r κ : ℕ) (y u : Fin κ → Fin (r + 1) → ℝ) :
    ∃ X : ℝ, X ^ 2 ≤ NoetherianSetSystem r κ y * NoetherianSetSystem r κ u ∧ NoetherianSetSystem r κ (y + u) = NoetherianSetSystem r κ y + 2 * X + NoetherianSetSystem r κ u := by
  let g : Fin κ × Fin (r + 1) → ℝ := fun p => ((fin_100 r 0)⁻¹ *ᵥ y p.1) p.2
  let h : Fin κ × Fin (r + 1) → ℝ := fun p => ((fin_100 r 0)⁻¹ *ᵥ u p.1) p.2
  have hy : NoetherianSetSystem r κ y = ∑ p, g p ^ 2 := by rw [quadratic_energy_eq_sum_sq r κ 0, Fintype.sum_prod_type]
  have hu : NoetherianSetSystem r κ u = ∑ p, h p ^ 2 := by rw [quadratic_energy_eq_sum_sq r κ 0, Fintype.sum_prod_type]
  have h_loc_99 : NoetherianSetSystem r κ (y + u) = ∑ p, (g p + h p) ^ 2 := by
    rw [quadratic_energy_eq_sum_sq r κ 0, Fintype.sum_prod_type]
    simp [g, h, Matrix.mulVec_add]
  refine ⟨∑ p, g p * h p, ?_, ?_⟩
  · rw [hy, hu]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · rw [h_loc_99, hy, hu, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring

theorem quadratic_form_smul_3 (r κ : ℕ) (c : ℝ) (y : Fin κ → Fin (r + 1) → ℝ) :
    NoetherianSetSystem r κ (c • y) = c ^ 2 * NoetherianSetSystem r κ y := by
  rw [quadratic_energy_eq_sum_sq r κ 0, quadratic_energy_eq_sum_sq r κ 0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul]
  ring

theorem exists_subset_mean_le_log_card {α : Type*} (U : Finset α) (q : α → ℝ) (M : ℕ) (hM : 0 < M)
    (tan_101 : ∀ a ∈ U, 0 ≤ q a) (h_loc_19743 : ∀ a ∈ U, q a < M) (hW : 0 < ∑ a ∈ U, Real.exp (-q a)) :
    ∃ E ⊆ U, E.Nonempty ∧ (∑ a ∈ E, q a) / E.card ≤
      Real.log E.card - Real.log (∑ a ∈ U, Real.exp (-q a)) + Real.log M + 1 := by
  classical
  set W := ∑ a ∈ U, Real.exp (-q a) with h_loc_14994
  have h_lt_1269 : (0 : ℝ) < M := by exact_mod_cast hM
  have hmaps : ∀ a ∈ U, ⌊q a⌋₊ ∈ Finset.range M := by
    intro a ha
    rw [Finset.mem_range]
    exact (Nat.floor_lt (tan_101 a ha)).2 (h_loc_19743 a ha)
  have hsplit : ∑ j ∈ Finset.range M, ∑ a ∈ U with ⌊q a⌋₊ = j, Real.exp (-q a) = W :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  obtain ⟨j, -, h_le_535⟩ : ∃ j ∈ Finset.range M,
      W / M ≤ ∑ a ∈ U with ⌊q a⌋₊ = j, Real.exp (-q a) := by
    apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hM.ne')
    rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (M : ℝ) * (W / M) = W := by field_simp
    exact this.le
  set E := U.filter (fun a => ⌊q a⌋₊ = j) with hE
  have hbound : ∑ a ∈ E, Real.exp (-q a) ≤ E.card * Real.exp (-(j : ℝ)) := by
    have hle : ∀ a ∈ E, Real.exp (-q a) ≤ Real.exp (-(j : ℝ)) := by
      intro a ha
      rw [hE, Finset.mem_filter] at ha
      apply Real.exp_le_exp.2
      have := Nat.floor_le (tan_101 a ha.1)
      rw [ha.2] at this
      linarith
    calc ∑ a ∈ E, Real.exp (-q a) ≤ ∑ a ∈ E, Real.exp (-(j : ℝ)) := Finset.sum_le_sum hle
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < W / M := div_pos hW h_lt_1269
  have hcard : (0 : ℝ) < E.card := by
    by_contra hc
    push_neg at hc
    have h0 : (E.card : ℝ) * Real.exp (-(j : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le
    linarith
  have eva_108 : E.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hcard
  refine ⟨E, Finset.filter_subset _ _, eva_108, ?_⟩
  have exh_100 : Real.log W - Real.log M ≤ Real.log E.card - j := by
    have h1 : Real.log (W / M) ≤ Real.log (E.card * Real.exp (-(j : ℝ))) :=
      Real.log_le_log hpos (h_le_535.trans hbound)
    rw [Real.log_div hW.ne' h_lt_1269.ne', Real.log_mul hcard.ne' (Real.exp_pos _).ne',
      Real.log_exp] at h1
    linarith
  have h_loc_21451 : (∑ a ∈ E, q a) / E.card ≤ j + 1 := by
    rw [div_le_iff₀ hcard]
    have hle : ∀ a ∈ E, q a ≤ j + 1 := by
      intro a ha
      rw [hE, Finset.mem_filter] at ha
      have := Nat.lt_floor_add_one (q a)
      rw [ha.2] at this
      linarith
    calc ∑ a ∈ E, q a ≤ ∑ a ∈ E, ((j : ℝ) + 1) := Finset.sum_le_sum hle
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

theorem sum_partial_sums (F : ℕ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.range r, ∑ n ∈ Finset.range (i + 1), F n =
      ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) * F n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ (fun i => ∑ n ∈ Finset.range (i + 1), F n) r, ih,
      Finset.sum_range_succ (fun n => (((r + 1 : ℕ) : ℝ) - n) * F n) (r + 1)]
    have h : ∑ n ∈ Finset.range (r + 1), (((r + 1 : ℕ) : ℝ) - n) * F n =
        ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) * F n + ∑ n ∈ Finset.range (r + 1), F n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by push_cast; ring
    rw [h]
    push_cast
    ring

theorem sum_partial_sums_eq_weighted_sum_2 (r : ℕ) (f : Fin (r + 1) → ℝ) :
    ∑ i : Fin r, ∑ m : Fin ((i : ℕ) + 1), f (Fin.castLE (Nat.succ_le_succ i.2.le) m) =
      ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * f l := by
  let F : ℕ → ℝ := fun n => if h : n < r + 1 then f ⟨n, h⟩ else 0
  have h1 : ∀ i : Fin r, ∑ m : Fin ((i : ℕ) + 1), f (Fin.castLE (Nat.succ_le_succ i.2.le) m) =
      ∑ n ∈ Finset.range ((i : ℕ) + 1), F n := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range F]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : (m : ℕ) < r + 1 := by have := m.2; have := i.2; omega
    show _ = (if h : (m : ℕ) < r + 1 then f ⟨m, h⟩ else 0)
    rw [dif_pos hm]
    rfl
  have h2 : ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * f l =
      ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) * F n := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => ((r : ℝ) - n) * F n)]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = _ * (if h : (l : ℕ) < r + 1 then f ⟨l, h⟩ else 0)
    rw [dif_pos l.2]
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, ← sum_partial_sums F r]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ n ∈ Finset.range (i + 1), F n) r

theorem sum_range_sub_index (r : ℕ) : ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) = r * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ n ∈ Finset.range (r + 1), (((r + 1 : ℕ) : ℝ) - n) =
        ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) + (r + 1) := by
      have e : ∀ n ∈ Finset.range (r + 1), (((r + 1 : ℕ) : ℝ) - n) = ((r : ℝ) - n) + 1 :=
        fun n _ => by push_cast; ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
      simp
    rw [h, ih]
    push_cast
    ring

theorem sum_reverse_range_eq_triangular (r : ℕ) :
    ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => (r : ℝ) - n) (r + 1)]
  exact sum_range_sub_index r

theorem sum_projective_weights_1 : ∑ v, exists_bounded_projective_scaling v = 2 := by
  norm_num [exists_bounded_projective_scaling, A, Fin.sum_univ_three]

theorem projective_scaling_pos (v : Fin 3) : 0 < exists_bounded_projective_scaling v := by
  fin_cases v <;> norm_num [exists_bounded_projective_scaling, A]

end ExtendedRiemannHypothesis_1.Filter.BoundaryClosedFlags
