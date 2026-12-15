module

public import P.RationalUltrascale_M24752
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem frame_matrix_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono fun ω hω => h ω hω

private theorem event_union_le_add (A B : characteristic_locus → Prop) : thi_100 (fun ω => A ω ∨ B ω) ≤ thi_100 A + thi_100 B := by
  unfold thi_100
  have h : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
  rw [h]
  exact measureReal_union_le _ _

private theorem measure_finset_exists_le {ι : Type} (s : Finset ι) (A : ι → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, thi_100 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : thi_100 (fun ω => ∃ i ∈ (∅ : Finset ι), A i ω) ≤ thi_100 (fun _ => False) :=
      frame_matrix_mono fun ω ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)
    refine h.trans (le_of_eq ?_)
    simp [thi_100]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : thi_100 (fun ω => ∃ j ∈ insert i s, A j ω) ≤ thi_100 (fun ω => A i ω ∨ ∃ j ∈ s, A j ω) := by
      refine frame_matrix_mono fun ω ⟨j, hj, hA⟩ => ?_
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Or.inl hA
      · exact Or.inr ⟨j, hj, hA⟩
    have h2 := event_union_le_add (A i) fun ω => ∃ j ∈ s, A j ω
    linarith

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem uniform_residue_family {sc : RationalUltrascale} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (g : Matrix σ σ ℤ) {P : Nat.Primes} (hP : P ∈ sc.ω.S) {X : ∀ α, characteristic_locus → ZMod (q α)}
    {X' : ∀ α, characteristic_locus → ZMod (q' α)} (hX : siegel_uniformization_1 fun ω α => X α ω)
    (h_loc_12064 : ∀ α, thi_100 (fun ω => exists_uniform_adjoint_residual_bound (X' α) ω ≠ ∑ β, g α β * exists_uniform_adjoint_residual_bound (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4) :
    ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω α => E α ω) ∧
      (∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X α)) ω) ≤ sc.τ / 40) ∧
      ∀ α, thi_100 (fun ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
        derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X' α)) ω) ≤ sc.τ := by
  classical
  set N := Fintype.card σ with h_arg_2983
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have he : 0 < sc.e := sc.ramification_index_pos
  have h_loc_6344 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have he1 : sc.e ≤ 1 / 100 := h_loc_6344.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have h_le_4907 : 0 < sc.τ := sc.tau_pos
  have hτ1 : sc.τ ≤ 1 := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact sc.tau_eq_1.trans (pow_le_one₀ h0 h1)
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have h_mem_1963 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) h_loc_19448 _
  have tan_101 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_loc_18716 : ∀ α, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α) ≤ sc.τ / 40 := fun α => by
    have h1 := hq α
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.Y ^ sc.n / q α :=
      div_le_div_of_nonneg_right h_mem_1963 (tan_101 α).le
    have h3 : (N : ℝ) * (10 * sc.Y ^ sc.n / q α) = 10 * ((N : ℝ) * (sc.Y ^ sc.n / q α)) := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [h3] at h1
    linarith
  have hN1 : ∀ α : σ, (1 : ℝ) ≤ N := fun α => by
    haveI : Nonempty σ := ⟨α⟩
    exact_mod_cast Fintype.card_pos
  have bounded_field_representation_one : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.τ / 40 := fun α => by
    have h0 : 0 ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α := by positivity
    have h1 := h_loc_18716 α
    have h2 := hN1 α
    nlinarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ 1 := (bounded_field_representation_one α).trans (by linarith)
    rw [div_le_one (tan_101 α)] at h2
    exact_mod_cast h2
  obtain ⟨E, h_loc_22855, h_loc_18923⟩ := uniform_coordinates_at_good_prime hX hm
  refine ⟨E, h_loc_22855, fun α => (h_loc_18923 α).trans (bounded_field_representation_one α), fun α => ?_⟩
  have h_loc_9509 : ∀ ω, (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
      derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X' α)) ω →
      exists_uniform_adjoint_residual_bound (X' α) ω ≠ ∑ β, g α β * exists_uniform_adjoint_residual_bound (X β) ω ∨ ∃ β ∈ Finset.univ, E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X β)) ω := by
    intro ω eva_108
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply eva_108
    simp only [derivation_residue_set, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [h1]
    push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    exact congrArg _ (h2 β (Finset.mem_univ β))
  have hsum : ∑ β, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β ≤ sc.τ / 40 := by
    have h1 : ∑ β, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β) ≤ ∑ _β : σ, sc.τ / 40 :=
      Finset.sum_le_sum fun β _ => h_loc_18716 β
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_arg_2983] at h1
    exact le_of_mul_le_mul_left h1 (by linarith [hN1 α])
  have s1 := (frame_matrix_mono h_loc_9509).trans (event_union_le_add _ _)
  have s2 : thi_100 (fun ω => ∃ β ∈ Finset.univ, E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X β)) ω) ≤
      ∑ β, thi_100 (fun ω => E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X β)) ω) :=
    measure_finset_exists_le Finset.univ fun β ω => E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X β)) ω
  have mul_vec_eq_zero_of_det_ne_zero : ∑ β, thi_100 (fun ω => E β ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (X β)) ω) ≤ sc.τ / 40 :=
    (Finset.sum_le_sum fun β _ => h_loc_18923 β).trans hsum
  linarith [h_loc_12064 α]

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1
