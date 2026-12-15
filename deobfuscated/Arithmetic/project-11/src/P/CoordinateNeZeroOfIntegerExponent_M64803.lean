import P.MatrixDimensionBound_M81703
import P.CombinedIndependenceBoundOfUniformEsti_M19416
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem coordinate_ne_zero_of_integer_exponent (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : integer_exponent_condition x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have eva_108 : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) eva_108

omit [NumberField K] in
private theorem successor_dot_ne_zero (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : integer_exponent_condition x) (r : Fin (n + 1)) :
    successor_vector_family n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : successor_vector_family (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [successor_vector_family, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (coordinate_ne_zero_of_integer_exponent hn hx 0)
  | succ k =>
    have e : successor_vector_family (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [successor_vector_family, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact coordinate_ne_zero_of_integer_exponent hn hx _

private theorem successor_forms_height :
    linear_forms_height_bound (fun r j => ((1 : ℕ) : K) * successor_vector_family (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + listHeight_1 (successor_vector_family (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold successor_vector_family
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one

theorem integral_matrix_property : linear_independence_bound_criterion := by
  intro G C₃ C₇ h_arg_10363 hMin hMk h_arg_13460 hSP h_le_527 hSub n d t hn K _ _ hd x hs h_loc_21909 hA T h_loc_6440 arithmetic_parameter_bound_3 hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    coordinate_ne_zero_of_integer_exponent hn h_loc_21909 (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases integral_family_bound_1 G C₃ C₇ (fun _ _ _ => 0) h_arg_10363 hMin hMk h_arg_13460 hSP h_le_527 hn hd
      (successor_vector_family n) (fun _ => 1) (fun _ => Nat.one_pos) successor_forms_height (fun _ => by simp)
      T h_loc_6440 arithmetic_parameter_bound_3 hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (successor_dot_ne_zero hn hs h_loc_21909 r)
  · exact absurd h_loc_21909 (hSub n K U hU x hs hyU)
  · exact h

end ExplicitBounds_1.EffectiveSubspace_1
