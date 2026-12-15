module

public import P.ExistsSeqLiftWithAlgebraicExtension_M03765

@[expose] public section

noncomputable section
namespace Ari_102
namespace Had_100
variable {X : Type*} [MetricSpace X]

def boolean_cube_average {q : ℕ} (x : (Fin q → Bool) → X) : ℝ := ∑ s, dist (x s) (x fun i => !s i) ^ 2

def boolean_cube_average_1 {q : ℕ} (x : (Fin q → Bool) → X) : ℝ :=
  ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2

def boolean_cube_slice {q : ℕ} (x : (Fin (q + 1) → Bool) → X) (b : Bool) (s : Fin q → Bool) : X :=
  x (Fin.cons b s)

variable {q : ℕ}

theorem sum_bool_functions_cons (f : (Fin (q + 1) → Bool) → ℝ) :
    ∑ s, f s = ∑ s : Fin q → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

theorem sum_boolean_complement (f : (Fin q → Bool) → ℝ) : ∑ s : Fin q → Bool, f (fun i => !s i) = ∑ s, f s :=
  Fintype.sum_equiv ⟨fun s i => !s i, fun s i => !s i, fun s => by simp, fun s => by simp⟩
    _ _ fun _ => rfl

theorem complement_fin_cons (b : Bool) (s : Fin q → Bool) :
    (fun i => !(Fin.cons b s : Fin (q + 1) → Bool) i) = Fin.cons (!b) fun i => !s i := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem antipodal_sum_eq_slice_sum (x : (Fin (q + 1) → Bool) → X) : boolean_cube_average x = ∑ s : Fin q → Bool,
    (dist (boolean_cube_slice x true s) (boolean_cube_slice x false fun i => !s i) ^ 2 +
      dist (boolean_cube_slice x false s) (boolean_cube_slice x true fun i => !s i) ^ 2) := by
  rw [boolean_cube_average, sum_bool_functions_cons]
  simp only [complement_fin_cons, Bool.not_true, Bool.not_false, boolean_cube_slice]

theorem edge_energy_eq_slice_sum (x : (Fin (q + 1) → Bool) → X) : boolean_cube_average_1 x = boolean_cube_average_1 (boolean_cube_slice x true) +
    boolean_cube_average_1 (boolean_cube_slice x false) + 2 * ∑ s, dist (boolean_cube_slice x true s) (boolean_cube_slice x false s) ^ 2 := by
  simp only [boolean_cube_average_1, sum_bool_functions_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, ← Fin.cons_update, boolean_cube_slice, Bool.not_true, Bool.not_false]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dist_comm (x (Fin.cons false s))]
  ring

variable [Had_100 X]

theorem antipodal_energy_le_slice_sum (x : (Fin (q + 1) → Bool) → X) : boolean_cube_average x ≤ boolean_cube_average (boolean_cube_slice x true) +
    boolean_cube_average (boolean_cube_slice x false) + 2 * ∑ s, dist (boolean_cube_slice x true s) (boolean_cube_slice x false s) ^ 2 := by
  rw [antipodal_sum_eq_slice_sum]
  have key := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
    four_point_inequality (boolean_cube_slice x true s) (boolean_cube_slice x false s) (boolean_cube_slice x false fun i => !s i)
      (boolean_cube_slice x true fun i => !s i)
  simp only [Finset.sum_add_distrib] at key
  have h1 := sum_boolean_complement fun s => dist (boolean_cube_slice x true s) (boolean_cube_slice x false s) ^ 2
  have h2 : ∑ s, dist (boolean_cube_slice x true fun i => !s i) (boolean_cube_slice x true s) ^ 2 =
      boolean_cube_average (boolean_cube_slice x true) := Finset.sum_congr rfl fun _ _ => by rw [dist_comm]
  have h3 : ∑ s : Fin q → Bool,
      dist (boolean_cube_slice x false fun i => !s i) (boolean_cube_slice x true fun i => !s i) ^ 2 =
      ∑ s, dist (boolean_cube_slice x true s) (boolean_cube_slice x false s) ^ 2 := by
    rw [← h1]; exact Finset.sum_congr rfl fun _ _ => by rw [dist_comm]
  have h4 : ∑ s : Fin q → Bool, dist (boolean_cube_slice x false s) (boolean_cube_slice x false fun i => !s i) ^ 2 =
      boolean_cube_average (boolean_cube_slice x false) := rfl
  rw [Finset.sum_add_distrib]
  linarith

theorem cube_functional_le (x : (Fin q → Bool) → X) : boolean_cube_average x ≤ boolean_cube_average_1 x := by
  induction q with
  | zero =>
    have h : ∀ s : Fin 0 → Bool, (fun i => !s i) = s := fun s => funext fun i => i.elim0
    simp [boolean_cube_average, boolean_cube_average_1, h]
  | succ q ih =>
    have := antipodal_energy_le_slice_sum x
    have := ih (boolean_cube_slice x true)
    have := ih (boolean_cube_slice x false)
    rw [edge_energy_eq_slice_sum]
    linarith

end Had_100
end Ari_102
