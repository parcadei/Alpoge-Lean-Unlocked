import P.FiniteRelationWitnesses_M03304
import P.AlgebraicIndependentOfAdjoinEqTop_M38827

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.Int_100
open Matrix finite_scale_index.H finite_scale_index.N finite_scale_index.N.IntermediateFieldIntegrality_2
open SiegelGeometry.scalar_extension_condition_1 (Int_100)
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : PointedDifferentialAlgebra A N)

def symmetric_lift_of_box : List (Fin N) → A →ₗ[ℂ] ℂ
  | [] => R.ev.toLinearMap
  | a :: w => symmetric_lift_of_box w ∘ₗ (R.d a : A →ₗ[ℂ] A)
theorem residue_coordinate_eq : ∀ w f, R.exists_glued_residue_data w f = symmetric_lift_of_box R w f
  | [], _ => rfl
  | _ :: w, _ => residue_coordinate_eq w _
theorem analytic_expansion_mul (a : Fin N) (w : List (Fin N)) (f g : A) :
    R.exists_glued_residue_data (a :: w) (f * g) = R.exists_glued_residue_data w (f * R.d a g) + R.exists_glued_residue_data w (R.d a f * g) := by
  rw [PointedDifferentialAlgebra.exists_glued_residue_data, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, residue_coordinate_eq, map_add, residue_coordinate_eq, residue_coordinate_eq]
variable {R}
theorem differential_transition_mul {M : ℕ} {f : A} (h : R.Flat M f) (g : A) : R.Flat M (f * g) := fun w l => by
  replace h : R.Flat w.length f := fun v k => h v (k.trans l)
  clear l
  induction w generalizing f g with
  | nil => exact (map_mul R.ev f g).trans (mul_eq_zero_of_left (h [] le_rfl) _)
  | cons a w ih => rw [analytic_expansion_mul, ih _ fun v k => h v (k.trans (Nat.le_succ _)), ih _ fun v k => h (a :: v) (Nat.succ_le_succ k),
      add_zero]

variable (R) in
def theta_pair_condition (K : Equ_100) (M D : ℕ) (f : A) : Prop := ∀ w : List (Fin N), w.length ≤ M → HeightGrowthBounds K D (R.exists_glued_residue_data w f)
variable {K : Equ_100} {M M' D D' E a b : ℕ} {f g : A}
theorem theta_pair_condition.lo (h : theta_pair_condition R K M D f) (l : M' ≤ M) : theta_pair_condition R K M' D f := fun w k => h w (k.trans l)
theorem theta_pair_condition.aev_100 (h : theta_pair_condition R K (M + 1) D f) (i : Fin N) : theta_pair_condition R K M D (R.d i f) := fun w k => h (i :: w) (Nat.succ_le_succ k)
theorem theta_pair_condition.up (h : theta_pair_condition R K M D f) (d : D ∣ D') (p : 0 < D') : theta_pair_condition R K M D' f := fun w k => (h w k).up d p
theorem theta_pair_condition.le (h : theta_pair_condition R K M (E ^ a) f) (p : 0 < E) (l : a ≤ b) : theta_pair_condition R K M (E ^ b) f := fun w k => (h w k).le p l
theorem theta_pair_algebra_map {c : ℂ} (h : HeightGrowthBounds K D c) : theta_pair_condition R K M D (algebraMap ℂ A c)
  | [], _ => by rw [PointedDifferentialAlgebra.exists_glued_residue_data, R.ev.commutes]; exact h
  | i :: w, _ => by rw [PointedDifferentialAlgebra.exists_glued_residue_data, Derivation.map_algebraMap, residue_coordinate_eq, map_zero]; exact height_growth_zero
theorem automorphy_factor_one_sq : theta_pair_condition R K M (E ^ 0) (1 : A) := by
  rw [← map_one (algebraMap ℂ A)]; exact theta_pair_algebra_map (height_growth_one one_pos)
theorem height_growth_mul (w : List (Fin N)) : ∀ {f g : A}, theta_pair_condition R K w.length D f → theta_pair_condition R K w.length D' g →
    HeightGrowthBounds K (D * D' * 2 ^ w.length) (R.exists_glued_residue_data w (f * g)) := by
  induction w with
  | nil =>
      intro f g h h'
      rw [List.length_nil, pow_zero, mul_one, PointedDifferentialAlgebra.exists_glued_residue_data, map_mul]; exact (h [] le_rfl).mul (h' [] le_rfl)
  | cons i w ih =>
      intro f g h h'
      rw [analytic_expansion_mul, List.length_cons, pow_succ, ← mul_assoc]
      exact (ih (h.lo (Nat.le_succ _)) (h'.aev_100 i)).add (ih (h.aev_100 i) (h'.lo (Nat.le_succ _))) le_rfl
theorem theta_pair_finset_sum {ι : Type} {s : Finset ι} {F : ι → A} (h : ∀ i ∈ s, theta_pair_condition R K M (E ^ a) (F i)) (c : s.card ≤ E) :
    theta_pair_condition R K M (E ^ (a + 1)) (∑ i ∈ s, F i) := fun w k => by
  rw [residue_coordinate_eq, map_sum]
  exact height_growth_bounds_sum (fun i m => by rw [← residue_coordinate_eq]; exact h i m w k) c
theorem height_growth_comp {ψ : A →ₐ[ℂ] A} {T : transform_compatible N ℂ} (s : R.Sub ψ T) (t : ∀ i j, HeightGrowthBounds K E (T i j)) (n : N ≤ E) (w : List (Fin N)) :
    ∀ {f : A}, theta_pair_condition R K w.length E f → HeightGrowthBounds K (E ^ (2 * w.length + 1)) (R.exists_glued_residue_data w (ψ f)) := by
  induction w with
  | nil =>
      intro f h
      rw [List.length_nil, mul_zero, zero_add, pow_one, PointedDifferentialAlgebra.exists_glued_residue_data, (s _).1]; exact h [] le_rfl
  | cons i w ih =>
      intro f h
      rw [PointedDifferentialAlgebra.exists_glued_residue_data, (s _).2, residue_coordinate_eq, map_sum, show E ^ (2 * (i :: w).length + 1) = E * E ^ (2 * w.length + 1) * E by
        rw [List.length_cons]; ring]
      exact height_growth_bounds_sum (fun j _ => by rw [_root_.map_smul, ← residue_coordinate_eq]; exact (t j i).mul (ih (h.aev_100 j))) (by simpa using n)

section
variable (p : 0 < E) (d : 2 ^ M ∣ E)
include p d
theorem automorphy_factor_mul_of_mem (h : theta_pair_condition R K M (E ^ a) f) (h' : theta_pair_condition R K M (E ^ b) g) : theta_pair_condition R K M (E ^ (a + b + 1)) (f * g) := fun w k =>
  (height_growth_mul w (h.lo k) (h'.lo k)).up (by
    rw [pow_succ, pow_add]; exact mul_dvd_mul_left _ ((pow_dvd_pow 2 k).trans d)) (pow_pos p _)
theorem jet_relation_finset_prod {ι : Type} (s : Finset ι) {F : ι → A} (h : ∀ i, theta_pair_condition R K M (E ^ a) (F i)) :
    theta_pair_condition R K M (E ^ ((a + 1) * s.card)) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact automorphy_factor_one_sq
  | cons i s m ih => rw [Finset.prod_cons, Finset.card_cons, mul_comm (F i)]; exact automorphy_factor_mul_of_mem p d ih (h i)
theorem theta_pair_pow (h : theta_pair_condition R K M (E ^ a) f) (k : ℕ) : theta_pair_condition R K M (E ^ ((a + 1) * k)) (f ^ k) := by
  simpa using jet_relation_finset_prod p d (Finset.range k) fun _ => h
theorem theta_pair_det {n : ℕ} {X : Matrix (Fin n) (Fin n) A} (c : n.factorial ≤ E) (h : ∀ i j, theta_pair_condition R K M (E ^ a) (X i j)) :
    theta_pair_condition R K M (E ^ ((a + 1) * n + 1)) X.det := by
  rw [det_apply]
  refine theta_pair_finset_sum (fun σ _ w k => ?_) (by simpa [Fintype.card_perm] using c)
  have := jet_relation_finset_prod p d Finset.univ (fun i => h (σ i) i) w k
  rw [Finset.card_univ, Fintype.card_fin] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul, residue_coordinate_eq, map_neg, ← residue_coordinate_eq]
    exact this.exi_106
end

theorem algebra_compatibility_2 : coefficient_valuation_condition := fun K N k => by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun W => ((2 * N + 1 + 1) * k + (2 * W + 1) + 1 + 1) * (N + 1) + 1 := ⟨_, rfl⟩
  have pa : Int_100 a := by
    rw [ha]
    repeat' first | exact .analytic_at_matrix_of | exact .const _ | apply Int_100.add | apply Int_100.mul
  obtain ⟨c, hc⟩ : Int_100 fun W => (2 * W + (W + (N + 1).factorial)) * (1 + (a W + (a W + 1) * (k - 1) + 1) + 1) := by
    repeat' first | exact pa | exact .analytic_at_matrix_of | exact .const _ | apply Int_100.add | apply Int_100.mul
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H s h => ?_⟩
  obtain ⟨D, padic_field_derivation, D1, hD⟩ := exists_common_height_bound h
  obtain ⟨E, p, e1, d, e2, spe_100⟩ : ∃ E, 0 < E ∧ D ∣ E ^ 1 ∧ 2 ^ (M + 1) ∣ E ∧ (N + 1).factorial ≤ E ∧
      E ≤ 2 ^ (2 * (M + H + 2) + (M + H + 2 + (N + 1).factorial)) :=
    ⟨D * (2 ^ (M + 1) * (N + 1).factorial), by positivity, by rw [pow_one]; exact dvd_mul_right _ _,
      (dvd_mul_right _ _).mul_left _, (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ padic_field_derivation), by
      rw [pow_add 2 (2 * _), pow_add 2 (M + H + 2)]
      exact Nat.mul_le_mul (D1.trans (Nat.pow_le_pow_right two_pos (by omega)))
        (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) Nat.lt_two_pow_self.le)⟩
  replace hD := fun a m => (hD a m).up e1 (pow_pos p 1)
  have d' := (pow_dvd_pow 2 M.le_succ).trans d
  have f1 : ∀ i, theta_pair_condition R K (M + 1) (E ^ 1) (φ i) := fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩)
  have t1 := fun g i j => hD (T g i j) (.inr (.inr ⟨g, i, j, rfl⟩))
  have wei_130 : ∀ F : Fin (N + 1) → A, (∀ i, theta_pair_condition R K (M + 1) (E ^ ((2 * N + 1 + 1) * k + (2 * (M + H + 2) + 1) + 1)) (F i)) →
      theta_pair_condition R K M (E ^ a (M + H + 2)) (R.wei_130 F).det := fun F h => by
    rw [ha]
    refine theta_pair_det p d' e2 fun i j => ?_
    cases j using Fin.cases
    exacts [(h i).lo M.le_succ, (h i).aev_100 _]
  refine expression_bound_of_height (pow_pos p _) ((Nat.pow_le_pow_left spe_100 _).trans ((pow_mul _ _ _).symm.trans_le
    (Nat.pow_le_pow_right two_pos (hc _ (by omega))))) ?_
  rintro _ (⟨i, w, l, rfl⟩ | ⟨⟨g, I, i, j⟩, w, l, rfl⟩)
  · exact (f1 i w (l.trans M.le_succ)).le p (by omega)
  beta_reduce
  rw [Algebra.smul_def]
  refine automorphy_factor_mul_of_mem p d' (theta_pair_algebra_map (hD z (.inr (.inl rfl)))) (automorphy_factor_mul_of_mem p d' (wei_130 _ fun i' => ?_)
    (theta_pair_pow p d' (wei_130 _ fun i => (f1 _).le p (by omega)) _)) w l
  rw [Function.update_apply]
  split_ifs
  · rw [Algebra.smul_def, map_pow, RingHom.map_det]
    exact automorphy_factor_mul_of_mem p d (theta_pair_pow p d (theta_pair_det p d ((Nat.factorial_le N.le_succ).trans e2) fun i j => theta_pair_algebra_map (t1 g i j)) k)
      fun w l => (height_growth_comp (s g) (fun i j => by simpa only [pow_one] using t1 g i j) (N.le_succ.trans ((Nat.self_le_factorial _).trans e2)) w
        (by simpa only [pow_one] using (f1 j).lo l)).le p (by omega)
  · exact (f1 _).le p (by omega)

end finite_scale_index.weight_submonoid.Int_100
