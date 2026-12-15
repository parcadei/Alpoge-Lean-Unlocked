import P.AevalPreservesCongruence_M22433
import P.ExistsBoundedAnnihilatorOfAeval_M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ContainsSpecialLinear_1 Z) {P : MvPolynomial σ ℂ}
include z
theorem dependent_eval (l : Fintype.card σ ≤ Z) (p : ZeroFreePolydisc Z P) {x : σ → ℂ} (s : ∀ i, is_dependent_over_set Z (x i)) : is_dependent_over_set (A 1 Z) (eval x P) := by
  classical
  have : ScaleDominates (det_102 z) (Fintype.card σ) 0 := ⟨l⟩
  have : BoundedProjectionData ℂ (det_102 z) x 0 := ⟨fun i => s i.1⟩
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 z) p
  exact is_dependent_over_set_mono (K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 z) 99 (b := eval x P) (by decide) ()) (special_linear_bound_aux z 99)
theorem zero_free_rename_pderiv (p : ZeroFreePolydisc Z P) (o : σ) : ZeroFreePolydisc (A 1 Z) (pderiv o P) :=
  AckermannBounds_1.closed_projective_embedding_mono (estimate_le_of_index_le.period_mul_vec_eq_zero p (le_trans (by decide) z) o) (((det_102 z).optional_place_transition 0 4).trans (special_linear_bound_aux z 1))
theorem dependence_of_bounded_family (l : n ≤ Z) (l' : w ≤ Z) {b : Fin n → ℂ} (s : ∀ i, is_dependent_over_set Z (b i)) : is_dependent_over_set (A 1 Z) ((∏ i, (0 - b i)) ^ w) := by
  have : ScaleDominates (det_102 z) n 0 := ⟨l⟩
  have : ScaleDominates (det_102 z) w 0 := ⟨l'⟩
  have : ∀ i, BoundedProjectionData ℂ (det_102 z) (b i) 0 := fun i => ⟨fun _ => s i⟩
  exact is_dependent_over_set_mono (K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 z) 99 (b := (∏ i, (0 - b i)) ^ w) (by decide) ()) (special_linear_bound_aux z 99)
theorem det_pow_dependent_of_entries (l : n ≤ Z) (l' : w ≤ Z) {a : Matrix (Fin n) (Fin n) ℂ} (s : ∀ i k, is_dependent_over_set Z (a i k)) : is_dependent_over_set (A 1 Z) (a.det ^ w) := by
  have : ScaleDominates (det_102 z) n 0 := ⟨l⟩
  have : ScaleDominates (det_102 z) w 0 := ⟨l'⟩
  have : BoundedProjectionData ℂ (det_102 z) a 0 := ⟨fun i => s i.1 i.2.1⟩
  exact is_dependent_over_set_mono (K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 z) 99 (b := a.det ^ w) (by decide) ()) (special_linear_bound_aux z 99)
theorem dependent_of_quartic_eq_one (p : 0 < w) (l : w ≤ Z) {t u : ℂ} (s : is_dependent_over_set Z u) (e : t ^ w = u) : is_dependent_over_set (A 2 Z) t := by
  have : ScaleDominates (det_102 z) w 0 := ⟨l⟩
  have : BoundedProjectionData ℂ (det_102 z) u 0 := ⟨fun _ => s⟩
  have chart_linear_comp_eq_transition : GeneratedDegreeBound ℂ ((det_102 z).arithmetic_function_family_of_intertwining 99) fun p : Unit × ℂ => p.2 ^ w - u := exi_101 _ 99
  have n : ∃ t : ℂ, t ^ w - u ≠ 0 := (eq_or_ne u 0).elim (fun q => ⟨1, by simp [q]⟩) fun q => ⟨0, by simp [q, p.ne']⟩
  exact is_dependent_over_set_mono (box_parametrization_principle.weighted_vanishing_transfer.1 Unit ℂ _ ((det_102 z).definable_vector_combination 99) (Nat.zero_le _) (o097893 _ _ 99) () t (·.elim) (projector_data_of_specialized_root chart_linear_comp_eq_transition (sub_eq_zero.2 e) n) ())
    ((monotone_bound 1 (special_linear_bound_aux z 99)).trans_eq (scale_add 1 1 Z))
omit [Fintype κ] in
theorem log_power_error_bound (l : w ≤ Z) {x : κ → ℂ} (h : EventuallyRingHom Z x) : EventuallyRingHom (A 1 Z) fun i => x i ^ w :=
  let ⟨s, a, b⟩ := h.2
  ⟨fun e => h.1 (funext fun i => eq_zero_of_pow_eq_zero (congrFun e i)), s ^ w, pow_ne_zero _ a, fun i => by
    have := det_pow_dependent_of_entries z (n := 1) (le_trans (by decide) z) l (a := of fun _ _ => s * x i) fun _ _ => b i
    rwa [det_fin_one, of_apply, mul_pow] at this⟩
end PolynomialMethods.AdjointGeneratingTriple.PolynomialCharts
