module

public import P.ProjectiveGeneratorsTrdegBound_M88508

@[expose] public section

namespace Ari_102.PolynomialEliminationData.finite_window
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → DifferentialHeightData}

omit [Val] in
lemma sum_binary_unit_functions (f : (Unit → F) → DifferentialHeightData) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma negation_filtration_bound {p : (ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) : joint_weight_filtration (10 * s + 11) fun x => algebraic_independent_of_adjoin_eq_top (¬ p x) := by
  have v : depends_on_one_coordinate fun x : ι ⊕ Unit → F => x (.inr ()) := .exists_complex_lattice_realization _
  refine (joint_weight_sum (joint_weight_filtration_ite v (joint_weight_filtration_one (s := 0)) ((joint_weight_filtration.val v v v fun _ _ _ => -1).mul (joint_weight_filtration_reindex h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sum_binary_unit_functions]
  by_cases q : p x <;> simp [q]

lemma sum_singleton_indicators_eq_sum [Fintype J] (f : J → DifferentialHeightData) :
    ∑ e : J → F, algebraic_independent_of_adjoin_eq_top (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * algebraic_independent_of_adjoin_eq_top (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (algebraic_independent_of_adjoin_eq_top p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (algebraic_independent_of_adjoin_eq_top (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (indicator_eq_one_of_true rfl))
  · by_contra eva_108
    have h1 := of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul eva_108))
    obtain ⟨j, hj⟩ := not_forall.1 (of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul eva_108)))
    have hj := (eq_zero_or_one_2 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [indicator_eq_one_of_true q, q, hj]
    · rw [indicator_eq_zero_of_not q, h1 (j, k) (Ne.symm q) hj]
  · rw [indicator_eq_one_of_true, indicator_eq_one_of_true, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((indicator_eq_one_of_true rfl).symm.trans (h j))
    · exact fun q h1 h2 => indicator_eq_zero_of_not fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma finite_sum_filtration_bound [Fintype J] {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ j, joint_weight_filtration s (Φ j)) :
    joint_weight_filtration (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, depends_on_one_coordinate fun x : ι ⊕ J → F => x (.inr j) := fun j => .exists_complex_lattice_realization _
  refine (joint_weight_sum (((joint_weight_filtration_forall fun q : J × J => joint_weight_filtration_ternary (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (negation_filtration_bound (joint_weight_filtration_forall fun j => joint_weight_filtration_ternary (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (joint_weight_filtration_prod fun j => finite_configuration_condition_holds_2 _ _ _ _ (v j) (joint_weight_filtration_reindex (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact sum_singleton_indicators_eq_sum fun j => Φ j x

def PlaneCurveParametrizationData (D i s : ℕ) (Φ : (ι → F) → DifferentialHeightData) : Prop :=
  joint_weight_filtration s Φ ∧ ∀ y, LieSupportProjector i (i + 1) (Φ y) ∧ isi_100 D (Φ y) ≤ 2 ^ (2 * s)

namespace PlaneCurveParametrizationData
lemma mono (h : PlaneCurveParametrizationData D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : PlaneCurveParametrizationData D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma line_estimate_of_local_max {p : (ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) : PlaneCurveParametrizationData D i s fun x => algebraic_independent_of_adjoin_eq_top (p x) :=
  ⟨h, fun _ => ⟨(is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928, (integral_bound_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : PlaneCurveParametrizationData D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, depends_on_one_coordinate fun x => g x j) :
    PlaneCurveParametrizationData D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : PlaneCurveParametrizationData D i s Φ) (h' : PlaneCurveParametrizationData D i s' Ψ) : PlaneCurveParametrizationData D i (s + s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, nonarchimedean_matrix_mul_bound.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (matrix_norm_nonneg ..) (by positivity))⟩⟩
omit [Val] in
private lemma sum_weight_le_pow [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → DifferentialHeightData} (h : ∀ j, isi_100 D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : isi_100 D (∑ j, f j) ≤ 2 ^ s' :=
  calc isi_100 D (∑ j, f j) ≤ card J * 2 ^ s := (differential_height_data_sum_le ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma pol_100 [Fintype B] {Φ : (ι ⊕ B → F) → DifferentialHeightData} (h : PlaneCurveParametrizationData D i s Φ) :
    PlaneCurveParametrizationData D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.pol_100, fun _ => ⟨LieSupportProjector.pol_100 fun _ _ => (h.2 _).1,
    sum_weight_le_pow (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma plane_curve_parametrization_sum [Fintype J] {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ j, PlaneCurveParametrizationData D i s (Φ j)) :
    PlaneCurveParametrizationData D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨finite_sum_filtration_bound fun j => (h j).1, fun _ => ⟨LieSupportProjector.pol_100 fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact sum_weight_le_pow (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end PlaneCurveParametrizationData

end
end Ari_102.PolynomialEliminationData.finite_window
