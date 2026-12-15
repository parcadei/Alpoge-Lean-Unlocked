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
  have h1 : joint_weight_filtration (1 + s) fun y : ι ⊕ Unit → F => (-1 : DifferentialHeightData) * algebraic_independent_of_adjoin_eq_top (p fun i => y (Sum.inl i)) :=
    (joint_weight_filtration.val (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr ())) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr ())) fun _ _ _ => -1).mul (joint_weight_filtration_reindex h Sum.inl)
  refine joint_weight_filtration.mono (joint_weight_sum (B := Unit) (joint_weight_filtration_ite (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr ())) (joint_weight_filtration_one (s := 0)) h1)) (by simp; omega) fun x => ?_
  rw [sum_binary_unit_functions]
  by_cases hp : p x <;> simp [algebraic_independent_of_adjoin_eq_top, hp]

lemma sum_singleton_indicators_eq_sum [Fintype J] (f : J → DifferentialHeightData) :
    ∑ e : J → F, algebraic_independent_of_adjoin_eq_top (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * algebraic_independent_of_adjoin_eq_top (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  refine (Fintype.sum_of_injective (fun j k => (algebraic_independent_of_adjoin_eq_top (k = j) : F)) (fun j j' e => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · simpa [algebraic_independent_of_adjoin_eq_top] using congrFun e j
  · by_contra h0
    obtain ⟨h1, h2⟩ : (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) ∧ ¬ ∀ j, e j = 0 :=
      of_indicator_ne_zero (K := DifferentialHeightData) (by rw [indicator_and_1]; exact left_ne_zero_of_mul h0)
    obtain ⟨j, hj⟩ := not_forall.mp h2
    have hj1 : e j = 1 := (eq_zero_or_one_2 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    by_cases hk : k = j
    · simp [algebraic_independent_of_adjoin_eq_top, hk, hj1]
    · simp [algebraic_independent_of_adjoin_eq_top, hk, h1 (j, k) (Ne.symm hk) hj1]
  · rw [Finset.prod_eq_single j (fun k _ hk => by simp [algebraic_independent_of_adjoin_eq_top, hk]) (by simp)]
    simp [algebraic_independent_of_adjoin_eq_top]

lemma finite_sum_filtration_bound [Fintype J] {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ j, joint_weight_filtration s (Φ j)) :
    joint_weight_filtration (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have hp : joint_weight_filtration (Fintype.card (J × J) * 1) fun y : ι ⊕ J → F =>
      algebraic_independent_of_adjoin_eq_top (∀ q : J × J, q.1 ≠ q.2 → y (Sum.inr q.1) = 1 → y (Sum.inr q.2) = 0) :=
    joint_weight_filtration_forall fun q => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr q.1)) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr q.2)) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr q.2))
      fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0
  have hz : joint_weight_filtration (10 * (Fintype.card J * 1) + 11) fun y : ι ⊕ J → F => algebraic_independent_of_adjoin_eq_top (¬ ∀ j, y (Sum.inr j) = 0) :=
    negation_filtration_bound (joint_weight_filtration_forall fun j => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr j)) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr j)) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr j)) fun a _ _ => a = 0)
  have hq : joint_weight_filtration (Fintype.card J * (10 * s)) fun y : ι ⊕ J → F =>
      ∏ j, if y (Sum.inr j) = 1 then Φ j (fun i => y (Sum.inl i)) else 1 :=
    joint_weight_filtration_prod fun j => finite_configuration_condition_holds_2 _ _ _ _ (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr j)) (joint_weight_filtration_reindex (h j) Sum.inl)
  refine joint_weight_filtration.mono (joint_weight_sum (B := J) ((hp.mul hz).mul hq)) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod]; ring
  · exact sum_singleton_indicators_eq_sum (J := J) fun j => Φ j x

def PlaneCurveParametrizationData (D i s : ℕ) (Φ : (ι → F) → DifferentialHeightData) : Prop :=
  joint_weight_filtration s Φ ∧ ∀ y, LieSupportProjector i (i + 1) (Φ y) ∧ isi_100 D (Φ y) ≤ 2 ^ (2 * s)

omit [Val] in
private lemma integral_test_sum_le_pow {κ : Type} [Fintype κ] {f : κ → DifferentialHeightData} {a c : ℕ} (h : ∀ k, isi_100 D (f k) ≤ 2 ^ c)
    (ha : Fintype.card κ ≤ 2 ^ a) : isi_100 D (∑ k, f k) ≤ 2 ^ (a + c) := by
  refine (differential_height_data_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => h k).trans ?_)
  rw [nsmul_eq_mul, card_univ, pow_add]
  gcongr
  exact_mod_cast ha

namespace PlaneCurveParametrizationData
lemma mono (h : PlaneCurveParametrizationData D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : PlaneCurveParametrizationData D i s' Ψ := by
  refine ⟨joint_weight_filtration.mono h.1 hs e, fun y => ?_⟩
  rw [← e]
  exact ⟨(h.2 y).1, (h.2 y).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
lemma line_estimate_of_local_max {p : (ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) : PlaneCurveParametrizationData D i s fun x => algebraic_independent_of_adjoin_eq_top (p x) := by
  refine ⟨h, fun y => ⟨?_, (integral_bound_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
  show LieSupportProjector i (i + 1) (algebraic_independent_of_adjoin_eq_top (p y))
  by_cases hp : p y
  · rw [indicator_eq_one_of_true hp]; simpa using LieSupportProjector.power_series_condition_map (lo := i) (hi := i + 1) 1
  · rw [indicator_eq_zero_of_not hp]; exact LieSupportProjector.exists_bounded_local_ideal_expansion
lemma comp {κ : Type} (h : PlaneCurveParametrizationData D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, depends_on_one_coordinate fun x => g x j) :
    PlaneCurveParametrizationData D i s fun x => Φ (g x) :=
  ⟨h.1.comp hg, fun x => h.2 (g x)⟩
lemma mul (h : PlaneCurveParametrizationData D i s Φ) (h' : PlaneCurveParametrizationData D i s' Ψ) : PlaneCurveParametrizationData D i (s + s') fun x => Φ x * Ψ x := by
  refine ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, ?_⟩⟩
  calc isi_100 D (Φ y * Ψ y) ≤ isi_100 D (Φ y) * isi_100 D (Ψ y) := nonarchimedean_matrix_mul_bound
    _ ≤ 2 ^ (2 * s) * 2 ^ (2 * s') := mul_le_mul (h.2 y).2 (h'.2 y).2 (matrix_norm_nonneg _ _) (by positivity)
    _ = 2 ^ (2 * (s + s')) := by rw [mul_add, pow_add]
lemma pol_100 [Fintype B] {Φ : (ι ⊕ B → F) → DifferentialHeightData} (h : PlaneCurveParametrizationData D i s Φ) :
    PlaneCurveParametrizationData D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  refine ⟨joint_weight_sum h.1, fun y => ⟨LieSupportProjector.pol_100 fun b _ => (h.2 _).1, ?_⟩⟩
  refine (integral_test_sum_le_pow (a := Fintype.card B) (fun b => (h.2 _).2) (by simp)).trans
    (pow_le_pow_right₀ one_le_two (by omega))
lemma plane_curve_parametrization_sum [Fintype J] {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ j, PlaneCurveParametrizationData D i s (Φ j)) :
    PlaneCurveParametrizationData D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨finite_sum_filtration_bound fun j => (h j).1, fun y => ⟨LieSupportProjector.pol_100 fun j _ => ((h j).2 y).1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos (Fintype.card J) with blo_104 | blo_104
  · have := Fintype.card_eq_zero_iff.mp blo_104
    simp
  refine (integral_test_sum_le_pow (a := Fintype.card J) (fun j => ((h j).2 y).2) Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ one_le_two (by nlinarith))
end PlaneCurveParametrizationData

end
end Ari_102.PolynomialEliminationData.finite_window
