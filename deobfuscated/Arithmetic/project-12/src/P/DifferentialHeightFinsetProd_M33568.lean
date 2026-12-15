module

public import P.TwoStageEncodingInduction_M77574
public import P.ProjectiveGeneratorsTrdegBound_M88508
public import P.ExistsMapOfAevalEqZeroIff_M22786

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SiegelGeneratorStep
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section

lemma differential_height_finset_prod {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma box_mono [Val] {T : ℕ} {ι : Type} [Fintype ι] {DifferentialGeneratingSystem : Frame} {h i : ℕ} {p q : FiniteCountingParameters} {f : (modular_matrix_space T → ι → F) → DifferentialHeightData}
    (H : Box DifferentialGeneratingSystem h i p f) (e : p.f670928 = q.f670928) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box DifferentialGeneratingSystem h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2 ^ T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩

lemma activity_sum_estimate {complex_scalar_tuple_condition : Type} [Fintype complex_scalar_tuple_condition] {b : complex_scalar_tuple_condition → ℝ} {act fl : complex_scalar_tuple_condition → ℕ} {S : ℝ} {N w x σ GeometricallyPrimeLinearPresentation Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * GeometricallyPrimeLinearPresentation ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ GeometricallyPrimeLinearPresentation) (h_loc_24784 : card complex_scalar_tuple_condition * N ≤ GeometricallyPrimeLinearPresentation) (hΔ : Δ ≤ GeometricallyPrimeLinearPresentation * w)
    (hν : ν ≤ GeometricallyPrimeLinearPresentation * w) : ∑ t, b t ≤ 2 * (card complex_scalar_tuple_condition * S - Δ - ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1 : 2 * (x + 2) * (∑ t, fl t) * w ≤ GeometricallyPrimeLinearPresentation * w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w h_loc_24784
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def relation_height_data (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def extend_sum_map (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma relation_height_reindex (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (extend_sum_map e q v)) = relation_height_data (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl

lemma sum_reindex_curried_functions {A : Type} [Fintype Q] [Fintype A] (f : (modular_matrix_space T × Q → A → F) → DifferentialHeightData) :
    ∑ u : modular_matrix_space T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def has_normalized_inverse_data {complex_scalar_tuple_condition A BoundedLieFiltration : Type} [Fintype complex_scalar_tuple_condition] [Fintype BoundedLieFiltration] (fl : Bool × Bool → BoundedLieFiltration → A) (σ : ℕ) (y : complex_scalar_tuple_condition → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma finite_family_cardinality_estimate [Val] [Fintype Q] {BoundedLieFiltration : Type} [Fintype BoundedLieFiltration] {s : ℕ} {CompatibleTorsionAction : ((X ⊕ A₁) ⊕ A₂ → F) → DifferentialHeightData} (h : joint_weight_filtration s CompatibleTorsionAction)
    (e : Q → X → Y) (fl : Bool × Bool → BoundedLieFiltration → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × BoundedLieFiltration) ≤ 2 ^ T) :
    differential_height_functional_condition (4 * (10 ^ 5 * (card (Q × BoundedLieFiltration) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : modular_matrix_space T → Y ⊕ Q × (A₁ ⊕ A₂) → F => algebraic_independent_of_adjoin_eq_top (has_normalized_inverse_data fl σ fun (t : modular_matrix_space T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : modular_matrix_space T × Q, CompatibleTorsionAction fun v => x t.1 (extend_sum_map e t.2 v) := by
  refine ((differential_height_family_condition.witt_filtration_finset_prod fun c : Bool × Bool => differential_height_family_condition.reindex_bounded_family (weight_threshold_indicator_bound (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p : Q × BoundedLieFiltration) => x (.inr (p.1, fl c p.2))) (fun _ => .exists_complex_lattice_realization _) σ hT)).mul
    (differential_height_family_condition.exists_column_choice_for_det_product (joint_weight_filtration_prod fun q => joint_weight_filtration_reindex h (extend_sum_map e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [prod_indicator_eq_indicator_forall, has_normalized_inverse_data, differential_height_finset_prod, Fintype.sum_prod_type, Fintype.prod_prod_type]

lemma matrix_induction_coordinate_identity [Fintype Q] {J PrimeAdicLiftingHypotheses Kv S : Type} (z : modular_matrix_space T → Q × J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) (a b : modular_matrix_space T → Q × S → F) :
    modular_differential_height z * algebraic_independent_of_adjoin_eq_top (a = b) = ∏ t, IntegralFieldRealization (fun j => reindex_modular_coordinates (polynomial_matrix_induction_step z a b) t (.inl j)) *
      algebraic_independent_of_adjoin_eq_top (∀ j, reindex_modular_coordinates (polynomial_matrix_induction_step z a b) t (.inr (false, j)) = reindex_modular_coordinates (polynomial_matrix_induction_step z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (indicator_congr ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)

theorem exists_uniform_card_bound [Val] {DifferentialGeneratingSystem : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : MonomialParameters} {p' : FiniteCountingParameters}
    (HI : two_stage_encoding_bound DifferentialGeneratingSystem.D i p x w s C) (hF : DifferentialGeneratingSystem.Flat i (i + 3) h) (Q J PrimeAdicLiftingHypotheses : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses]
    (hQ : card Q ≤ W) (blo_104 : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card PrimeAdicLiftingHypotheses ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.AuxiliarySizeBounds h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : DifferentialGeneratingSystem.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (reindex_coefficients : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ Num_100 : (modular_matrix_space T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → Num_100 S) ∧
        Box DifferentialGeneratingSystem h (i + 3) p' fun y : modular_matrix_space T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          algebraic_independent_of_adjoin_eq_top (Num_100 fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * modular_differential_height y) :
    Box DifferentialGeneratingSystem h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := BranchedFiberData x w)) := by
  obtain ⟨A₁, A₂, J', BoundedLieFiltration, NormalizedWeightCoordinates, _, _, _, _, _, F₁, CompatibleTorsionAction, r, f₁, f₂, nm, isa_101, relation_idempotent_presentation, cF, cN, hL, h_le_4045, hr, E₁, E₂, hnm, h_loc_11894⟩ :=
    HI J PrimeAdicLiftingHypotheses N k τ blo_104 hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨Num_100, hG, hB⟩ := reindex_coefficients J' relation_idempotent_presentation
  choose b hb h_arg_7292 using h_loc_11894
  have h_le_1955 : C * N ≤ E * N := Nat.mul_le_mul_right _ hC
  have h_le_4669 : card (A₁ ⊕ A₂) ≤ E * N * w := by simpa using isa_101.trans (Nat.mul_le_mul_right _ h_le_1955)
  have cs : C * N * (s + w) ≤ E * N * (s + w) := Nat.mul_le_mul_right _ h_le_1955
  have h_le_1460 : card (modular_matrix_space T × Q) ≤ 2 ^ T * W := by simpa using hQ
  have h_le_2957 : card (Q × BoundedLieFiltration) ≤ W * (E * N) := by simpa using Nat.mul_le_mul hQ (cF.trans h_le_1955)
  have h_le_391 : ∀ z, LieSupportProjector 0 (i + 2) (CompatibleTorsionAction z * IntegralFieldRealization (r z)) ∧ isi_100 DifferentialGeneratingSystem.D (CompatibleTorsionAction z * IntegralFieldRealization (r z)) ≤ 2 ^ (E * N * (s + w)) := fun z =>
    ⟨((h_le_4045 z).1.mono (by omega) le_rfl).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928, nonarchimedean_matrix_mul_bound.trans ((mul_le_of_le_one_right
      (matrix_norm_nonneg _ _) (integral_bound_le_one _)).trans ((h_le_4045 z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl : Bool × Bool → BoundedLieFiltration → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine box_mono (Box.exists_log_bound_of_flat (m := m) (e := 3) _ (fun y p => r (fun v => y (extend_sum_map exists_map_of_aeval_eq_zero_iff p.1 v)) p.2) (fun p => (hr p.2).exists_polynomial_lift_with_support _)
    (finite_family_cardinality_estimate hL exists_map_of_aeval_eq_zero_iff fl σ (h_le_2957.trans hT)) (fun y => ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine nonarchimedean_matrix_mul_bound.trans ((mul_le_of_le_one_left (matrix_norm_nonneg _ _) (integral_bound_le_one _)).trans ?_)
    refine (size_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => matrix_norm_nonneg _ _) fun _ _ => (h_le_4045 _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs h_le_1460).trans ?_)
    rw [mul_comm (2 ^ T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun _ _ => (h_le_4045 _).1.mono (by omega) (by omega))
  · have hc' : c + card (modular_matrix_space T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + DifferentialGeneratingSystem.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ h_le_1460).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := differential_height_composition_bound (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono h_le_1955 cs) (hF.fg_adjoin_and_is_transcendence_basis le_rfl (by omega) (by omega)) (m' := E * N * w)
      (by rw [card_function_space, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) h_le_4669)) hc'
      (polynomial_triple_condition_mono hp (Nat.mul_le_mul_right _ h_le_1460)) fun z => reindex_modular_coordinates (polynomial_matrix_induction_step z.1 z.2.1 z.2.2)
    have R₂ := differential_height_family_bound (T := T) (Q := Q) (c := c) (i := i + 2) (hF.fg_adjoin_and_is_transcendence_basis (by omega) (by omega) le_rfl)
      (fun z a => CompatibleTorsionAction (relation_height_data z a) * IntegralFieldRealization (r (relation_height_data z a))) (fun z a => nm (relation_height_data z a)) b (fun _ _ => h_le_391 _)
      (m' := E * N * w) (by rw [card_function_space, ZMod.card]; exact Nat.pow_le_pow_right two_pos h_le_4669)
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => sum_fun_sum_type _) (fun _ y => has_normalized_inverse_data fl σ y)
      (fun z y => Num_100 fun t => r (relation_height_data (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y norm_sq_mul_pow_le_sum_of_squares polynomial_family_relation_of_det_bound nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => matrix_induction_coordinate_identity ..)
        fun z a a' => ?_
      · rw [sum_fun_sum_equiv]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (indicator_congr ?_) rfl
        rw [has_normalized_inverse_data, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← sum_reindex_curried_functions]
        refine sum_congr rfl fun u _ => ?_
        simp only [modular_differential_height, relation_height_reindex, prod_mul_distrib, ← indicator_mul_indicator, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (activity_sum_estimate (Δ := DifferentialGeneratingSystem.Δ) (ν := card (modular_matrix_space T × Q) * card NormalizedWeightCoordinates) (fun t => h_arg_7292 _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ h_le_1460) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) polynomial_family_relation_of_det_bound)
        rw [differential_height_finset_prod, show 64 * N * W * 2 ^ T = 64 * (2 ^ T * W * N) by ring] at this
        simpa only [differential_height_finset_prod, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => norm_sq_mul_pow_le_sum_of_squares c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul h_le_1460 (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, card_function_space, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ h_le_4669) _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ h_le_4669)) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) blo_104)) _

end
end Ari_102.PolynomialEliminationData.SiegelGeneratorStep
