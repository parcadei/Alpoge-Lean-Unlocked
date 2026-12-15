module
public import P.TwoStageEncodingInduction_M77574
public import P.ProjectiveGeneratorsTrdegBound_M88508
public import P.ExistsMapOfAevalEqZeroIff_M22786
import P.PrimeIdealExtensionStep_M03968

@[expose] public section

namespace Ari_102.PolynomialEliminationData.SiegelGeneratorStep
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section

lemma differential_height_finset_prod {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma box_mono [Val] {T : ℕ} {ι : Type} [Fintype ι] {DifferentialGeneratingSystem : Frame} {h i : ℕ} {p q : FiniteCountingParameters} {f : (modular_matrix_space T → ι → F) → DifferentialHeightData}
    (H : Box DifferentialGeneratingSystem h i p f) (e : p.f670928 = q.f670928) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box DifferentialGeneratingSystem h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, differential_height_family_condition.mono hB h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← e]
  exact hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)

lemma activity_sum_estimate {complex_scalar_tuple_condition : Type} [Fintype complex_scalar_tuple_condition] {b : complex_scalar_tuple_condition → ℝ} {act fl : complex_scalar_tuple_condition → ℕ} {S : ℝ} {N w x σ GeometricallyPrimeLinearPresentation Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * GeometricallyPrimeLinearPresentation ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ GeometricallyPrimeLinearPresentation) (h_loc_24784 : card complex_scalar_tuple_condition * N ≤ GeometricallyPrimeLinearPresentation) (hΔ : Δ ≤ GeometricallyPrimeLinearPresentation * w)
    (hν : ν ≤ GeometricallyPrimeLinearPresentation * w) : ∑ t, b t ≤ 2 * (card complex_scalar_tuple_condition * S - Δ - ν) := by
  have h_loc_16211 : (64 * GeometricallyPrimeLinearPresentation : ℝ) ≤ ∑ t, (act t : ℝ) := by exact_mod_cast hact
  have h_loc_18642 : ∑ t, (fl t : ℝ) ≤ 4 * σ := by exact_mod_cast hfl
  have hσ' : (8 * (x + 2) * σ : ℝ) ≤ GeometricallyPrimeLinearPresentation := by exact_mod_cast hσ
  have h_loc_5243 : (card complex_scalar_tuple_condition * N : ℝ) ≤ GeometricallyPrimeLinearPresentation := by exact_mod_cast h_loc_24784
  have h_loc_21985 : (Δ : ℝ) ≤ GeometricallyPrimeLinearPresentation * w := by exact_mod_cast hΔ
  have hν' : (ν : ℝ) ≤ GeometricallyPrimeLinearPresentation * w := by exact_mod_cast hν
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : ∑ t, (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      card complex_scalar_tuple_condition * (2 * S + 9 * N * w) - w / 4 * ∑ t, (act t : ℝ) + 2 * (x + 2) * w * ∑ t, (fl t : ℝ) := by
    rw [Finset.sum_congr rfl fun t _ => show (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      (2 * S + 9 * N * w) - w / 4 * act t + 2 * (x + 2) * w * fl t by ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
  have h1 := (Finset.sum_le_sum fun t _ => hb t).trans e.le
  nlinarith [mul_le_mul_of_nonneg_left h_loc_16211 hw, mul_le_mul_of_nonneg_left h_loc_18642 (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w),
    mul_le_mul_of_nonneg_right hσ' hw, mul_le_mul_of_nonneg_right h_loc_5243 hw]

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def relation_height_data (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def extend_sum_map (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma relation_height_reindex (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (extend_sum_map e q v)) = relation_height_data (fun v => y (e q v)) fun j => u (q, j) := by
  funext v; rcases v with (v | j) | j <;> rfl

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
  have hb : differential_height_family_condition (card (Bool × Bool) * (10 ^ 5 * (card (Q × BoundedLieFiltration) + (T + 1) ^ 2))) (card (Bool × Bool) * 0)
      fun (_ : Unit) (x : modular_matrix_space T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, algebraic_independent_of_adjoin_eq_top (∑ g, wt (fun k : Q × BoundedLieFiltration => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    differential_height_family_condition.witt_filtration_finset_prod fun c => differential_height_family_condition.reindex_bounded_family (weight_threshold_indicator_bound (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : differential_height_family_condition (card Q * s) 0 fun (_ : Unit) (x : modular_matrix_space T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, CompatibleTorsionAction fun v => x g (extend_sum_map e q v) := differential_height_family_condition.exists_column_choice_for_det_product (joint_weight_filtration_prod fun q => joint_weight_filtration_reindex h (extend_sum_map e q))
  refine differential_height_family_condition.mono (hb.mul hl) (by simp) (by simp) fun _ x => ?_
  rw [has_normalized_inverse_data, ← prod_indicator_eq_indicator_forall (K := DifferentialHeightData)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => indicator_congr (K := DifferentialHeightData) ?_
    simp only [Fintype.sum_prod_type, differential_height_finset_prod]
  · exact (Fintype.prod_prod_type fun t : modular_matrix_space T × Q => CompatibleTorsionAction fun v => x t.1 (extend_sum_map e t.2 v)).symm

lemma matrix_induction_coordinate_identity [Fintype Q] {J PrimeAdicLiftingHypotheses Kv S : Type} (z : modular_matrix_space T → Q × J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) (a b : modular_matrix_space T → Q × S → F) :
    modular_differential_height z * algebraic_independent_of_adjoin_eq_top (a = b) = ∏ t, IntegralFieldRealization (fun j => reindex_modular_coordinates (polynomial_matrix_induction_step z a b) t (.inl j)) *
      algebraic_independent_of_adjoin_eq_top (∀ j, reindex_modular_coordinates (polynomial_matrix_induction_step z a b) t (.inr (false, j)) = reindex_modular_coordinates (polynomial_matrix_induction_step z a b) t (.inr (true, j))) := by
  simp only [modular_differential_height, reindex_modular_coordinates, polynomial_matrix_induction_step, exists_map_of_aeval_eq_zero_iff, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
    Bool.cond_true, Finset.prod_mul_distrib, Fintype.prod_prod_type, prod_indicator_eq_indicator_forall]
  congr 1
  exact indicator_congr ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩

private lemma exists_lie_support_projector (P : Prop) {lo hi : ℕ} : LieSupportProjector lo hi (algebraic_independent_of_adjoin_eq_top P : DifferentialHeightData) := by
  unfold algebraic_independent_of_adjoin_eq_top; split_ifs
  · simpa using LieSupportProjector.power_series_condition_map (lo := lo) (hi := hi) 1
  · exact LieSupportProjector.exists_bounded_local_ideal_expansion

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
  obtain ⟨A₁, A₂, J', BoundedLieFiltration, NormalizedWeightCoordinates, _, _, _, _, _, F₁, CompatibleTorsionAction, r, f₁, f₂, nm, hA, hJ', h_finite_128, h_loc_4948, h_loc_13446, hLc, hr, decode_assignment, E2, hnm, h_loc_11894⟩ :=
    HI J PrimeAdicLiftingHypotheses N k τ blo_104 hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨Num_100, h_loc_21843, hB⟩ := reindex_coefficients J' hJ'
  choose map_polynomial_family_comp h_ne_zero_1195 hbb' using h_loc_11894
  have h_loc_2163 : card (modular_matrix_space T) = 2 ^ T := by simp
  have isa_101 : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have extension_set_of_finset : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card BoundedLieFiltration ≤ W * (E * N) := Nat.mul_le_mul hQ (h_finite_128.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m :=
    (Nat.mul_le_mul_left W (by omega : E * N * (s + w) ≤ E * N * w + E * N * (s + w) + E * N * (p.m + 2))).trans hm
  let fl : Bool × Bool → BoundedLieFiltration → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have residue_subgroup := finite_family_cardinality_estimate (T := T) h_loc_13446 (exists_map_of_aeval_eq_zero_iff (Q := Q) (Λ := J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ BranchedFiberData x w)) (S := J × BranchedFiberData x w)) fl σ
    (by rw [Fintype.card_prod]; exact cF.trans hT)
  have hr' : ∀ transfer_of_algebraic_independent_images : Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w), Comp.depends_on_one_coordinate
      fun v : ((Q × J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ BranchedFiberData x w) ⊕ Bool × Q × J × BranchedFiberData x w) ⊕ Q × (A₁ ⊕ A₂) → F) =>
        r (fun u => v (extend_sum_map exists_map_of_aeval_eq_zero_iff transfer_of_algebraic_independent_images.1 u)) transfer_of_algebraic_independent_images.2 := fun transfer_of_algebraic_independent_images => by
    obtain ⟨i₀, φ, hφ⟩ := hr transfer_of_algebraic_independent_images.2
    exact ⟨extend_sum_map exists_map_of_aeval_eq_zero_iff transfer_of_algebraic_independent_images.1 i₀, φ, fun v => hφ _⟩
  have H := Box.exists_log_bound_of_flat (f := modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := BranchedFiberData x w)) (e := 3) (m := m) _ _ hr' residue_subgroup
    ?_ ?_ hB
  · have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) blo_104)
    refine box_mono H rfl ?_ ?_ le_rfl ?_ <;> dsimp only [HAdd.hAdd, Add.add] <;>
      simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;> omega
  · intro y
    refine ⟨HeightTransfer_1.indicator_mul_norm.trans ((HeightTransfer_1.product_height_le fun t => (hLc _).2).trans
      (pow_le_pow_right₀ (by norm_num) ?_)), (exists_lie_support_projector _).mul (LieSupportProjector.witt_filtration_finset_prod fun t _ => (hLc _).1.mono (Nat.zero_le _) (by omega))⟩
    rw [Fintype.card_prod, h_loc_2163, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ (extension_set_of_finset.trans hm')
  · intro c hc
    have nor_101 : c + card (modular_matrix_space T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + DifferentialGeneratingSystem.s ≤ h := by
      have : card (modular_matrix_space T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, h_loc_2163, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have h_le_2879 : C * N * w ≤ E * N * w := by gcongr
    have has_prescribed_valuation_weights_1 := differential_height_composition_bound (Z := modular_matrix_space T → Q × (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ BranchedFiberData x w)) → F) (ThetaTransformationLaw := modular_matrix_space T → Q × (J × BranchedFiberData x w) → F)
      (complex_scalar_tuple_condition := modular_matrix_space T × Q) (m' := E * N * w) (σ := σ)
      (decode_assignment.mono (u' := E * N) (m' := E * N * (s + w)) (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (u' := E * N) (m' := E * N * (s + w)) (by gcongr) (by gcongr))
      (hF.fg_adjoin_and_is_transcendence_basis le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) nor_101
      (polynomial_triple_condition_mono hp (by rw [Fintype.card_prod, h_loc_2163]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => reindex_modular_coordinates (polynomial_matrix_induction_step q.1 q.2.1 q.2.2) t
    have hc3 : c + card (modular_matrix_space T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have : card (modular_matrix_space T × Q) * (C * N * w + C * N * (s + w)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, h_loc_2163, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hQ (show C * N * w + C * N * (s + w) ≤ E * N * w + E * N * (s + w)
          by gcongr)).trans ((Nat.mul_le_mul_left W (by omega)).trans hm))
      omega
    have key : ∀ φ : (A₁ ⊕ A₂ → F) → DifferentialHeightData, ∑ a, φ a = ∑ a₁, ∑ a₂, φ (Sum.elim a₁ a₂) := fun φ => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun a => congrArg φ (funext fun j => by cases j <;> rfl)
    let PairedRepresentationBounds : (modular_matrix_space T × Q → augmented_index_sum J PrimeAdicLiftingHypotheses x w → F) → (modular_matrix_space T × Q → A₁ ⊕ A₂ → F) → Prop := fun z y =>
      Num_100 fun rr => r (relation_height_data (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    have hP : ∀ (z : modular_matrix_space T × Q → augmented_index_sum J PrimeAdicLiftingHypotheses x w → F) (a : modular_matrix_space T × Q → A₁ ⊕ A₂ → F) z' a',
        (∀ t, nm (relation_height_data (z t) (a t)) = nm (relation_height_data (z' t) (a' t))) → (has_normalized_inverse_data fl σ a → has_normalized_inverse_data fl σ a') ∧ (PairedRepresentationBounds z' a' → PairedRepresentationBounds z a) := by
      intro z a z' a' hn
      have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
        obtain ⟨b, c⟩ := c
        cases b
        exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
      refine ⟨fun hb c => by simpa only [ha] using hb c, fun hg => ?_⟩
      have e : (fun rr : modular_matrix_space T × Q × J' => r (relation_height_data (z (rr.1, rr.2.1)) (a (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))) =
          fun rr => r (relation_height_data (z' (rr.1, rr.2.1)) (a' (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true)) :=
        funext fun rr => (hnm _ _ (hn _)).1 _
      show Num_100 _
      rw [e]
      exact hg
    refine frame_kernel_comparison.trans (k := 2) (k' := 1) (frame_kernel_comparison.congr has_prescribed_valuation_weights_1 (fun z a b => ?_) (fun z a b => ?_))
      (frame_kernel_comparison.congr (differential_height_family_bound (T := T) (Q := Q) (i := i + 2) (m := C * N * (s + w)) (m' := C * N * w)
        (hF.fg_adjoin_and_is_transcendence_basis (by omega) (by omega) le_rfl) (fun z a => CompatibleTorsionAction (relation_height_data z a) * IntegralFieldRealization (r (relation_height_data z a))) (fun z a => nm (relation_height_data z a)) map_polynomial_family_comp
        (fun z a => ⟨((hLc _).1.mono (Nat.zero_le _) le_rfl).mul (exists_lie_support_projector _),
          by rw [mul_comm]; exact HeightTransfer_1.indicator_mul_norm.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hA) hc3 (fun ν c => by simp only [key]; exact h_ne_zero_1195 ν c) (fun _ y => has_normalized_inverse_data fl σ y) PairedRepresentationBounds hP ?_)
        (fun z a b => rfl) (fun z a b => ?_))
    · exact matrix_induction_coordinate_identity z a b
    · rw [sum_fun_sum_equiv]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine indicator_congr (K := DifferentialHeightData) ?_
      simp only [has_normalized_inverse_data, local_sum_add_base_le_bound, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a noe_100 hg hne_106
      have h_le_554 : C * N * (τ + 1) ≤ N * w := by
        calc C * N * (τ + 1) = N * (C * (τ + 1)) := by ring
          _ ≤ N * w := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      have hS := activity_sum_estimate (complex_scalar_tuple_condition := modular_matrix_space T × Q) (S := (card J : ℝ) * (x * w)) (N := N) (w := w) (x := x) (σ := σ)
        (GeometricallyPrimeLinearPresentation := 2 ^ T * W * N) (Δ := DifferentialGeneratingSystem.Δ) (ν := card (modular_matrix_space T × Q) * card NormalizedWeightCoordinates)
        (b := fun t => map_polynomial_family_comp (nm (relation_height_data (z t) (a t))) false + map_polynomial_family_comp (nm (relation_height_data (z t) (a t))) true)
        (act := fun t => wt fun j => r (relation_height_data (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (hne_106 t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fin, h_loc_2163]
        push_cast
        ring
      · have := lt_of_not_ge (mt (h_loc_21843 _) hg)
        simp only [differential_height_finset_prod] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Fintype.sum_bool]
        have h1 := noe_100 (false, false)
        have h2 := noe_100 (false, true)
        have h3 := noe_100 (true, false)
        have h4 := noe_100 (true, true)
        simp only [fl, Bool.cond_false, Bool.cond_true] at h1 h2 h3 h4
        omega
      · rw [Fintype.card_prod, h_loc_2163]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      · rw [Fintype.card_prod, h_loc_2163, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (h_loc_4948.trans h_le_554)
    · rw [← sum_reindex_curried_functions]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, reindex_modular_coordinates (polynomial_matrix_induction_step z a b) t = fun v => polynomial_matrix_induction_step z a b t.1 (exists_map_of_aeval_eq_zero_iff t.2 v) := fun _ => rfl
      simp only [relation_height_reindex, modular_differential_height, hi, PairedRepresentationBounds, Sum.elim_inr, Fintype.prod_prod_type, Finset.prod_mul_distrib, ← indicator_mul_indicator]
      ring

end
end Ari_102.PolynomialEliminationData.SiegelGeneratorStep
