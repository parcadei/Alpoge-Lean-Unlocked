module
public import P.DerivationEmbeddingInvariance_M21355

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace indexed_series_transform

def is_analytic_over_of_involution_preserving : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def norm_leading_coeff_mul_le : Fin 4 → Bool := ![false, false, true, true]
lemma boolean_index_reconstruction : ∀ s, boolean_index_action (is_analytic_over_of_involution_preserving s) (norm_leading_coeff_mul_le s) = s := by
  decide
lemma boolean_action_recovers_bit : ∀ v b, norm_leading_coeff_mul_le (boolean_index_action v b) = b := by
  decide

section h_arg_9342
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def paired_label_condition (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = lie_word_functional_of_card_bound (m none · = 1) d k) ∧ ∀ b j, u b j = lie_word_functional_of_card_bound (m (some b) · = 1) d (ε b j)

lemma sum_paired_label_indicators (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (algebraic_independent_of_adjoin_eq_top (∀ v, paired_label_condition ε m (d v) L fun b => u (boolean_index_action v b)) : DifferentialHeightData) =
      algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_indicator_eq_indicator (Q := fun p : (Fin N' → F) × (Fin 4 → O → F) =>
    ∀ v, paired_label_condition ε m (d v) p.1 fun b => p.2 (boolean_index_action v b)) ?_ ?_
  · rintro ⟨L, u⟩ hS (_ | b) e he v v' wed_100
    · exact (functional_eq_iff_coordinates_eq (Equiv.refl _) h0 _ _).1 (fun k => ((hS v).1 k).symm.trans ((hS v').1 k)) e he
    · change boolean_index_action v b = boolean_index_action v' b at wed_100
      refine (functional_eq_iff_coordinates_eq (ε b) (h1 b) _ _).1 (fun j => ?_) e he
      have h := (hS v).2 b j
      have h' := (hS v').2 b j
      simp only [wed_100] at h
      exact h.symm.trans h'
  · intro hC
    refine ⟨(fun k => lie_word_functional_of_card_bound (m none · = 1) (d 0) k,
      fun s j => lie_word_functional_of_card_bound (m (some (norm_leading_coeff_mul_le s)) · = 1) (d (is_analytic_over_of_involution_preserving s)) (ε (norm_leading_coeff_mul_le s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩, ?_⟩
    · exact (functional_eq_iff_coordinates_eq (Equiv.refl _) h0 _ _).2 (fun e he => hC none e he 0 v trivial) k
    · have hs := boolean_index_reconstruction (boolean_index_action v b)
      simp only [boolean_action_recovers_bit] at hs ⊢
      exact (functional_eq_iff_coordinates_eq (ε b) (h1 b) _ _).2 (fun e he => hC (some b) e he _ v hs) j
    · rintro ⟨L, u⟩ hQ
      refine Prod.ext (funext fun k => (hQ 0).1 k) (funext fun s => funext fun j => ?_)
      have := (hQ (is_analytic_over_of_involution_preserving s)).2 (norm_leading_coeff_mul_le s) j
      simpa only [boolean_index_reconstruction] using this

lemma sum_prod_paired_label_weights (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → DifferentialHeightData) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, algebraic_independent_of_adjoin_eq_top (paired_label_condition ε m d L fun b => u (boolean_index_action v b)) * T v d =
      ∑ d : Fin 4 → J → F, algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition m d) * ∏ v, T v (d v) := by
  have e : ∀ (L : Fin N' → F) (u : Fin 4 → O → F),
      ∏ v, ∑ d, (algebraic_independent_of_adjoin_eq_top (paired_label_condition ε m d L fun b => u (boolean_index_action v b)) : DifferentialHeightData) * T v d =
        ∑ d : Fin 4 → J → F, algebraic_independent_of_adjoin_eq_top (∀ v, paired_label_condition ε m (d v) L fun b => u (boolean_index_action v b)) * ∏ v, T v (d v) := by
    intro L u
    rw [← sum_pi_prod_eq_prod_sum]
    simp only [Finset.prod_mul_distrib, prod_indicator_eq_indicator_forall]
  simp only [e]
  conv_lhs => enter [2, L]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← sum_paired_label_indicators ε h0 h1 d, Finset.sum_mul]
  exact Finset.sum_congr rfl fun L _ => (Finset.sum_mul ..).symm
end h_arg_9342

def exists_alg_closed_valuation_extension (x w : ℕ) (b : Bool) : BranchedFiberData x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma forward_fiber_index_val {x w : ℕ} (j : BranchedFiberData x w) : (exists_alg_closed_valuation_extension x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma reverse_fiber_index_val {x w : ℕ} (j : BranchedFiberData x w) : (exists_alg_closed_valuation_extension x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def PolynomialListBounds (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma PolynomialListBounds.lift_unique_of_jacobian {w c c' P : ℕ} (h : PolynomialListBounds w c P) (h' : PolynomialListBounds w c' P) : c = c' := by
  have key : ∀ {a b}, PolynomialListBounds w a P → PolynomialListBounds w b P → a ≤ b := fun ha hb => by
    have := ha.2; have := hb.1
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by rw [Nat.succ_mul]; omega))
  exact le_antisymm (key h h') (key h' h)
lemma sum_block_indicators_eq_one {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (algebraic_independent_of_adjoin_eq_top (PolynomialListBounds w c P) : DifferentialHeightData) = 1 := by
  rw [sum_indicator_eq_indicator (p := True) (fun _ _ => trivial), indicator_true]
  intro _
  have h1 := Nat.lt_div_mul_add (a := P + w - 1) hw
  have h2 := Nat.div_mul_le_self (P + w - 1) w
  have hc : PolynomialListBounds w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, (Nat.div_lt_iff_lt_mul hw).2 (by rw [add_mul, one_mul]; omega)⟩, hc,
    fun c h => Fin.ext (h.lift_unique_of_jacobian hc)⟩

namespace DerivationEmbeddingInvariance
variable {E PrimitiveIdempotentData Y polar_bilinear_form ConvexCoordinateChart : Type} [Fintype E] [Fintype polar_bilinear_form] [Fintype PrimitiveIdempotentData] [Fintype ConvexCoordinateChart] (S : DerivationEmbeddingInvariance (ConvexCoordinateChart → F) E PrimitiveIdempotentData Y)
  {x w N : ℕ} (i : ℕ) (Q : PrimitiveIdempotentData → ℕ → Prop) (q : polar_bilinear_form × ConvexCoordinateChart ⊕ Fin N ↪ Fin w)

def differential_height_data_of_coordinates_2 (c : ℕ) (v : Fin 4) (cd : polar_bilinear_form → ConvexCoordinateChart → F) (L : Fin N → F) (y : polar_bilinear_form → Y → F) (u : Bool → BranchedFiberData (x + 1) w → F) :
    DifferentialHeightData := algebraic_independent_of_adjoin_eq_top (S.is_dependent_over_set Q cd ∧ PolynomialListBounds w c (wt (S.polar_state_value cd (some false)))) *
  ∑ d : polar_bilinear_form × E → F, algebraic_independent_of_adjoin_eq_top (paired_label_condition (exists_alg_closed_valuation_extension (x + 1) w) (S.polar_state_value cd) d L u) * S.transcendence_under_algebraic_extension i v cd y d

def ring (e : polar_bilinear_form × Y → BranchedFiberData x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.differential_height_data_of_coordinates_2 i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : polar_bilinear_form × Y → BranchedFiberData x w}
lemma cut_eq_of_left_coordinates_eq {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have hk : ∀ {c : Fin (x + 1)} {v : Fin 4} {y : Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w → F},
      S.ring i Q q e c v y ≠ 0 → PolynomialListBounds w c (wt (S.polar_state_value (fun b k => y (.inl (q (.inl (b, k))))) (some false))) :=
    fun h => (of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have hc := hk h'
  simp only [← hy] at hc
  exact Fin.ext ((hk h).lift_unique_of_jacobian hc)

lemma inactive_fiber_coordinate_eq_zero (hm : ∀ cd : polar_bilinear_form → ConvexCoordinateChart → F, wt (S.polar_state_value cd (some false)) + wt (S.polar_state_value cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  obtain ⟨-, hP⟩ := of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((of_indicator_ne_zero (left_ne_zero_of_mul hd)).2 b j).trans (lie_word_functional_vanishes_of_small_weight ?_ _)
  have hx := hm (fun b k => y (.inl (q (.inl (b, k)))))
  have hc := c.2
  obtain ⟨hP1, hP2⟩ := hP
  cases b
  · rw [forward_fiber_index_val]
    have h1 : c.1 * w ≤ w * j.1.1 := by
      rw [mul_comm]; exact Nat.mul_le_mul_left w (by simpa using hj)
    omega
  · rw [reverse_fiber_index_val]
    have hj' := hj.2 rfl
    have h1 : w * (x + 1 - c.1) ≤ w * (x + 1 - (j.1.1 + 1)) := Nat.mul_le_mul_left w (by omega)
    have h2 : w * (x + 1 - c.1) + c.1 * w = x * w + w := by
      rw [mul_comm c.1 w, ← mul_add, Nat.sub_add_cancel hc.le]; ring
    omega

lemma ring_bound_of_polar_weight_bounds (hw : 0 < w)
    (hm : ∀ cd : polar_bilinear_form → ConvexCoordinateChart → F, wt (S.polar_state_value cd (some false)) + wt (S.polar_state_value cd (some true)) ≤ x * w)
    (hN : ∀ cd : polar_bilinear_form → ConvexCoordinateChart → F, S.is_dependent_over_set Q cd → wt (S.polar_state_value cd none) ≤ N) (X : Fin 4 × BranchedFiberData x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BranchedFiberData (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (boolean_index_action v p.1) p.2)) =
    S.exists_eventual_affine_exponent i Q fun b v r => X (v, e (b, r)) := by
  have hp : ∀ (c : Fin (x + 1)) (θ : Fin w → F) (u : Fin 4 → BranchedFiberData (x + 1) w → F),
      ∏ v, S.ring i Q q e c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (boolean_index_action v p.1) p.2)) =
        algebraic_independent_of_adjoin_eq_top (∀ k, (¬ ∃ a, q a = k) → θ k = 0) *
          (algebraic_independent_of_adjoin_eq_top (S.is_dependent_over_set Q (fun b k => θ (q (.inl (b, k)))) ∧
              PolynomialListBounds w c (wt (S.polar_state_value (fun b k => θ (q (.inl (b, k)))) (some false)))) *
            ∏ v, ∑ d, algebraic_independent_of_adjoin_eq_top (paired_label_condition (exists_alg_closed_valuation_extension (x + 1) w)
              (S.polar_state_value fun b k => θ (q (.inl (b, k)))) d (fun k => θ (q (.inr k))) fun b => u (boolean_index_action v b)) *
                S.transcendence_under_algebraic_extension i v (fun b k => θ (q (.inl (b, k)))) (fun b r => X (v, e (b, r))) d) := by
    intro c θ u
    simp only [DerivationEmbeddingInvariance.ring, DerivationEmbeddingInvariance.differential_height_data_of_coordinates_2, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, prod_indicator_eq_indicator_forall, forall_const]
  have key : ∀ cd : polar_bilinear_form → ConvexCoordinateChart → F, ∑ L : Fin N → F, ∑ c : Fin (x + 1),
      algebraic_independent_of_adjoin_eq_top (S.is_dependent_over_set Q cd ∧ PolynomialListBounds w c (wt (S.polar_state_value cd (some false)))) *
        ∑ u : Fin 4 → BranchedFiberData (x + 1) w → F, ∏ v, ∑ d, algebraic_independent_of_adjoin_eq_top (paired_label_condition (exists_alg_closed_valuation_extension (x + 1) w) (S.polar_state_value cd) d L
          fun b => u (boolean_index_action v b)) * S.transcendence_under_algebraic_extension i v cd (fun b r => X (v, e (b, r))) d =
      algebraic_independent_of_adjoin_eq_top (S.is_dependent_over_set Q cd) * ∏ b, S.term i (cd b) fun v r => X (v, e (b, r)) := by
    intro cd
    by_cases hA : S.is_dependent_over_set Q cd
    · have hx : x * w ≤ (x + 1) * w := Nat.mul_le_mul_right w (Nat.le_succ x)
      have h1 : ∀ b, wt (S.polar_state_value cd (some b)) ≤ (x + 1) * w := by
        have := hm cd
        rintro (_ | _) <;> omega
      rw [indicator_eq_one_of_true hA, one_mul, polar_state_product_formula, ← sum_prod_paired_label_weights (exists_alg_closed_valuation_extension (x + 1) w) (hN cd hA) h1]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [hA, true_and, ← Finset.sum_mul]
      rw [sum_block_indicators_eq_one hw ((Nat.le_add_right _ _).trans (hm cd)), one_mul]
    · simp only [hA, false_and, false_indicator_eq_zero, zero_mul, Finset.sum_const_zero]
  rw [DerivationEmbeddingInvariance.exists_eventual_affine_exponent, ← (Equiv.curry polar_bilinear_form ConvexCoordinateChart F).sum_comp]
  simp only [hp, ← Finset.mul_sum]
  refine (Finset.sum_congr rfl fun (c : Fin (x + 1)) _ => sum_extend_relation_terms (K := DifferentialHeightData) (0 : F) q q.injective fun a =>
    algebraic_independent_of_adjoin_eq_top (S.is_dependent_over_set Q (fun b k => a (.inl (b, k))) ∧ PolynomialListBounds w c (wt (S.polar_state_value (fun b k => a (.inl (b, k))) (some false)))) *
      ∑ u : Fin 4 → BranchedFiberData (x + 1) w → F, ∏ v, ∑ d, algebraic_independent_of_adjoin_eq_top (paired_label_condition (exists_alg_closed_valuation_extension (x + 1) w) (S.polar_state_value fun b k => a (.inl (b, k))) d
        (fun k => a (.inr k)) fun b => u (boolean_index_action v b)) *
          S.transcendence_under_algebraic_extension i v (fun b k => a (.inl (b, k))) (fun b r => X (v, e (b, r))) d).trans ?_
  rw [Finset.sum_comm, sum_pi_sum_type_mul]
  exact Finset.sum_congr rfl fun cd _ => key (Function.curry cd)

lemma ring_joint_weight_filtration [V : Val] (hS : S.ArithmeticScaleConditions V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card polar_bilinear_form + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (polar_bilinear_form × E) + (x + 1) * w ≤ Z) (h4 : card (polar_bilinear_form × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    joint_weight_filtration (10 ^ 6 * (card PrimitiveIdempotentData + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have lit : ∀ {κ : Type} (k : κ), depends_on_one_coordinate fun z : κ → F => z k := fun k => ⟨k, id, fun _ => rfl⟩
  have p1 := joint_weight_filtration_forall (J := Fin w) (s := 1)
    (p := fun k (y : Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w → F) => (¬ ∃ a, q a = k) → y (.inl k) = 0)
    fun k => have l := lit (Sum.inl k : Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w)
      joint_weight_filtration_ternary l l l fun a _ _ => (¬ ∃ a', q a' = k) → a = 0
  have p2 := joint_weight_filtration_and
    (residual_independence_filtration hS (cd := fun (y : Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _) Q)
    (coordinate_functional_bound (hS.mask (some false))
      (cd := fun (y : Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w → F) b k => y (.inl (q (.inl (b, k)))))
      (fun b k => lit _)
      (residual_weight_bound (a := fun (z : (Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w) ⊕ polar_bilinear_form × E → F) p => z (.inr p))
        (fun p => lit _) (PolynomialListBounds w c)))
  have projection_eq_of_bracket_eq_zero := coordinate_functional_bound (hS.mask none)
    (cd := fun (z : (Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w) ⊕ polar_bilinear_form × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (coordinatewise_output_bound (Equiv.refl (Fin N)) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' k => z' (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have transpose_mul_form_eq_form_mul := joint_weight_filtration_forall (J := Bool) fun b => coordinate_functional_bound (hS.mask (some b))
    (cd := fun (z : (Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w) ⊕ polar_bilinear_form × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _)
    (coordinatewise_output_bound (exists_alg_closed_valuation_extension (x + 1) w b) (act := fun z' p => z' (.inr p)) (val := fun z' p => z' (.inl (.inr p)))
      (out := fun z' j => z' (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ) (fun _ => lit _) (fun _ => lit _)
      fun _ => lit _)
  have closed_pair_orbit_bound := joint_filtration_of_coordinate_dependence_2 hS
    (cd := fun (z : (Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w) ⊕ polar_bilinear_form × E → F) b k => z (.inl (.inl (q (.inl (b, k))))))
    (fun b k => lit _) v (y := fun z b r => z (.inl (.inr (.inl (e (b, r)))))) (fun b k => lit _)
    (d := fun z p => z (.inr p)) fun _ => lit _
  refine joint_weight_filtration.mono (p1.mul (p2.mul (joint_weight_sum ((joint_weight_filtration_and projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul).mul closed_pair_orbit_bound)))) ?_ fun _ => rfl
  simp only [Fintype.card_fin, Fintype.card_bool]
  have hT : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  clear p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound
  generalize (σ + 2) ^ 3 = T at *
  have a1 := Nat.mul_le_mul_right T h4
  have a2 := Nat.mul_le_mul_right T h3
  have a3 : Z ≤ Z * T := Nat.le_mul_of_pos_right _ hT
  have le_one_sub_inv_mul := Nat.mul_le_mul_left (card PrimitiveIdempotentData + 1) (h1.trans a3)
  have iterate_two_pow_le_ack : 1 ≤ (x + 1) * w := Nat.mul_pos (Nat.succ_pos x) hw
  have iterate_ack_le_higher_ack := Nat.zero_le (card PrimitiveIdempotentData * Z * T)
  linarith
end DerivationEmbeddingInvariance
end indexed_series_transform
end
end Ari_102.PolynomialEliminationData
