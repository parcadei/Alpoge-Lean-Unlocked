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
lemma boolean_index_reconstruction : ∀ s, boolean_index_action (is_analytic_over_of_involution_preserving s) (norm_leading_coeff_mul_le s) = s := by decide
lemma boolean_action_recovers_bit : ∀ v b, norm_leading_coeff_mul_le (boolean_index_action v b) = b := by decide

section h_arg_9342
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def paired_label_condition (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = lie_word_functional_of_card_bound (m none · = 1) d k) ∧ ∀ b j, u b j = lie_word_functional_of_card_bound (m (some b) · = 1) d (ε b j)

lemma sum_paired_label_indicators (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (algebraic_independent_of_adjoin_eq_top (∀ v, paired_label_condition ε m (d v) L fun b => u (boolean_index_action v b)) : DifferentialHeightData) =
      algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition m d) := by
  rw [← Fintype.sum_prod_type']
  refine sum_indicator_eq_indicator (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => lie_word_functional_of_card_bound (m none · = 1) (d 0) k,
    fun s j => lie_word_functional_of_card_bound (m (some (norm_leading_coeff_mul_le s)) · = 1) (d (is_analytic_over_of_involution_preserving s)) (ε (norm_leading_coeff_mul_le s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (functional_eq_iff_coordinates_eq (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (functional_eq_iff_coordinates_eq (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : boolean_index_action v b = boolean_index_action v' b)).trans ((h v').2 b k)
  · exact (functional_eq_iff_coordinates_eq (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [boolean_action_recovers_bit]
    refine (functional_eq_iff_coordinates_eq (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := boolean_index_reconstruction (boolean_index_action v b)
    rwa [boolean_action_recovers_bit] at this
  · have := (ha (is_analytic_over_of_involution_preserving s)).2 (norm_leading_coeff_mul_le s) j
    simpa only [boolean_index_reconstruction] using this

lemma sum_prod_paired_label_weights (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → DifferentialHeightData) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, algebraic_independent_of_adjoin_eq_top (paired_label_condition ε m d L fun b => u (boolean_index_action v b)) * T v d =
      ∑ d : Fin 4 → J → F, algebraic_independent_of_adjoin_eq_top (weighted_complex_coordinate_condition m d) * ∏ v, T v (d v) := by
  simp only [← sum_pi_prod_eq_prod_sum, prod_mul_distrib, prod_indicator_eq_indicator_forall, ← sum_paired_label_indicators ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end h_arg_9342

def exists_alg_closed_valuation_extension (x w : ℕ) (b : Bool) : BranchedFiberData x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma forward_fiber_index_val {x w : ℕ} (j : BranchedFiberData x w) : (exists_alg_closed_valuation_extension x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma reverse_fiber_index_val {x w : ℕ} (j : BranchedFiberData x w) : (exists_alg_closed_valuation_extension x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def PolynomialListBounds (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma PolynomialListBounds.lift_unique_of_jacobian {w c c' P : ℕ} (h : PolynomialListBounds w c P) (h' : PolynomialListBounds w c' P) : c = c' := by
  have k : ∀ {a b}, PolynomialListBounds w a P → PolynomialListBounds w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma sum_block_indicators_eq_one {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (algebraic_independent_of_adjoin_eq_top (PolynomialListBounds w c P) : DifferentialHeightData) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (sum_indicator_eq_indicator (p := True) (fun _ _ => trivial) fun _ => ?_).trans indicator_true
  have hc : PolynomialListBounds w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.lift_unique_of_jacobian hc)⟩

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
  have k := (of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.lift_unique_of_jacobian k')

lemma inactive_fiber_coordinate_eq_zero (hm : ∀ cd : polar_bilinear_form → ConvexCoordinateChart → F, wt (S.polar_state_value cd (some false)) + wt (S.polar_state_value cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (of_indicator_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((of_indicator_ne_zero (left_ne_zero_of_mul hd)).2 b j).trans (lie_word_functional_vanishes_of_small_weight ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [forward_fiber_index_val, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [reverse_fiber_index_val]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma ring_bound_of_polar_weight_bounds (hw : 0 < w)
    (hm : ∀ cd : polar_bilinear_form → ConvexCoordinateChart → F, wt (S.polar_state_value cd (some false)) + wt (S.polar_state_value cd (some true)) ≤ x * w)
    (hN : ∀ cd : polar_bilinear_form → ConvexCoordinateChart → F, S.is_dependent_over_set Q cd → wt (S.polar_state_value cd none) ≤ N) (X : Fin 4 × BranchedFiberData x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → BranchedFiberData (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (boolean_index_action v p.1) p.2)) =
    S.exists_eventual_affine_exponent i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (algebraic_independent_of_adjoin_eq_top p : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top p := fun p => by rw [prod_indicator_eq_indicator_forall]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => sum_extend_relation_terms 0 q q.injective fun a => ∑ u : Fin 4 → BranchedFiberData (x + 1) w → F, ∏ v,
    S.differential_height_data_of_coordinates_2 i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (boolean_index_action v b) j, sum_comm, sum_pi_sum_type_mul, exists_eventual_affine_exponent, ← sum_curry_eq_sum]
  refine sum_congr rfl fun cd _ => ?_
  simp only [differential_height_data_of_coordinates_2, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← indicator_mul_indicator]
  by_cases hA : S.is_dependent_over_set Q fun b k => cd (b, k)
  swap
  · simp only [indicator_eq_zero_of_not hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [sum_block_indicators_eq_one hw (by omega), mul_one, polar_state_product_formula, sum_prod_paired_label_weights _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma ring_joint_weight_filtration [V : Val] (hS : S.ArithmeticScaleConditions V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card polar_bilinear_form + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (polar_bilinear_form × E) + (x + 1) * w ≤ Z) (h4 : card (polar_bilinear_form × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    joint_weight_filtration (10 ^ 6 * (card PrimitiveIdempotentData + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ BranchedFiberData x w ⊕ Bool × BranchedFiberData (x + 1) w
  let cd : (ι → F) → polar_bilinear_form → ConvexCoordinateChart → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, depends_on_one_coordinate (cd · b k) := fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have h_loc_10770 : ∀ b k, depends_on_one_coordinate fun y : ι ⊕ polar_bilinear_form × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).exists_polynomial_lift_with_support Sum.inl
  have p1 := joint_weight_filtration_forall fun k : Fin w => joint_weight_filtration_ternary (ι := ι) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl k)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl k)) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := joint_weight_filtration_and (residual_independence_filtration hS lc Q) (coordinate_functional_bound (hS.mask (some false)) lc
    (residual_weight_bound (a := fun y p => y (.inr p)) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (PolynomialListBounds w c)))
  have projection_eq_of_bracket_eq_zero := coordinate_functional_bound (hS.mask none) h_loc_10770 (coordinatewise_output_bound (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
  have transpose_mul_form_eq_form_mul := joint_weight_filtration_forall fun b : Bool => coordinate_functional_bound (hS.mask (some b)) h_loc_10770 (coordinatewise_output_bound (exists_alg_closed_valuation_extension (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
  have closed_pair_orbit_bound := joint_filtration_of_coordinate_dependence_2 hS h_loc_10770 v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine growth_le_of_power_bound (p1.mul (p2.mul (joint_weight_sum ((joint_weight_filtration_and projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul).mul closed_pair_orbit_bound)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have le_one_sub_inv_mul : (card PrimitiveIdempotentData + 1) * (card polar_bilinear_form + 1) ≤ (card PrimitiveIdempotentData + 1) * (Z * (σ + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 le_one_sub_inv_mul ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card PrimitiveIdempotentData) 1 U] at *
  omega
end DerivationEmbeddingInvariance
end indexed_series_transform
end
end Ari_102.PolynomialEliminationData
