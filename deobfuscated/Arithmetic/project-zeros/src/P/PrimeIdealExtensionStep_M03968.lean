module

public import P.ControlledDifferential_M72641
public import P.ExistsBoundedLocalIdealExpansion_M50631

@[expose] public section

namespace Ari_102.PolynomialEliminationData.HeightTransfer_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev weighted_index_family (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev EvenHeightInequalities (R : Type) := Bool ⊕ Bool × Option R
abbrev FiniteComparisonData (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev differential_growth_estimate (R : Type) (τ w : ℕ) := (Bool ⊕ FiniteComparisonData R τ) ⊕ Fin w
abbrev RationalMatrixFamilyBounds (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev ApproximateDerivation_1 (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × weighted_index_family R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3
    × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (weighted_index_family R w ⊕ Bool × L → F) → DifferentialHeightData)

def signed_level_set_estimate (u : Bool × Fin 3 × Fin k → F) (b i) := integral_field_realization_norm_of_coords fun j => u (b, i, j)
def valuation_det_le_of_span (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (algebraic_independent_of_adjoin_eq_top (signed_level_set_estimate u false 0 < e)) fun p => algebraic_independent_of_adjoin_eq_top (cond p.2 (signed_level_set_estimate u false 1 < signed_level_set_estimate u p.1 2) (signed_level_set_estimate u p.1 2 <
    signed_level_set_estimate u false 1)))
def indexed_field_value (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def slice_intersection_dimension_bound (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × weighted_index_family R w → F)
    (g : Option (Bool × Bool) → F) : EvenHeightInequalities R → differential_growth_estimate R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (algebraic_independent_of_adjoin_eq_top b)) (Sum.elim (algebraic_independent_of_adjoin_eq_top <| none = ·) fun i => c (b,
    i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g
      (p.1, true)))
      (Sum.elim (algebraic_independent_of_adjoin_eq_top <| some p = ·) (indexed_field_value e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def exists_uniform_homogeneous_map_bound (g g' : F) (m : weighted_index_family R w → F) (x : Bool × L → F) : DifferentialHeightData :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else algebraic_independent_of_adjoin_eq_top (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def weighted_block_relation_1 (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : EvenHeightInequalities R × differential_growth_estimate R τ w → F) (u : Bool × Fin 3 ×
    Fin k → F)
    (m : Bool × weighted_index_family R w → F) : Prop :=
  (∀ p, y p = slice_intersection_dimension_bound e₁ e₂ e₃ c u m (valuation_det_le_of_span e u) p.1 p.2) ∧ ControlledDifferential e (signed_level_set_estimate u true) (signed_level_set_estimate u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def prime_ideal_extension_step (e : ℕ) (x : RationalMatrixFamilyBounds τ L ⊕ EvenHeightInequalities R × differential_growth_estimate R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × weighted_index_family R w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (weighted_block_relation_1 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, exists_uniform_homogeneous_map_bound A (valuation_det_le_of_span e u (s, true)) (valuation_det_le_of_span e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def Non_101 (e : ℕ) (x : RationalMatrixFamilyBounds τ L ⊕ EvenHeightInequalities R × differential_growth_estimate R τ w → F) : DifferentialHeightData := ∑ u, ∑ v, ∑ m, prime_ideal_extension_step e₁ e₂ e₃ A e x u v m

lemma coordinate_dependence_comp {ι : Type} [Nonempty ι] (hA : ∀ b, joint_weight_filtration s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → weighted_index_family
    R w → F}
    {x : (ι → F) → Bool × L → F} (hg : depends_on_one_coordinate g) (hg' : depends_on_one_coordinate g') (hm : ∀ j, depends_on_one_coordinate (m · j)) (hx : ∀ j, depends_on_one_coordinate
      (x · j)) :
    joint_weight_filtration (10 * s + 10 * (10 * s + 10 * (card (weighted_index_family R w) + card L))) fun z => exists_uniform_homogeneous_map_bound A (g z) (g' z) (m z)
      (x z) := by
  have hy : ∀ i, depends_on_one_coordinate fun z => Sum.elim (m z) (x z) i := Sum.rec hm hx
  exact joint_weight_filtration_congr (joint_weight_filtration_ite hg ((hA true).comp hy) (joint_weight_filtration_ite hg' ((hA false).comp hy)
    (joint_weight_filtration_and (joint_weight_eq_indicator (K := weighted_index_family R w) hm fun _ => depends_on_one_coordinate.const 0)
      (joint_weight_eq_indicator (K := L) (fun i => hx (false, i)) fun i => hx (true, i))))) fun z => rfl

lemma valuation_det_joint_weight {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    Mie_100 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => valuation_det_le_of_span e fun p => x (r p) := by
  letI := Val.aeval_zero_of_universal_vanishing
  have hc : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} (o), (∀ i, depends_on_one_coordinate (a · i)) →
      (∀ i, depends_on_one_coordinate (b · i)) → joint_weight_filtration (5 * k + 1) fun x => algebraic_independent_of_adjoin_eq_top (x (.inr o) = algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a x) < integral_field_realization_norm_of_coords (b x))) :=
    fun o ha hb => joint_weight_filtration_congr (h_arg_4220.carry_predicate_weight_bound k ha hb (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr o))) fun x =>
      indicator_congr <| eq_indicator_iff_1.trans <| iff_congr Iff.rfl
        ⟨Or.inl, fun h => h.resolve_right fun h' => absurd h'.2 (by decide)⟩
  refine joint_weight_filtration_congr (joint_weight_filtration_forall fun o => ?_) fun x => indicator_congr funext_iff
  rcases o with _ | ⟨b, _ | _⟩ <;> simp only [valuation_det_le_of_span, signed_level_set_estimate, cond, Option.elim]
  · simpa only [decode_encode_of_lt_two_pow he] using hc (a := fun x j => x (.inl (r (false, 0, j))))
      (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero k e) none (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.const _
  all_goals exact hc _ (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _

lemma differential_joint_weight_bound {ι : Type} (rc : Option (Bool × Fin τ) → ι) (exists_uniform_power_eq : Bool × Fin 3 × Fin k → ι) (matrix_map_mul_1 :
    Bool × weighted_index_family R w → ι)
    (weierstrass_invariants_and_torsion_mem : Option (Bool × Bool) → ι) (o : ι) (p : EvenHeightInequalities R × differential_growth_estimate R τ w) : joint_weight_filtration 128 fun x : ι → F => algebraic_independent_of_adjoin_eq_top (x
      o =
      slice_intersection_dimension_bound e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (exists_uniform_power_eq i)) (fun i => x (matrix_map_mul_1 i)) (fun i => x (weierstrass_invariants_and_torsion_mem i))
        p.1 p.2) := by
  haveI : Nonempty ι := ⟨o⟩
  have hl : ∀ {f : (ι → F) → F}, depends_on_one_coordinate f → joint_weight_filtration 128 fun x : ι → F => algebraic_independent_of_adjoin_eq_top (x o = f x) := fun hf =>
    joint_filtration_four_inputs (depends_on_one_coordinate.exists_complex_lattice_realization o) hf (depends_on_one_coordinate.const 0) (depends_on_one_coordinate.const 0) fun a b _ _ => a = b
  obtain ⟨b | ⟨b, _ | r⟩, ((_ | _) | t | i) | j⟩ := p
  all_goals try simp only [slice_intersection_dimension_bound, indexed_field_value, Sum.elim_inl, Sum.elim_inr, cond, Option.elim]
  all_goals first
    | exact hl (by first | exact depends_on_one_coordinate.exists_complex_lattice_realization _ | exact depends_on_one_coordinate.const _ | exact depends_on_one_coordinate_extend _ _ _)
    | exact joint_filtration_four_inputs (depends_on_one_coordinate.exists_complex_lattice_realization o) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) (by first | exact depends_on_one_coordinate.exists_complex_lattice_realization _ | exact depends_on_one_coordinate.const _)
        fun a b c e => a = (b + c) * e
    | exact joint_filtration_four_inputs (depends_on_one_coordinate.exists_complex_lattice_realization o) (depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate_extend _ _ _) (depends_on_one_coordinate_extend _ _ _)
        fun a b c e => a = if b = 1 then c else e

lemma functional_eq_residual_of_approximation {ι : Type} {e : ℕ} (he : e < 2 ^ k) (exists_uniform_power_eq : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → DifferentialHeightData, joint_weight_filtration (200 * k + 100) Φ ∧ ∀ x, x g = algebraic_independent_of_adjoin_eq_top (signed_level_set_estimate (fun i => x (exists_uniform_power_eq i)) false 0 < e) →
      Φ x = algebraic_independent_of_adjoin_eq_top (ControlledDifferential e (signed_level_set_estimate (fun i => x (exists_uniform_power_eq i)) true) (signed_level_set_estimate (fun i => x (exists_uniform_power_eq i)) false)) := by
  haveI : Nonempty ι := ⟨g⟩
  have h0 : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero k 0) = 0 := decode_encode_of_lt_two_pow (Nat.two_pow_pos k)
  have h1 : (1 : F).val = 1 := rfl
  have l : ∀ b i, ∀ j : Fin k, depends_on_one_coordinate fun x : ι → F => x (exists_uniform_power_eq (b, i, j)) := fun _ _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have c : ∀ n, ∀ j : Fin k, depends_on_one_coordinate fun _ : ι → F => valuation_nat_cast_eq_one_of_ne_zero k n j := fun _ _ => depends_on_one_coordinate.const _
  refine ⟨_, growth_le_of_power_bound ((joint_weight_eq_indicator (l false 0) (l true 0)).mul (joint_weight_filtration_ite (depends_on_one_coordinate.exists_complex_lattice_realization g)
    ((joint_weight_coordinate_test k (l true 1) (c 0) (l false 1) (depends_on_one_coordinate.const 1)).eve_100
      (joint_weight_coordinate_test k (l false 2) (c 0) (l true 2) (depends_on_one_coordinate.const 1)))
    ((joint_weight_eq_indicator (l false 0) (c e)).eve_100 ((joint_weight_eq_indicator (l false 1) (c 0)).eve_100 (joint_weight_eq_indicator (l true 2) (c 0))))))
    (by simp; omega), fun x hx => ?_⟩
  rw [conditional_residual_eq, indicator_mul_indicator]
  refine indicator_congr ?_
  simp only [hx, indicator_eq_one_iff_2, ControlledDifferential, signed_level_set_estimate, ← binary_encoding_injective.eq_iff, decode_encode_of_lt_two_pow he, h0, h1, add_zero]
  omega

lemma coordinate_dependence_of_encoding (hA : ∀ b, joint_weight_filtration s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    joint_weight_filtration (1000 * (s + card (EvenHeightInequalities R × differential_growth_estimate R τ w) + card (ApproximateDerivation_1 R k w L) + 1)) (Non_101 e₁ e₂ e₃ A e) := by
  obtain ⟨Φ, hΦ, wed_100⟩ := functional_eq_residual_of_approximation (ι := ((RationalMatrixFamilyBounds τ L ⊕ EvenHeightInequalities R × differential_growth_estimate R τ w) ⊕ ApproximateDerivation_1 R k w L) ⊕
    Option (Bool × Bool)) he (fun i => .inl (.inr (.inl i))) (.inr none)
  refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_sum (Mie_100.use (valuation_det_joint_weight he fun p => .inr (.inl p)) (joint_weight_filtration.mul (joint_weight_filtration.mul
    (joint_weight_filtration.mul (joint_weight_filtration_forall fun q => differential_joint_weight_bound e₁ e₂ e₃ (fun i => .inl (.inl (.inl (.inl i))))
      (fun i => .inl (.inr (.inl i))) (fun i => .inl (.inr (.inr (.inr i)))) .inr
      (.inl (.inl (.inr q))) q) hΦ) (joint_weight_filtration_forall fun q : Fin 3 × Fin k =>
      joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inl (.inl (.inl none))))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inr (.inl (true, q)))))
        (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (.inr (.inl (false, q))))) fun a b c => a ≠ 1 → b = c))
    (joint_weight_filtration_prod fun t => coordinate_dependence_comp A hA (m := fun z j => z (.inl (.inr (.inr (.inr (t, j))))))
      (x := fun z p => z (if p.1 = t then .inl (.inl (.inl (.inr p))) else
        .inl (.inr (.inr (.inl p.2)))))
      (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (some (t, true)))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (some (t, false)))) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
      fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _))))
    fun x => ?_) ?_
  · simp only [Non_101, prime_ideal_extension_step, sum_pi_sum_type_mul, apply_ite, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [wed_100]
    · simp only [weighted_block_relation_1, indicator_mul_indicator, and_assoc, imp_forall_iff, Sum.elim_inl, Sum.elim_inr]
    rfl
  · have hAx : card (ApproximateDerivation_1 R k w L) = 6 * k + card L + 2 * card (weighted_index_family R w) := by
      simp only [ApproximateDerivation_1, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have h5 : card (Option (Bool × Bool)) = 5 := rfl
    have h3 : card (Fin 3 × Fin k) = 3 * k := by simp
    have h2 : card Bool = 2 := rfl
    rw [h5, h3, h2, hAx]
    omega

variable {D i : ℕ}
lemma homogeneous_map_norm_bound (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    LieSupportProjector i (i + 1) (exists_uniform_homogeneous_map_bound A g g' m x) ∧ isi_100 D (exists_uniform_homogeneous_map_bound A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold exists_uniform_homogeneous_map_bound
  split_ifs
  exacts [hA _ _, hA _ _,
    ⟨(is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928, (integral_bound_le_one _).trans (one_le_pow₀ (by norm_num))⟩]

lemma size_sum_le_pow {B : Type} [Fintype B] {f : (B → F) → DifferentialHeightData} {n : ℕ} (h : ∀ b, isi_100 D (f b) ≤ 2 ^ n) :
    isi_100 D (∑ b, f b) ≤ 2 ^ (card B + n) := by
  refine (differential_height_data_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq ?_)
  simp [Fintype.card_fun, ZMod.card, pow_add, nsmul_eq_mul]
lemma product_height_le {B : Type} [Fintype B] {f : B → DifferentialHeightData} {n : ℕ} (h : ∀ b, isi_100 D (f b) ≤ 2 ^ n) :
    isi_100 D (∏ b, f b) ≤ 2 ^ (card B * n) := by
  refine (size_prod_le _ _).trans
    ((Finset.prod_le_prod₀ (fun b _ => matrix_norm_nonneg _ _) fun b _ => h b).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
lemma indicator_mul_norm {p : Prop} {a : DifferentialHeightData} : isi_100 D (algebraic_independent_of_adjoin_eq_top p * a) ≤ isi_100 D a := by
  exact nonarchimedean_matrix_mul_bound.trans
    (by simpa using mul_le_mul_of_nonneg_right (integral_bound_le_one (D := D) p) (matrix_norm_nonneg D a))

lemma evaluation_frame_norm_bound (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    LieSupportProjector i (i + 1) (Non_101 e₁ e₂ e₃ A e x) ∧ isi_100 D (Non_101 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (ApproximateDerivation_1 R k w L) + 4 * s)
      := by
  unfold Non_101 prime_ideal_extension_step
  refine ⟨LieSupportProjector.pol_100 fun u _ => LieSupportProjector.pol_100 fun v _ => LieSupportProjector.pol_100 fun m _ =>
    (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun b _ => (homogeneous_map_norm_bound A hA _ _ _ _).1), ?_⟩
  refine (size_sum_le_pow fun u => size_sum_le_pow fun v => size_sum_le_pow fun m => indicator_mul_norm.trans
    (product_height_le fun b => (homogeneous_map_norm_bound A hA _ _ _ _).2)).trans_eq ?_
  congr 1
  simp only [ApproximateDerivation_1, Fintype.card_sum, Fintype.card_bool]
  ring

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
