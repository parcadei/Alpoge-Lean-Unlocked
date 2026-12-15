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

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (weighted_index_family R w ⊕ Bool × L → F) → DifferentialHeightData)

def signed_level_set_estimate (u : Bool × Fin 3 × Fin k → F) (b i) := integral_field_realization_norm_of_coords fun j => u (b, i, j)
def valuation_det_le_of_span (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (algebraic_independent_of_adjoin_eq_top (signed_level_set_estimate u false 0 < e)) fun p => algebraic_independent_of_adjoin_eq_top (cond p.2 (signed_level_set_estimate u false 1 < signed_level_set_estimate u p.1 2) (signed_level_set_estimate u p.1 2 < signed_level_set_estimate u false 1)))
def indexed_field_value (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def slice_intersection_dimension_bound (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × weighted_index_family R w → F)
    (g : Option (Bool × Bool) → F) : EvenHeightInequalities R → differential_growth_estimate R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (algebraic_independent_of_adjoin_eq_top b)) (Sum.elim (algebraic_independent_of_adjoin_eq_top <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (algebraic_independent_of_adjoin_eq_top <| some p = ·) (indexed_field_value e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def exists_uniform_homogeneous_map_bound (g g' : F) (m : weighted_index_family R w → F) (x : Bool × L → F) : DifferentialHeightData :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else algebraic_independent_of_adjoin_eq_top (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def weighted_block_relation_1 (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : EvenHeightInequalities R × differential_growth_estimate R τ w → F) (u : Bool × Fin 3 × Fin k → F)
    (m : Bool × weighted_index_family R w → F) : Prop :=
  (∀ p, y p = slice_intersection_dimension_bound e₁ e₂ e₃ c u m (valuation_det_le_of_span e u) p.1 p.2) ∧ ControlledDifferential e (signed_level_set_estimate u true) (signed_level_set_estimate u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def prime_ideal_extension_step (e : ℕ) (x : RationalMatrixFamilyBounds τ L ⊕ EvenHeightInequalities R × differential_growth_estimate R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × weighted_index_family R w → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (weighted_block_relation_1 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, exists_uniform_homogeneous_map_bound A (valuation_det_le_of_span e u (s, true)) (valuation_det_le_of_span e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def Non_101 (e : ℕ) (x : RationalMatrixFamilyBounds τ L ⊕ EvenHeightInequalities R × differential_growth_estimate R τ w → F) : DifferentialHeightData := ∑ u, ∑ v, ∑ m, prime_ideal_extension_step e₁ e₂ e₃ A e x u v m

lemma coordinate_dependence_comp {ι : Type} [Nonempty ι] (hA : ∀ b, joint_weight_filtration s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → weighted_index_family R w → F}
    {x : (ι → F) → Bool × L → F} (hg : depends_on_one_coordinate g) (hg' : depends_on_one_coordinate g') (hm : ∀ j, depends_on_one_coordinate (m · j)) (hx : ∀ j, depends_on_one_coordinate (x · j)) :
    joint_weight_filtration (10 * s + 10 * (10 * s + 10 * (card (weighted_index_family R w) + card L))) fun z => exists_uniform_homogeneous_map_bound A (g z) (g' z) (m z) (x z) := by
  have host : ∀ b, joint_weight_filtration s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact joint_weight_filtration_ite hg (host _) (joint_weight_filtration_ite hg' (host _) (joint_weight_filtration_and (joint_weight_eq_indicator hm fun _ => .const 0)
    (joint_weight_eq_indicator (fun i => hx (false, i)) fun i => hx (true, i))))

lemma valuation_det_joint_weight {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    Mie_100 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => valuation_det_le_of_span e fun p => x (r p) := by
  let _ := Val.aeval_zero_of_universal_vanishing
  have lt : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, depends_on_one_coordinate (a · i)) → (∀ i, depends_on_one_coordinate (b · i)) →
      joint_weight_filtration (5 * k + 1) fun x => algebraic_independent_of_adjoin_eq_top (x o = algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a x) < integral_field_realization_norm_of_coords (b x))) := fun o a b =>
    joint_weight_filtration_congr (h_arg_4220.carry_predicate_weight_bound k a b (.const 0) (.exists_complex_lattice_realization o)) fun x => by simp [eq_indicator_iff_1]
  have root_system_element : ∀ b i j, depends_on_one_coordinate fun x : ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .exists_complex_lattice_realization _
  refine joint_weight_filtration_congr (joint_weight_filtration_forall ?_) fun x => indicator_congr funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [joint_weight_filtration_congr (lt (b := fun _ => valuation_nat_cast_eq_one_of_ne_zero k e) _ (root_system_element false 0) fun _ => .const _) fun x => by rw [decode_encode_of_lt_two_pow he]; rfl,
    lt _ (root_system_element s 2) (root_system_element false 1), lt _ (root_system_element false 1) (root_system_element s 2)]

lemma differential_joint_weight_bound {ι : Type} (rc : Option (Bool × Fin τ) → ι) (exists_uniform_power_eq : Bool × Fin 3 × Fin k → ι) (matrix_map_mul_1 : Bool × weighted_index_family R w → ι)
    (weierstrass_invariants_and_torsion_mem : Option (Bool × Bool) → ι) (o : ι) (p : EvenHeightInequalities R × differential_growth_estimate R τ w) : joint_weight_filtration 128 fun x : ι → F => algebraic_independent_of_adjoin_eq_top (x o =
      slice_intersection_dimension_bound e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (exists_uniform_power_eq i)) (fun i => x (matrix_map_mul_1 i)) (fun i => x (weierstrass_invariants_and_torsion_mem i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  have c0 : depends_on_one_coordinate fun _ : ι → F => (0 : F) := .const _
  have v : ∀ {f : _ → F}, depends_on_one_coordinate f → joint_weight_filtration 128 fun x => algebraic_independent_of_adjoin_eq_top (x o = f x) := fun h =>
    joint_filtration_four_inputs (.exists_complex_lattice_realization o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.exists_complex_lattice_realization _)
  · exact v (.const _)
  · exact v (.exists_complex_lattice_realization _)
  · exact v (depends_on_one_coordinate_extend e₂ (fun p => exists_uniform_power_eq (b, p)) i)
  · exact v (.exists_complex_lattice_realization _)
  · exact joint_filtration_four_inputs (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization _) (by cases t; exacts [.const _, .exists_complex_lattice_realization _]) fun a b c e => a = (b + c) * e
  · exact v (.const _)
  · exact joint_filtration_four_inputs (.exists_complex_lattice_realization _) (.exists_complex_lattice_realization _) (depends_on_one_coordinate_extend e₁ (fun q => exists_uniform_power_eq (false, cond q.1 1 0, q.2)) i)
      (depends_on_one_coordinate_extend e₁ (fun q => exists_uniform_power_eq (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [depends_on_one_coordinate_extend e₃ (fun j => matrix_map_mul_1 (s, .inl j)) i, .exists_complex_lattice_realization _])

lemma functional_eq_residual_of_approximation {ι : Type} {e : ℕ} (he : e < 2 ^ k) (exists_uniform_power_eq : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → DifferentialHeightData, joint_weight_filtration (200 * k + 100) Φ ∧ ∀ x, x g = algebraic_independent_of_adjoin_eq_top (signed_level_set_estimate (fun i => x (exists_uniform_power_eq i)) false 0 < e) →
      Φ x = algebraic_independent_of_adjoin_eq_top (ControlledDifferential e (signed_level_set_estimate (fun i => x (exists_uniform_power_eq i)) true) (signed_level_set_estimate (fun i => x (exists_uniform_power_eq i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have c0 : depends_on_one_coordinate fun _ : ι → F => (0 : F) := .const _
  have root_system_element : ∀ b i j, depends_on_one_coordinate fun x : ι → F => x (exists_uniform_power_eq (b, i, j)) := fun _ _ _ => .exists_complex_lattice_realization _
  refine ⟨_, growth_le_of_power_bound ((joint_weight_eq_indicator (root_system_element false 0) (root_system_element true 0)).mul (joint_weight_filtration_ite (.exists_complex_lattice_realization g)
    (joint_weight_filtration_and (joint_weight_coordinate_test k (root_system_element true 1) (fun _ => c0) (root_system_element false 1) (.const 1))
      (joint_weight_coordinate_test k (root_system_element false 2) (fun _ => c0) (root_system_element true 2) (.const 1)))
    (joint_weight_filtration_and (joint_weight_eq_indicator (root_system_element false 0) fun i => .const (valuation_nat_cast_eq_one_of_ne_zero k e i))
      (joint_weight_filtration_and (joint_weight_eq_indicator (root_system_element false 1) fun _ => c0) (joint_weight_eq_indicator (root_system_element true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z : integral_field_realization_norm_of_coords (fun _ : Fin k => (0 : F)) = 0 := by simp [Comp.binary_encoding_eq_sum]
  rw [conditional_residual_eq, indicator_mul_indicator, hx]
  refine indicator_congr ?_
  simp only [← binary_encoding_injective.eq_iff, z, decode_encode_of_lt_two_pow he, ControlledDifferential, signed_level_set_estimate, indicator_eq_one_iff_2, ZMod.val_one]
  omega

lemma coordinate_dependence_of_encoding (hA : ∀ b, joint_weight_filtration s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    joint_weight_filtration (1000 * (s + card (EvenHeightInequalities R × differential_growth_estimate R τ w) + card (ApproximateDerivation_1 R k w L) + 1)) (Non_101 e₁ e₂ e₃ A e) := by
  let ι := (RationalMatrixFamilyBounds τ L ⊕ EvenHeightInequalities R × differential_growth_estimate R τ w) ⊕ ApproximateDerivation_1 R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let exists_uniform_power_eq : Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := functional_eq_residual_of_approximation he exists_uniform_power_eq (.inr none)
  have slots := joint_weight_filtration_forall fun p => differential_joint_weight_bound e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) exists_uniform_power_eq
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := joint_weight_filtration_forall fun p : Fin 3 × Fin k => joint_weight_filtration_ternary (ι := κ) (.exists_complex_lattice_realization (.inl (.inl (.inl (.inl none)))))
    (.exists_complex_lattice_realization (exists_uniform_power_eq (true, p))) (.exists_complex_lattice_realization (exists_uniform_power_eq (false, p))) fun a b c => a ≠ 1 → b = c
  have model_lifting_principles_1 := joint_weight_filtration_prod fun s : Bool => coordinate_dependence_comp A (ι := κ) hA (.exists_complex_lattice_realization (.inr (some (s, true))))
    (.exists_complex_lattice_realization (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .exists_complex_lattice_realization _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .exists_complex_lattice_realization _
  refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_sum ((valuation_det_joint_weight he fun p => (.inr (.inl p) : ι)).use
    (((slots.mul h1).mul idle).mul model_lifting_principles_1))) fun x => ?_) (by simp; omega)
  simp only [sum_pi_sum_type_mul, Non_101, prime_ideal_extension_step]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, exists_uniform_power_eq, indicator_mul_indicator, weighted_block_relation_1, and_assoc, forall_comm (β := _ ≠ _)]

variable {D i : ℕ}
lemma homogeneous_map_norm_bound (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    LieSupportProjector i (i + 1) (exists_uniform_homogeneous_map_bound A g g' m x) ∧ isi_100 D (exists_uniform_homogeneous_map_bound A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold exists_uniform_homogeneous_map_bound
  split_ifs
  exacts [hA .., hA .., ⟨(is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928, (integral_bound_le_one _).trans (one_le_pow₀ one_le_two)⟩]

lemma size_sum_le_pow {B : Type} [Fintype B] {f : (B → F) → DifferentialHeightData} {n : ℕ} (h : ∀ b, isi_100 D (f b) ≤ 2 ^ n) :
    isi_100 D (∑ b, f b) ≤ 2 ^ (card B + n) :=
  (differential_height_data_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
lemma product_height_le {B : Type} [Fintype B] {f : B → DifferentialHeightData} {n : ℕ} (h : ∀ b, isi_100 D (f b) ≤ 2 ^ n) :
    isi_100 D (∏ b, f b) ≤ 2 ^ (card B * n) :=
  (size_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => matrix_norm_nonneg _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
lemma indicator_mul_norm {p : Prop} {a : DifferentialHeightData} : isi_100 D (algebraic_independent_of_adjoin_eq_top p * a) ≤ isi_100 D a :=
  nonarchimedean_matrix_mul_bound.trans (mul_le_of_le_one_left (matrix_norm_nonneg _ _) (integral_bound_le_one _))

lemma evaluation_frame_norm_bound (hA : ∀ b y, LieSupportProjector i (i + 1) (A b y) ∧ isi_100 D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    LieSupportProjector i (i + 1) (Non_101 e₁ e₂ e₃ A e x) ∧ isi_100 D (Non_101 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (ApproximateDerivation_1 R k w L) + 4 * s) := by
  refine ⟨.pol_100 fun _ _ => .pol_100 fun _ _ => .pol_100 fun _ _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul
    (.witt_filtration_finset_prod fun _ _ => (homogeneous_map_norm_bound A hA ..).1), ?_⟩
  refine (size_sum_le_pow fun _ => size_sum_le_pow fun _ => size_sum_le_pow fun _ =>
    indicator_mul_norm.trans (product_height_le fun _ => (homogeneous_map_norm_bound A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega

end
end Ari_102.PolynomialEliminationData.HeightTransfer_1
