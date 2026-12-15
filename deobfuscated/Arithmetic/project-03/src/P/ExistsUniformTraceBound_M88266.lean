module

public import P.GenericPointDegreeComparison_M58773

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteFamilies_6
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def height_comparison (s a : ℕ) (f : (ι → F) → DifferentialHeightData) (g : (κ → F) → DifferentialHeightData) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → DifferentialHeightData) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ differential_data_joint_weight_filtration s L ∧
    (∀ x, is_admissible_scalar (L x)) ∧ (∀ k, depends_on_one_coordinate (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def differential_height_family_condition_1 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → DifferentialHeightData) : Prop :=
  height_comparison s a (fun x : ι ⊕ μ → F => algebraic_independent_of_adjoin_eq_top ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def exi_114 (f : (ι → F) → DifferentialHeightData) (g : (κ → F) → DifferentialHeightData) (x : ι ⊕ κ → F) : DifferentialHeightData :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def exists_uniform_card_bound (Q : Type) [Fintype Q] (f : (ι → F) → DifferentialHeightData) (x : Q × ι → F) : DifferentialHeightData := ∏ q, f fun i => x (q, i)

lemma depends_on_one_coordinate_comp_1 {f : (κ → F) → F} (hf : depends_on_one_coordinate f) {r : (ι → F) → κ → F} (hr : ∀ k, depends_on_one_coordinate (r · k)) :
    depends_on_one_coordinate fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace height_comparison
variable {f f' : (ι → F) → DifferentialHeightData} {g : (κ → F) → DifferentialHeightData} {g' : (κ' → F) → DifferentialHeightData}

lemma mono (H : height_comparison s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : height_comparison s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, growth_le_of_power_bound p h1, o⟩

lemma congr (H : height_comparison s a f g) (e : ∀ x, f' x = f x) : height_comparison s a f' g := by rwa [funext e]

lemma reindex_bounded_family [IsEmpty κ] (H : differential_data_joint_weight_filtration s f) (hf : ∀ x, is_admissible_scalar (f x)) (hg : ∀ y, g y = 1) : height_comparison s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, joint_weight_filtration_reindex H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : height_comparison s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, depends_on_one_coordinate (ρ · i)) :
    height_comparison s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, depends_on_one_coordinate fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).exists_polynomial_lift_with_support Sum.inl, .exists_complex_lattice_realization _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => depends_on_one_coordinate_comp_1 (l k) hl, fun x => e _⟩

lemma target (H : height_comparison s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, depends_on_one_coordinate (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    height_comparison s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => depends_on_one_coordinate_comp_1 (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : height_comparison s a f g) (H' : height_comparison s' a' f' g') :
    height_comparison (s + s') (a + a') (fun x => f x * f' x) (exi_114 g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', h_loc_10991, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (joint_weight_filtration_reindex p (Sum.map id .inl)).mul (joint_weight_filtration_reindex p' (Sum.map id .inr)),
    fun _ => (sg _).mul (h_loc_10991 _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).exists_polynomial_lift_with_support _, (l' k).exists_polynomial_lift_with_support _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [sum_pi_sum_type_mul]
  simp only [e x, e' x, sum_mul_sum, e1, e2, exi_114, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma pol_100 [Fintype μ] {f : (ι ⊕ μ → F) → DifferentialHeightData} (H : height_comparison s a f g) :
    height_comparison s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    joint_weight_filtration_reindex p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).exists_polynomial_lift_with_support _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [sum_pi_sum_type_mul]
  simp only [e1, e]

lemma witt_filtration_finset_prod (Q : Type) [Fintype Q] (H : height_comparison s a f g) : height_comparison (card Q * s) (card Q * a) (exists_uniform_card_bound Q f) (exists_uniform_card_bound Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, joint_weight_filtration_prod fun q : Q => joint_weight_filtration_reindex p (Sum.map (q, ·) (q, ·)),
    fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => sg _, fun k => (l k.2).exists_polynomial_lift_with_support _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [exists_uniform_card_bound, e, e1, ← prod_mul_distrib, ← sum_pi_prod_eq_prod_sum, ← sum_curry_eq_sum]

lemma product_joint_complexity_bound (T : ℕ) (H : height_comparison s a f g) :
    joint_complexity_bound s 0 a (fun x : modular_matrix_space T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, differential_height_family_condition.exists_column_choice_for_det_product p, fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sum_pi_prod_eq_prod_sum]

lemma constant_coeff_eq_algebra_map (H : height_comparison s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, depends_on_one_coordinate (ρ · i)) :
    height_comparison (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : depends_on_one_coordinate fun x : ι' ⊕ Unit → F => x (.inr ()) := .exists_complex_lattice_realization _
  have Z : height_comparison 1 0 (fun x : ι' ⊕ Unit → F => algebraic_independent_of_adjoin_eq_top (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    reindex_bounded_family (joint_weight_filtration_ternary v v v fun a _ _ => a = 0) (fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).pol_100.target (fun y k => y (.inr k)) (fun _ => .exists_complex_lattice_realization _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sum_indicator_eq_mul]

lemma indep_pair_reassoc {h_arg_14523 : Type} {g'' : (h_arg_14523 → F) → DifferentialHeightData} (H : height_comparison s a f (exi_114 g (exi_114 g' g''))) :
    height_comparison s a f (exi_114 (exi_114 g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .exists_complex_lattice_realization _) fun _ => (mul_assoc ..).symm

lemma bound_of_adjoint_spectral_condition {r : ℕ} (H : height_comparison s a f (exi_114 g (exists_uniform_card_bound (Fin r) g))) : height_comparison s a f (exists_uniform_card_bound (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .exists_complex_lattice_realization _) fun y => by
    simp only [exi_114, exists_uniform_card_bound, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end height_comparison

lemma differential_height_family_condition_1.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → DifferentialHeightData} {g : (κ → F) → DifferentialHeightData} {g' : (κ' → F) → DifferentialHeightData}
    (H : differential_height_family_condition_1 s a φ g) (H' : height_comparison s' a' f g') :
    height_comparison (s + s') (card μ + (a + a')) (fun x => f (φ x)) (exi_114 g g') :=
  (height_comparison.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .exists_complex_lattice_realization _)).pol_100.congr
    fun x => (sum_indicator_eq_mul (φ x) f).symm

end
end Ari_102.PolynomialEliminationData.FiniteFamilies_6
