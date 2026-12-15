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
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → DifferentialHeightData) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    differential_data_joint_weight_filtration s L ∧ (∀ x, is_admissible_scalar (L x)) ∧ (∀ k, depends_on_one_coordinate (r · k)) ∧
    ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def differential_height_family_condition_1 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → DifferentialHeightData) : Prop :=
  height_comparison s a (fun x : ι ⊕ μ → F => algebraic_independent_of_adjoin_eq_top ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def exi_114 (f : (ι → F) → DifferentialHeightData) (g : (κ → F) → DifferentialHeightData) (x : ι ⊕ κ → F) : DifferentialHeightData :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def exists_uniform_card_bound (Q : Type) [Fintype Q] (f : (ι → F) → DifferentialHeightData) (x : Q × ι → F) : DifferentialHeightData := ∏ q, f fun i => x (q, i)

lemma depends_on_one_coordinate_comp_1 {f : (κ → F) → F} (hf : depends_on_one_coordinate f) {r : (ι → F) → κ → F} (hr : ∀ k, depends_on_one_coordinate (r · k)) :
    depends_on_one_coordinate fun x => f (r x) :=
  let ⟨k, φ, e⟩ := hf; let ⟨i, ψ, e'⟩ := (hr k).map φ; ⟨i, ψ, fun x => (e _).trans (e' x)⟩

namespace height_comparison
variable {f f' : (ι → F) → DifferentialHeightData} {g : (κ → F) → DifferentialHeightData} {g' : (κ' → F) → DifferentialHeightData}

lemma mono (H : height_comparison s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : height_comparison s' a' f g :=
  let ⟨A, i, L, r, hA, hL, R⟩ := H; ⟨A, i, L, r, hA.trans h2, growth_le_of_power_bound hL h1, R⟩

lemma congr (H : height_comparison s a f g) (e : ∀ x, f' x = f x) : height_comparison s a f' g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, h⟩ := H; ⟨A, i, L, r, hA, hL, hs, hr, fun x => (e x).trans (h x)⟩

lemma reindex_bounded_family [IsEmpty κ] (H : differential_data_joint_weight_filtration s f) (hf : ∀ x, is_admissible_scalar (f x)) (hg : ∀ y, g y = 1) : height_comparison s 0 f g := by
  refine ⟨Empty, inferInstance, fun x => f fun i => x (.inl i), fun _ => isEmptyElim, by simp,
    joint_weight_filtration_reindex H Sum.inl, fun _ => hf _, isEmptyElim, fun x => ?_⟩
  simp [hg]

lemma comp (H : height_comparison s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, depends_on_one_coordinate (ρ · i)) :
    height_comparison s a (fun x => f (ρ x)) g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  have hσ : ∀ j, depends_on_one_coordinate fun y : ι' ⊕ A → F => Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr) j := by
    rintro (i | b)
    exacts [(hρ i).exists_polynomial_lift_with_support _, .exists_complex_lattice_realization _]
  ⟨A, _, fun y => L (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)),
    fun y => r (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)), hA, joint_weight_filtration.comp hL hσ,
    fun _ => hs _, fun k => depends_on_one_coordinate_comp_1 (hr k) hσ, fun x => e (ρ x)⟩

lemma target (H : height_comparison s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, depends_on_one_coordinate (ρ · k))
    (e' : ∀ y, g y = g' (ρ y)) :
    height_comparison s a f g' :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  ⟨A, i, L, fun x => ρ (r x), hA, hL, hs, fun k => depends_on_one_coordinate_comp_1 (hρ k) hr,
    fun x => by simp [e, e']⟩

lemma mul (H : height_comparison s a f g) (H' : height_comparison s' a' f' g') :
    height_comparison (s + s') (a + a') (fun x => f x * f' x) (exi_114 g g') := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, fun y => L (y ∘ Sum.map id .inl) * L' (y ∘ Sum.map id .inr),
    fun y => Sum.elim (r (y ∘ Sum.map id .inl)) (r' (y ∘ Sum.map id .inr)),
    by simp; omega, joint_weight_filtration.mul (joint_weight_filtration_reindex hL _) (joint_weight_filtration_reindex hL' _),
    fun y => (hs _).mul (hs' _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(hr k).exists_polynomial_lift_with_support _, (hr' k).exists_polynomial_lift_with_support _]
  · dsimp only
    rw [e, e', sum_mul_sum, sum_pi_sum_type_mul]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [Sum.elim_comp_map, exi_114]
    ring

lemma pol_100 [Fintype μ] {f : (ι ⊕ μ → F) → DifferentialHeightData} (H : height_comparison s a f g) :
    height_comparison s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  have h (x : ι → F) b u : (fun j => Sum.elim x (Sum.elim b u) (Equiv.sumAssoc ι μ A j))
      = Sum.elim (Sum.elim x b) u := by
    funext j; rcases j with (_ | _) | _ <;> rfl
  refine ⟨μ ⊕ A, inferInstance, fun y => L fun j => y (Equiv.sumAssoc ι μ A j),
    fun y => r fun j => y (Equiv.sumAssoc ι μ A j), by simp; omega,
    joint_weight_filtration_reindex hL (Equiv.sumAssoc ι μ A), fun _ => hs _, fun k => (hr k).exists_polynomial_lift_with_support (Equiv.sumAssoc ι μ A),
    fun x => ?_⟩
  simp only [e, sum_pi_sum_type_mul, h]

lemma witt_filtration_finset_prod (Q : Type) [Fintype Q] (H : height_comparison s a f g) :
    height_comparison (card Q * s) (card Q * a) (exists_uniform_card_bound Q f) (exists_uniform_card_bound Q g) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨Q × A, inferInstance, fun y => ∏ q, L (y ∘ Sum.map (q, ·) (q, ·)),
    fun y p => r (y ∘ Sum.map (p.1, ·) (p.1, ·)) p.2,
    by simpa using Nat.mul_le_mul_left _ hA,
    joint_weight_filtration_prod fun q => joint_weight_filtration_reindex hL (Sum.map (q, ·) (q, ·)), fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => hs _,
    fun p => (hr p.2).exists_polynomial_lift_with_support (Sum.map (p.1, ·) (p.1, ·)), fun x => ?_⟩
  simp only [exists_uniform_card_bound, e, Sum.elim_comp_map, ← prod_mul_distrib]
  rw [← sum_pi_prod_eq_prod_sum, ← sum_curry_eq_sum]
  rfl

lemma product_joint_complexity_bound (T : ℕ) (H : height_comparison s a f g) :
    joint_complexity_bound s 0 a (fun x : modular_matrix_space T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, _, fun x => ∏ c, L (x c), r, hA, differential_height_family_condition.exists_column_choice_for_det_product hL, fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => hs _, hr,
    fun x => ?_⟩
  simp only [e, ← sum_pi_prod_eq_prod_sum, prod_mul_distrib]

lemma constant_coeff_eq_algebra_map (H : height_comparison s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, depends_on_one_coordinate (ρ · i)) :
    height_comparison (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : depends_on_one_coordinate fun y : ι' ⊕ Unit → F => y (.inr ()) := .exists_complex_lattice_realization _
  have Z : height_comparison 1 0 (fun y : ι' ⊕ Unit → F => algebraic_independent_of_adjoin_eq_top (y (.inr ()) = 0))
      fun _ : Empty → F => (1 : DifferentialHeightData) :=
    reindex_bounded_family (joint_weight_filtration_ternary v v v fun b _ _ => b = 0) (fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _) fun _ => rfl
  refine ((((Z.mul (H.comp ρ hρ)).pol_100).target (fun y k => y (.inr k)) (fun k => .exists_complex_lattice_realization _)
    fun y => by simp [exi_114]).mono le_rfl (by simp)).congr fun x => (sum_indicator_eq_mul (0 : Unit → F)
    fun b => f (ρ (Sum.elim x b))).symm.trans
    (sum_congr rfl fun b _ => ?_)
  rw [funext_iff, Unique.forall_iff]
  rfl

lemma indep_pair_reassoc {h_arg_14523 : Type} {g'' : (h_arg_14523 → F) → DifferentialHeightData} (H : height_comparison s a f (exi_114 g (exi_114 g' g''))) :
    height_comparison s a f (exi_114 (exi_114 g g') g'') :=
  H.target (fun y j => y (Equiv.sumAssoc κ κ' h_arg_14523 j)) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun y => by
    simp [exi_114, mul_assoc]

lemma bound_of_adjoint_spectral_condition {r : ℕ} (H : height_comparison s a f (exi_114 g (exists_uniform_card_bound (Fin r) g))) :
    height_comparison s a f (exists_uniform_card_bound (Fin (r + 1)) g) :=
  H.target (fun y p => y (if h : p.1 = 0 then .inl p.2 else .inr (p.1.pred h, p.2)))
    (fun _ => .exists_complex_lattice_realization _) fun y => by simp [exi_114, exists_uniform_card_bound, Fin.prod_univ_succ]
end height_comparison

lemma differential_height_family_condition_1.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → DifferentialHeightData} {g : (κ → F) → DifferentialHeightData}
    {g' : (κ' → F) → DifferentialHeightData} (H : differential_height_family_condition_1 s a φ g) (H' : height_comparison s' a' f g') :
    height_comparison (s + s') (card μ + (a + a')) (fun x => f (φ x)) (exi_114 g g') :=
  (height_comparison.pol_100 (height_comparison.mul H (H'.comp (fun x k => x (Sum.inr k)) fun k => .exists_complex_lattice_realization _))).congr
    fun x => (sum_indicator_eq_mul (φ x) f).symm

end
end Ari_102.PolynomialEliminationData.FiniteFamilies_6
