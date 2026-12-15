import P.AlgebraicRelationOfCofiniteSpecializat_M87200

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K
open Finset AckermannBounds_1 Matrix P
attribute [local irreducible] exists_uniform_valuation_bound_of_is_algebraic

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, ContainsSpecialLinear_1 x → exists_uniform_valuation_bound_of_is_algebraic^[99] x ≤ F x
  exi_138 : ContainsSpecialLinear_1 R
def is_term_fintype_sum (m : ℕ) {R : ℕ} (b : ContainsSpecialLinear_1 R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (iterate_le_succ_level (exists_rescaled_parameter_bounds b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def coordinate_row_pairing {R : ℕ} (b : ContainsSpecialLinear_1 R) : Sc := is_term_fintype_sum 2 b
def product_coordinate_model_of_automorphic_norm {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R : ℕ} (b : ContainsSpecialLinear_1 R) : Sc := ⟨F, R, g.mono, fun x b => ((special_linear_small_rank b).trans (le_expanded_bound_of_level_le 8 _)).trans (g.le x), b⟩
namespace Sc
variable (s : Sc) {i j : ℕ}
def arithmetic_function_family_of_intertwining (j : ℕ) : ℕ := s.F^[j] s.R
theorem resolution_step_of_smooth (j : ℕ) : s.arithmetic_function_family_of_intertwining (j + 1) = s.F (s.arithmetic_function_family_of_intertwining j) := Function.iterate_succ_apply' _ _ _
theorem definable_vector_combination (j : ℕ) : ContainsSpecialLinear_1 (s.arithmetic_function_family_of_intertwining j) := j.rec s.exi_138 fun j b => b.trans (((le_iterate_bounded_step _ _).trans (s.le _ b)).trans (s.resolution_step_of_smooth j).ge)
theorem optional_place_transition (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : exists_uniform_valuation_bound_of_is_algebraic^[k] (s.arithmetic_function_family_of_intertwining j) ≤ s.arithmetic_function_family_of_intertwining (j + 1) :=
  (iterate_le_iterate_of_le h _).trans ((s.le _ (s.definable_vector_combination j)).trans (s.resolution_step_of_smooth j).ge)
theorem up (h : i ≤ j := by omega) : s.arithmetic_function_family_of_intertwining i ≤ s.arithmetic_function_family_of_intertwining j := monotone_nat_of_le_succ (s.optional_place_transition · 0) h
end Sc
theorem generated_subring_le {F : ℕ → ℕ} (g : GradedFractionGenerators F) {j n : ℕ} (h : j ≤ 9 * n) (R : ℕ) : A j R ≤ F^[n] R :=
  (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R).trans ((congrFun (Function.iterate_mul _ 9 n) R).trans_le
    (g.mono.le_iterate_of_le g.le n R))

class ScaleDominates (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.arithmetic_function_family_of_intertwining j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem o097893 (s : Sc) (n k : ℕ) {j : ℕ} [h : ScaleDominates s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.arithmetic_function_family_of_intertwining k := h.le.trans (s.up l)
namespace ScaleDominates
class IsTrue (b : Bool) : Prop where h : b = true
instance : IsTrue (no_index true) := ⟨rfl⟩
instance (priority := 10) bounded_projection_nat_cast [h : IsTrue (Nat.ble n 65536)] : ScaleDominates s (no_index (OfNat.ofNat n)) 0 := ⟨exists_rescaled_parameter_bounds s.exi_138 (Nat.le_of_ble_eq_true h.h)⟩
instance arithmetic_function_family_of_intertwining : ScaleDominates s (s.arithmetic_function_family_of_intertwining j) j := ⟨le_rfl⟩
instance scale_dominates_row_pairing {R : ℕ} {b : ContainsSpecialLinear_1 R} : ScaleDominates (coordinate_row_pairing b) R 0 := ⟨le_rfl⟩
instance scale_dominates_matrix_bound {F R} {g : GradedFractionGenerators F} {b : ContainsSpecialLinear_1 R} : ScaleDominates (product_coordinate_model_of_automorphic_norm g b) R 0 := ⟨le_rfl⟩
instance scale_dominates_finite_sum {R : ℕ} {b : ContainsSpecialLinear_1 R} : ScaleDominates (is_term_fintype_sum k b) R 0 := ⟨le_rfl⟩
section
variable [a : ScaleDominates s m i] [b : ScaleDominates s n j]
instance mul : ScaleDominates s (m * n) (max i j + 1) := ⟨(mat_101 (o097893 s m _) (o097893 s n _)).trans (s.optional_place_transition _ 1)⟩
instance add : ScaleDominates s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [o097893 s m (max i j), o097893 s n (max i j)]) ((reduced_gram_coordinate_bound _).trans (s.optional_place_transition _ 1))⟩
instance pow : ScaleDominates s (m ^ n) (max i j + 1) := ⟨(pow_le_span_bounded_monomials ((o097893 s m _).trans (Nat.le_add_right _ _)) ((o097893 s n _).trans (Nat.le_add_right _ _))).trans
  (s.optional_place_transition _ 1)⟩
instance homogeneous_relation_matrix : ScaleDominates s (max m n) (max i j) := ⟨max_le (o097893 s m _) (o097893 s n _)⟩
omit b
instance factorial_mem_prime_of_log_norm_bound : ScaleDominates s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (is_unit_factorial_of_le_1 _)).trans (s.optional_place_transition _ 1)⟩
instance fg_adjoin_and_is_transcendence_basis : ScaleDominates s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance hol_100 : ScaleDominates s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance mem_adjoin_iff_exists_preimage : ScaleDominates s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : ScaleDominates s x.1 i := ⟨x.2.le.trans a.le⟩
theorem symplectic_similitude_restriction {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : ScaleDominates s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : ScaleDominates s (Fintype.card (Fin m)) i := symplectic_similitude_restriction (Fintype.card_fin m)
end
instance exists_adjoin_coeffs_of_valuation_cover {_ : Fintype Unit} : ScaleDominates s (Fintype.card Unit) 0 := symplectic_similitude_restriction (a := ⟨exists_rescaled_parameter_bounds s.exi_138⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : ScaleDominates s (Fintype.card Empty) 0 := symplectic_similitude_restriction (a := ⟨exists_rescaled_parameter_bounds s.exi_138⟩) Fintype.card_empty
instance scale_dominates_bool_card {_ : Fintype Bool} : ScaleDominates s (Fintype.card Bool) 0 := symplectic_similitude_restriction (a := ⟨exists_rescaled_parameter_bounds s.exi_138⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : ScaleDominates s (Fintype.card σ) i] [ScaleDominates s (Fintype.card τ) j]
instance prod_map_permuted_ratio {_ : Fintype (σ × τ)} : ScaleDominates s (Fintype.card (σ × τ)) (max i j + 1) := symplectic_similitude_restriction (Fintype.card_prod σ τ)
instance cont_diff_at_smul_fderiv_apply {_ : Fintype (σ ⊕ τ)} : ScaleDominates s (Fintype.card (σ ⊕ τ)) (max i j + 1) := symplectic_similitude_restriction (Fintype.card_sum (α := σ) (β := τ))
instance fif_100 {_ : Fintype (τ → σ)} : ScaleDominates s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact symplectic_similitude_restriction Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : ScaleDominates s (Fintype.card (Option σ)) (max i 0 + 1) := symplectic_similitude_restriction (a := add (b := ⟨exists_rescaled_parameter_bounds s.exi_138⟩)) Fintype.card_option
instance scale_dominates_subtype_card {p : σ → Prop} {_ : Fintype {x // p x}} : ScaleDominates s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) exists_local_analytic_test (t : Finset σ) : ScaleDominates s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance ceil_div_identities : ScaleDominates s (smooth_transition_chain_rule K K) 0 := ⟨exists_rescaled_parameter_bounds s.exi_138 (k := 1)⟩
instance product_space_complexity_bound : ScaleDominates s (smooth_transition_chain_rule ℝ ℂ) 0 := ⟨exists_rescaled_parameter_bounds s.exi_138 (k := 2)⟩
instance scale_dominates_unit : ScaleDominates s (smooth_transition_chain_rule K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] [ScaleDominates s (smooth_transition_chain_rule K α) i] [ScaleDominates s (smooth_transition_chain_rule K β) j] {_ : Fintype σ} {_ : Fintype τ} [ScaleDominates s (Fintype.card σ) k]
  [ScaleDominates s (Fintype.card τ) l]
instance continuous_on_augmented_eval : ScaleDominates s (smooth_transition_chain_rule K (α × β)) (max i j + 1) := symplectic_similitude_restriction (m := smooth_transition_chain_rule K α + smooth_transition_chain_rule K β) Fintype.card_sum
instance dimension_le_of_card_le : ScaleDominates s (smooth_transition_chain_rule K (σ → α)) (max k i + 1) := symplectic_similitude_restriction (m := Fintype.card σ * smooth_transition_chain_rule K α) (Fintype.card_prod _ _)
instance convex_coordinate_chart_mono : ScaleDominates s (smooth_transition_chain_rule K (Matrix σ τ α)) (max k (max l i + 1) + 1) := dimension_le_of_card_le (α := τ → α)
end ScaleDominates

variable [Field K] [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] [WeightedAutomorphyFactor K γ] [WeightedAutomorphyFactor K E]
class BoundedProjectionData (K : Type) [Field K] (s : Sc) {β : Type} [WeightedAutomorphyFactor K β] (b : β) (j : outParam ℕ) : Prop where al : dependent_automorphy_entries K (s.arithmetic_function_family_of_intertwining j) b
class PadicComplexValuation (K : Type) [Field K] (s : Sc) {α β : Type} [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] (f : α → β) (j : outParam ℕ) : Prop where
  c : smooth_transition_chain_rule K α ≤ s.arithmetic_function_family_of_intertwining j
  h : GeneratedDegreeBound K (s.arithmetic_function_family_of_intertwining j) f
class MapComplexityBound (K : Type) [Field K] (s : Sc) {α β : Type} [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] (f : α → β) (j : outParam ℕ) : Prop where p : PadicComplexValuation K s f j
variable (K β) in
class ParameterIdentities [AddCommGroup β] : Prop where add : ∀ x y : β, WeightedAutomorphyFactor.e (K := K) (x + y) = WeightedAutomorphyFactor.e x + WeightedAutomorphyFactor.e y
variable (K E) in
class BoundedProductRing [CommRing E] : Prop extends ParameterIdentities K E where
  prod : ∀ {α ι : Type} [WeightedAutomorphyFactor K α] {R : ℕ}, ContainsSpecialLinear_1 R → smooth_transition_chain_rule K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, GeneratedDegreeBound K R (f i)) →
    GeneratedDegreeBound K (exists_uniform_valuation_bound_of_is_algebraic^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, ContainsSpecialLinear_1 R → is_dependent_over_set R z → dependent_automorphy_entries K (exists_uniform_valuation_bound_of_is_algebraic^[8] R) z
  la : ∀ {R : ℕ} {z : E}, ContainsSpecialLinear_1 R → dependent_automorphy_entries K R z → is_dependent_over_set (exists_uniform_valuation_bound_of_is_algebraic^[8] R) z
instance : BoundedProductRing K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (witt_filtration_finset_prod n c h) (iterate_le_iterate_of_le (by omega) _)
  al _ h _ := is_dependent_over_set_mono_1 h (le_iterate_bounded_step _ _)
  la _ h := is_dependent_over_set_mono_1 (h ()) (le_iterate_bounded_step _ _)
instance : BoundedProductRing ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := generated_degree_bound_prod_1 b n
  al b := valuation_condition_of_dependence b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (dependent_add_1 (R := exists_uniform_valuation_bound_of_is_algebraic^[4] R) (is_dependent_over_set_mono_1 (dependent_map Complex.ofRealHom (h (0 : Fin 2))) (le_iterate_bounded_step 4 R))
    (dependent_mul (dependent_map Complex.ofRealHom (h (1 : Fin 2))) (dependent_of_quartic_eq_one b 1 (by omega) (by simp)) (exists_rescaled_parameter_bounds b)) ((exists_rescaled_parameter_bounds b).trans (le_iterate_bounded_step 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : ParameterIdentities K α] [v : ParameterIdentities K β] [Fintype σ] [Fintype τ]
instance : ParameterIdentities K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : ParameterIdentities K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : ParameterIdentities K (Matrix σ τ α) := inferInstanceAs (ParameterIdentities K (σ → τ → α))
instance BoundedProjectionData.exists_bounded_local_ideal_expansion : BoundedProjectionData K s (0 : β) 0 := ⟨fun j => (congrFun (AddMonoidHom.mk' _ v.add).map_zero j).symm ▸ zero_is_dependent (exists_rescaled_parameter_bounds s.exi_138)⟩
end
namespace BoundedProjectionData
theorem up {b : β} (h : BoundedProjectionData K s b i) (l : i ≤ j := by omega) : dependent_automorphy_entries K (s.arithmetic_function_family_of_intertwining j) b := fun x => is_dependent_over_set_mono_1 (h.al x) (s.up l)
instance mk' {a : α} {b : β} [h : BoundedProjectionData K s a i] [h' : BoundedProjectionData K s b j] : BoundedProjectionData K s (a, b) (max i j) := ⟨Sum.rec h.up h'.up⟩
instance (priority := 100) cont_diff_at_complex_linear_apply [Fintype σ] {b : σ → β} {x : σ} [h : BoundedProjectionData K s b i] : BoundedProjectionData K s (b x) i := ⟨fun y => h.al (x, y)⟩
instance (priority := 100) row [Fintype σ] [Fintype τ] {b : Matrix σ τ β} {x : σ} [h : BoundedProjectionData K s b i] : BoundedProjectionData K s (b x : τ → β) i :=
  ⟨fun y => h.al (x, y)⟩
instance exi_104 [Field E] [r : BoundedProductRing K E] {z : E} [h : BoundedProjectionData K s z i] : BoundedProjectionData K s z⁻¹ (i + 1) :=
  ⟨fun y => is_dependent_over_set_mono_1 (r.al ((s.definable_vector_combination i).trans (le_iterate_bounded_step 8 _)) (dependent_inv (r.la (s.definable_vector_combination i) h.al)) y) (s.optional_place_transition i 16)⟩
variable [CommRing E] [r : BoundedProductRing K E]
theorem reindex_bounded_family {z : E} (h : is_dependent_over_set (s.arithmetic_function_family_of_intertwining i) z) : BoundedProjectionData K s z (i + 1) := ⟨fun y => is_dependent_over_set_mono_1 (r.al (s.definable_vector_combination i) h y) (s.optional_place_transition i 8)⟩
instance int {c : ℤ} [h : ScaleDominates s c.natAbs i] : BoundedProjectionData K s (c : E) (i + 1) := reindex_bounded_family (exists_int_eq_coordinate ((Int.natCast_natAbs c).ge.trans (Int.ofNat_le.2 h.le)) (exists_rescaled_parameter_bounds (s.definable_vector_combination i)))
instance linear_differential_operator_identity [h : ScaleDominates s n i] : BoundedProjectionData K s (n : E) (i + 1) := Int.cast_natCast (R := E) n ▸ int (c := n) (h := h)
instance tendsto_of_flat_valuation_transfer : BoundedProjectionData K s (1 : E) 1 := Nat.cast_one (R := E) ▸ linear_differential_operator_identity (h := ⟨exists_rescaled_parameter_bounds s.exi_138⟩)
instance bounded_projection_nat_cast [n.AtLeastTwo] [ScaleDominates.IsTrue (Nat.ble n 65536)] : BoundedProjectionData K s (no_index (OfNat.ofNat n) : E) 1 := linear_differential_operator_identity (h := .bounded_projection_nat_cast)
instance res_100 [WeightedAutomorphyFactor K ℂ] [BoundedProductRing K ℂ] : BoundedProjectionData K s Complex.I 1 := reindex_bounded_family (dependent_of_quartic_eq_one (s.definable_vector_combination 0) 1 (by omega) (by simp))
end BoundedProjectionData

end PolynomialMethods.K
