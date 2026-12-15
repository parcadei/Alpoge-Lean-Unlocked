import P.PadicComplexValuation_M67588

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.K
open Finset AckermannBounds_1 Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [WeightedAutomorphyFactor K α] [WeightedAutomorphyFactor K β] [WeightedAutomorphyFactor K γ] [WeightedAutomorphyFactor K δ] [WeightedAutomorphyFactor K E]

theorem exi_101 (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : MapComplexityBound K s f j] (l : j ≤ n := by first | decide | omega) : GeneratedDegreeBound K (s.arithmetic_function_family_of_intertwining n) f :=
  mono h.p.h (s.up l)
theorem exists_uniform_bound_of_small_sq_integral (s : Sc) (n : ℕ) {b : β} {j : ℕ} [h : MapComplexityBound K s (fun _ : Unit => b) j] (l : j ≤ n := by first | decide | omega) :
    dependent_automorphy_entries K (s.arithmetic_function_family_of_intertwining n) b := fun x =>
  let ⟨P, p, e⟩ := exi_101 s n (h := h) l x
  (congrArg _ ((e ()).trans ((congrArg _ (MvPolynomial.eq_C_of_isEmpty (σ := Empty) P)).trans (MvPolynomial.eval_C _)))).mpr (p.2 0)
instance MapComplexityBound.reindex_bounded_family {f : α → β} [h : PadicComplexValuation K s f i] : MapComplexityBound K s f i := ⟨h⟩
namespace PadicComplexValuation
theorem up {f : α → β} (h : PadicComplexValuation K s f i) (l : i ≤ j := by omega) : PadicComplexValuation K s f j := ⟨h.c.trans (s.up l), mono h.h (s.up l)⟩
theorem reindex_bounded_family {f : α → β} [ScaleDominates s (smooth_transition_chain_rule K α) i] {R : ℕ} (h : GeneratedDegreeBound K R f) [ScaleDominates s R j] : PadicComplexValuation K s f (max i j) := ⟨o097893 s _ _, mono h (o097893 s _ _)⟩
theorem mem_succ_of_bounded_iteration {f : α → β} (c : smooth_transition_chain_rule K α ≤ s.arithmetic_function_family_of_intertwining i) (h : GeneratedDegreeBound K (exists_uniform_valuation_bound_of_is_algebraic^[k] (s.arithmetic_function_family_of_intertwining i)) f) (l : k ≤ 99 := by omega) : PadicComplexValuation K s f (i + 1) :=
  ⟨c.trans s.up, mono h (s.optional_place_transition i k l)⟩
theorem symplectic_similitude_restriction {f g : α → β} (h : PadicComplexValuation K s f i) (e : ∀ a, g a = f a) : PadicComplexValuation K s g i := funext e ▸ h
theorem comp {g : β → γ} (h : PadicComplexValuation K s g i) (α : Type) [WeightedAutomorphyFactor K α] (f : α → β) (j : ℕ) [h' : MapComplexityBound K s f j] :
    PadicComplexValuation K s (fun a => g (f a)) (max i j + 1) := mem_succ_of_bounded_iteration h'.p.up.c (P.comp h'.p.up.c h.up.c (exists_rescaled_parameter_bounds (s.definable_vector_combination _)) h'.p.up.h h.up.h)
section
variable [Fintype σ] [Fintype τ]
local instance (priority := 20) wei_100 {f : α → σ → β} [ScaleDominates s (smooth_transition_chain_rule K α) i] [h : ∀ x, PadicComplexValuation K s (fun a => f a x) j] : PadicComplexValuation K s f (max i j) :=
  ⟨o097893 s _ _, fun y => (h y.1).up.h y.2⟩
instance (priority := 30) cont_diff_at_complex_linear_apply {f : α → σ → β} {x : σ} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => f a x) i := ⟨h.c, fun y => h.h (x, y)⟩
instance (priority := 30) row {f : α → Matrix σ τ β} {x : σ} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => (f a x : τ → β)) i :=
  ⟨h.c, fun y => h.h (x, y)⟩
theorem exists_uniform_residue_bound {f : α → Matrix σ τ β} (h : PadicComplexValuation K s f i) (x y) : PadicComplexValuation K s (fun a => f a x y) i := ⟨h.c, fun z => h.h (x, y, z)⟩
theorem exists_invertible_matrix_of_embeddings {f : α → Matrix σ τ β} (c : smooth_transition_chain_rule K α ≤ s.arithmetic_function_family_of_intertwining i) (h : ∀ x y, PadicComplexValuation K s (fun a => f a x y) i) : PadicComplexValuation K s f i :=
  ⟨c, fun y => (h y.1 y.2.1).h y.2.2⟩
local instance of' {f : α → σ → τ → β} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => Matrix.of (f a)) i := ⟨h.c, h.h⟩
instance trdeg_of_independent_coordinate_polynomials {f : α → Matrix σ τ β} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => (f a)ᵀ) i := exists_invertible_matrix_of_embeddings h.c fun x y => h.exists_uniform_residue_bound y x
instance padic_complex_valuation_submatrix {σ' τ' : Type} [Fintype σ'] [Fintype τ'] {f : α → Matrix σ τ β} {p : σ' → σ} {q : τ' → τ} [h : PadicComplexValuation K s f i] :
    PadicComplexValuation K s (fun a => (f a).submatrix p q) i := exists_invertible_matrix_of_embeddings h.c fun x y => h.exists_uniform_residue_bound (p x) (q y)
local instance power_series_map_of_derivations {f : α → σ → β} {p : τ → σ} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => f a ∘ p) i := ⟨h.c, fun y => h.h (p y.1, y.2)⟩
local instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : PadicComplexValuation K s f i] [h' : PadicComplexValuation K s g j] :
    PadicComplexValuation K s (fun a => Sum.elim (f a) (g a)) (max i j) :=
  ⟨h.up.c, fun | (.inl x, y) => h.up.h (x, y) | (.inr x, y) => h'.up.h (x, y)⟩
instance exists_map_of_cone_preserving {f : α → Matrix σ τ β} {g : β → γ} [h' : PadicComplexValuation K s g j] [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => (f a).map g) (max j i + 1) :=
  exists_invertible_matrix_of_embeddings h.up.c fun x y => h'.comp α (fun a => f a x y) i
end
instance exists_level_three_translate {f : α → β × γ} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => (f a).1) i := ⟨h.c, fun y => h.h (.inl y)⟩
instance snd {f : α → β × γ} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => (f a).2) i := ⟨h.c, fun y => h.h (.inr y)⟩
local instance mk' {f : α → β} {g : α → γ} [h : PadicComplexValuation K s f i] [h' : PadicComplexValuation K s g j] : PadicComplexValuation K s (fun a => (f a, g a)) (max i j) :=
  ⟨h.up.c, Sum.rec h.up.h h'.up.h⟩
local instance computable_ite {p : Prop} {_ : Decidable p} {f g : α → β} [h : PadicComplexValuation K s f i] [h' : PadicComplexValuation K s g j] :
    PadicComplexValuation K s (fun a => if p then f a else g a) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance (priority := 2000) id' [h : ScaleDominates s (smooth_transition_chain_rule K α) i] : PadicComplexValuation K s (fun a : α => a) i := ⟨h.le, generated_degree_bound_id (exists_rescaled_parameter_bounds (s.definable_vector_combination i))⟩
instance padic_complex_valuation_id [h : ScaleDominates s (smooth_transition_chain_rule K α) i] : PadicComplexValuation K s (id : α → α) i := id'
instance padic_complex_valuation_fst [h : ScaleDominates s (smooth_transition_chain_rule K (α × β)) i] : PadicComplexValuation K s (Prod.fst : α × β → α) i := exists_level_three_translate (h := id')
instance snd_padic_complex_valuation [h : ScaleDominates s (smooth_transition_chain_rule K (α × β)) i] : PadicComplexValuation K s (Prod.snd : α × β → β) i := snd (h := id')
instance (priority := 2000) const {b : β} [h : BoundedProjectionData K s b j] [ScaleDominates s (smooth_transition_chain_rule K α) i] : PadicComplexValuation K s (fun _ : α => b) (max i j) := ⟨o097893 s _ _, algebraic_relation_of_cofinite_specializations h.up⟩
theorem comp₂ {g : β → γ → δ} (h : PadicComplexValuation K s (fun p : β × γ => g p.1 p.2) i) (α : Type) [WeightedAutomorphyFactor K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : MapComplexityBound K s f j] [v : MapComplexityBound K s f' k] : PadicComplexValuation K s (fun a => g (f a) (f' a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨mk' (h := u.p) (h' := v.p)⟩)
section
variable [AddCommGroup β] [v : ParameterIdentities K β] {f g : α → β}
theorem sum' {t : Finset ι} {f : ι → α → β} (c : smooth_transition_chain_rule K α ≤ s.arithmetic_function_family_of_intertwining i) (u : t.card ≤ s.arithmetic_function_family_of_intertwining i) (h : ∀ x ∈ t, PadicComplexValuation K s (f x) i) :
    PadicComplexValuation K s (fun a => ∑ x ∈ t, f x a) (i + 1) := mem_succ_of_bounded_iteration c (of_fn_eq_sub_leading_term fun y => by
  simpa only [← Finset.sum_apply, ← fun a => show WeightedAutomorphyFactor.e _ = ∑ x ∈ t, WeightedAutomorphyFactor.e (f x a) from map_sum (AddMonoidHom.mk' _ v.add) _ t] using
    P.pol_100 u fun x m => co (h x m).h y)
local instance pol_100 {t : Finset ι} {f : α → ι → β} [ScaleDominates s (smooth_transition_chain_rule K α) i] [ScaleDominates s t.card k] [h : ∀ x, PadicComplexValuation K s (fun a => f a x) j] :
    PadicComplexValuation K s (fun a => t.sum (f a)) (max i (max k j) + 1) := sum' (o097893 s _ _) (o097893 s _ _) fun x _ => (h x).up
variable [h : PadicComplexValuation K s f i] [h' : PadicComplexValuation K s g j]
local instance add : PadicComplexValuation K s (fun a => f a + g a) (max i j + 1) := (sum' (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (exists_rescaled_parameter_bounds (s.definable_vector_combination _) (k := 2))
  fun | true, _ => h.up | false, _ => h'.up).symplectic_similitude_restriction fun _ => by simp
omit h' in
local instance exi_106 : PadicComplexValuation K s (fun a => -f a) (i + 1) := mem_succ_of_bounded_iteration (k := 8) h.c (of_fn_eq_sub_leading_term fun y => (congrArg _ (funext fun a => (congrFun (map_neg (AddMonoidHom.mk' _ v.add) _) y).trans
  (by simp))).mpr (P.witt_filtration_finset_prod (t := univ) (f := fun b a => cond b (WeightedAutomorphyFactor.e (K := K) (f a) y) ((-1 : ℤ) : K)) h.c (exists_rescaled_parameter_bounds (s.definable_vector_combination i) (k := 2))
    fun | true, _ => co h.h y | false, _ => algebraic_relation_of_cofinite_specializations fun _ => exists_int_eq_coordinate (by simpa using exists_rescaled_parameter_bounds (s.definable_vector_combination i) (k := 1)) (exists_rescaled_parameter_bounds (s.definable_vector_combination i))))
local instance fg_adjoin_and_is_transcendence_basis : PadicComplexValuation K s (fun a => f a - g a) (max i (j + 1) + 1) := (add (g := fun a => -g a)).symplectic_similitude_restriction fun _ => sub_eq_add_neg _ _
end
variable [CommRing E] [r : BoundedProductRing K E]
theorem valuation_bound_finset_prod {t : Finset ι} {f : ι → α → E} (c : smooth_transition_chain_rule K α ≤ s.arithmetic_function_family_of_intertwining i) (u : t.card ≤ s.arithmetic_function_family_of_intertwining i) (h : ∀ x ∈ t, PadicComplexValuation K s (f x) i) :
    PadicComplexValuation K s (fun a => ∏ x ∈ t, f x a) (i + 1) := mem_succ_of_bounded_iteration c (r.prod (s.definable_vector_combination i) c u fun x m => (h x m).h)
instance witt_filtration_finset_prod {t : Finset ι} {f : α → ι → E} [ScaleDominates s (smooth_transition_chain_rule K α) i] [ScaleDominates s t.card k] [h : ∀ x, PadicComplexValuation K s (fun a => f a x) j] :
    PadicComplexValuation K s (fun a => t.prod (f a)) (max i (max k j) + 1) := valuation_bound_finset_prod (o097893 s _ _) (o097893 s _ _) fun x _ => (h x).up
instance mul {f g : α → E} [h : PadicComplexValuation K s f i] [h' : PadicComplexValuation K s g j] : PadicComplexValuation K s (fun a => f a * g a) (max i j + 1) :=
  (valuation_bound_finset_prod (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (exists_rescaled_parameter_bounds (s.definable_vector_combination _) (k := 2)) fun | true, _ => h.up | false, _ => h'.up).symplectic_similitude_restriction
    fun _ => by simp
instance pow {f : α → E} [h : PadicComplexValuation K s f i] [ScaleDominates s n j] : PadicComplexValuation K s (fun a => f a ^ n) (max i j + 1) :=
  (valuation_bound_finset_prod (t := range n) (f := fun _ => f) h.up.c (o097893 s _ _) fun _ _ => h.up).symplectic_similitude_restriction fun _ => by simp
instance hol_100 {E : Type} [WeightedAutomorphyFactor K E] [Field E] [BoundedProductRing K E] {f : α → E} {c : E} [BoundedProjectionData K s c j] [h : PadicComplexValuation K s f i] :
    PadicComplexValuation K s (fun a => f a / c) (max i (max i (j + 1)) + 1) :=
  have : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨h.c⟩
  mul.symplectic_similitude_restriction fun _ => div_eq_mul_inv _ _
section
variable [Fintype σ] [Fintype τ] [Fintype υ] [ScaleDominates s (Fintype.card τ) k]
local instance dot_singleton_coordinate {f g : α → τ → E} [h : PadicComplexValuation K s f i] [PadicComplexValuation K s g j] : PadicComplexValuation K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) :=
  sum' h.up.c (o097893 s (Fintype.card τ) _) fun _ _ => mul.up
local instance aeval_preserves_congruence {f : α → Matrix σ τ E} {g : α → τ → E} [h : PadicComplexValuation K s f i] [PadicComplexValuation K s g j] :
    PadicComplexValuation K s (fun a => f a *ᵥ g a) (max k (max i j + 1) + 1) := ⟨h.up.c, fun y => (dot_singleton_coordinate (h := row (h := h))).h y.2⟩
local instance homogeneous_eval_ne_zero_and_place {f : α → τ → E} {g : α → Matrix τ σ E} [h : PadicComplexValuation K s f i] [PadicComplexValuation K s g j] :
    PadicComplexValuation K s (fun a => f a ᵥ* g a) (max k (max j i + 1) + 1) := aeval_preserves_congruence.symplectic_similitude_restriction fun _ => (mulVec_transpose _ _).symm
instance local_number_field_estimate {f : α → Matrix σ τ E} {g : α → Matrix τ υ E} [h : PadicComplexValuation K s f i] [h' : PadicComplexValuation K s g j] :
    PadicComplexValuation K s (fun a => f a * g a) (max k (max i j + 1) + 1) := exists_invertible_matrix_of_embeddings h.up.c fun x y => dot_singleton_coordinate (f := fun a => f a x) (g := fun a => (g a)ᵀ y)
instance fraction_field_evaluation {f : α → Matrix τ τ E} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => (f a).trace) (max k i + 1) :=
  sum' h.up.c (o097893 s (Fintype.card τ) _) fun _ _ => (cont_diff_at_complex_linear_apply (h := row (h := h))).up
variable [DecidableEq τ]
instance padic_valuation_matrix_mul {f g : α → Matrix τ τ E} [PadicComplexValuation K s f i] [PadicComplexValuation K s g j] :
    PadicComplexValuation K s (fun a => @HMul.hMul _ _ _ instHMul (f a) (g a)) (max k (max i j + 1) + 1) := local_number_field_estimate
instance sq_le_sum_norm_pow_sq {f : α → Matrix τ τ E} [PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => f a ^ 2) (max k (max i i + 1) + 1) := local_number_field_estimate.symplectic_similitude_restriction fun _ => pow_two _
instance mem_of_coordinate_extension {f : α → Matrix τ τ E} [PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => f a ^ 3) (max k (max i (max k (max i i + 1) + 1) + 1) + 1) :=
  local_number_field_estimate.symplectic_similitude_restriction fun _ => pow_three _
instance det {f : α → Matrix τ τ E} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => (f a).det) (max k i + 3) :=
  have : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨h.c⟩
  (sum' h.up.c (Fintype.card_perm.trans_le (o097893 s _ _)) fun p _ =>
    have : ScaleDominates s (Equiv.Perm.sign p : ℤ).natAbs 0 := ⟨(Int.units_natAbs _).trans_le (exists_rescaled_parameter_bounds s.exi_138)⟩
    mul.up).symplectic_similitude_restriction fun _ => det_apply' _
omit [ScaleDominates s (Fintype.card τ) k]
local instance coefficient_bound_of_algebraic_independence {f : α → τ → E} [h : PadicComplexValuation K s f i] : PadicComplexValuation K s (fun a => diagonal (f a)) i :=
  have : ScaleDominates s (smooth_transition_chain_rule K α) i := ⟨h.c⟩
  exists_invertible_matrix_of_embeddings h.c fun _ _ => computable_ite.up
instance _root_.PolynomialMethods.K.BoundedProjectionData.matrix_map_one : BoundedProjectionData K s (1 : Matrix τ τ E) 1 := ⟨fun y => by
  change is_dependent_over_set _ (WeightedAutomorphyFactor.e (if y.1 = y.2.1 then (1 : E) else 0) y.2.2)
  split_ifs; exacts [BoundedProjectionData.tendsto_of_flat_valuation_transfer.al _, BoundedProjectionData.exists_bounded_local_ideal_expansion.up (by omega) _]⟩
instance _root_.PolynomialMethods.K.BoundedProjectionData.real_bound_of_theta_relations {x : τ} : BoundedProjectionData K s (Pi.single x 1 : τ → E) 1 :=
  (funext fun _ => one_eq_pi_single : (1 : Matrix τ τ E) x = Pi.single x 1) ▸ BoundedProjectionData.row (h := BoundedProjectionData.matrix_map_one)
end
end PadicComplexValuation
variable (K E β) in
class RelativelyClosedPullbackField [SMul E β] : Prop where
  h : ∀ {α : Type} [WeightedAutomorphyFactor K α] {s i} {f : α → E} {g : α → β}, PadicComplexValuation K s f i → PadicComplexValuation K s g i → PadicComplexValuation K s (fun a => f a • g a) (i + 1)
section
variable [SMul E β] [SMul E γ] [u : RelativelyClosedPullbackField K β E] [v : RelativelyClosedPullbackField K γ E] [Fintype σ] [Fintype τ]
instance : RelativelyClosedPullbackField K (σ → β) E := ⟨fun h h' => ⟨h.up.c, fun y => (u.h h (.cont_diff_at_complex_linear_apply (h := h'))).h y.2⟩⟩
instance : RelativelyClosedPullbackField K (Matrix σ τ β) E := inferInstanceAs (RelativelyClosedPullbackField K (σ → τ → β) E)
instance : RelativelyClosedPullbackField K (β × γ) E := ⟨fun h h' => ⟨h.up.c, Sum.rec (u.h h (.exists_level_three_translate (h := h'))).h (v.h h (.snd (h := h'))).h⟩⟩
local instance PadicComplexValuation.smul {f : α → E} {g : α → β} [h : PadicComplexValuation K s f i] [h' : PadicComplexValuation K s g j] : PadicComplexValuation K s (fun a => f a • g a) (max i j + 1) := u.h h.up h'.up
end
instance [CommRing E] [BoundedProductRing K E] : RelativelyClosedPullbackField K E E := ⟨fun h h' => (PadicComplexValuation.mul (h := h) (h' := h')).up⟩

namespace MapComplexityBound
variable [Fintype σ] [Fintype τ]
instance (priority := 20) wei_100 {f : α → σ → β} [ScaleDominates s (smooth_transition_chain_rule K α) i] [h : ∀ x, MapComplexityBound K s (fun a => f a x) j] : MapComplexityBound K s f (max i j) :=
  ⟨.wei_100 (h := fun x => (h x).p)⟩
instance (priority := 20) mk' {f : α → β} {g : α → γ} [h : MapComplexityBound K s f i] [h' : MapComplexityBound K s g j] : MapComplexityBound K s (fun a => (f a, g a)) (max i j) :=
  ⟨.mk' (h := h.p) (h' := h'.p)⟩
instance of' {f : α → σ → τ → β} [h : MapComplexityBound K s f i] : PadicComplexValuation K s (fun a => Matrix.of (f a)) i := .of' (h := h.p)
instance power_series_map_of_derivations {f : α → σ → β} {p : τ → σ} [h : MapComplexityBound K s f i] : PadicComplexValuation K s (fun a => f a ∘ p) i := .power_series_map_of_derivations (h := h.p)
instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : MapComplexityBound K s f i] [h' : MapComplexityBound K s g j] :
    PadicComplexValuation K s (fun a => Sum.elim (f a) (g a)) (max i j) := .elim (h := h.p) (h' := h'.p)
section
variable {f g : α → β} [h : MapComplexityBound K s f i] [h' : MapComplexityBound K s g j]
instance computable_ite {p : Prop} {_ : Decidable p} : PadicComplexValuation K s (fun a => if p then f a else g a) (max i j) := .computable_ite (h := h.p) (h' := h'.p)
instance smul [SMul E β] [RelativelyClosedPullbackField K β E] {c : α → E} [PadicComplexValuation K s c k] : PadicComplexValuation K s (fun a => c a • g a) (max k j + 1) := .smul (h' := h'.p)
variable [AddCommGroup β] [ParameterIdentities K β]
instance add : PadicComplexValuation K s (fun a => f a + g a) (max i j + 1) := .add (h := h.p) (h' := h'.p)
instance fg_adjoin_and_is_transcendence_basis : PadicComplexValuation K s (fun a => f a - g a) (max i (j + 1) + 1) := .fg_adjoin_and_is_transcendence_basis (h := h.p) (h' := h'.p)
instance exi_106 : PadicComplexValuation K s (fun a => -f a) (i + 1) := .exi_106 (h := h.p)
instance pol_100 {t : Finset ι} {f : α → ι → β} [ScaleDominates s (smooth_transition_chain_rule K α) i] [ScaleDominates s t.card k] [h : ∀ x, MapComplexityBound K s (fun a => f a x) j] :
    PadicComplexValuation K s (fun a => t.sum (f a)) (max i (max k j) + 1) := .pol_100 (h := fun x => (h x).p)
end
variable [CommRing E] [BoundedProductRing K E] {f g : α → τ → E} [h : MapComplexityBound K s f i] [h' : MapComplexityBound K s g j]
instance coefficient_bound_of_algebraic_independence [DecidableEq τ] : PadicComplexValuation K s (fun a => diagonal (f a)) i := .coefficient_bound_of_algebraic_independence (h := h.p)
variable [ScaleDominates s (Fintype.card τ) k]
instance dot_singleton_coordinate : PadicComplexValuation K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) := have := h'.p; .dot_singleton_coordinate (h := h.p)
instance aeval_preserves_congruence {M : α → Matrix σ τ E} [PadicComplexValuation K s M l] : PadicComplexValuation K s (fun a => M a *ᵥ g a) (max k (max l j + 1) + 1) := have := h'.p; .aeval_preserves_congruence
instance homogeneous_eval_ne_zero_and_place {M : α → Matrix τ σ E} [PadicComplexValuation K s M l] : PadicComplexValuation K s (fun a => f a ᵥ* M a) (max k (max l i + 1) + 1) := .homogeneous_eval_ne_zero_and_place (h := h.p)
end MapComplexityBound
end PolynomialMethods.K
