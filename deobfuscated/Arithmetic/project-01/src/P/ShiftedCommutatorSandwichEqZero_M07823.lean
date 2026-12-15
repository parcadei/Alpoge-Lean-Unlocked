import P.ExistsFiniteValuationCover_M39775

namespace ind_102.ListEncoding

open val_166 FieldCoordinates

abbrev RationalMatrixAlgebraConditions := List ℕ × ℕ
abbrev U := ℕ × RationalMatrixAlgebraConditions

def bounded_aeval_of_common_denominator (b t : ℕ) (e : RationalMatrixAlgebraConditions) : ℕ :=
  Nat.pair (Nat.pair b t) (Nat.pair (Encodable.encode e.1) e.2) + 1

def A (a b : ℕ) : ℕ := bounded_aeval_of_common_denominator 0 (RingExpr.add (.var 0) (.var 1)).exists_bounded_projection_code ([a, b], 0)
def M (a b : ℕ) : ℕ := bounded_aeval_of_common_denominator 0 (RingExpr.mul (.var 0) (.var 1)).exists_bounded_projection_code ([a, b], 0)
def N (a : ℕ) : ℕ := bounded_aeval_of_common_denominator 0 (RingExpr.neg (.var 0)).exists_bounded_projection_code ([a], 0)
def I (a : ℕ) : ℕ := bounded_aeval_of_common_denominator 0 (RingExpr.inv (.var 0)).exists_bounded_projection_code ([a], 0)
def Z : ℕ := bounded_aeval_of_common_denominator 0 (RingExpr.nat 0).exists_bounded_projection_code ([], 0)
def E : ℕ := bounded_aeval_of_common_denominator 0 (RingExpr.nat 1).exists_bounded_projection_code ([], 0)
def Q (a b : ℕ) : U := ((FormalPointLift.eq (.var 0) (.var 1)).exists_bounded_projection_code, [a, b], 0)
def laurent_series_compatible (a : ℕ) : U := ((FormalPointLift.base (.var 0)).exists_bounded_projection_code, [a], 0)
def nat_code (a : ℕ) : U := ((FormalPointLift.int (.var 0)).exists_bounded_projection_code, [a], 0)
def formal_point_code (i : ℕ) : ℕ := Nat.pair 0 i
def computable_index (i : ℕ) : ℕ := Nat.pair 1 i

def word_pairs (x y z w : ℕ) : List (List U × List U) :=
  [([], [Q x x]),
    ([Q x y], [Q y x]),
    ([Q x y, Q y z], [Q x z]),
    ([Q x y, Q z w], [Q (A x z) (A y w)]),
    ([Q x y, Q z w], [Q (M x z) (M y w)]),
    ([Q x y], [Q (N x) (N y)]),
    ([Q x y], [Q (I x) (I y)]),
    ([Q x y, laurent_series_compatible x], [laurent_series_compatible y]),
    ([Q x y, nat_code x], [nat_code y]),
    ([], [Q (A (A x y) z) (A x (A y z))]),
    ([], [Q (A Z x) x]),
    ([], [Q (A (N x) x) Z]),
    ([], [Q (M (M x y) z) (M x (M y z))]),
    ([], [Q (M x y) (M y x)]),
    ([], [Q (M E x) x]),
    ([], [Q x Z, Q (M x (I x)) E]),
    ([], [Q (I Z) Z]),
    ([], [Q (M x (A y z)) (A (M x y) (M x z))]),
    ([Q Z E], [])]

def matrix_word_pairs (s t x : ℕ) (e : RationalMatrixAlgebraConditions) : List (List U × List U) :=
  [([], [Q (bounded_aeval_of_common_denominator 0 (formal_point_code x) e) (e.1.getD x e.2)]),
    ([], [Q (bounded_aeval_of_common_denominator 0 (computable_index 0) e) Z]),
    ([], [Q (bounded_aeval_of_common_denominator 0 (computable_index (x + 1)) e) (A (bounded_aeval_of_common_denominator 0 (computable_index x) e) E)]),
    ([], [Q (bounded_aeval_of_common_denominator 0 (Nat.pair 2 (Nat.pair s t)) e) (A (bounded_aeval_of_common_denominator 0 s e) (bounded_aeval_of_common_denominator 0 t e))]),
    ([], [Q (bounded_aeval_of_common_denominator 0 (Nat.pair 3 (Nat.pair s t)) e) (M (bounded_aeval_of_common_denominator 0 s e) (bounded_aeval_of_common_denominator 0 t e))]),
    ([], [Q (bounded_aeval_of_common_denominator 0 (Nat.pair 4 s) e) (N (bounded_aeval_of_common_denominator 0 s e))]),
    ([], [Q (bounded_aeval_of_common_denominator 0 (Nat.pair 5 s) e) (I (bounded_aeval_of_common_denominator 0 s e))]),
    ([(Nat.pair 0 (Nat.pair s t), e)], [Q (bounded_aeval_of_common_denominator 0 s e) (bounded_aeval_of_common_denominator 0 t e)]),
    ([Q (bounded_aeval_of_common_denominator 0 s e) (bounded_aeval_of_common_denominator 0 t e)], [(Nat.pair 0 (Nat.pair s t), e)]),
    ([(Nat.pair 1 s, e)], [laurent_series_compatible (bounded_aeval_of_common_denominator 0 s e)]),
    ([laurent_series_compatible (bounded_aeval_of_common_denominator 0 s e)], [(Nat.pair 1 s, e)]),
    ([(Nat.pair 2 s, e)], [nat_code (bounded_aeval_of_common_denominator 0 s e)]),
    ([nat_code (bounded_aeval_of_common_denominator 0 s e)], [(Nat.pair 2 s, e)])]

def matrix_word_pairs_aux (φ ψ x : ℕ) (l : List ℕ) (e : RationalMatrixAlgebraConditions) : List (List U × List U) :=
  [([(Nat.pair 3 φ, e), (φ, e)], []),
    ([], [(φ, e), (Nat.pair 3 φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(ψ, e)]),
    ([(φ, e), (ψ, e)], [(Nat.pair 4 (Nat.pair φ ψ), e)]),
    ([(φ, x :: e.1, e.2)], [(Nat.pair 5 φ, e)]),
    ([(Nat.pair 5 φ, e)], [(φ, bounded_aeval_of_common_denominator 1 φ e :: e.1, e.2)]),
    ([(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)],
      [(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)]),
    ([(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)],
      [(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)])]

section
variable {α : Type} [Primcodable α] {f g k : α → ℕ} {e : α → RationalMatrixAlgebraConditions}

@[fun_prop] theorem computable_denominator_bound (hf : Computable f) (hg : Computable g) (he : Computable e) :
    Computable fun a => bounded_aeval_of_common_denominator (f a) (g a) (e a) := by unfold bounded_aeval_of_common_denominator; fun_prop
@[fun_prop] theorem computable_addition_operator (hf : Computable f) (hg : Computable g) :
    Computable fun a => A (f a) (g a) := by unfold A; fun_prop
@[fun_prop] theorem computable_multiplication_operator (hf : Computable f) (hg : Computable g) :
    Computable fun a => M (f a) (g a) := by unfold M; fun_prop
@[fun_prop] theorem mem_closure_of_comp_maps_to (hf : Computable f) (hg : Computable g) :
    Computable fun a => Q (f a) (g a) := by unfold Q; fun_prop
@[fun_prop] theorem computable_negation_operator (hf : Computable f) : Computable fun a => N (f a) := by
  unfold N; fun_prop
@[fun_prop] theorem computable_inverse_operator (hf : Computable f) : Computable fun a => I (f a) := by
  unfold I; fun_prop
@[fun_prop] theorem computable_laurent_compatibility (hf : Computable f) : Computable fun a => laurent_series_compatible (f a) := by
  unfold laurent_series_compatible; fun_prop
@[fun_prop] theorem computable_natural_code (hf : Computable f) : Computable fun a => nat_code (f a) := by
  unfold nat_code; fun_prop
@[fun_prop] theorem computable_natural_index (hf : Computable f) : Computable fun a => formal_point_code (f a) := by
  unfold formal_point_code; fun_prop
@[fun_prop] theorem computable_natural_bound_1 (hf : Computable f) : Computable fun a => computable_index (f a) := by
  unfold computable_index; fun_prop

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_list_transform {r : α → ℕ} (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (hr : Computable r) : Computable fun a => word_pairs (f a) (g a) (k a) (r a) := by
  unfold word_pairs; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_list_parameter (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (he : Computable e) : Computable fun a => matrix_word_pairs (f a) (g a) (k a) (e a) := by
  unfold matrix_word_pairs; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_list_encoding {l : α → List ℕ} (hf : Computable f) (hg : Computable g)
    (hk : Computable k) (hl : Computable l) (he : Computable e) :
    Computable fun a => matrix_word_pairs_aux (f a) (g a) (k a) (l a) (e a) := by
  unfold matrix_word_pairs_aux; fun_prop (config := { maxSteps := 1000000 })

end

def SubspaceDivisorData (affine_relation_system_and : ℕ → ℕ) (c : ℕ) (k : List U × List U) : Prop :=
  (∃ y : ℕ × ℕ × ℕ × ℕ, k ∈ word_pairs y.1 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × RationalMatrixAlgebraConditions, (∃ s : RingExpr, s.exists_bounded_projection_code = y.1.1) ∧ (∃ t : RingExpr, t.exists_bounded_projection_code = y.1.2) ∧
    k ∈ matrix_word_pairs y.1.1 y.1.2 y.2.1 y.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × List ℕ × RationalMatrixAlgebraConditions, (∃ s : FormalPointLift, s.exists_bounded_projection_code = y.1.1) ∧ (∃ t : FormalPointLift, t.exists_bounded_projection_code = y.1.2) ∧
    k ∈ matrix_word_pairs_aux y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : ℕ × RationalMatrixAlgebraConditions, k = ([], [(affine_relation_system_and y.1, y.2)])) ∨ k = ([(c, [], Z)], [])

theorem subspace_divisor_data_condition {affine_relation_system_and : ℕ × ℕ → ℕ} (h : Computable affine_relation_system_and) :
    REPred fun x : (ℕ × ℕ) × List U × List U => SubspaceDivisorData (fun n => affine_relation_system_and (x.1.1, n)) x.1.2 x.2 := by
  refine re_pred_or (re_pred_exists_of_computable (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × ℕ × ℕ × ℕ =>
      z.1.2 ∈ word_pairs z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by h_arg_6873))
    (re_pred_or (re_pred_exists_of_computable (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × RationalMatrixAlgebraConditions =>
      (∃ s : RingExpr, s.exists_bounded_projection_code = z.2.1.1) ∧ (∃ t : RingExpr, t.exists_bounded_projection_code = z.2.1.2) ∧
        z.1.2 ∈ matrix_word_pairs z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
      (eventually_mono (comp_pow_eq_pow_comp computable_ring_expr_code_range (by fun_prop)) (eventually_mono (comp_pow_eq_pow_comp computable_ring_expr_code_range (by fun_prop)) (by h_arg_6873))))
    (re_pred_or (re_pred_exists_of_computable (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × List ℕ × RationalMatrixAlgebraConditions =>
      (∃ s : FormalPointLift, s.exists_bounded_projection_code = z.2.1.1) ∧ (∃ t : FormalPointLift, t.exists_bounded_projection_code = z.2.1.2) ∧
        z.1.2 ∈ matrix_word_pairs_aux z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (eventually_mono (comp_pow_eq_pow_comp computable_pred_formal_point_code (by fun_prop)) (eventually_mono (comp_pow_eq_pow_comp computable_pred_formal_point_code (by fun_prop)) (by h_arg_6873))))
    (re_pred_or (re_pred_exists_of_computable (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × RationalMatrixAlgebraConditions =>
      z.1.2 = ([], [(affine_relation_system_and (z.1.1.1, z.2.1), z.2.2)])) (by h_arg_6873))
      (ComputablePred.to_re (by h_arg_6873)))))

theorem saturation_of_divisor_data {τ : U → Prop} {affine_relation_system_and : ℕ → ℕ} {c : ℕ} : (∀ k, SubspaceDivisorData affine_relation_system_and c k → IsSaturated_1 τ k) ↔
    (∀ x y z w, ∀ k ∈ word_pairs x y z w, IsSaturated_1 τ k) ∧
    (∀ (s t : RingExpr) x e, ∀ k ∈ matrix_word_pairs s.exists_bounded_projection_code t.exists_bounded_projection_code x e, IsSaturated_1 τ k) ∧
    (∀ (φ ψ : FormalPointLift) x l e, ∀ k ∈ matrix_word_pairs_aux φ.exists_bounded_projection_code ψ.exists_bounded_projection_code x l e, IsSaturated_1 τ k) ∧
    (∀ n e, τ (affine_relation_system_and n, e)) ∧ ¬ τ (c, [], Z) := by
  constructor
  · intro h
    refine ⟨fun x y z w k hk => h k (.inl ⟨(x, y, z, w), hk⟩),
      fun s t x e k hk => h k (.inr (.inl ⟨((_, _), x, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩)),
      fun s t x l e k hk => h k (.inr (.inr (.inl ⟨((_, _), x, l, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩))),
      fun n e => ?_, ?_⟩
    · simpa [IsSaturated_1] using h _ (.inr (.inr (.inr (.inl ⟨(n, e), rfl⟩))))
    · simpa [IsSaturated_1] using h _ (.inr (.inr (.inr (.inr rfl))))
  · rintro ⟨h1, h2, h3, h4, h5⟩ k (⟨y, h⟩ | ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ |
      ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ | ⟨y, rfl⟩ | rfl)
    · exact h1 _ _ _ _ k h
    · exact h2 _ _ _ _ k h
    · exact h3 _ _ _ _ _ k h
    · simpa [IsSaturated_1] using h4 _ _
    · simpa [IsSaturated_1] using h5

section
variable (s t : RingExpr) (φ ψ : FormalPointLift) (i : ℕ) (l : List ℕ)
theorem com_109 : formal_point_code i = (RingExpr.var i).exists_bounded_projection_code := rfl
theorem shifted_commutator_sandwich_eq_zero : computable_index i = (RingExpr.nat i).exists_bounded_projection_code := rfl
theorem mul_106 : Nat.pair 2 (Nat.pair s.exists_bounded_projection_code t.exists_bounded_projection_code) = (RingExpr.add s t).exists_bounded_projection_code := rfl
theorem ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Nat.pair 3 (Nat.pair s.exists_bounded_projection_code t.exists_bounded_projection_code) = (RingExpr.mul s t).exists_bounded_projection_code := rfl
theorem scaled_product_le_scaled_sq : Nat.pair 4 s.exists_bounded_projection_code = (RingExpr.neg s).exists_bounded_projection_code := rfl
theorem connected_invariant_open_comparison : Nat.pair 5 s.exists_bounded_projection_code = (RingExpr.inv s).exists_bounded_projection_code := rfl
theorem pair_eq_code_of_equality : Nat.pair 0 (Nat.pair s.exists_bounded_projection_code t.exists_bounded_projection_code) = (FormalPointLift.eq s t).exists_bounded_projection_code := rfl
theorem coordinate_reduction_hom : Nat.pair 1 s.exists_bounded_projection_code = (FormalPointLift.base s).exists_bounded_projection_code := rfl
theorem coordinate_reduction_map : Nat.pair 2 s.exists_bounded_projection_code = (FormalPointLift.int s).exists_bounded_projection_code := rfl
theorem map_ring_bifiltration_exp_mul_exp : Nat.pair 3 φ.exists_bounded_projection_code = φ.not.exists_bounded_projection_code := rfl
theorem lie_bracket_matrix_intertwine : Nat.pair 4 (Nat.pair φ.exists_bounded_projection_code ψ.exists_bounded_projection_code) = (φ.and ψ).exists_bounded_projection_code := rfl
theorem bracket_eq_zero_of_fixed : Nat.pair 5 φ.exists_bounded_projection_code = φ.ex.exists_bounded_projection_code := rfl
theorem bracket_map_of_fixed_vector : Nat.pair 6 (Nat.pair (Encodable.encode l) φ.exists_bounded_projection_code) = (φ.exists_polynomial_lift_with_support l).exists_bounded_projection_code := rfl
end

theorem saturated_cons_iff {τ : U → Prop} {u : U} {n p : List U} :
    IsSaturated_1 τ (u :: n, p) ↔ (τ u → IsSaturated_1 τ (n, p)) := by simp [IsSaturated_1]

theorem saturated_empty_iff_false {τ : U → Prop} : IsSaturated_1 τ ([], []) ↔ False := by simp [IsSaturated_1]

theorem saturated_singleton_iff {τ : U → Prop} {u : U} : IsSaturated_1 τ ([], [u]) ↔ τ u := by simp [IsSaturated_1]

theorem saturated_pair_iff {τ : U → Prop} {u v : U} : IsSaturated_1 τ ([], [u, v]) ↔ (¬ τ u → τ v) := by
  rw [← or_iff_not_imp_left]
  simp [IsSaturated_1]

def quadratic_growth_remainder_bounds {Ω : Type} (ι : ℕ → Ω) (e : RationalMatrixAlgebraConditions) (i : ℕ) : Ω := ι (e.1.getD i e.2)

theorem environment_cons_eq_cases {Ω : Type} (ι : ℕ → Ω) (x : ℕ) (e : RationalMatrixAlgebraConditions) :
    quadratic_growth_remainder_bounds ι (x :: e.1, e.2) = fun i => Nat.casesOn i (ι x) (quadratic_growth_remainder_bounds ι e) := by
  funext i
  cases i <;> rfl

theorem remainder_bounds_map_getD {Ω : Type} (ι : ℕ → Ω) (l : List ℕ) (e : RationalMatrixAlgebraConditions) :
    quadratic_growth_remainder_bounds ι (l.map (e.1.getD · e.2), e.1.getD 0 e.2) = fun i => quadratic_growth_remainder_bounds ι e (l.getD i 0) := by
  funext i
  exact congrArg ι (List.getD_map l 0 (e.1.getD · e.2))

end ind_102.ListEncoding
