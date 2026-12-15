import P.EventuallyAndOfFieldExtensions_M06824
import P.NumberFieldCoordinateConditions_M74354
set_option autoImplicit false

namespace RecursiveComplexity.RecursiveSequences
open Classical
noncomputable section
variable {σ : Type} {HasComplexityBound : σ → Type} [∀ s, Nonempty (HasComplexityBound s)]

def exists_zero_free_specialization {s : σ} (a : HasComplexityBound s) : ∀ s, HasComplexityBound s := Function.update (fun _ => Classical.ofNonempty) s a
theorem specialization_at_same_index {s : σ} (a : HasComplexityBound s) : exists_zero_free_specialization a s = a := Function.update_self _ _ _
def complexity_functional_splitting {s : σ} (F : (ℕ → ∀ s, HasComplexityBound s) → HasComplexityBound s) : OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) := (fun w => exists_zero_free_specialization (F w), fun _ _ => True)
omit [∀ s, Nonempty (HasComplexityBound s)] in
def coordinate_relation_splitting {a b : σ} (r : HasComplexityBound a → HasComplexityBound b → Prop) : OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) := (fun w => w 0, fun u v => r (u a) (v b))
theorem val_functional_splitting {D : ℕ → OrthogonalMatrixSplitting (∀ s, HasComplexityBound s)} {c : ℕ} {s : σ} {F : (ℕ → ∀ s, HasComplexityBound s) → HasComplexityBound s} (h : D c = complexity_functional_splitting F) (B) (e : ℕ) :
    val D B (coordinate_field_condition_matrix c e) s = F fun i => val D B (height_bound_of_cm_count e i) := (congrFun (val_coordinate_field_matrix h B e) s).trans (specialization_at_same_index _)
def quadratic_growth_remainder_bounds (M : ComplexityInterpretation HasComplexityBound) : ∀ Γ : List σ, (ℕ → ∀ s, M.T s) → RationalMatrixAlgebraConditions M Γ
  | [], _ => ()
  | s :: Γ, w => (w 0 s, quadratic_growth_remainder_bounds M Γ fun i => w (i + 1))
def primitive_recursive_complexity_bound (c : OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) → ℕ) (s : σ) : ℕ := c (coordinate_relation_splitting fun x y : HasComplexityBound s => x = y)
def product_orthogonal_splitting {a b s : σ} (f : HasComplexityBound a → HasComplexityBound b → HasComplexityBound s) : OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) := complexity_functional_splitting fun w => f (w 0 a) (w 1 b)
def padic_int_cast_regular (n x y : ℕ) : ℕ := coordinate_field_condition_matrix n (Nat.pair x (Nat.pair y 0))
theorem val_binary_operation {D : ℕ → OrthogonalMatrixSplitting (∀ s, HasComplexityBound s)} {c : ℕ} {a b s : σ} {f : HasComplexityBound a → HasComplexityBound b → HasComplexityBound s} (h : D c = product_orthogonal_splitting f) (B) (x y : ℕ) :
    val D B (padic_int_cast_regular c x y) s = f (val D B x a) (val D B y b) := (val_functional_splitting h B _).trans (by simp)
def PadicComplexRealization (c : OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) → ℕ) (t : ℕ → Prop) : ComplexityInterpretation HasComplexityBound where
  T s := Quot fun x y => t (prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) x y)
  ap f x y := Quot.mk _ (padic_int_cast_regular (c (product_orthogonal_splitting f)) x.out y.out)
  matrix_reduction_of_auxiliary_bounds a := Quot.mk _ (coordinate_field_condition_matrix (c (complexity_functional_splitting fun _ => a)) 0)
  partial_derivative_relations r x y := t (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x.out y.out)
def mk (c : OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) → ℕ) (t : ℕ → Prop) (x : ℕ) (s : σ) : (PadicComplexRealization c t).T s := Quot.mk _ x
def decode_assignment (c : OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) → ℕ) (t : ℕ → Prop) (Γ : List σ) (e : ℕ) : RationalMatrixAlgebraConditions (PadicComplexRealization c t) Γ := quadratic_growth_remainder_bounds _ Γ fun i => mk c t (height_bound_of_cm_count e i)
def inverse_matrix_relations (D : ℕ → OrthogonalMatrixSplitting (∀ s, HasComplexityBound s)) (B : ∀ s, HasComplexityBound s) (Γ : List σ) (e : ℕ) : RationalMatrixAlgebraConditions (eventually_zero_of_wronskian_eq_zero HasComplexityBound) Γ :=
  quadratic_growth_remainder_bounds (eventually_zero_of_wronskian_eq_zero HasComplexityBound) Γ fun i => val D B (height_bound_of_cm_count e i)
theorem decode_assignment_cons_pair (c : OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) → ℕ) (t) (s Γ) (x e : ℕ) : decode_assignment c t (s :: Γ) (Nat.pair x e) = (mk c t x s, decode_assignment c t Γ e) := by
  show (mk c t (height_bound_of_cm_count (Nat.pair x e) 0) s, decode_assignment c t Γ (Nat.pair x e).unpair.2) = _
  rw [decode_pair_first, Nat.unpair_pair]
omit [∀ s, Nonempty (HasComplexityBound s)] in
theorem decode_cons_pair (D : ℕ → OrthogonalMatrixSplitting (∀ s, HasComplexityBound s)) (B) (s Γ) (x e : ℕ) : inverse_matrix_relations D B (s :: Γ) (Nat.pair x e) = (val D B x s, inverse_matrix_relations D B Γ e) := by
  show (val D B (height_bound_of_cm_count (Nat.pair x e) 0) s, inverse_matrix_relations D B Γ (Nat.pair x e).unpair.2) = _
  rw [decode_pair_first, Nat.unpair_pair]

omit [∀ s, Nonempty (HasComplexityBound s)] in
theorem affine_relation_system_of_eq (s : σ) : AffineRelationSystem (U := ∀ s, HasComplexityBound s) (fun _ _ => True) fun c D B => ∀ x y, compatibility_of_iteration D B (prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) x y) ↔ val D B x s = val D B y s :=
  (AffineRelationSystem.sym _).mono (fun _ _ h => h) fun _ _ B h => encoded_relation_iff h B

theorem binary_operation_realizable {a b s : σ} (f : HasComplexityBound a → HasComplexityBound b → HasComplexityBound s) :
    AffineRelationSystem (fun c t => ∀ x y, (PadicComplexRealization c t).ap f (mk c t x a) (mk c t y b) = mk c t (padic_int_cast_regular (c (product_orthogonal_splitting f)) x y) s)
      fun c D B => ∀ x y, val D B (padic_int_cast_regular (c (product_orthogonal_splitting f)) x y) s = f (val D B x a) (val D B y b) := by
  have p : ∀ n i j, Primrec fun e => padic_int_cast_regular n (height_bound_of_cm_count e i) (height_bound_of_cm_count e j) := fun n i j => primrec_coordinate_matrix n (primrec_nested_pair (primrec_height_bound_1 i) (primrec_height_bound_1 j))
  refine ((((AffineRelationSystem.sym (product_orthogonal_splitting f)).eve_100 ((affine_relation_system_of_eq a).eve_100 ((affine_relation_system_of_eq b).eve_100 (affine_relation_system_of_eq s)))).affine_relation_system_and
    (fun c => (Num_100.prime_power_window_of_primrec (primitive_recursive_complexity_bound c a) (primrec_height_bound_1 0) (primrec_height_bound_1 1)).projective_point_condition_mono (Num_100.prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) (p (c (product_orthogonal_splitting f)) 0 2) (p (c (product_orthogonal_splitting f)) 1 2)))
    fun c D B h e k => ?_).affine_relation_system_and
    (fun c => (Num_100.prime_power_window_of_primrec (primitive_recursive_complexity_bound c b) (primrec_height_bound_1 0) (primrec_height_bound_1 1)).projective_point_condition_mono (Num_100.prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) (p (c (product_orthogonal_splitting f)) 2 0) (p (c (product_orthogonal_splitting f)) 2 1)))
    fun c D B h e k => ?_).mono (fun c t h x y => ?_) fun c D B h => val_binary_operation h.1 B
  · exact (h.2.2.2 _ _).2 (by rw [val_binary_operation h.1, val_binary_operation h.1, (h.2.1 _ _).1 k])
  · exact (h.2.2.2 _ _).2 (by rw [val_binary_operation h.1, val_binary_operation h.1, (h.2.2.1 _ _).1 k])
  · have h1 := forall_triples_of_forall_codes (A := fun x x' y => t (prime_power_window_of_primrec (primitive_recursive_complexity_bound c a) x x') → t (prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) (padic_int_cast_regular (c (product_orthogonal_splitting f)) x y) (padic_int_cast_regular (c (product_orthogonal_splitting f)) x' y))) h.1.2
    have h2 := forall_triples_of_forall_codes (A := fun y y' x => t (prime_power_window_of_primrec (primitive_recursive_complexity_bound c b) y y') → t (prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) (padic_int_cast_regular (c (product_orthogonal_splitting f)) x y) (padic_int_cast_regular (c (product_orthogonal_splitting f)) x y'))) h.2
    exact (invariant_quotient_out (fun x => mk c t (padic_int_cast_regular (c (product_orthogonal_splitting f)) x (Quot.out (mk c t y b))) s) (fun x x' k => Quot.sound (h1 x x' _ k)) x).trans
      (invariant_quotient_out (fun y => mk c t (padic_int_cast_regular (c (product_orthogonal_splitting f)) x y) s) (fun y y' k => Quot.sound (h2 y y' x k)) y)

theorem affine_relation_of_binary_predicate {a b : σ} (r : HasComplexityBound a → HasComplexityBound b → Prop) :
    AffineRelationSystem (fun c t => ∀ x y, (PadicComplexRealization c t).partial_derivative_relations r (mk c t x a) (mk c t y b) ↔ t (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x y))
      fun c D B => ∀ x y, compatibility_of_iteration D B (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x y) ↔ r (val D B x a) (val D B y b) := by
  have p : ∀ n i j, Num_100 fun e t => t (prime_power_window_of_primrec n (height_bound_of_cm_count e i) (height_bound_of_cm_count e j)) := fun n i j => .prime_power_window_of_primrec n (primrec_height_bound_1 i) (primrec_height_bound_1 j)
  have q : AffineRelationSystem (U := ∀ s, HasComplexityBound s) (fun _ _ => True) fun c D B => ∀ x y, compatibility_of_iteration D B (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x y) ↔ r (val D B x a) (val D B y b) :=
    (AffineRelationSystem.sym _).mono (fun _ _ h => h) fun _ _ B h => encoded_relation_iff h B
  refine (((q.eve_100 ((affine_relation_system_of_eq a).eve_100 (affine_relation_system_of_eq b))).affine_relation_system_and
    (fun c => (p (primitive_recursive_complexity_bound c a) 0 1).projective_point_condition_mono ((p (c (coordinate_relation_splitting r)) 0 2).iff (p (c (coordinate_relation_splitting r)) 1 2))) fun c D B h e k => ?_).affine_relation_system_and
    (fun c => (p (primitive_recursive_complexity_bound c b) 0 1).projective_point_condition_mono ((p (c (coordinate_relation_splitting r)) 2 0).iff (p (c (coordinate_relation_splitting r)) 2 1))) fun c D B h e k => ?_).mono
    (fun c t h x y => ?_) fun c D B h => h.1
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.1 _ _).1 k]) (h.1 _ _).symm)
  · exact (h.1 _ _).trans (Iff.trans (by rw [(h.2.2 _ _).1 k]) (h.1 _ _).symm)
  · have h1 := forall_triples_of_forall_codes (A := fun x x' y => t (prime_power_window_of_primrec (primitive_recursive_complexity_bound c a) x x') → (t (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x y) ↔ t (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x' y))) h.1.2
    have h2 := forall_triples_of_forall_codes (A := fun y y' x => t (prime_power_window_of_primrec (primitive_recursive_complexity_bound c b) y y') → (t (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x y) ↔ t (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x y'))) h.2
    exact iff_of_eq ((invariant_quotient_out (fun x => t (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x (Quot.out (mk c t y b)))) (fun x x' k => propext (h1 x x' _ k)) x).trans
      (invariant_quotient_out (fun y => t (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) x y)) (fun y y' k => propext (h2 y y' x k)) y))

theorem affine_relation_variable (s : σ) : AffineRelationSystem (U := ∀ s, HasComplexityBound s) (fun c t => ∀ x y, mk c t x s = mk c t y s ↔ t (prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) x y))
    fun c D B => ∀ x y, compatibility_of_iteration D B (prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) x y) ↔ val D B x s = val D B y s :=
  ((affine_relation_of_binary_predicate fun x y : HasComplexityBound s => x = y).affine_relation_system_and (fun c => Num_100.prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) .id .id) fun _ _ _ h _ => (h _ _).2 rfl).mono
    (fun _ _ h x y => ⟨fun e => (h.1 x y).1 (by rw [e]; exact (h.1 y y).2 (h.2 y)), fun k => Quot.sound k⟩) fun _ _ _ h => h

theorem constant_relation_system {s : σ} (a : HasComplexityBound s) : AffineRelationSystem (U := ∀ s, HasComplexityBound s) (fun _ _ => True) fun c D B => val D B (coordinate_field_condition_matrix (c (complexity_functional_splitting fun _ => a)) 0) s = a :=
  (AffineRelationSystem.sym _).mono (fun _ _ h => h) fun _ _ B h => val_functional_splitting h B 0

theorem affine_relation_of_decoded_assignment {Γ : List σ} {s : σ} {τ : ∀ M : ComplexityInterpretation HasComplexityBound, RationalMatrixAlgebraConditions M Γ → M.T s} (h : IsTerm Γ s τ) : ∃ f : (OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) → ℕ) → ℕ → ℕ,
    (∀ c, Primrec (f c)) ∧ AffineRelationSystem (fun c t => ∀ e, τ (PadicComplexRealization c t) (decode_assignment c t Γ e) = mk c t (f c e) s)
      fun c D B => ∀ e, τ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (inverse_matrix_relations D B Γ e) = val D B (f c e) s := by
  induction h with
  | hd Γ s => exact ⟨fun _ e => height_bound_of_cm_count e 0, fun _ => primrec_height_bound_1 0, .triv (fun _ _ _ => rfl) fun _ _ _ _ => rfl⟩
  | tendsto_coeff_sum_smul s' _ ih =>
    obtain ⟨f, a, b⟩ := ih
    exact ⟨fun c e => f c e.unpair.2, fun c => (a c).comp primrec_unpair_snd_1,
      b.mono (fun _ _ h e => h e.unpair.2) fun _ _ _ h e => h e.unpair.2⟩
  | matrix_reduction_of_auxiliary_bounds Γ s a => exact ⟨fun c _ => coordinate_field_condition_matrix (c (complexity_functional_splitting fun _ => a)) 0, fun _ => .const _,
      (constant_relation_system a).mono (fun _ _ _ _ => rfl) fun _ _ _ h _ => h.symm⟩
  | ap g _ _ ih ih' =>
    obtain ⟨f, a, b⟩ := ih
    obtain ⟨f', a', b'⟩ := ih'
    exact ⟨fun c e => padic_int_cast_regular (c (product_orthogonal_splitting g)) (f c e) (f' c e), fun c => primrec_coordinate_matrix _ (primrec_nested_pair (a c) (a' c)),
      ((b.eve_100 b').eve_100 (binary_operation_realizable g)).mono (fun c t h e => (congrArg₂ ((PadicComplexRealization c t).ap g) (h.1.1 e) (h.1.2 e)).trans (h.2 _ _))
        fun _ _ _ h e => (congrArg₂ g (h.1.1 e) (h.1.2 e)).trans (h.2 _ _).symm⟩

theorem affine_relation_forall_code {Γ : List σ} {φ : ∀ M : ComplexityInterpretation HasComplexityBound, RationalMatrixAlgebraConditions M Γ → Prop} (h : DefinableFormula Γ φ) : ∃ P : (OrthogonalMatrixSplitting (∀ s, HasComplexityBound s) → ℕ) → ℕ → (ℕ → Prop) → Prop,
    (∀ c, Num_100 (P c)) ∧ AffineRelationSystem (fun c t => ∀ e, φ (PadicComplexRealization c t) (decode_assignment c t Γ e) ↔ P c e t)
      fun c D B => ∀ e, φ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (inverse_matrix_relations D B Γ e) ↔ P c e (compatibility_of_iteration D B) := by
  induction h with
  | @eq Γ s _ _ h h' =>
    obtain ⟨f, a, b⟩ := affine_relation_of_decoded_assignment h
    obtain ⟨f', a', b'⟩ := affine_relation_of_decoded_assignment h'
    exact ⟨fun c e t => t (prime_power_window_of_primrec (primitive_recursive_complexity_bound c s) (f c e) (f' c e)), fun c => .prime_power_window_of_primrec _ (a c) (a' c),
      ((b.eve_100 b').eve_100 (affine_relation_variable s)).mono (fun c t h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ Eq (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | partial_derivative_relations r h h' =>
    obtain ⟨f, a, b⟩ := affine_relation_of_decoded_assignment h
    obtain ⟨f', a', b'⟩ := affine_relation_of_decoded_assignment h'
    exact ⟨fun c e t => t (prime_power_window_of_primrec (c (coordinate_relation_splitting r)) (f c e) (f' c e)), fun c => .prime_power_window_of_primrec _ (a c) (a' c),
      ((b.eve_100 b').eve_100 (affine_relation_of_binary_predicate r)).mono
        (fun c t h e => (iff_of_eq (congrArg₂ ((PadicComplexRealization c t).partial_derivative_relations r) (h.1.1 e) (h.1.2 e))).trans (h.2 _ _))
        fun _ _ _ h e => (iff_of_eq (congrArg₂ r (h.1.1 e) (h.1.2 e))).trans (h.2 _ _).symm⟩
  | not _ ih =>
    obtain ⟨P, a, b⟩ := ih
    exact ⟨fun c e t => ¬ P c e t, fun c => (a c).prime_power_window_not, b.mono (fun _ _ h e => not_congr (h e)) fun _ _ _ h e => not_congr (h e)⟩
  | and _ _ ih ih' =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨P', a', b'⟩ := ih'
    exact ⟨fun c e t => P c e t ∧ P' c e t, fun c => (a c).eve_100 (a' c),
      (b.eve_100 b').mono (fun _ _ h e => and_congr (h.1 e) (h.2 e)) fun _ _ _ h e => and_congr (h.1 e) (h.2 e)⟩
  | @all Γ s φ _ ih =>
    obtain ⟨P, a, b⟩ := ih
    obtain ⟨F, hF⟩ : ∃ F : (ℕ → ∀ s, HasComplexityBound s) → HasComplexityBound s, ∀ w, φ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (F w, quadratic_growth_remainder_bounds (eventually_zero_of_wronskian_eq_zero HasComplexityBound) Γ w) → ∀ x : HasComplexityBound s, φ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (x, quadratic_growth_remainder_bounds (eventually_zero_of_wronskian_eq_zero HasComplexityBound) Γ w) :=
      ⟨fun w => epsilon fun x : HasComplexityBound s => ¬ φ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (x, quadratic_growth_remainder_bounds (eventually_zero_of_wronskian_eq_zero HasComplexityBound) Γ w), fun w h x => by_contra fun n =>
        epsilon_spec (p := fun x : HasComplexityBound s => ¬ φ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (x, quadratic_growth_remainder_bounds (eventually_zero_of_wronskian_eq_zero HasComplexityBound) Γ w)) ⟨x, n⟩ h⟩
    have g : ∀ c, Num_100 fun e t => P c (Nat.pair (coordinate_field_condition_matrix (c (complexity_functional_splitting F)) e) e) t := fun c =>
      (a c).comp (Primrec₂.natPair.comp (primrec_coordinate_matrix _ .id) .id)
    have k : ∀ c D B, ((∀ e, φ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (inverse_matrix_relations D B (s :: Γ) e) ↔ P c e (compatibility_of_iteration D B)) ∧ D (c (complexity_functional_splitting F)) = complexity_functional_splitting F) →
        ∀ e, (∀ x : HasComplexityBound s, φ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (x, inverse_matrix_relations D B Γ e)) ↔ P c (Nat.pair (coordinate_field_condition_matrix (c (complexity_functional_splitting F)) e) e) (compatibility_of_iteration D B) := fun c D B h e => by
      rw [← h.1, decode_cons_pair, val_functional_splitting h.2]
      exact ⟨fun h => h _, hF _⟩
    refine ⟨_, g, ((b.eve_100 (AffineRelationSystem.sym (complexity_functional_splitting F))).affine_relation_system_and (fun c => ((g c).comp primrec_unpair_snd_1).projective_point_condition_mono (a c))
      fun c D B h e m => (h.1 e).1 ((k c D B h _).2 m _)).mono (fun c t h e => ⟨fun m => (h.1.1 _).1 ?_, fun m x => ?_⟩) k⟩
    · rw [decode_assignment_cons_pair]; exact m _
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x
      have := (h.1.1 _).2 (h.2 (Nat.pair x e) (by rw [Nat.unpair_pair]; exact m))
      rw [decode_assignment_cons_pair] at this
      exact this
end
end RecursiveComplexity.RecursiveSequences

namespace RecursiveComplexity
open RecursiveSequences
theorem computability_principle_3 : computable_list_condition_2 := by
  rintro σ HasComplexityBound _ n z sc lt reduction_of_canonical_height_hypotheses ⟨φ, hφ, h0, H⟩
  obtain ⟨P, a, b⟩ := affine_relation_forall_code hφ
  obtain ⟨c, D, A, g, h1, h2⟩ := ((b.eve_100 ((binary_operation_realizable sc).eve_100 (constant_relation_system z))).eve_100 ((affine_relation_of_binary_predicate lt).eve_100 (affine_relation_of_binary_predicate reduction_of_canonical_height_hypotheses))).differential_elimination_bound
  let nm : ℕ → ℕ := fun k => (fun x => padic_int_cast_regular (c (product_orthogonal_splitting sc)) x x)^[k] (coordinate_field_condition_matrix (c (complexity_functional_splitting fun _ => z)) 0)
  have exists_factorial_unit_bound : Primrec nm := Primrec.nat_iterate (h := fun (_ : ℕ) x => padic_int_cast_regular (c (product_orthogonal_splitting sc)) x x) .id (.const _)
    ((primrec_coordinate_matrix _ (primrec_nested_pair .id .id)).comp .snd)
  obtain ⟨G, hG, h⟩ := (((g.comp primrec_unpair_snd_1).eve_100 ((a c).comp (.const 0))).eve_100 ((Num_100.prime_power_window_of_primrec (c (coordinate_relation_splitting lt)) (exists_factorial_unit_bound.comp primrec_unpair_snd_1) (.const 0)).eve_100
    (Num_100.prime_power_window_of_primrec (c (coordinate_relation_splitting reduction_of_canonical_height_hypotheses)) (exists_factorial_unit_bound.comp (primrec_height_bound_1 0)) (.const 0)))).exists_computable_counterexample_bound fun k t => by
      by_contra eva_108
      simp only [not_exists, not_not, Nat.unpair_pair, decode_pair_first] at eva_108
      obtain ⟨⟨r1, r2, -⟩, add_le_mul_add_div, mul_pow_add_sq_le⟩ := h1 t fun e => (eva_108 e).1.1
      have e : ∀ j, (PadicComplexRealization c t).exists_exponential_counting_parameters z sc j = mk c t (nm j) n := fun j =>
        ((show Function.Semiconj (fun x => mk c t x n) (fun x => padic_int_cast_regular (c (product_orthogonal_splitting sc)) x x) fun x => (PadicComplexRealization c t).ap sc x x from
          fun x => (r2 x x).symm).iterate_right j _).symm
      refine H (PadicComplexRealization c t) ((r1 0).2 (eva_108 0).1.2) k (mk c t 0 n) (fun j => ?_) ?_
      · rw [e]; exact (add_le_mul_add_div _ _).2 (eva_108 j).2.1
      · rw [e]; exact (mul_pow_add_sq_le _ _).2 (eva_108 0).2.2
  refine ⟨G, hG, fun k B hB hb => ?_⟩
  obtain ⟨j, hj, hn⟩ := h k (compatibility_of_iteration D (exists_zero_free_specialization B))
  obtain ⟨tendsto_inv_pow_at_top_zero, ⟨r1, r2, polynomial_comparison⟩, add_le_mul_add_div, mul_pow_add_sq_le⟩ := h2 (exists_zero_free_specialization B)
  have e : ∀ j, val D (exists_zero_free_specialization B) (nm j) n = (eventually_zero_of_wronskian_eq_zero HasComplexityBound).exists_exponential_counting_parameters z sc j := fun j =>
    ((show Function.Semiconj (fun x => val D (exists_zero_free_specialization B) x n) (fun x => padic_int_cast_regular (c (product_orthogonal_splitting sc)) x x) fun x => sc x x from
      fun x => r2 x x).iterate_right j _).trans (congrArg (fun x => sc x x)^[j] polynomial_comparison)
  simp only [Nat.unpair_pair, decode_pair_first] at hn
  refine hn ⟨⟨tendsto_inv_pow_at_top_zero j, (r1 0).1 h0⟩, (add_le_mul_add_div _ _).2 ?_, (mul_pow_add_sq_le _ _).2 ?_⟩
  · rw [e, place_val_zero, specialization_at_same_index]; exact hB j hj
  · rw [e, place_val_zero, specialization_at_same_index]; exact hb
end RecursiveComplexity
