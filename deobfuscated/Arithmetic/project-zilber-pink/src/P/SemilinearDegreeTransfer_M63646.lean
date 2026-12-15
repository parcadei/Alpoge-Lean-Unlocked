import P.ExistsUniformAdjointResidualBound_M70619
import P.CurvePointVanishingOfFiberHypotheses_M68198

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100.int_102
open Matrix Module MvPolynomial finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family prime_degree_bounds_map_cast_int_matrix)
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x y : complex_coordinate_condition D.n α} {x' y' : complex_coordinate_condition D'.n α}
theorem projection_eq_sub_sum (a) : thi_100 e x x' (e a) = Sum.elim x x' a := by simp only [thi_100, Function.comp_apply, Equiv.symm_apply_apply]
theorem frame_matrix_inl (a) : thi_100 e x x' (e (.inl a)) = x a := projection_eq_sub_sum _
theorem frame_right_apply (a) : thi_100 e x x' (e (.inr a)) = x' a := projection_eq_sub_sum _
variable (e) in
theorem exists_frame_coordinates (u : complex_coordinate_condition E.n α) : ∃ x x', u = thi_100 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [frame_matrix_inl, frame_right_apply]⟩
theorem frame_precomposition_injective : thi_100 e x x' = thi_100 e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [frame_matrix_inl] using congrFun h (e (.inl a)),
    funext fun a => by simpa only [frame_right_apply] using congrFun h (e (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem integral_realization_map_1 (f : α → β) : f ∘ thi_100 e x x' = thi_100 e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, frame_matrix_inl, frame_right_apply]
theorem realization_forall (P : α → Prop) : (∀ i, P (thi_100 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, frame_matrix_inl, frame_right_apply])
end
section
variable {R : Type} [CommRing R] {x y : complex_coordinate_condition D.n R} {x' y' : complex_coordinate_condition D'.n R} {A A' : transform_compatible D.n R} {B B' : transform_compatible D'.n R}
theorem gluing_exception_measure : thi_100 e x x' - thi_100 e y y' = thi_100 e (x - y) (x' - y') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Pi.sub_apply, frame_matrix_inl, frame_right_apply]
theorem frame_matrix_eq_zero_iff : thi_100 e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((realization_forall (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem block_diagonal_adjoint_apply (a b) : block_diagonal_adjoint e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [block_diagonal_adjoint, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem block_diagonal_mul_vec_1 : block_diagonal_adjoint e A B *ᵥ thi_100 e x x' = thi_100 e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, frame_matrix_inl, frame_right_apply, block_diagonal_adjoint_apply, Fintype.sum_sum_type] <;> simp
theorem block_diagonal_adjoint_mul : block_diagonal_adjoint e A B * block_diagonal_adjoint e A' B' = block_diagonal_adjoint e (A * A') (B * B') := by
  simp only [block_diagonal_adjoint, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem block_diagonal_adjoint_one : block_diagonal_adjoint e (1 : transform_compatible D.n R) 1 = 1 := by rw [block_diagonal_adjoint, fromBlocks_one, reindex_apply, submatrix_one_equiv]
theorem block_diagonal_adjoint_eq_iff : block_diagonal_adjoint e A B = block_diagonal_adjoint e A' B' ↔ A = A' ∧ B = B' :=
  ⟨fun h => let k := fromBlocks_inj.1 ((reindex e e).injective h); ⟨k.1, k.2.2.2⟩, fun h => by rw [h.1, h.2]⟩
theorem map_block_diagonal_adjoint {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (block_diagonal_adjoint e A B).map f = block_diagonal_adjoint e (A.map f) (B.map f) := by
  rw [block_diagonal_adjoint, block_diagonal_adjoint, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
end
theorem block_diagonal_conjugate_iff {N : ℕ} {A A' : transform_compatible D.n ℤ} {B B' : transform_compatible D'.n ℤ} : ConjugatePeriodLattice N (block_diagonal_adjoint e A B) (block_diagonal_adjoint e A' B') ↔ ConjugatePeriodLattice N A A' ∧ ConjugatePeriodLattice N B B' := by
  rw [local_conjugacy_of_period_lattice, local_conjugacy_of_period_lattice, local_conjugacy_of_period_lattice, map_block_diagonal_adjoint _ (map_zero _), map_block_diagonal_adjoint _ (map_zero _), block_diagonal_adjoint_eq_iff]
theorem block_diagonal_preserves_lattice {N : ℕ} {A : transform_compatible D.n ℤ} {B : transform_compatible D'.n ℤ} (a : ConjugatePeriodLattice N A 1) (b : ConjugatePeriodLattice N B 1) : ConjugatePeriodLattice N (block_diagonal_adjoint e A B) 1 := by
  rw [← block_diagonal_adjoint_one (e := e)]; exact block_diagonal_conjugate_iff.2 ⟨a, b⟩
theorem conjugate_period_lattice_ad {N : ℕ} {A B : transform_compatible D.n ℤ} (h : ConjugatePeriodLattice N A B) (a : complex_coordinate_condition D.n ℤ) : ConjugatePeriodLattice N (ad D.L ℤ (A *ᵥ a)) (ad D.L ℤ (B *ᵥ a)) :=
  local_conjugacy_of_period_lattice.2 (by
    rw [map_ad_integral_lie_bracket, map_ad_integral_lie_bracket]
    exact congrArg _ (funext fun i => ((RingHom.map_mulVec _ A a i).trans (by rw [local_conjugacy_of_period_lattice.1 h])).trans
      (RingHom.map_mulVec _ B a i).symm))
theorem block_adjoint_base_change (u : ℕ → transform_compatible D.n ℤ) (v : ℕ → transform_compatible D'.n ℤ) : rational_matrix_bound_base (fun N => block_diagonal_adjoint e (u N) (v N)) = block_diagonal_adjoint e (rational_matrix_bound_base u) (rational_matrix_bound_base v) := by
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [block_diagonal_adjoint_apply]
  refine (congrArg hat (funext fun N => block_diagonal_adjoint_apply (e := e) (A := u N) (B := v N) a b)).trans ?_
  rcases a with a | a <;> rcases b with b | b
  exacts [rfl, map_zero hat, map_zero hat, rfl]

variable {x y : complex_coordinate_condition D.n ℝ} {x' y' : complex_coordinate_condition D'.n ℝ}
theorem frame_action_compatibility {γ : matrix_transformation_group E.n} {a : matrix_transformation_group D.n} {b : matrix_transformation_group D'.n} (h : γ.1 = block_diagonal_adjoint e a.1 b.1) :
    arithmeticAction_1 γ (thi_100 e x x') = thi_100 e (arithmeticAction_1 a x) (arithmeticAction_1 b x') := by rw [arithmeticAction_1, h, map_block_diagonal_adjoint _ Int.cast_zero, block_diagonal_mul_vec_1]; rfl
theorem centralizes_product_iff (h : analytic_polynomial_principle e) {a : complex_coordinate_condition D.n ℚ} {a' : complex_coordinate_condition D'.n ℚ} : centralizes_rational_vector E (thi_100 e x x') (thi_100 e a a') ↔ centralizes_rational_vector D x a ∧ centralizes_rational_vector D' x' a' := by
  rw [centralizes_rational_vector, show cartier_operator_of_perfect_field (thi_100 e a a') = thi_100 e (cartier_operator_of_perfect_field a) (cartier_operator_of_perfect_field a') from integral_realization_map_1 Rat.cast, h.1, block_diagonal_mul_vec_1, frame_matrix_eq_zero_iff]; rfl
theorem frame_product_coordinates {κ κ' : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (θ' : complex_coordinate_condition D'.n ℝ → κ' → ℂ) :
    exists_generators_with_coordinate_ratios e θ θ' (thi_100 e x x') = fun p => θ x p.1 * θ' x' p.2 := funext fun p => by simp only [exists_generators_with_coordinate_ratios, frame_matrix_inl, frame_right_apply]

theorem pm (lp : analytic_polynomial_condition_17) : theta_conjugation_relation := fun D D' E e h T T' => by
  obtain ⟨l1, exists_square_decomposition_of_quartic, -⟩ := lp D D' E e h
  refine ⟨⟨fun σ z z' w => ∃ x y u x' y' u', T.GaloisLevelCompatibility σ x y u ∧ T'.GaloisLevelCompatibility σ x' y' u' ∧ z = thi_100 e x x' ∧ z' = thi_100 e y y' ∧
    ∀ N, 0 < N → ConjugatePeriodLattice N (w N) (block_diagonal_adjoint e (u N) (u' N)), ?_, fun z hz z' w => ?_, ?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := T.wf _ _ _ _ m
    obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := T'.wf _ _ _ _ m'
    refine ⟨(h.2.1 _ _).2 ⟨a1, evr_100⟩, (h.2.1 _ _).2 ⟨a2, blm_100⟩, conjugate_period_lattice_trans (c 3 three_pos) (block_diagonal_preserves_lattice a3 def_100), fun N N' p d =>
      conjugate_period_lattice_trans (c N (Nat.pos_of_dvd_of_pos d p)) (conjugate_period_lattice_trans (block_diagonal_conjugate_iff.2 ⟨le_one_sub_inv_mul N N' p d, par_102 N N' p d⟩) (is_symm_congr (conjugate_period_lattice_of_dvd_1 d (c N' p)))),
      fun N p a => ?_⟩
    obtain ⟨a, a', rfl⟩ := exists_frame_coordinates e a
    refine ⟨conjugate_period_lattice_trans (conjugate_period_lattice_mul (c N p) conjugate_period_lattice_refl) (conjugate_period_lattice_trans ?_ (is_symm_congr (conjugate_period_lattice_mul (conjugate_period_lattice_ad (c N p) _) (c N p)))), fun k i => ?_⟩
    · rw [block_diagonal_mul_vec_1, h.1, h.1, block_diagonal_adjoint_mul, block_diagonal_adjoint_mul]; exact block_diagonal_conjugate_iff.2 ⟨(iterate_two_pow_le_ack N p a).1, (auxiliary_height_bound N p a').1⟩
    · rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (thi_100 e a a') = thi_100 e (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a') from integral_realization_map_1 Int.cast] at k
      have k' := fun z s z' s' => (centralizes_product_iff h).1 (k (thi_100 e z z') ((h.2.1 _ _).2 ⟨s, s'⟩))
      have : ∀ i, (N : ℤ) ∣ (block_diagonal_adjoint e (u N) (u' N) *ᵥ thi_100 e a a' - thi_100 e a a') i := by
        rw [block_diagonal_mul_vec_1, gluing_exception_measure]
        exact (realization_forall _).2 ⟨(iterate_two_pow_le_ack N p a).2 fun z s => (k' z s x' evr_100).1, (auxiliary_height_bound N p a').2 fun z s => (k' x a1 z s).2⟩
      have := dvd_add (dvd_mul_vec_sub_1 (c N p) (thi_100 e a a') i) (this i)
      rwa [← Pi.add_apply, sub_add_sub_cancel] at this
  · obtain ⟨x, x', rfl⟩ := exists_frame_coordinates e z
    obtain ⟨s, s'⟩ := (h.2.1 _ _).1 hz
    constructor
    · rintro ⟨_, y, u, _, y', u', m, m', q, rfl, c⟩
      obtain ⟨rfl, rfl⟩ := frame_precomposition_injective.1 q
      obtain ⟨a, a1, rfl, a2⟩ := (T.one _ s _ _).1 m
      obtain ⟨b, evr_100, rfl, blm_100⟩ := (T'.one _ s' _ _).1 m'
      obtain ⟨γ, g⟩ := exists_square_decomposition_of_quartic a b
      exact ⟨γ, (l1 3 γ dvd_rfl).2 ⟨a, a1, b, evr_100, g⟩, (frame_action_compatibility g).symm, fun N p =>
        conjugate_period_lattice_trans (c N p) (by rw [g]; exact block_diagonal_conjugate_iff.2 ⟨a2 N p, blm_100 N p⟩)⟩
    · rintro ⟨γ, g, rfl, c⟩
      obtain ⟨a, a1, b, evr_100, g⟩ := (l1 3 γ dvd_rfl).1 g
      rw [g] at c
      exact ⟨x, _, fun _ => a.1, x', _, fun _ => b.1, (T.one _ s _ _).2 ⟨a, a1, rfl, fun _ _ => conjugate_period_lattice_refl⟩,
        (T'.one _ s' _ _).2 ⟨b, evr_100, rfl, fun _ _ => conjugate_period_lattice_refl⟩, rfl, frame_action_compatibility g, c⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨v, a, a'⟩ := T.inv _ _ _ _ m
    obtain ⟨v', b, b'⟩ := T'.inv _ _ _ _ m'
    exact ⟨fun N => block_diagonal_adjoint e (v N) (v' N), ⟨y, x, v, y', x', v', a, b, rfl, rfl, fun _ _ => conjugate_period_lattice_refl⟩, fun N p =>
      conjugate_period_lattice_trans (conjugate_period_lattice_mul conjugate_period_lattice_refl (c N p)) (by rw [block_diagonal_adjoint_mul]; exact block_diagonal_preserves_lattice (a' N p) (b' N p))⟩
  · rintro σ σ' _ _ _ w w' ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ ⟨_, z, v, _, z', v', k, k', q, rfl, c'⟩
    obtain ⟨rfl, rfl⟩ := frame_precomposition_injective.1 q
    exact ⟨x, z, _, x', z', _, T.mul _ _ _ _ _ _ _ m k, T'.mul _ _ _ _ _ _ _ m' k', rfl, rfl, fun N p => by
      rw [← block_diagonal_adjoint_mul]; exact conjugate_period_lattice_mul (c' N p) (c N p)⟩
  · rintro M σ _ _ w p d ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ z hz
    obtain ⟨z, z', rfl⟩ := exists_frame_coordinates e z
    obtain ⟨t, v, a, a'⟩ := T.tot M _ _ _ _ p d m z ((h.2.1 _ _).1 hz).1
    obtain ⟨t', v', b, b'⟩ := T'.tot M _ _ _ _ p d m' z' ((h.2.1 _ _).1 hz).2
    exact ⟨_, fun N => block_diagonal_adjoint e (v N) (v' N), ⟨z, t, v, z', t', v', a, b, rfl, rfl, fun _ _ => conjugate_period_lattice_refl⟩,
      conjugate_period_lattice_trans (block_diagonal_conjugate_iff.2 ⟨a', b'⟩) (is_symm_congr (c M p))⟩

theorem conjugate_orbit_of_frame_relations {T : CompatibleLevelSystem D} {T' : CompatibleLevelSystem D'} {P : CompatibleLevelSystem E} (i : CompatibleThetaPair e T T' P) {σ u v w} {N : ℕ} (p : 0 < N)
    (c : ConjugatePeriodLattice N (w N) (block_diagonal_adjoint e (u N) (v N))) (h : P.conjugate_orbit_condition σ w N (thi_100 e x x') (thi_100 e y y')) : T.conjugate_orbit_condition σ u N x y ∧ T'.conjugate_orbit_condition σ v N x' y' := by
  obtain ⟨w', m, c'⟩ := h
  obtain ⟨_, _, u', _, _, v', a, b, q, q', k⟩ := (i _ _ _ _).1 m
  obtain ⟨rfl, rfl⟩ := frame_precomposition_injective.1 q
  obtain ⟨rfl, rfl⟩ := frame_precomposition_injective.1 q'
  have := block_diagonal_conjugate_iff.1 (conjugate_period_lattice_trans (is_symm_congr (k N p)) (conjugate_period_lattice_trans c' c))
  exact ⟨⟨u', a, this.1⟩, v', b, this.2⟩
theorem exists_conjugate_orbit_preimage (m0 : integer_exponent_data) {T : CompatibleLevelSystem D} {σ u} {M : ℕ} (m : T.GaloisLevelCompatibility σ x y u) (p : 0 < M) (d : 3 ∣ M) :
    ∀ z' ∈ D.X, ∃ z, T.conjugate_orbit_condition σ u M z z' := fun z' s =>
  let ⟨_, _, a, b⟩ := (m0 D T σ x y u m).1
  (T.tot M _ _ _ _ p d a z' s).imp fun z => (b M p z z').2
theorem semilinear_degree_transfer {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (B : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ a b : κ → ℂ, HomogeneousEliminationData (fun i => σ (a i)) (B *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  have q := h.eval₂ (C.comp σ.toRingHom) (fun i => ∑ j, C (B i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _
  rw [one_mul] at q
  refine ⟨_, q, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e1 : (eval b).comp (C.comp σ.toRingHom) = σ.toRingHom := RingHom.ext fun _ => eval_C _
  have e2 : (fun i => eval b (∑ j, C (B i j) * MvPolynomial.X j)) = fun i => s * (σ.toRingHom ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e1, e2, SiegelGeometry.scaled_corrections_mem_valuation_subring.eval_homogeneous_mul_2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← eval₂_comp]
  exact σ.map_eq_zero_iff.symm
theorem homogeneous_elimination_transport {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {R : A → A → Prop} {σ : ℂ ≃+* ℂ} (B : Matrix κ κ ℂ)
    (h : ∀ x x', R x x' → x ∈ X ∧ x' ∈ X ∧ HomogeneousEliminationData (fun i => σ (θ x i)) (B *ᵥ θ x')) (o : ∀ x' ∈ X, ∃ x, R x x')
    (w : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) W) : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) (prime_degree_bounds_map_cast_int_matrix R W) := by
  obtain ⟨S, a, rfl⟩ := w
  refine ⟨{g ∈ exists_valuation_comparison_family θ | ∃ f ∈ S, ∀ x x', R x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left, Set.ext fun x' =>
    ⟨fun ⟨x, b, r⟩ => ⟨(h _ _ r).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩, fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := o x' b.1
  refine ⟨x, ⟨(h _ _ r).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := semilinear_degree_transfer σ B h1
  exact (e _ _ (h _ _ r).2.2).2 (b.2 (fun z => eval (θ z) Q) ⟨⟨k, Q, q, fun _ => trivial, rfl⟩, _, c,
    fun _ _ r => e _ _ (h _ _ r).2.2⟩)
theorem homogeneous_elimination_comp {κ κ' : Type} [Fintype κ] [Fintype κ'] {σ : ℂ ≃+* ℂ} {A : Matrix κ κ ℂ} {B : Matrix κ' κ' ℂ} {a a' : κ → ℂ}
    {b b' : κ' → ℂ} (h : HomogeneousEliminationData (fun i => σ (a i)) (A *ᵥ a')) (h' : HomogeneousEliminationData (fun i => σ (b i)) (B *ᵥ b')) :
    HomogeneousEliminationData (fun p : κ × κ' => σ (a p.1 * b p.2)) ((of fun p q => A p.1 q.1 * B p.2 q.2) *ᵥ fun q : κ × κ' => a' q.1 * b' q.2) := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨t, t0, e'⟩ := h'
  refine ⟨s * t, mul_ne_zero s0 t0, funext fun p => .trans (b := (A *ᵥ a') p.1 * (B *ᵥ b') p.2) ?_ ?_⟩
  · simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  · simp only [e, e', Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem exists_denominator_dual_derivation_basis (pd : matrix_function_bound) (pm : theta_conjugation_relation) (finite_condition_of_analytic_bounds : analytic_polynomial_bounds) (m0 : integer_exponent_data) : joint_weight_filtration := fun D D' C C' => by
  obtain ⟨E, e, h⟩ := pd D D'
  obtain ⟨P, i⟩ := pm D D' E e h (graded_matrix_ring C) (graded_matrix_ring C')
  refine ⟨E, e, P, h, i, fun M σ z z' w p d m W => ?_⟩
  have k := finite_condition_of_analytic_bounds D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨x, y, u, x', y', v, a, b, -, -, c⟩ := (i _ _ _ _).1 m
  obtain ⟨A, -, a'⟩ := C.lin M σ x y u p d a
  obtain ⟨B, -, b'⟩ := C'.lin M σ x' y' v p d b
  rw [k, k]
  refine homogeneous_elimination_transport (σ := σ) (of fun p q => A p.1 q.1 * B p.2 q.2) (fun s t r =>
    ⟨(P.wf _ _ _ _ r.choose_spec.1).1, (P.wf _ _ _ _ r.choose_spec.1).2.1, ?_⟩) (exists_conjugate_orbit_preimage m0 m p d)
  obtain ⟨s, s', rfl⟩ := exists_frame_coordinates e s
  obtain ⟨t, t', rfl⟩ := exists_frame_coordinates e t
  obtain ⟨⟨u', r1, r2⟩, v', add_le_mul_add_div, mul_pow_add_sq_le⟩ := conjugate_orbit_of_frame_relations i p (c M p) r
  rw [frame_product_coordinates, frame_product_coordinates]
  exact homogeneous_elimination_comp ((a' s (C.wf _ _ _ _ r1).1).2 t u' r1 r2) ((b' s' (C'.wf _ _ _ _ add_le_mul_add_div).1).2 t' v' add_le_mul_add_div mul_pow_add_sq_le)

end finite_scale_index.fib_100.int_102
