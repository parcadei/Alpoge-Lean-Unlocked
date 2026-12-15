import Mathlib
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
open Matrix Polynomial
variable {n : ℕ}
abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
section
variable {R : Type} [CommRing R] {P g g' : M n R}
def deriv_eval_eq_sum_linear_coeff_mul_deriv (P g : M n R) : R := (P * g * P + (1 - P)).det
theorem coordinate_derivative_product_rule (i : P * P = P) (h : P * g = P * g * P ∨ g' * P = P * g' * P) : deriv_eval_eq_sum_linear_coeff_mul_deriv P (g * g') = deriv_eval_eq_sum_linear_coeff_mul_deriv P g * deriv_eval_eq_sum_linear_coeff_mul_deriv P g' := by
  have i' : ∀ A, P * (P * A) = P * A := fun A => by rw [← mul_assoc, i]
  have e : P * (g * (g' * P)) = P * (g * (P * (g' * P))) := h.elim (fun h => by rw [← mul_assoc, h]; simp only [mul_assoc])
    fun h => by rw [← mul_assoc P g', ← h]
  rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, deriv_eval_eq_sum_linear_coeff_mul_deriv, deriv_eval_eq_sum_linear_coeff_mul_deriv, ← det_mul]
  congr 1
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, i, i', ← e]
  abel
theorem idempotent_transform_one (i : P * P = P) : deriv_eval_eq_sum_linear_coeff_mul_deriv P 1 = 1 := by rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, mul_one, i, add_sub_cancel, det_one]
theorem pderiv_map_1 {R' : Type} [CommRing R'] (φ : R →+* R') (P g : M n R) : φ (deriv_eval_eq_sum_linear_coeff_mul_deriv P g) = deriv_eval_eq_sum_linear_coeff_mul_deriv (φ.mapMatrix P) (φ.mapMatrix g) := by
  rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, RingHom.map_det, map_add, map_mul, map_mul, map_sub, map_one, deriv_eval_eq_sum_linear_coeff_mul_deriv]
variable (R) in
def algebraic_independent_of_adjoin_eq_top (p : Fin n → Prop) [DecidablePred p] : M n R := diagonal fun a => if p a then 1 else 0
variable {p : Fin n → Prop} [DecidablePred p]
theorem residual_matrix_idempotent : algebraic_independent_of_adjoin_eq_top R p * algebraic_independent_of_adjoin_eq_top R p = algebraic_independent_of_adjoin_eq_top R p := by
  rw [algebraic_independent_of_adjoin_eq_top, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem algebraic_independent_comp_ring_hom {R' : Type} [CommRing R'] (φ : R →+* R') : φ.mapMatrix (algebraic_independent_of_adjoin_eq_top R p) = algebraic_independent_of_adjoin_eq_top R' p := by
  rw [algebraic_independent_of_adjoin_eq_top, RingHom.mapMatrix_apply, diagonal_map (map_zero φ)]; congr 1; funext a; split_ifs <;> simp
theorem conjugation_matrix_formula (h : ∀ a b, p a → ¬p b → g a b = 0) : algebraic_independent_of_adjoin_eq_top R p * g = algebraic_independent_of_adjoin_eq_top R p * g * algebraic_independent_of_adjoin_eq_top R p := Matrix.ext fun a b => by
  rw [algebraic_independent_of_adjoin_eq_top, mul_diagonal, diagonal_mul]
  by_cases s : p a <;> by_cases t : p b <;> simp [s, t, h]
theorem residual_conjugation_formula (h : ∀ a b, ¬p a → p b → g a b = 0) : g * algebraic_independent_of_adjoin_eq_top R p = algebraic_independent_of_adjoin_eq_top R p * g * algebraic_independent_of_adjoin_eq_top R p := Matrix.ext fun a b => by
  rw [algebraic_independent_of_adjoin_eq_top, mul_diagonal, mul_diagonal, diagonal_mul]
  by_cases s : p a <;> by_cases t : p b <;> simp [s, t, h]
variable (ht : Fin n → ℤ) (I : Finset ℤ)
def LocalMatrixAlgebraData (g : M n R) : R := ∏ c ∈ I, deriv_eval_eq_sum_linear_coeff_mul_deriv (algebraic_independent_of_adjoin_eq_top R fun a => c ≤ ht a) g
variable {ht I}
theorem local_matrix_data_mul (h : (∀ a b, ht b < ht a → g a b = 0) ∨ ∀ a b, ht a < ht b → g' a b = 0) : LocalMatrixAlgebraData ht I (g * g') = LocalMatrixAlgebraData ht I g * LocalMatrixAlgebraData ht I g' := by
  rw [LocalMatrixAlgebraData, LocalMatrixAlgebraData, LocalMatrixAlgebraData, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => coordinate_derivative_product_rule residual_matrix_idempotent (h.imp (fun h => conjugation_matrix_formula fun a b s t => h a b (by omega))
    fun h => residual_conjugation_formula fun a b s t => h a b (by omega))
theorem local_matrix_invariant_one : LocalMatrixAlgebraData ht I (1 : M n R) = 1 := Finset.prod_eq_one fun _ _ => idempotent_transform_one residual_matrix_idempotent
theorem map_local_matrix_algebra {R' : Type} [CommRing R'] (φ : R →+* R') (g : M n R) : φ (LocalMatrixAlgebraData ht I g) = LocalMatrixAlgebraData ht I (φ.mapMatrix g) := by
  simp only [LocalMatrixAlgebraData, map_prod, pderiv_map_1, algebraic_independent_comp_ring_hom]
theorem local_matrix_invariant_mem_subring {S : Subring R} (h : ∀ a b, g a b ∈ S) : LocalMatrixAlgebraData ht I g ∈ S := by
  have := map_local_matrix_algebra (ht := ht) (I := I) S.subtype (of fun a b => ⟨g a b, h a b⟩)
  exact (show _ = LocalMatrixAlgebraData ht I g from this) ▸ Subtype.mem _
theorem matrix_mul_entry_mem {S : Subring R} (h : ∀ a b, g a b ∈ S) (h' : ∀ a b, g' a b ∈ S) (a b) : (g * g') a b ∈ S := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem local_matrix_invariant_constant_coeff (W : M n R[X]) : (LocalMatrixAlgebraData ht I (1 + (X : R[X]) • W)).coeff 0 = 1 ∧
    (LocalMatrixAlgebraData ht I (1 + (X : R[X]) • W)).coeff 1 = ∑ c ∈ I, ∑ a, if c ≤ ht a then (W a a).coeff 0 else 0 := by
  induction I using Finset.cons_induction with
  | empty => simp [LocalMatrixAlgebraData, coeff_one]
  | cons c I h ih =>
    have e : ∀ P : M n R[X], P * P = P → ∃ q, deriv_eval_eq_sum_linear_coeff_mul_deriv P (1 + (X : R[X]) • W) = 1 + (P * W).trace * X + q * X * X := fun P i => ⟨_, by
      rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, mul_add, add_mul, mul_one, i, mul_smul_comm, smul_mul_assoc, add_right_comm, add_sub_cancel, det_one_add_smul,
        trace_mul_comm, ← mul_assoc, i, pow_two, ← mul_assoc]⟩
    obtain ⟨q, e⟩ := e (algebraic_independent_of_adjoin_eq_top _ fun a => c ≤ ht a) residual_matrix_idempotent
    rw [LocalMatrixAlgebraData] at ih ⊢
    rw [Finset.prod_cons, Finset.sum_cons, mul_coeff_zero, mul_coeff_one, ih.1, ih.2, e]
    have : ((algebraic_independent_of_adjoin_eq_top R[X] fun a => c ≤ ht a) * W).trace.coeff 0 = ∑ a, if c ≤ ht a then (W a a).coeff 0 else 0 := by
      rw [trace, finset_sum_coeff]
      exact Finset.sum_congr rfl fun a _ => by rw [diag_apply, algebraic_independent_of_adjoin_eq_top, diagonal_mul]; split_ifs <;> simp
    simp [coeff_one, coeff_mul_X, this, add_comm]
end
variable {K : Type} [NormedField K] {ι : Type}
variable (ι K) in
def ProductCoordinateModel : Subring (ι → K) where
  carrier := {f | ∃ C, ∀ i, ‖f i‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨C, a⟩ ⟨D, b⟩ => ⟨C + D, fun i => norm_add_le_of_le (a i) (b i)⟩
  neg_mem' := fun ⟨C, a⟩ => ⟨C, fun i => (norm_neg _).trans_le (a i)⟩
  mul_mem' := fun ⟨C, a⟩ ⟨D, b⟩ => ⟨C * D, fun i => norm_mul_le_of_le (a i) (b i)⟩
theorem const_mem_product_model (c : K) : (fun _ => c) ∈ ProductCoordinateModel K ι := ⟨‖c‖, fun _ => le_rfl⟩
theorem product_model_diagonal_selection {κ : Type} {s : Set κ} (hs : s.Finite) {f : κ → ι → K} {p : ι → κ} (hp : ∀ i, p i ∈ s) (h : ∀ q ∈ s, f q ∈ ProductCoordinateModel K ι) :
    (fun i => f (p i) i) ∈ ProductCoordinateModel K ι := by
  haveI := hs.to_subtype
  choose C hC using fun q : s => h q.1 q.2
  obtain ⟨D, hD⟩ := Finite.exists_le C
  exact ⟨D, fun i => (hC ⟨_, hp i⟩ i).trans (hD _)⟩
theorem sum_basis_eq_double_sum {κ : Type} (s : Finset κ) {f : κ → ι → K} (h : ∀ q ∈ s, f q ∈ ProductCoordinateModel K ι) : (fun i => ∑ q ∈ s, f q i) ∈ ProductCoordinateModel K ι := by
  convert sum_mem h using 1; funext i; simp
theorem mul_mem_product_model {f g : ι → K} (a : f ∈ ProductCoordinateModel K ι) (b : g ∈ ProductCoordinateModel K ι) : (fun i => f i * g i) ∈ ProductCoordinateModel K ι := mul_mem a b
theorem binary_map_height_bound [CharZero K] (p : (ι → K)[X]) (h : ∀ s : ℕ, p.eval (s : ι → K) ∈ ProductCoordinateModel K ι) : p.coeff 1 ∈ ProductCoordinateModel K ι := by
  classical
  convert sum_basis_eq_double_sum (Finset.range (p.natDegree + 1)) fun s _ => mul_mem_product_model (h s)
    (const_mem_product_model ((Lagrange.basis (Finset.range (p.natDegree + 1)) (Nat.cast : ℕ → K) s).coeff 1)) using 1
  funext i
  have := congrArg (·.coeff 1) (Lagrange.eq_interpolate (s := Finset.range (p.natDegree + 1)) (v := (Nat.cast : ℕ → K))
    (f := p.map (Pi.evalRingHom (fun _ => K) i)) Nat.cast_injective.injOn (by
      rw [Finset.card_range]; exact degree_map_le.trans_lt (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))))
  simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul, coeff_map, eval_natCast_map] at this
  exact this
def entries_mem_product_coordinate_model (g : ι → M n K) : Prop := ∀ a b, (fun i => g i a b) ∈ ProductCoordinateModel K ι
variable {g g' : ι → M n K}
theorem entries_mem_product_coordinate_model.mul (h : entries_mem_product_coordinate_model g) (h' : entries_mem_product_coordinate_model g') : entries_mem_product_coordinate_model fun i => g i * g' i := fun a b => by
  simp only [Matrix.mul_apply]; exact sum_basis_eq_double_sum _ fun s _ => mul_mem_product_model (h a s) (h' s b)
theorem entries_mem_product_coordinate_model.const (A : M n K) : entries_mem_product_coordinate_model fun _ : ι => A := fun _ _ => const_mem_product_model _
theorem entries_mem_product_coordinate_model.fin {s : Set (M n K)} (hs : s.Finite) (h : ∀ i, g i ∈ s) : entries_mem_product_coordinate_model g := fun a b =>
  product_model_diagonal_selection hs (f := fun A _ => A a b) h fun _ _ => const_mem_product_model _
theorem entries_mem_product_coordinate_model.trdeg_of_independent_coordinate_polynomials (h : entries_mem_product_coordinate_model g) : entries_mem_product_coordinate_model fun i => (g i)ᵀ := fun a b => h b a
theorem matrix_family_iff_uniform_entry_bound : entries_mem_product_coordinate_model g ↔ ∃ C, ∀ i a b, ‖g i a b‖ ≤ C := by
  refine ⟨fun h => ?_, fun ⟨C, h⟩ a b => ⟨C, fun i => h i a b⟩⟩
  choose C hC using h
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : Fin n × Fin n => C p.1 p.2
  exact ⟨D, fun i a b => (hC a b i).trans (hD (a, b))⟩
theorem finsum_over_fiber_eq_base_add_ite [CharZero K] {ht : Fin n → ℤ} {I : Finset ℤ} {N : ℕ} (n0 : ∀ i, g i ^ N = 0)
    (h : ∀ s : ℕ, (fun i => LocalMatrixAlgebraData ht I (IsNilpotent.exp ((s : K) • g i))) ∈ ProductCoordinateModel K ι) :
    (fun i => ∑ c ∈ I, ∑ a, if c ≤ ht a then g i a a else 0) ∈ ProductCoordinateModel K ι := by
  let W : M n (ι → K)[X] := of fun a b => ∑ k ∈ Finset.range (N + 1), C (fun i => ((((k + 1).factorial : ℕ) : ℚ)⁻¹ • g i ^ (k + 1)) a b) * X ^ k
  have := binary_map_height_bound (LocalMatrixAlgebraData ht I (1 + (X : (ι → K)[X]) • W)) fun s => by
    convert h s using 1
    funext i
    refine (map_local_matrix_algebra ((Pi.evalRingHom (fun _ => K) i).comp (evalRingHom (s : ι → K))) _).trans (congrArg _ ?_)
    rw [IsNilpotent.exp_eq_sum (k := N + 1 + 1) (by rw [_root_.smul_pow, pow_succ (g i), pow_succ (g i), n0,
      zero_mul, zero_mul, smul_zero]), Finset.sum_range_succ', map_add, map_one, add_comm]
    congr 1
    · ext a b
      simp only [W, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, of_apply, smul_eq_mul, map_mul, map_sum, map_pow, RingHom.comp_apply,
        coe_evalRingHom, eval_X, eval_C, Pi.evalRingHom_apply, Pi.natCast_apply, Matrix.sum_apply, Finset.mul_sum, _root_.smul_pow, Rat.smul_def]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp
  rw [(local_matrix_invariant_constant_coeff W).2] at this
  convert this using 1
  funext i
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp [W, Finset.sum_range_succ']
  · rfl
variable {Y : Type}
variable (ι K Y) in
def LevelFieldConditions : Subring (ι → Y → K) where
  carrier := {f | ∃ W : Submodule K (Y → K), W.FG ∧ ∀ i, f i ∈ W}
  zero_mem' := ⟨⊥, Submodule.fg_bot, fun _ => zero_mem _⟩
  one_mem' := ⟨_, Submodule.fg_span_singleton 1, fun _ => Submodule.mem_span_singleton_self _⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sup c, fun i => Submodule.add_mem_sup (b i) (d i)⟩
  neg_mem' := fun ⟨W, a, b⟩ => ⟨W, a, fun i => neg_mem (b i)⟩
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, fun i => Submodule.mul_mem_mul (b i) (d i)⟩
theorem prime_quotient_substitution_relations {φ : ι → Y → K} (h : φ ∈ LevelFieldConditions K ι Y) (nz : ∀ y, ∃ i, φ i y ≠ 0) : ∃ (s : Set ι) (p : Y → ι), s.Finite ∧ (∀ y, p y ∈ s) ∧
    (∀ y, φ (p y) y ≠ 0) ∧ ∀ i, (fun y => φ i y / φ (p y) y) ∈ ProductCoordinateModel K Y := by
  obtain ⟨W, a, b⟩ := h
  obtain ⟨t, t1, t2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range φ)).1
    (a.of_le (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact b i)))
  obtain ⟨s, s1, s2⟩ := t.finite_toSet.exists_subset_finite_image_eq (s := Set.univ) (f := φ) (by rwa [Set.image_univ]) |>.imp fun _ h => h.2
  have k : ∀ {P : (Y → K) → Prop}, (∀ j ∈ s, P (φ j)) → P 0 → (∀ f g, P f → P g → P (f + g)) → (∀ (c : K) f, P f → P (c • f)) → ∀ i, P (φ i) :=
    fun {P} p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul i => Submodule.span_induction (p := fun f _ => P f) (by rw [← s2]; rintro _ ⟨j, q, rfl⟩; exact p1 j q) p2
      (fun f g _ _ => projection_eq_of_bracket_eq_zero f g) (fun c f _ => transpose_mul_form_eq_form_mul c f) (t2 ▸ Submodule.subset_span ⟨i, rfl⟩ : φ i ∈ Submodule.span K (t : Set (Y → K)))
  have z : ∀ y, ∃ j ∈ s, φ j y ≠ 0 := fun y => by
    by_contra! f
    obtain ⟨i, e⟩ := nz y
    exact e (k (P := fun f => f y = 0) f rfl (fun _ _ a b => by simp [a, b]) (fun _ _ a => by simp [a]) i)
  choose p p1 p2 using fun y => Set.exists_max_image s (fun j => ‖φ j y‖) s1 ((z y).imp fun _ h => h.1)
  refine ⟨s, p, s1, p1, fun y e => ?_, k (P := fun f => (fun y => f y / φ (p y) y) ∈ ProductCoordinateModel K Y) (fun j q => ⟨1, fun y => ?_⟩)
    ⟨0, by simp⟩ (fun f g a b => ?_) fun c f a => ?_⟩
  · obtain ⟨j, q, r⟩ := z y
    exact r (by simpa [e] using p2 y j q)
  · rw [norm_div]; exact div_le_one_of_le₀ (p2 y j q) (norm_nonneg _)
  · convert add_mem a b using 1; funext y; exact add_div _ _ _
  · convert mul_mem_product_model (const_mem_product_model c) a using 1; funext y; exact mul_div_assoc _ _ _
theorem translated_matrix_invariant_mem_level_field {ht : Fin n → ℤ} {I : Finset ℤ} (k k' : ι → M n K) (g : Y → M n K) : (fun i y => LocalMatrixAlgebraData ht I (k i * g y * k' i)) ∈ LevelFieldConditions K ι Y := by
  have c : ∀ f : ι → K, (fun i _ => f i) ∈ LevelFieldConditions K ι Y := fun f => ⟨_, Submodule.fg_span_singleton 1, fun i =>
    Submodule.mem_span_singleton.2 ⟨f i, funext fun _ => by simp⟩⟩
  have c' : ∀ f : Y → K, (fun _ => f) ∈ LevelFieldConditions K ι Y := fun f => ⟨_, Submodule.fg_span_singleton f, fun _ => Submodule.mem_span_singleton_self _⟩
  obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ Z : M n (ι → Y → K), (∀ a b, Z a b ∈ LevelFieldConditions K ι Y) ∧ ∀ i y a b, Z a b i y = (k i * g y * k' i) a b :=
    ⟨of fun a b => ∑ t, (∑ s, (fun i _ => k i a s) * fun _ y => g y s t) * fun i _ => k' i t b, fun a b => by
      rw [of_apply]; exact sum_mem fun t _ => mul_mem (sum_mem fun s _ => mul_mem (c _) (c' _)) (c _), fun i y a b => by
      simp only [of_apply, Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply]⟩
  rw [show (fun i y => LocalMatrixAlgebraData ht I (k i * g y * k' i)) = LocalMatrixAlgebraData ht I Z from funext fun i => funext fun y => ((map_local_matrix_algebra
    ((Pi.evalRingHom (fun _ => K) y).comp (Pi.evalRingHom (fun _ => Y → K) i)) Z).trans (congrArg _ (Matrix.ext (determinant_product_equations_of_fintype i y)))).symm]
  exact local_matrix_invariant_mem_subring map_zeta_ratio_inv_action
theorem exists_finite_valuation_cover_2 {K : Type} [NontriviallyNormedField K] [ProperSpace K] (V : Submodule K (M n K)) {δ : M n K → K} (c : Continuous δ) {N : ℕ}
    (is_compatible_lie_extension : N ≠ 0) (h : ∀ (t : K) x, δ (t • x) = t ^ N * δ x) (nz : ∀ x ∈ V, x ≠ 0 → δ x ≠ 0) {g : ι → M n K} (hg : ∀ i, g i ∈ V)
    (b : (fun i => δ (g i)) ∈ ProductCoordinateModel K ι) : entries_mem_product_coordinate_model g := by
  letI : NormedAddCommGroup (M n K) := Matrix.normedAddCommGroup
  letI : NormedSpace K (M n K) := Matrix.normedSpace
  haveI : ProperSpace (M n K) := FiniteDimensional.proper K _
  obtain ⟨μ, m0, hμ⟩ := ((isCompact_sphere (0 : M n K) 1).inter_left V.closed_of_finiteDimensional).exists_forall_le' c.norm.continuousOn
    (a := 0) fun x p => norm_pos_iff.2 (nz x p.1 fun e => by simpa [e] using p.2)
  obtain ⟨C, hC⟩ := b
  refine matrix_family_iff_uniform_entry_bound.2 ⟨max 1 (C / μ), fun i a b => ?_⟩
  haveI : Nonempty (Fin n × Fin n) := ⟨(a, b)⟩
  obtain ⟨q, hq⟩ := Finite.exists_max fun q : Fin n × Fin n => ‖g i q.1 q.2‖
  refine (hq (a, b)).trans ((le_or_gt _ 1).elim le_max_of_le_left fun o => le_max_of_le_right ?_)
  have t0 : g i q.1 q.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans o)
  have e : ‖g i‖ = ‖g i q.1 q.2‖ := le_antisymm ((Matrix.norm_le_iff (norm_nonneg _)).2 fun a b => hq (a, b))
    (Matrix.norm_entry_le_entrywise_sup_norm _)
  have := hμ ((g i q.1 q.2)⁻¹ • g i) ⟨V.smul_mem _ (hg i), by rw [mem_sphere_zero_iff_norm, norm_smul, e, ← norm_mul, inv_mul_cancel₀ t0, norm_one]⟩
  have f : ‖δ (g i)‖ ≤ C := hC i
  rw [← smul_inv_smul₀ t0 (g i), h, norm_mul, norm_pow] at f
  exact (le_div_iff₀ m0).2 ((mul_le_mul (le_self_pow₀ o.le is_compatible_lie_extension) this m0.le (by positivity)).trans f)

end finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
