import P.NumberFieldCoordinateConditions_M63426
set_option autoImplicit false

noncomputable section
namespace estimate_le_of_index_le.NaturalFinset
open RecursiveComplexity
theorem analytic_composition_bound : Primrec₂ fun a _ : ℕ => 2 * a := (Primrec.nat_double.comp Primrec.fst).to₂
theorem ana_101 : Primrec₂ fun a _ : ℕ => 2 * a + 1 := (Primrec.nat_double_succ.comp Primrec.fst).to₂
theorem projection_eq_of_bracket_eq_zero : Primrec₂ fun a _ : ℕ => a.unpair.2 := (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to₂
theorem transpose_mul_form_eq_form_mul : Primrec₂ fun a i : ℕ => Nat.pair a.unpair.1 i := (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to₂
theorem closed_pair_orbit_bound {f : ℕ → ℕ} (h : Primrec f) : Primrec₂ fun a _ : ℕ => f a := (h.comp Primrec.fst).to₂

section
variable {σ : Type} {L : σ → Type} {Γ : List σ} {φ ψ : ∀ M : ComplexityInterpretation L, RationalMatrixAlgebraConditions M Γ → Prop} {s s' s'' : σ}
theorem symplectic_similitude_restriction (h : DefinableFormula Γ φ) (e : ∀ M x, φ M x ↔ ψ M x) : DefinableFormula Γ ψ := (funext fun M => funext fun x => propext (e M x) : φ = ψ) ▸ h
theorem definable_formula_imp (h : DefinableFormula Γ φ) (h' : DefinableFormula Γ ψ) : DefinableFormula Γ fun M x => φ M x → ψ M x :=
  symplectic_similitude_restriction (h.and h'.not).not fun _ _ => ⟨fun u a => by_contra fun b => u ⟨a, b⟩, fun u a => a.2 (u a.1)⟩
theorem definable_formula_iff (h : DefinableFormula Γ φ) (h' : DefinableFormula Γ ψ) : DefinableFormula Γ fun M x => φ M x ↔ ψ M x := symplectic_similitude_restriction ((definable_formula_imp h h').and (definable_formula_imp h' h)) fun _ _ => iff_def.symm
theorem definable_exists_1 {χ : ∀ M : ComplexityInterpretation L, RationalMatrixAlgebraConditions M (s :: Γ) → Prop} (h : DefinableFormula (s :: Γ) χ) : DefinableFormula Γ fun M e => ∃ x : M.T s, χ M (x, e) := symplectic_similitude_restriction h.not.all.not fun _ _ => not_forall_not
theorem ev {χ : ∀ M : ComplexityInterpretation L, RationalMatrixAlgebraConditions M [] → Prop} (h : DefinableFormula [] χ) (t : χ (eventually_zero_of_wronskian_eq_zero L) ()) : IntegralMatrixHypotheses fun M => χ M () := ⟨χ, h, t, fun _ u => u⟩
theorem torsion_valuation_of_unit_order : IsTerm (s :: Γ) s fun (_ : ComplexityInterpretation L) e => e.1 := .hd Γ s
theorem valuation_bound_of_derivation_basis : IsTerm (s' :: s :: Γ) s fun (_ : ComplexityInterpretation L) e => e.2.1 := IsTerm.tendsto_coeff_sum_smul s' (torsion_valuation_of_unit_order (L := L) (Γ := Γ) (s := s))
theorem pow_lt_of_scaled_bound : IsTerm (s'' :: s' :: s :: Γ) s fun (_ : ComplexityInterpretation L) e => e.2.2.1 := IsTerm.tendsto_coeff_sum_smul s'' (valuation_bound_of_derivation_basis (L := L) (Γ := Γ) (s := s) (s' := s'))
end

abbrev R (M : PadicComplexRealization) (φ : OrthogonalTripotentDecomposition) : M.T .n → M.T .e → Prop := M.partial_derivative_relations (a := .n) (b := .e) (φ.IsSaturated_1 ℂ)
abbrev A (M : PadicComplexRealization) : M.T .e → M.T .n → M.T .k := M.ap (a := .e) (b := .n) (c := .k) fun e i => e i
abbrev N (M : PadicComplexRealization) (f : ℕ → ℕ → ℕ) : M.T .n → M.T .n → M.T .n := M.ap (a := .n) (b := .n) (c := .n) f
abbrev I (M : PadicComplexRealization) : M.T .e → M.T .e → M.T .e := M.ap (a := .e) (b := .e) (c := .e) (rel_index_eq_map_mul_ker (α := ℂ))
abbrev S (M : PadicComplexRealization) (r : ℕ → ℕ → ℕ) : M.T .n → M.T .e → M.T .e := M.ap (a := .n) (b := .e) (c := .e) fun (n : ℕ) (e : E) (i : ℕ) => e (r n i)
section
variable {Γ : List model_pair_subobject} {t t' : ∀ M : PadicComplexRealization, RationalMatrixAlgebraConditions M Γ → M.T .n} {u u' : ∀ M : PadicComplexRealization, RationalMatrixAlgebraConditions M Γ → M.T .e}
theorem definable_relation_of_terms (φ : OrthogonalTripotentDecomposition) (h : IsTerm Γ .n t) (h' : IsTerm Γ .e u) : DefinableFormula Γ fun M x => R M φ (t M x) (u M x) := DefinableFormula.partial_derivative_relations _ h h'
theorem is_term_binary_apply (h : IsTerm Γ .e u) (h' : IsTerm Γ .n t) : IsTerm Γ .k fun M x => A M (u M x) (t M x) := IsTerm.ap _ h h'
theorem is_term_binary_nat (f : ℕ → ℕ → ℕ) (h : IsTerm Γ .n t) (h' : IsTerm Γ .n t') : IsTerm Γ .n fun M x => N M f (t M x) (t' M x) := IsTerm.ap _ h h'
theorem combined_coordinate_index (h : IsTerm Γ .e u) (h' : IsTerm Γ .e u') : IsTerm Γ .e fun M x => I M (u M x) (u' M x) := IsTerm.ap _ h h'
theorem residue_parameter_endomorphism (r : ℕ → ℕ → ℕ) (h : IsTerm Γ .n t) (h' : IsTerm Γ .e u) : IsTerm Γ .e fun M x => S M r (t M x) (u M x) := IsTerm.ap _ h h'
theorem adjoint_relation_of_comparison : IsTerm Γ .n fun (M : PadicComplexRealization) _ => sum_sq_norm_inner_matrix_mul_vec_eq M 0 := IsTerm.matrix_reduction_of_auxiliary_bounds (HasComplexityBound := HasComplexityBound) Γ .n (0 : ℕ)
theorem affine_height_le_of_pullback_vanishes : IsTerm Γ .n fun (M : PadicComplexRealization) _ => sum_sq_norm_inner_matrix_mul_vec_eq M 1 := (is_term_binary_nat (fun a _ => a + 1) (adjoint_relation_of_comparison (Γ := Γ)) adjoint_relation_of_comparison :)
theorem homogeneous_quotient_span_eq_iff : IsTerm Γ .n fun (M : PadicComplexRealization) _ => sum_sq_norm_inner_matrix_mul_vec_eq M 2 := (is_term_binary_nat (fun a _ => a + 1) (affine_height_le_of_pullback_vanishes (Γ := Γ)) affine_height_le_of_pullback_vanishes :)
end
theorem transfer_definable_iff_from_distinguished_model (φ : OrthogonalTripotentDecomposition) {χ : ∀ M : PadicComplexRealization, RationalMatrixAlgebraConditions M [model_pair_subobject.e, model_pair_subobject.n] → Prop} (h : DefinableFormula [model_pair_subobject.e, model_pair_subobject.n] χ) (t : ∀ (a : ℕ) (e : E), φ.IsSaturated_1 ℂ a e ↔ χ (eventually_zero_of_wronskian_eq_zero HasComplexityBound) (e, a, ())) :
    IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ x e, R M φ x e ↔ χ M (e, x, ()) := (ev (definable_formula_iff (definable_relation_of_terms φ valuation_bound_of_derivation_basis torsion_valuation_of_unit_order) h).all.all t).mono fun _ u => u

theorem interleave_even {α : Type} (e e' : ℕ → α) (i : ℕ) : rel_index_eq_map_mul_ker e e' (2 * i) = e i := by
  rw [rel_index_eq_map_mul_ker, if_pos (Nat.mul_mod_right 2 i), Nat.mul_div_cancel_left i two_pos]
theorem interleave_odd_2 {α : Type} (e e' : ℕ → α) (i : ℕ) : rel_index_eq_map_mul_ker e e' (2 * i + 1) = e' i := by
  rw [rel_index_eq_map_mul_ker, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
theorem interleave_congr_prefix {α : Type} {e e' v v' : ℕ → α} {m : ℕ} (h : ∀ i < m, e i = v i) (h' : ∀ i < m, e' i = v' i) : ∀ i < m, rel_index_eq_map_mul_ker e e' i = rel_index_eq_map_mul_ker v v' i := fun i l => by
  rw [rel_index_eq_map_mul_ker, rel_index_eq_map_mul_ker, h _ ((Nat.div_le_self i 2).trans_lt l), h' _ ((Nat.div_le_self i 2).trans_lt l)]

theorem fin (K : Type) [Field K] (φ : OrthogonalTripotentDecomposition) : ∀ n, ∃ m, ∀ e v : ℕ → K, (∀ i < m, e i = v i) → (φ.IsSaturated_1 K n e ↔ φ.IsSaturated_1 K n v) := by
  induction φ with
  | add => exact fun n => ⟨3, fun e v h => show e 0 + e 1 = e 2 ↔ v 0 + v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | mul => exact fun n => ⟨3, fun e v h => show e 0 * e 1 = e 2 ↔ v 0 * v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | one => exact fun n => ⟨1, fun e v h => show e 0 = 1 ↔ v 0 = 1 by rw [h 0 (by omega)]⟩
  | not φ ih => exact fun n => (ih n).imp fun m a e v h => not_congr (a e v h)
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨m, a⟩ := ih n
    obtain ⟨m', b⟩ := ih' n
    exact ⟨m + m', fun e v h => and_congr (a e v fun i l => h i (by omega)) (b e v fun i l => h i (by omega))⟩
  | ex φ ih => exact fun n => (ih n).imp fun m a e v h => exists_congr fun e' => a _ _ (interleave_congr_prefix h fun _ _ => rfl)
  | all φ ih =>
    intro n
    choose m a using ih
    exact ⟨(Finset.range n.unpair.2).sup fun j => m (Nat.pair n.unpair.1 j), fun e v h => forall₂_congr fun j l => a _ e v fun i u =>
      h i (u.trans_le (Finset.le_sup (f := fun j => m (Nat.pair n.unpair.1 j)) (Finset.mem_range.2 l)))⟩
  | exists_polynomial_lift_with_support f r hf hr φ ih =>
    intro n
    obtain ⟨m, a⟩ := ih (f n)
    exact ⟨(Finset.range m).sup (r n) + 1, fun e v h => a _ _ fun i l => h _ (Nat.lt_succ_of_le (Finset.le_sup (f := r n) (Finset.mem_range.2 l)))⟩

theorem eventually_compatible_level_coordinates (rep : mv_polynomial_relation_condition) : IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ e e', eigenvalue_valuation_eq_of_integral_left_mul M (I M e e') = rel_index_eq_map_mul_ker (eigenvalue_valuation_eq_of_integral_left_mul M e) (eigenvalue_valuation_eq_of_integral_left_mul M e') := by
  have s : IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ e e' x, A M (I M e e') (N M (fun a _ => 2 * a) x x) = A M e x ∧ A M (I M e e') (N M (fun a _ => 2 * a + 1) x x) = A M e' x :=
    (ev (L := HasComplexityBound) ((DefinableFormula.eq (Γ := [model_pair_subobject.n, model_pair_subobject.e, model_pair_subobject.e]) (is_term_binary_apply (combined_coordinate_index pow_lt_of_scaled_bound valuation_bound_of_derivation_basis) (is_term_binary_nat (fun a _ => 2 * a) torsion_valuation_of_unit_order torsion_valuation_of_unit_order)) (is_term_binary_apply pow_lt_of_scaled_bound torsion_valuation_of_unit_order)).and
      (DefinableFormula.eq (is_term_binary_apply (combined_coordinate_index pow_lt_of_scaled_bound valuation_bound_of_derivation_basis) (is_term_binary_nat (fun a _ => 2 * a + 1) torsion_valuation_of_unit_order torsion_valuation_of_unit_order)) (is_term_binary_apply valuation_bound_of_derivation_basis torsion_valuation_of_unit_order))).all.all.all fun (e e' : E) (x : ℕ) => ⟨interleave_even e e' x, interleave_odd_2 e e' x⟩).mono fun _ u => u
  refine (s.eve_100 ((rep.1 _ analytic_composition_bound).eve_100 (rep.1 _ ana_101))).mono fun M h e e' => funext fun i => ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [interleave_even]
    exact (congrArg (A M (I M e e')) (h.2.1 j j)).symm.trans (h.1 e e' _).1
  · rw [interleave_odd_2]
    exact (congrArg (A M (I M e e')) (h.2.2 j j)).symm.trans (h.1 e e' _).2

theorem primrec_reindex_representation (rep : mv_polynomial_relation_condition) {r : ℕ → ℕ → ℕ} (hr : Primrec₂ r) : IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ a e, eigenvalue_valuation_eq_of_integral_left_mul M (S M r (sum_sq_norm_inner_matrix_mul_vec_eq M a) e) = fun i => eigenvalue_valuation_eq_of_integral_left_mul M e (r a i) := by
  have s : IntegralMatrixHypotheses fun M : PadicComplexRealization => ∀ x e y, A M (S M r x e) y = A M e (N M r x y) :=
    (ev (L := HasComplexityBound) (DefinableFormula.eq (Γ := [model_pair_subobject.n, model_pair_subobject.e, model_pair_subobject.n]) (is_term_binary_apply (residue_parameter_endomorphism r pow_lt_of_scaled_bound valuation_bound_of_derivation_basis) torsion_valuation_of_unit_order) (is_term_binary_apply valuation_bound_of_derivation_basis (is_term_binary_nat r pow_lt_of_scaled_bound torsion_valuation_of_unit_order))).all.all.all fun _ _ _ => rfl).mono fun _ u => u
  exact (s.eve_100 (rep.1 r hr)).mono fun M h a e => funext fun i => (h.1 _ e _).trans (congrArg (A M e) (h.2 a i))

theorem finite_polynomial_bound_2 : multivariate_polynomial_condition_52 := by
  intro rep exists_bounded_conjugate_fields φ
  induction φ with
  | add =>
    exact (transfer_definable_iff_from_distinguished_model .add (DefinableFormula.eq (IsTerm.ap (c := model_pair_subobject.k) (fun x y : ℂ => x + y) (is_term_binary_apply torsion_valuation_of_unit_order adjoint_relation_of_comparison) (is_term_binary_apply torsion_valuation_of_unit_order affine_height_le_of_pullback_vanishes)) (is_term_binary_apply torsion_valuation_of_unit_order homogeneous_quotient_span_eq_iff)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.1 (eigenvalue_valuation_eq_of_integral_left_mul M e 0) (eigenvalue_valuation_eq_of_integral_left_mul M e 1)).symm)
  | mul =>
    exact (transfer_definable_iff_from_distinguished_model .mul (DefinableFormula.eq (IsTerm.ap (c := model_pair_subobject.k) (fun x y : ℂ => x * y) (is_term_binary_apply torsion_valuation_of_unit_order adjoint_relation_of_comparison) (is_term_binary_apply torsion_valuation_of_unit_order affine_height_le_of_pullback_vanishes)) (is_term_binary_apply torsion_valuation_of_unit_order homogeneous_quotient_span_eq_iff)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.2.1 (eigenvalue_valuation_eq_of_integral_left_mul M e 0) (eigenvalue_valuation_eq_of_integral_left_mul M e 1)).symm)
  | one => exact (transfer_definable_iff_from_distinguished_model .one (DefinableFormula.eq (is_term_binary_apply torsion_valuation_of_unit_order adjoint_relation_of_comparison) (IsTerm.matrix_reduction_of_auxiliary_bounds _ model_pair_subobject.k (1 : ℂ))) fun _ _ => Iff.rfl).mono fun M h F f a e => (h _ e).trans (Eq.congr_right f.2.2.symm)
  | not φ ih => exact ((transfer_definable_iff_from_distinguished_model φ.not (DefinableFormula.not (definable_relation_of_terms φ valuation_bound_of_derivation_basis torsion_valuation_of_unit_order)) fun _ _ => Iff.rfl).eve_100 ih).mono fun M h F f a e => (h.1 _ e).trans (not_congr (h.2 F f a e))
  | and φ ψ ih ih' =>
    exact ((transfer_definable_iff_from_distinguished_model (φ.and ψ) (DefinableFormula.and (definable_relation_of_terms φ valuation_bound_of_derivation_basis torsion_valuation_of_unit_order) (definable_relation_of_terms ψ valuation_bound_of_derivation_basis torsion_valuation_of_unit_order)) fun _ _ => Iff.rfl).eve_100 (ih.eve_100 ih')).mono fun M h F f a e =>
      (h.1 _ e).trans (and_congr (h.2.1 F f a e) (h.2.2 F f a e))
  | ex φ ih =>
    refine ((transfer_definable_iff_from_distinguished_model φ.ex (definable_exists_1 (s := model_pair_subobject.e) (definable_relation_of_terms φ pow_lt_of_scaled_bound (combined_coordinate_index valuation_bound_of_derivation_basis torsion_valuation_of_unit_order))) fun _ _ => Iff.rfl).eve_100 (ih.eve_100 ((eventually_compatible_level_coordinates rep).eve_100 exists_bounded_conjugate_fields))).mono fun M h F f a e => (h.1 _ e).trans ?_
    obtain ⟨m, hm⟩ := @fin _ F φ a
    have k : ∀ e', R M φ (sum_sq_norm_inner_matrix_mul_vec_eq M a) (I M e e') ↔ @OrthogonalTripotentDecomposition.IsSaturated_1 _ F φ a (rel_index_eq_map_mul_ker (eigenvalue_valuation_eq_of_integral_left_mul M e) (eigenvalue_valuation_eq_of_integral_left_mul M e')) := fun e' => by
      rw [← h.2.2.1 e e']
      exact h.2.1 F f a _
    refine ⟨fun ⟨e', u⟩ => ⟨_, (k e').1 u⟩, fun ⟨v, u⟩ => ?_⟩
    obtain ⟨e', he⟩ := h.2.2.2.2 v m
    exact ⟨e', (k e').2 ((hm _ _ (interleave_congr_prefix (fun _ _ => rfl) he)).2 u)⟩
  | all φ ih =>
    refine ((transfer_definable_iff_from_distinguished_model φ.all (DefinableFormula.all (s := model_pair_subobject.n) (definable_formula_imp (DefinableFormula.partial_derivative_relations (a := model_pair_subobject.n) (b := model_pair_subobject.n) (fun x y : ℕ => x < y) torsion_valuation_of_unit_order (is_term_binary_nat (fun a _ => a.unpair.2) pow_lt_of_scaled_bound pow_lt_of_scaled_bound))
      (definable_relation_of_terms φ (is_term_binary_nat (fun a i => Nat.pair a.unpair.1 i) pow_lt_of_scaled_bound torsion_valuation_of_unit_order) valuation_bound_of_derivation_basis))) fun _ _ => Iff.rfl).eve_100 (ih.eve_100 (rep.2.eve_100 ((rep.1 _ projection_eq_of_bracket_eq_zero).eve_100 (rep.1 _ transpose_mul_form_eq_form_mul))))).mono
        fun M h F f a e => (h.1 _ e).trans ?_
    have l : ∀ y, M.partial_derivative_relations (a := .n) (b := .n) (fun x y : ℕ => x < y) y (N M (fun a _ => a.unpair.2) (sum_sq_norm_inner_matrix_mul_vec_eq M a) (sum_sq_norm_inner_matrix_mul_vec_eq M a)) ↔ ∃ i < a.unpair.2, y = sum_sq_norm_inner_matrix_mul_vec_eq M i := fun y =>
      (iff_of_eq (congrArg (M.partial_derivative_relations (a := .n) (b := .n) (fun x y : ℕ => x < y) y) (h.2.2.2.1 a a))).trans (h.2.2.1 y _)
    have k : ∀ i, R M φ (N M (fun a i => Nat.pair a.unpair.1 i) (sum_sq_norm_inner_matrix_mul_vec_eq M a) (sum_sq_norm_inner_matrix_mul_vec_eq M i)) e ↔ @OrthogonalTripotentDecomposition.IsSaturated_1 _ F φ (Nat.pair a.unpair.1 i) (eigenvalue_valuation_eq_of_integral_left_mul M e) := fun i =>
      (iff_of_eq (congrArg (fun x => R M φ x e) (h.2.2.2.2 a i))).trans (h.2.1 F f _ e)
    refine ⟨fun u i b => (k i).1 (u _ ((l _).2 ⟨i, b, rfl⟩)), fun u y b => ?_⟩
    obtain ⟨i, c, rfl⟩ := (l y).1 b
    exact (k i).2 (u i c)
  | exists_polynomial_lift_with_support g r hg hr φ ih =>
    refine ((transfer_definable_iff_from_distinguished_model (.exists_polynomial_lift_with_support g r hg hr φ) (definable_relation_of_terms φ (is_term_binary_nat (fun a _ => g a) valuation_bound_of_derivation_basis valuation_bound_of_derivation_basis) (residue_parameter_endomorphism r valuation_bound_of_derivation_basis torsion_valuation_of_unit_order)) fun _ _ => Iff.rfl).eve_100 (ih.eve_100 ((primrec_reindex_representation rep hr).eve_100 (rep.1 _ (closed_pair_orbit_bound hg))))).mono
      fun M h F f a e => (h.1 _ e).trans ?_
    exact (iff_of_eq (congrArg (fun x => R M φ x (S M r (sum_sq_norm_inner_matrix_mul_vec_eq M a) e)) (h.2.2.2 a a))).trans ((h.2.1 F f _ _).trans
      (iff_of_eq (congrArg (@OrthogonalTripotentDecomposition.IsSaturated_1 _ F φ (g a)) (h.2.2.1 a e))))
end estimate_le_of_index_le.NaturalFinset
