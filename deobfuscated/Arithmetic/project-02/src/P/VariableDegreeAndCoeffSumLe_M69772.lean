import P.OrderedRootData_M33554
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialRelations_1
open w_arith.EffectiveForm_1 MvPolynomial
open scoped Classical

section Bounds
variable {σ : Type}

theorem homogeneous_bound_ite_variable {g : ℕ} {p : MvPolynomial σ ℤ} (h : V.EffectiveForm_1.Bounded_1 g p) : primrec_homogeneous_vanishing_bound p ≤ g + 2 ^ g :=
  Nat.add_le_add h.1 h.2

theorem bounded_by_effective_height (p : MvPolynomial σ ℤ) : V.EffectiveForm_1.Bounded_1 (primrec_homogeneous_vanishing_bound p) p :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

theorem bounded_homogeneous_vanishing {P : Type} [Pol_100 P] {W : P → Type} {p : ∀ π, MvPolynomial (W π) ℤ} {g : P → ℕ} (hg : SublatticeShiftAndTailConditions g)
    (h : ∀ π, V.EffectiveForm_1.Bounded_1 (g π) (p π)) : SublatticeShiftAndTailConditions fun π => primrec_homogeneous_vanishing_bound (p π) :=
  (hg.add ((SublatticeShiftAndTailConditions.const 2).pow hg)).hei_100 fun π => homogeneous_bound_ite_variable (h π)

variable (local_basis_condition : V.EffectiveForm_1.bombieri_lang_height_conjecture_1)
include local_basis_condition

theorem effective_form_bounded_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (le : g ≤ g') (h : V.EffectiveForm_1.Bounded_1 g P) : V.EffectiveForm_1.Bounded_1 g' P :=
  (local_basis_condition σ σ g g' P P).1 le h
theorem variable_degree_and_coeff_sum_le (i : σ) : V.EffectiveForm_1.Bounded_1 1 (X i : MvPolynomial σ ℤ) := (local_basis_condition σ σ 0 0 0 0).2.2.1 i
theorem bounded_constant {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : V.EffectiveForm_1.Bounded_1 g (C m : MvPolynomial σ ℤ) :=
  (local_basis_condition σ σ g g 0 0).2.2.2.1 m h
theorem bounded_neg_3 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.EffectiveForm_1.Bounded_1 g P) : V.EffectiveForm_1.Bounded_1 g (-P) :=
  (local_basis_condition σ σ g g P P).2.2.2.2.1 h
theorem bounded_add_1 {g : ℕ} {P Q : MvPolynomial σ ℤ} (h : V.EffectiveForm_1.Bounded_1 g P) (h' : V.EffectiveForm_1.Bounded_1 g Q) :
    V.EffectiveForm_1.Bounded_1 (g + 1) (P + Q) := (local_basis_condition σ σ g g P Q).2.2.2.2.2.1 h h'
theorem bounded_pow_5 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.EffectiveForm_1.Bounded_1 g P) (k : ℕ) : V.EffectiveForm_1.Bounded_1 (k * g) (P ^ k) :=
  (local_basis_condition σ σ g g P P).2.2.2.2.2.2.2.1 h k
theorem bounded_rename_1 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.EffectiveForm_1.Bounded_1 g P) (f : σ → τ) :
    V.EffectiveForm_1.Bounded_1 g (rename f P) := (local_basis_condition σ τ g g P P).2.2.2.2.2.2.2.2.2.1 h f
theorem fourier_expansion_linear_combination {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.EffectiveForm_1.Bounded_1 g (f i)) :
    V.EffectiveForm_1.Bounded_1 (g + s.card) (∑ i ∈ s, f i) := ((local_basis_condition σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1
theorem exists_height_bound_of_log_norm_le {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.EffectiveForm_1.Bounded_1 g (f i)) :
    V.EffectiveForm_1.Bounded_1 (s.card * g) (∏ i ∈ s, f i) := ((local_basis_condition σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2
theorem bounded_det_1 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, V.EffectiveForm_1.Bounded_1 g (M i j)) : V.EffectiveForm_1.Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (local_basis_condition σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Bounds

theorem bounded_locus_mono {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_locus_condition b R) (le : b ≤ b') : bounded_locus_condition b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

variable {Γ : AnalyticLocalSection}

theorem parameterized_of_scalar_family {φ : ∀ π, Γ.X π → ℂ} (h : scalar_family_condition Γ φ) : parameterized_family_condition Γ (fun _ => Unit) fun π x _ => φ π x :=
  h.pull (Hom.reindex_projection Γ _)

theorem parameterized_family_sum {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} {a' : ∀ π, Γ.X π → W' π → ℂ}
    (h : parameterized_family_condition Γ W a) (h' : parameterized_family_condition Γ W' a') :
    parameterized_family_condition Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  obtain ⟨B, hB, hle⟩ := hc.exists_uniform_eventual_bound
  obtain ⟨B', hB', hle'⟩ := hc'.exists_uniform_eventual_bound
  refine ⟨fun p => B p.1 + B' p.1, (hB.add hB').comp (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support SublatticeShiftAndTailConditions.id'), fun p => ?_⟩
  obtain ⟨π, j⟩ := p
  cases j with
  | inl w =>
    obtain ⟨R, d, e⟩ := h ⟨π, w⟩
    exact ⟨R, bounded_locus_mono d ((hle π w).trans (Nat.le_add_right _ _)), e⟩
  | inr w =>
    obtain ⟨R, d, e⟩ := h' ⟨π, w⟩
    exact ⟨R, bounded_locus_mono d ((hle' π w).trans (Nat.le_add_left _ _)), e⟩

variable (local_basis_condition : V.EffectiveForm_1.bombieri_lang_height_conjecture_1) (D : PredicateClosureAxioms)

include D in
theorem unit_projection_condition : scalar_family_condition (Γ.exists_exponential_counting_parameters fun _ => Unit) fun _ x => x.2 () :=
  (D.var (Γ := Γ) fun _ => Unit).pullback_of_parameter_condition (Hom.exists_root_reflection_matrix _) fun _ => ()

include D in
theorem scalar_family_eq {φ ψ : ∀ π, Γ.X π → ℂ} (h : scalar_family_condition Γ φ) (h' : scalar_family_condition Γ ψ) : matrix_abs_value Γ fun π x => φ π x = ψ π x :=
  D.subst (W := fun _ => Unit) (R := fun π x w => w () = ψ π x) (a := fun π x _ => φ π x) h' (parameterized_of_scalar_family h)

include D in
theorem scalar_family_of_reindex {φ : ∀ π, Γ.X π → ℂ} (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), scalar_family_condition Γ' a →
    matrix_abs_value Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) : scalar_family_condition Γ φ :=
  h _ (Hom.family_projection Γ fun _ => Unit) (fun _ x => x.2 ()) (unit_projection_condition D)

include local_basis_condition D in
theorem scalar_family_aeval {W : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : SublatticeShiftAndTailConditions fun π => primrec_homogeneous_vanishing_bound (p π)) (ha : parameterized_family_condition Γ W a) : scalar_family_condition Γ fun π x => aeval (a π x) (p π) := by
  have hq : SublatticeShiftAndTailConditions fun π => primrec_homogeneous_vanishing_bound (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) :=
    bounded_homogeneous_vanishing (g := fun π => max 1 (primrec_homogeneous_vanishing_bound (p π)) + 1) (((SublatticeShiftAndTailConditions.const 1).max hp).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact bounded_add_1 local_basis_condition (effective_form_bounded_mono local_basis_condition (le_max_left _ _) (variable_degree_and_coeff_sum_le local_basis_condition _))
        (bounded_neg_3 local_basis_condition (bounded_rename_1 local_basis_condition (effective_form_bounded_mono local_basis_condition (le_max_right _ _) (bounded_by_effective_height _)) _))
  have hz : matrix_abs_value ((Γ.exists_exponential_counting_parameters fun _ => Unit).exists_exponential_counting_parameters fun π => Unit ⊕ W π) fun π x =>
      aeval x.2 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0 := D.zero _ hq
  have he : parameterized_family_condition (Γ.exists_exponential_counting_parameters fun _ => Unit) (fun π => Unit ⊕ W π) fun π x => Sum.elim x.2 (a π x.1) :=
    parameterized_family_sum (D.var fun _ => Unit) (ha.pull (Hom.family_projection Γ fun _ => Unit))
  have hs := D.subst (Γ := Γ.exists_exponential_counting_parameters fun _ => Unit) (W := fun π => Unit ⊕ W π)
    (R := fun π _ w => aeval w (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0) hz he
  refine hs.congr fun π x => ?_
  show x.2 () = aeval (a π x.1) (p π) ↔
    aeval (Sum.elim x.2 (a π x.1)) (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0
  rw [map_sub, aeval_X, aeval_rename, Sum.elim_comp_inr, sub_eq_zero]
  rfl

include local_basis_condition D in
theorem scalar_family_int {m : Γ.P → ℤ} (hm : SublatticeShiftAndTailConditions m) : scalar_family_condition Γ fun π _ => (m π : ℂ) :=
  (D.zero (Γ := Γ) (W := fun _ => Unit) (fun π => X () - C (m π))
    (bounded_homogeneous_vanishing (g := fun π => max 1 (m π).natAbs + 1) (((SublatticeShiftAndTailConditions.const 1).max hm.primrec_nat_abs).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact bounded_add_1 local_basis_condition (effective_form_bounded_mono local_basis_condition (le_max_left _ _) (variable_degree_and_coeff_sum_le local_basis_condition _))
        (bounded_neg_3 local_basis_condition (bounded_constant local_basis_condition _ ((le_max_right _ _).trans Nat.lt_two_pow_self.le))))).congr fun π x => by
    simp [sub_eq_zero]

end w_arith.EffectiveForm_1.PolynomialRelations_1
