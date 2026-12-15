module

public import P.FlatTensorRepresentation_M30288

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations.ThetaRelationMatrices

variable {ρ κ ρ' κ' h_arg_1510 h_arg_14523 : Type} {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

theorem normalized_gap_basis_sum_1 [DecidableEq ρ] [DecidableEq ρ'] {Q : configuration_space indexed_three_by_three_matrix → Prop} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'}
    (hs : s.theta_value_entry_nonvanishing Q) (hs' : s'.theta_value_entry_nonvanishing Q) : (s.pol_100 s').theta_value_entry_nonvanishing Q := by
  refine ⟨by rintro (i | i) <;> [exact hs.1 i; exact hs'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (_ | _) <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (_ | _) <;> simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, hi]⟩

theorem normalized_gap_basis_of_forall [DecidableEq ρ] {Q : configuration_space indexed_three_by_three_matrix → Prop} {x : ρ → configuration_space indexed_three_by_three_matrix} (hx : ∀ j, Q (x j))
    (β : ρ → ℝ) :
    (DerivationEmbeddingInvariance.exists_rational_shift_diagonal x β).theta_value_entry_nonvanishing Q := by
  exact ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

structure ThetaRelationEmbedding (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (e : ρ → ρ') (g : κ → κ') : Prop where
  v : ∀ j i, s.v j i = s'.v (e j) (g i)
  x : ∀ i, s.x i = s'.x (g i)
  β : ∀ i, s.β i = s'.β (g i)

theorem ThetaRelationEmbedding.pol_100 {ρ₁ κ₁ h_arg_4800 h_arg_11191 : Type} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ₁ κ₁}
    {t' : DerivationEmbeddingInvariance indexed_three_by_three_matrix h_arg_4800 h_arg_11191} {e : ρ → ρ'} {g : κ → κ'} {e₁ : ρ₁ → h_arg_4800} {g₁ : κ₁ → h_arg_11191}
    (h : ThetaRelationEmbedding s s' e g)
    (h₁ : ThetaRelationEmbedding t t' e₁ g₁) : ThetaRelationEmbedding (s.pol_100 t) (s'.pol_100 t') (Sum.map e e₁) (Sum.map g g₁) := by
  constructor <;> (rintro (_ | _) <;> try rintro (_ | _)) <;>
    simp [DerivationEmbeddingInvariance.pol_100, DerivationEmbeddingInvariance.bal_100, h.v, h₁.v, h.x, h₁.x, h.β, h₁.β]

theorem ThetaRelationEmbedding.exists_root_reflection_matrix (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) : ThetaRelationEmbedding s s id id := by
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem ThetaRelationEmbedding.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : prime_measure_space_type indexed_three_by_three_matrix} (hf : integral_matrix_criterion I E f) {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.theta_value_entry_nonvanishing
    (Local_1 I E))
    (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) {e : ρ ≃ ρ'} {g : κ → κ'} (h : ThetaRelationEmbedding s s' e g) : f s ≤ f s' := by
  classical
  refine hf s' s ((1 : Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl ρ'))
    ((1 : Matrix ρ' ρ' ℤ).submatrix (Equiv.refl ρ') e)
    ((1 : Matrix κ' κ' ℤ).submatrix (Equiv.refl κ') g) hs' hs ?_ ?_ ?_ fun i' i hq => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · simp [Matrix.one_apply] at hq
    subst hq
    exact ⟨(h.x i).symm, (h.β i).le⟩

def OrderedFamilyIso (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') : Prop := ∃ (e : ρ ≃ ρ') (g : κ ≃ κ'), ThetaRelationEmbedding s s' e g

theorem OrderedFamilyIso.exists_root_reflection_matrix (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) : OrderedFamilyIso s s := by
  exact ⟨.refl _, .refl _, .exists_root_reflection_matrix s⟩

theorem OrderedFamilyIso.symm {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (h : OrderedFamilyIso s s') : OrderedFamilyIso s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, by constructor <;> simp [h.v, h.x, h.β]⟩

theorem OrderedFamilyIso.trans {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {s'' : DerivationEmbeddingInvariance indexed_three_by_three_matrix h_arg_1510 h_arg_14523} (h : OrderedFamilyIso s s')
    (h' : OrderedFamilyIso s' s'') :
    OrderedFamilyIso s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _),
    fun i => (h.x i).trans (h'.x _), fun i => (h.β i).trans (h'.β _)⟩

theorem OrderedFamilyIso.pol_100 {ρ₁ κ₁ h_arg_4800 h_arg_11191 : Type} {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} {t : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ₁ κ₁}
    {t' : DerivationEmbeddingInvariance indexed_three_by_three_matrix h_arg_4800 h_arg_11191} (h : OrderedFamilyIso s s') (h₁ : OrderedFamilyIso t t') : OrderedFamilyIso (s.pol_100 t) (s'.pol_100 t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.pol_100 h₁⟩

theorem filtration_sum_comm_iso (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') : OrderedFamilyIso (s.pol_100 s') (s'.pol_100 s) := by
  exact ⟨.sumComm _ _, .sumComm _ _, by rintro (_ | _) (_ | _) <;> rfl, by rintro (_ | _) <;> rfl,
    by rintro (_ | _) <;> rfl⟩

theorem filtration_sum_assoc (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ') (s'' : DerivationEmbeddingInvariance indexed_three_by_three_matrix h_arg_1510 h_arg_14523) :
    OrderedFamilyIso ((s.pol_100 s').pol_100 s'') (s.pol_100 (s'.pol_100 s'')) := by
  exact ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((_ | _) | _) ((_ | _) | _) <;> rfl,
    by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩

def aeval_zero_of_universal_vanishing : DerivationEmbeddingInvariance indexed_three_by_three_matrix Empty Empty := DerivationEmbeddingInvariance.exists_rational_shift_diagonal Empty.elim Empty.elim

theorem normalized_gap_basis {Q : configuration_space indexed_three_by_three_matrix → Prop} : aeval_zero_of_universal_vanishing.theta_value_entry_nonvanishing Q := by
  exact ⟨nofun, nofun⟩

theorem zero_sum_iso_self (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) : OrderedFamilyIso (aeval_zero_of_universal_vanishing.pol_100 s) s := by
  exact ⟨.emptySum _ _, .emptySum _ _,
    by rintro (_ | _) (_ | _) <;> first | rfl | exact ‹Empty›.elim,
    by rintro (i | _) <;> [exact i.elim; rfl], by rintro (i | _) <;> [exact i.elim; rfl]⟩

theorem OrderedFamilyIso.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f : prime_measure_space_type indexed_three_by_three_matrix} (hf : integral_matrix_criterion I E f) {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.theta_value_entry_nonvanishing
    (Local_1 I E))
    (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) (h : OrderedFamilyIso s s') : f s = f s' := by
  obtain ⟨e', g', h'⟩ := h.symm
  obtain ⟨e, g, h⟩ := h
  exact (h.le hf hs hs').antisymm (h'.le hf hs' hs)

variable (I E) in
structure MatrixIndexTypes : Type 1 where
  {ρ : Type}
  {κ : Type}
  [h_arg_8685 : Fintype ρ]
  [h_arg_7255 : DecidableEq ρ]
  [h_arg_5251 : Fintype κ]
  {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
  valid : s.theta_value_entry_nonvanishing (Local_1 I E)

attribute [instance] MatrixIndexTypes.h_arg_8685 MatrixIndexTypes.h_arg_7255 MatrixIndexTypes.h_arg_5251

instance : Setoid (MatrixIndexTypes I E) := ⟨fun a b => OrderedFamilyIso a.s b.s, fun a => OrderedFamilyIso.exists_root_reflection_matrix a.s, OrderedFamilyIso.symm, OrderedFamilyIso.trans⟩

variable (I E) in
def PolynomialListBounds : Type 1 := Quotient (inferInstance : Setoid (MatrixIndexTypes I E))

def exists_multiple_of_eigenvalue_mem [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing
    (Local_1 I E)) : PolynomialListBounds I E :=
  Quotient.mk _ ⟨hs⟩

@[elab_as_elim]
theorem PolynomialListBounds.algebraic_independent_of_adjoin_eq_top {p : PolynomialListBounds I E → Prop} (a : PolynomialListBounds I E) (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ]
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)), p (exists_multiple_of_eigenvalue_mem hs)) : p a := by
  exact Quotient.inductionOn a fun b => h b.valid

instance : Add (PolynomialListBounds I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨normalized_gap_basis_sum_1 a.valid b.valid⟩) fun _ _ h _ _ h' => OrderedFamilyIso.pol_100 h h'⟩

instance : Zero (PolynomialListBounds I E) := ⟨exists_multiple_of_eigenvalue_mem normalized_gap_basis⟩

theorem normalized_gap_basis_comparison [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    {s' : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ' κ'} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hs' : s'.theta_value_entry_nonvanishing (Local_1 I E)) :
    exists_multiple_of_eigenvalue_mem hs + exists_multiple_of_eigenvalue_mem hs' = exists_multiple_of_eigenvalue_mem (normalized_gap_basis_sum_1 hs hs') := rfl

theorem PolynomialListBounds.polynomial_list_bounds_add_assoc (a b c : PolynomialListBounds I E) : a + b + c = a + (b + c) := by
  exact Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (filtration_sum_assoc x.s y.s z.s)

theorem PolynomialListBounds.bounds_add_comm (a b : PolynomialListBounds I E) : a + b = b + a := by
  exact Quotient.inductionOn₂ a b fun x y => Quotient.sound (filtration_sum_comm_iso x.s y.s)

theorem PolynomialListBounds.zero_add_polynomial_bounds (a : PolynomialListBounds I E) : 0 + a = a := by
  exact Quotient.inductionOn a fun x => Quotient.sound (zero_sum_iso_self x.s)

instance : AddCommMonoid (PolynomialListBounds I E) where
  add_assoc := PolynomialListBounds.polynomial_list_bounds_add_assoc
  zero_add := PolynomialListBounds.zero_add_polynomial_bounds
  add_zero a := (PolynomialListBounds.bounds_add_comm a 0).trans (PolynomialListBounds.zero_add_polynomial_bounds a)
  add_comm := PolynomialListBounds.bounds_add_comm
  nsmul := nsmulRec

def polynomial_list_size (f : prime_measure_space_type indexed_three_by_three_matrix) (a : PolynomialListBounds I E) : ℝ := f (Quotient.out a).s

theorem basis_reindex_apply [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f : prime_measure_space_type indexed_three_by_three_matrix} (hf : integral_matrix_criterion I E f)
    {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : polynomial_list_size f (exists_multiple_of_eigenvalue_mem hs) = f s := by
  exact OrderedFamilyIso.eq hf (Quotient.out (exists_multiple_of_eigenvalue_mem hs)).valid hs
    (Quotient.mk_out (s := inferInstance) (⟨hs⟩ : MatrixIndexTypes I E))

def polynomial_matrix_weight (Δ : PolynomialListBounds I E → ℝ) : prime_measure_space_type indexed_three_by_three_matrix := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ)
    (hs : s.theta_value_entry_nonvanishing (Local_1 I E)), a = exists_multiple_of_eigenvalue_mem hs)

theorem gap_bound_eq_of_normalized_basis [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ : PolynomialListBounds I E → ℝ) {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ}
    (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : polynomial_matrix_weight Δ s = Δ (exists_multiple_of_eigenvalue_mem hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (⟨exists_multiple_of_eigenvalue_mem hs, _, _, _, hs, rfl⟩ : ∃ a : PolynomialListBounds I E,
    ∃ (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Fintype κ) (hs : s.theta_value_entry_nonvanishing (Local_1 I E)), a = exists_multiple_of_eigenvalue_mem hs)
  exact congrArg Δ (h.trans (Quotient.sound (OrderedFamilyIso.exists_root_reflection_matrix s)))

end Ari_102.FiniteConfigurations.ThetaRelationMatrices
