import P.NumberFieldCoordinateConditions_M69038

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set
variable {k K Ω σ τ ι : Type} [Field k] [Field K] [Field Ω] [Algebra k K]
theorem prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (k K : Type) [Field k] [Field K] [Algebra k K] [CharZero k] : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
section
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K]
theorem extension_valuation_condition.trans (a : extension_valuation_condition k Ω) (b : extension_valuation_condition Ω K) : extension_valuation_condition k K :=
  have := fg_top_iff.1 a
  have := fg_top_iff.1 b
  fg_top_iff.2 (.comp k Ω K)
variable (Ω) in
theorem extension_valuation_condition.top (a : extension_valuation_condition k K) : extension_valuation_condition Ω K :=
  have := fg_top_iff.1 a
  fg_top_iff.2 (.of_comp k Ω K)
theorem is_transcendence_basis_tower {t : τ → Ω} {y : σ → K} (a : IsTranscendenceBasis k t) (b : IsTranscendenceBasis Ω y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap Ω K ∘ t) y) := by
  have := (a.sumElim_comp b).comp_equiv (Equiv.sumComm τ σ)
  convert this using 1
  ext (i | i) <;> rfl
theorem DualDerivationBasis.exists_prime_le_of_derivative_det_not_mem {O : ValuationSubring K} (h : DualDerivationBasis Ω O) : DualDerivationBasis k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k Ω K c ▸ h.2 _⟩
end
theorem extension_valuation_condition.fin (f : extension_valuation_condition k K) [Algebra.IsAlgebraic k K] : FiniteDimensional k K :=
  have := fg_top_iff.1 f
  Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem valuation_le_sup_1 [Fintype ι] (O : ValuationSubring K) (b : ι → K) (i : ι) : O.valuation (b i) ≤ sup_coordinate_valuation O b :=
  Finset.le_sup (f := fun i => O.valuation (b i)) (Finset.mem_univ i)
section
variable [Fintype ι] (b : ι → K) (O : ValuationSubring K)
theorem one_le_height : 1 ≤ ht b O := le_max_left _ _
theorem dot_one_pos_of_nonneg : 0 < ht b O := zero_lt_one.trans_le (one_le_height b O)
theorem log_height_le_of_comparison (i : ι) : O.valuation (b i) ≤ ht b O := (valuation_le_sup_1 O b i).trans (le_max_right _ _)
variable {b O}
theorem pointed_extension_bound {γ : O.ValueGroup} (h : 1 ≤ γ) (h' : ∀ i, O.valuation (b i) ≤ γ) : ht b O ≤ γ := max_le h (Finset.sup_le fun i _ => h' i)
theorem log_height_monomials_le_1 [Fintype τ] {b' : τ → K} (h : range b ⊆ range b') : ht b O ≤ ht b' O := pointed_extension_bound (one_le_height _ _) fun i => by
  obtain ⟨j, e⟩ := h ⟨i, rfl⟩
  exact e ▸ log_height_le_of_comparison b' O j
variable (b O) in
theorem exists_valuation_eq_height : ∃ β ∈ insert 1 (range b), β ≠ 0 ∧ O.valuation β = ht b O := by
  obtain ⟨β, m, h⟩ := exists_max_image (insert 1 (range b)) O.valuation ((finite_range b).insert 1) ⟨1, .inl rfl⟩
  have e : O.valuation β = ht b O := le_antisymm (by
    rcases m with rfl | ⟨i, rfl⟩
    exacts [(map_one _).trans_le (one_le_height _ _), log_height_le_of_comparison b O i]) (pointed_extension_bound ((map_one _).ge.trans (h 1 (.inl rfl))) fun i => h _ (.inr ⟨i, rfl⟩))
  exact ⟨β, m, O.valuation.pos_iff.1 (e ▸ dot_one_pos_of_nonneg b O), e⟩
end
variable [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g g' : K} {γ γ' : O.ValueGroup}
theorem OrthogonalTripotentDecomposition.fin (h : OrthogonalTripotentDecomposition z D) : FiniteDimensional (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  (extension_valuation_condition.top _ h.fg).fin
theorem OrthogonalTripotentDecomposition.coefficient_property_of_finite_expansion [CharZero k] (h : OrthogonalTripotentDecomposition z D) : Algebra.IsSeparable (adjoin k (range z)) K :=
  have := h.tb.isAlgebraic_field
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k (adjoin k (range z))
  inferInstance
theorem EtaleSolution.exists_rescaled_parameter_bounds (a : EtaleSolution D O m g γ) (b : EtaleSolution D O m' g' γ') : ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (eval_complexity_bound D u) ^ m ∧
    O.valuation g' ≤ γ' * O.valuation (eval_complexity_bound D u) ^ m' := by
  obtain ⟨u, p, q⟩ := a
  obtain ⟨u', p', q'⟩ := b
  rcases le_total (O.valuation (eval_complexity_bound D u)) (O.valuation (eval_complexity_bound D u')) with l | l
  exacts [⟨u', p', q.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _)), q'⟩, ⟨u, p, q, q'.trans (mul_le_mul' le_rfl (pow_le_pow_left' l _))⟩]
theorem EtaleSolution.add (a : EtaleSolution D O m g γ) (b : EtaleSolution D O m g' γ) : EtaleSolution D O m (g + g') γ :=
  (a.exists_rescaled_parameter_bounds b).imp fun _ h => ⟨h.1, O.valuation.map_add_le h.2.1 h.2.2⟩
theorem EtaleSolution.mul (a : EtaleSolution D O m g γ) (b : EtaleSolution D O m' g' γ') : EtaleSolution D O (m + m') (g * g') (γ * γ') :=
  (a.exists_rescaled_parameter_bounds b).imp fun _ h => ⟨h.1, by rw [map_mul, pow_add, mul_mul_mul_comm]; exact mul_le_mul' h.2.1 h.2.2⟩
theorem EtaleSolution.mono (a : EtaleSolution D O m g γ) (l : γ ≤ γ') : EtaleSolution D O m g γ' := a.imp fun _ h => ⟨h.1, h.2.trans (mul_le_mul' l le_rfl)⟩
theorem vanishing_of_opposite_linear_forms : EtaleSolution D O 0 g γ ↔ O.valuation g ≤ γ := ⟨fun ⟨_, _, h⟩ => by simpa using h, fun h => ⟨0, fun _ => O.zero_mem, by simpa using h⟩⟩
theorem EtaleSolution.smul (a : EtaleSolution D O m g γ) (l : O.valuation g' * γ ≤ γ') : EtaleSolution D O m (g' * g) γ' := by
  simpa using ((vanishing_of_opposite_linear_forms.2 le_rfl).mul a).mono l
theorem EtaleSolution.pow (a : EtaleSolution D O m g γ) (n : ℕ) : EtaleSolution D O (n * m) (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simpa using vanishing_of_opposite_linear_forms.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using h.mul a
theorem etale_solution_finset_prod (s : Finset ι) {m : ι → ℕ} {g : ι → K} {γ : ι → O.ValueGroup} (h : ∀ i ∈ s, EtaleSolution D O (m i) (g i) (γ i)) :
    EtaleSolution D O (∑ i ∈ s, m i) (∏ i ∈ s, g i) (∏ i ∈ s, γ i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using vanishing_of_opposite_linear_forms.2 (map_one _).le
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self _ _)).mul (ih fun j l => h j (Finset.mem_cons_of_mem l))
variable (D m γ) in
def valuation_subspace (F : Type) [Field F] [Algebra F K] (o : Over F O) : Submodule F K where
  carrier := {g | EtaleSolution D O m g γ}
  add_mem' := EtaleSolution.add
  zero_mem' := ⟨0, fun _ => O.zero_mem, by simp⟩
  smul_mem' c g h := (Algebra.smul_def c g).symm ▸ EtaleSolution.smul h (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c)))
section
variable {F : Type} [Field F] [Algebra F K] {o : Over F O} {U U' : Submodule F K}
theorem mul_le_valuation_subspace (a : U ≤ valuation_subspace D m γ F o) (b : U' ≤ valuation_subspace D m' γ' F o) : U * U' ≤ valuation_subspace D (m + m') (γ * γ') F o := mul_le.2 fun _ p _ q => EtaleSolution.mul (a p) (b q)
theorem pow_le_scaled_submodule (a : U ≤ valuation_subspace D m γ F o) (n : ℕ) : U ^ n ≤ valuation_subspace D (n * m) (γ ^ n) F o := by
  induction n with
  | zero => simpa using show (1 : K) ∈ valuation_subspace D 0 1 F o from vanishing_of_opposite_linear_forms.2 (map_one _).le
  | succ n h => simpa only [pow_succ, Nat.succ_mul] using mul_le_valuation_subspace h a
end
variable (D m) in
def valuation_bounded_submodule (w : ∀ O : ValuationSubring K, O.ValueGroup) : Submodule k K := ⨅ (O) (h : DualDerivationBasis k O), valuation_subspace D m (w O) k h.2
theorem mem_valuation_submodule_iff {w : ∀ O : ValuationSubring K, O.ValueGroup} : g ∈ valuation_bounded_submodule D m w ↔ PairedRepresentationBounds D m w g := by
  simp only [valuation_bounded_submodule, Submodule.mem_iInf]; rfl
section
variable {R L κ I : Type} [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Algebra k L] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Fintype I] [DecidableEq I]
  {t : τ → Ω} {y : κ → R} {j : I → R →ₐ[Ω] L} {c c' l l' : ℕ} {b : Fin l → Ω} {b' : Fin l' → Ω} {f : L}
variable (k t y j m c b) in
def germ_expression_submodule : Submodule k L := ⨅ (D) (_ : OrthogonalTripotentDecomposition (k := k) (Z t y j) D), valuation_bounded_submodule D m fun O => ht (algebraMap Ω L ∘ b) O ^ c
theorem mem_iff_prime_power_window : f ∈ germ_expression_submodule k m t y j c b ↔ Num_100 k t y j m c b f := by
  simp only [germ_expression_submodule, Submodule.mem_iInf, mem_valuation_submodule_iff]; rfl
theorem Num_100.mono (h : Num_100 k t y j m c b f) (p : c ≤ c') (q : range b ⊆ range b') : Num_100 k t y j m c' b' f := fun D a O o =>
  (h D a O o).mono ((pow_le_pow_left' (log_height_monomials_le_1 (by rw [range_comp, range_comp]; exact image_mono q)) _).trans (pow_le_pow_right₀ (one_le_height _ _) p))
end
theorem OrthogonalTripotentDecomposition.exists_valuation_adapted_coordinates [CharZero k] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : σ → K}
    {D' : τ ⊕ σ → Derivation k K K} (a : OrthogonalTripotentDecomposition t D₀) (b : OrthogonalTripotentDecomposition (Sum.elim (algebraMap Ω K ∘ t) y) D') (c : Ω) :
    (∀ i, D' (.inl i) (algebraMap Ω K c) = algebraMap Ω K (D₀ i c)) ∧ ∀ i, D' (.inr i) (algebraMap Ω K c) = 0 := by
  have := a.coefficient_property_of_finite_expansion
  have h := fun i => value_direct_sum_ge_log_card a.dual (IsScalarTower.toAlgHom k Ω K) (D' i) c
  have e : ∀ i j, D' i (algebraMap Ω K (t j)) = if i = .inl j then 1 else 0 := fun i j => b.dual i (.inl j)
  exact ⟨fun i => (h _).trans (by simp [e]), fun i => (h _).trans (by simp [e])⟩
theorem coordinate_chart_fg [Finite ι] (x : ι → K) : (map_aeval_eq_zero_of_ker_le k x).FG := fg_span (finite_range x)
theorem germ_expression_bound_fg [Finite ι] (d : σ → K → K) (x : ι → K) (θ : K) (a w : ℕ) : (GermExpressionBound k d x θ a w).FG :=
  ((fg_span_singleton _).mul ((coordinate_chart_fg _).pow _)).mul ((coordinate_chart_fg _).pow _)
end UniformBounds_1
