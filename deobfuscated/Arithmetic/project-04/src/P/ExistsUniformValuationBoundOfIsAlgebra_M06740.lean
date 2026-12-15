import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuationBasis_1
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set
variable {k Ω K R L σ σ' τ κ I ι : Type} [Field k] [Field Ω] [Field K] [Field R] [Field L]

theorem sub_is_relative_derivation_iff (O : ValuationSubring K) {a b : K} (h : b ≠ 0) : a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h)]
theorem smooth_mollifier_commutator_deriv_bound (f : K →+* L) {O : ValuationSubring K} {O' : ValuationSubring L} (e : O'.comap f = O) {a b : K}
    (h : O.valuation a ≤ O.valuation b) : O'.valuation (f a) ≤ O'.valuation (f b) := by
  subst e
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  exact (O'.valuation_le_iff _ _).2 ⟨⟨f c, c.2⟩, (map_mul f _ _).symm⟩
theorem height_le_of_valuation_extension [Fintype ι] (f : K →+* L) {O : ValuationSubring K} {O' : ValuationSubring L} (e : O'.comap f = O) {b : ι → K} {β : K}
    (h : ht b O ≤ O.valuation β) : ht (f ∘ b) O' ≤ O'.valuation (f β) :=
  pointed_extension_bound (by simpa using smooth_mollifier_commutator_deriv_bound f e (a := 1) ((map_one _).trans_le ((one_le_height _ _).trans h))) fun i => smooth_mollifier_commutator_deriv_bound f e ((log_height_le_of_comparison b O i).trans h)
theorem weighted_monomial_mem [Algebra Ω R] [Algebra Ω K] {A : Type} [Fintype A] {n : ℕ} (j : Fin (n + 1) → R →ₐ[Ω] K) (a : A → Ω) (φ : A → Fin (n + 1) → R)
    (p β s : Ω) (d : R) (m c : ℕ) :
    ∑ J, ∏ i, j i (algebraMap Ω R (if i = 0 then a J * (p ^ m / (β ^ c * s ^ m)) else 1) * φ J i / d ^ m) =
      (∑ J, a J • ∏ i, j i (φ J i)) * algebraMap Ω K p ^ m / (algebraMap Ω K β ^ c * (algebraMap Ω K s * ∏ i, j i d) ^ m) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [map_div₀, map_mul, map_pow, AlgHom.commutes, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [← map_prod (algebraMap Ω K), Finset.prod_ite_eq', if_pos (Finset.mem_univ _), Algebra.smul_def]
  simp only [map_div₀, map_mul, map_pow]
  ring
theorem scaled_ratio_mem_valuation_subring (O : ValuationSubring K) {μ s β p j₀ j₁ J : K} {m m₁ c n N : ℕ} (hβ : β ≠ 0) (hp : p ≠ 0) (h₀ : j₀ ≠ 0) (h₁ : j₁ ≠ 0) (blo_104 : J ≠ 0)
    (a : μ * p ^ m / (β ^ c * (j₀ * j₁ ^ (n + 1)) ^ m) ∈ O) (b : β * s / j₀ ^ m₁ ∈ O) (d : (j₀ * j₁) ^ (n + 1) / (J ^ (n + 1) * p) ∈ O)
    (i : 1 / β ∈ O) (l : c * m₁ + N ≤ n * m) : μ ^ m₁ * s ^ (n * m) * β ^ N / J ^ (m₁ * ((n + 1) * m)) ∈ O := by
  obtain ⟨r, h⟩ := Nat.exists_eq_add_of_le l
  have e : β ^ (n * m) = β ^ (c * m₁) * β ^ N * β ^ r := by rw [h, pow_add, pow_add]
  convert mul_mem (mul_mem (mul_mem (pow_mem a m₁) (pow_mem b (n * m))) (pow_mem d (m * m₁))) (pow_mem i r) using 1
  rw [div_pow (β * s), mul_pow β s, e]
  simp only [div_pow, mul_pow, ← pow_mul, one_pow]
  field_simp
  ring

variable [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {z z' : σ → K} {D D' : σ → Derivation k K K}
  {O : ValuationSubring K} {m : ℕ} {g : K} {γ : O.ValueGroup}
theorem tripotent_decomposition_reindex_2 (h : OrthogonalTripotentDecomposition z D) (e : σ' ≃ σ) : OrthogonalTripotentDecomposition (k := k) (z ∘ e) (D ∘ e) :=
  ⟨h.fg, h.tb.comp_equiv e, fun _ _ => (h.dual _ _).trans (if_congr e.injective.eq_iff rfl rfl)⟩
theorem etale_solution_of_reindex_1 (e : σ' ≃ σ) (h : EtaleSolution (D ∘ e) O m g γ) : EtaleSolution D O m g γ := by
  obtain ⟨u, p, q⟩ := h
  refine ⟨u ∘ e.symm, fun i => p _, ?_⟩
  have : eval_complexity_bound D (u ∘ e.symm) = eval_complexity_bound (D ∘ e) u := by
    rw [eval_complexity_bound, eval_complexity_bound, ← Matrix.det_submatrix_equiv_self e]
    exact congrArg _ (Matrix.ext fun a b => by simp)
  rwa [this]
theorem etale_solution_of_level_one (h : ∀ a, EtaleSolution D O 1 a 1) (p : 0 < m) (g : K) : EtaleSolution D O m g 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  simpa using ((h 1).pow m).mul (h g)
theorem etale_solution_iff_normalized {β : K} (h : EtaleSolution D O m (g * β) 1) (p : 0 < γ) (l : γ ≤ O.valuation β) : EtaleSolution D O m g γ⁻¹ := by
  have exi_122 : β ≠ 0 := O.valuation.pos_iff.1 (p.trans_le l)
  have := h.smul (g' := β⁻¹) (γ' := γ⁻¹) (by rw [mul_one, map_inv₀]; exact inv_anti₀ p l)
  rwa [mul_comm g, inv_mul_cancel_left₀ exi_122] at this
theorem etale_solution_of_power_series {u : σ → K} (p : ∀ i, u i ∈ O) (n : eval_complexity_bound D u ≠ 0) (h : g / eval_complexity_bound D u ^ m ∈ O) : EtaleSolution D O m g 1 :=
  ⟨u, p, by rw [one_mul, ← map_pow]; exact (sub_is_relative_derivation_iff O (pow_ne_zero _ n)).1 h⟩
variable [CharZero k]
theorem exists_fraction_of_adjoin_eq (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (f : extension_valuation_condition k K) (h : IsTranscendenceBasis k z) : ∃ D, OrthogonalTripotentDecomposition (k := k) z D := (exists_homogeneous_of_bounded_polynomial k K f σ z h).1.exists
theorem wei_130 (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (a : OrthogonalTripotentDecomposition z' D) (b : OrthogonalTripotentDecomposition z D') : eval_complexity_bound D z ≠ 0 ∧ ∀ u, eval_complexity_bound D u = eval_complexity_bound D z * eval_complexity_bound D' u :=
  have h := (exists_homogeneous_of_bounded_polynomial k K a.fg σ z b.tb).2 z' D a
  ⟨h.1, h.2 D' b⟩
theorem exists_integral_tuple_nonvanishing (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (a : OrthogonalTripotentDecomposition z D) {u : σ → K} {i : σ} (hd : is_valuation_minimal k O u i) (nu : ¬siegel_uniformization_1 O (u i)) (n : ℕ) :
    ∃ u' : σ → K, (∀ j, u' j ∈ O) ∧ eval_complexity_bound D u' ≠ 0 ∧ eval_complexity_bound D u ^ (n + 1 + 1) / (eval_complexity_bound D u' ^ (n + 1 + 1) * u i) ∈ O := by
  obtain ⟨-, mem, ⟨π, hπ⟩, valuation_of_transcendence_basis, -⟩ := dvd_of_frequently_pow_dvd k K a.fg σ O u i hd
  obtain ⟨-, mem', -, -, le, -⟩ := dvd_of_frequently_pow_dvd k K a.fg σ O _ i (valuation_of_transcendence_basis π hπ)
  obtain ⟨D₂, f₂⟩ := exists_fraction_of_adjoin_eq exists_homogeneous_of_bounded_polynomial a.fg (valuation_of_transcendence_basis π hπ).1
  obtain ⟨ne, mul⟩ := wei_130 exists_homogeneous_of_bounded_polynomial a f₂
  have u0 : u i ≠ 0 := hd.1.1.ne_zero i
  have p0 := hπ.1
  have h1 : eval_complexity_bound D₂ u * π / u i ∈ O := (sub_is_relative_derivation_iff O u0).2 (by
    have := (le D₂ f₂ u).1
    rw [Function.update_self, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at this
    exact this.trans (mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => (O.valuation_le_one_iff _).2 (mem j))))
  have h2 : u i / π / π ∈ O := (sub_is_relative_derivation_iff O p0).2 (hπ.2.2 _ (by
    rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 p0)]
    exact not_le.1 fun l => nu ⟨u0, hd.2.1, fun a h => (hπ.2.2 a h).trans l⟩))
  refine ⟨_, mem', ne, ?_⟩
  convert mul_mem (mul_mem (pow_mem h1 (n + 1 + 1)) (pow_mem h2 (n + 1))) (pow_mem ((O.valuation_le_one_iff _).1 hπ.2.1.le) n) using 1
  rw [mul u]
  simp only [div_pow, mul_pow]
  field_simp
  ring
theorem exists_uniform_valuation_bound_of_is_algebraic [Algebra k L] [Fintype I] [DecidableEq I] (a : OrthogonalTripotentDecomposition z D) (j : I → K →ₐ[k] L) {E : I × σ → Derivation k L L}
    (b : OrthogonalTripotentDecomposition (fun p : I × σ => j p.1 (z p.2)) E) (w : σ → K) : eval_complexity_bound E (fun p => j p.1 (w p.2)) = ∏ i, j i (eval_complexity_bound D w) := by
  have := a.coefficient_property_of_finite_expansion
  simp only [eval_complexity_bound, AlgHom.map_det]
  rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm σ I)]
  refine congrArg _ (Matrix.ext ?_)
  rintro ⟨p, i⟩ ⟨q, i'⟩
  have e : ∀ c, E (i, p) (j i' (z c)) = if (i, p) = (i', c) then 1 else 0 := fun c => b.dual (i, p) (i', c)
  refine (value_direct_sum_ge_log_card a.dual (j i') (E (i, p)) (w q)).trans ?_
  rw [Matrix.blockDiagonal_apply]
  by_cases h : i = i'
  · subst h
    simp [e]
  · simp [e, h]
variable [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Fintype τ] [DecidableEq τ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω}
  {E : σ → Derivation Ω K K} {E' : τ ⊕ σ → Derivation k K K}
theorem partial_derivative_relations (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (a : OrthogonalTripotentDecomposition z E) (b : OrthogonalTripotentDecomposition (Sum.elim (algebraMap Ω K ∘ t) z) E') :
    (∀ i a, E' (.inr i) a = E i a) ∧ ∀ O, DualDerivationBasis Ω O → ∀ m g γ, EtaleSolution E' O m g γ ↔ EtaleSolution E O m g γ :=
  rel k Ω K _ σ _ E' E Function.Embedding.inr b a (by
    rintro (i | i) h
    exacts [⟨t i, rfl⟩, (h ⟨i, rfl⟩).elim])
theorem eval_sum_elim_eq_algebra_map_mul (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (f : OrthogonalTripotentDecomposition t D₀) (a : OrthogonalTripotentDecomposition z E) (b : OrthogonalTripotentDecomposition (Sum.elim (algebraMap Ω K ∘ t) z) E') (u : τ → Ω) (w : σ → K) :
    eval_complexity_bound E' (Sum.elim (algebraMap Ω K ∘ u) w) = algebraMap Ω K (eval_complexity_bound D₀ u) * eval_complexity_bound E w := by
  rw [eval_complexity_bound, eval_complexity_bound, eval_complexity_bound, RingHom.map_det, ← Matrix.det_fromBlocks_zero₂₁ _ (Matrix.of fun a b => E' (.inl a) (w b))]
  refine congrArg _ (Matrix.ext ?_)
  rintro (i | i) (j | j)
  exacts [(f.exists_valuation_adapted_coordinates b _).1 i, rfl, (f.exists_valuation_adapted_coordinates b _).2 i, (partial_derivative_relations rel a b).1 i _]
end UniformBounds_1.ValuationBasis_1
