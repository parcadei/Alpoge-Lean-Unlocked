module
public import P.ExistsPolynomialOfIndependentRatios_M28183

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open IntermediateField Module has_bounded_polynomial_representation.V IntermediateFieldArithmetic

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsAlgClosed k] [Mie_100 k L] [IsGalois F k] [CharZero F]

private def transport_valuation_1 (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : PadicComplexValuation k L) : PadicComplexValuation k L :=
  ⟨P.1.comap (φ : L →+* L), fun g => by
      obtain ⟨f, hf⟩ := P.2.1 g
      exact ⟨φ.symm f, by simp [hf]⟩,
    fun a ha => by simpa [hφ] using P.2.2 (s a) ((map_ne_zero s).2 ha)⟩

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [Mie_100 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem order_pullback_eq (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : PadicComplexValuation k L) (f : L) :
    (transport_valuation_1 φ s hφ P).valuation_pow_degree_le_of_total_degree_le f = P.valuation_pow_degree_le_of_total_degree_le (φ f) := rfl

omit [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem order_at_place_eq_neg_order_deriv {x : L} (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k L) :
    order_at_place k x P = -P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k x P.u) := by
  have h := rat_func_derivation_chain_rule hx (padic_complex_valuation_bound P) x
  rw [rat_func_derivation_self_1 hx] at h
  have ha : rat_func_derivation k x P.u ≠ 0 := left_ne_zero_of_mul_eq_one h.symm
  have hb : rat_func_derivation k P.u x ≠ 0 := right_ne_zero_of_mul_eq_one h.symm
  have e := congrArg P.valuation_pow_degree_le_of_total_degree_le h
  rw [P.valuation_exponent_mul ha hb, ← map_one (algebraMap k L), P.order_constant_eq_zero] at e
  rw [order_at_place]
  linarith

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem rat_func_derivation_commutes {x : K} (hsep : valuation_tuple_condition k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (f : L) :
    rat_func_derivation k (algebraMap K L x) (φ f) = φ (rat_func_derivation k (algebraMap K L x) f) := by
  set d := rat_func_derivation k (algebraMap K L x)
  have hs : ∀ c, φ.symm (algebraMap k L (s c)) = algebraMap k L c := fun c => by
    rw [AlgEquiv.symm_apply_eq, hφ]
  let D : L →ₗ[k] L :=
    { toFun := fun f => φ.symm (d (φ f))
      map_add' := fun a b => by simp
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, hφ, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hs, ← Algebra.smul_def] }
  let D' : Derivation k L L := Derivation.mk' D fun a b => by
    simp [D, Derivation.leibniz, smul_eq_mul]
  have h1 : D' (algebraMap K L x) = 1 := by
    simp [D', D, d, AlgEquiv.commutes, rat_func_derivation_self_1 hsep]
  have e := congrArg (fun δ : Derivation k L L => δ f) (derivation_eq_smul_rat_func hsep D')
  simp only [h1, one_smul] at e
  exact (AlgEquiv.symm_apply_eq φ).mp e

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem order_at_place_pullback {x : K} (hsep : valuation_tuple_condition k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : PadicComplexValuation k L) :
    order_at_place k (algebraMap K L x) (transport_valuation_1 φ s hφ P) = order_at_place k (algebraMap K L x) P := by
  set P' := transport_valuation_1 φ s hφ P
  have hd : rat_func_derivation k (algebraMap K L x) ≠ 0 := fun e => by
    simpa [e] using rat_func_derivation_self_1 hsep
  have hu : P.valuation_pow_degree_le_of_total_degree_le (φ P'.u) = 1 := P'.uniformizer_spec.2.1
  rw [order_at_place_eq_neg_order_deriv hsep, order_at_place_eq_neg_order_deriv hsep, order_pullback_eq, ← rat_func_derivation_commutes hsep φ s hφ, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le,
    (valuation_derivative_uniformizer_1 hd P hu).2]

theorem map_mem_power_span {x : K} (hx : Transcendental F x) (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) {n : ℕ} {u : L}
    (hu : u ∈ power_span_1 k (algebraMap K L x) n) : φ u ∈ power_span_1 k (algebraMap K L x) n := by
  have hsep := algebra_map_condition_of_transcendental k L hx
  rw [power_span_1, mem_divisor_space_iff] at hu ⊢
  intro P
  have h := hu (transport_valuation_1 φ s hφ P)
  rwa [Finsupp.smul_apply, valuation_expansion_eq hsep, order_at_place_pullback hsep, ← valuation_expansion_eq hsep,
    ← Finsupp.smul_apply] at h

variable (k L)

theorem image_span_eq_power_span {x : K} (hx : Transcendental F x) (n : ℕ) :
    Submodule.span k (algebraMap K L '' (exists_polynomial_of_independent_ratios F k L x n : Set K)) = power_span_1 k (algebraMap K L x) n := by
  obtain ⟨act, hact⟩ := exists_galois_action_lift F K k L
  exact span_fixed_preimage_eq_of_stable hact _ fun s _ hu => map_mem_power_span hx (act s) s (hact s) hu

omit [IsGalois F k] [CharZero F] in
theorem finite_dimensional_power_space {x : K} (hx : Transcendental F x) (n : ℕ) :
    FiniteDimensional F (exists_polynomial_of_independent_ratios F k L x n) := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis F (exists_polynomial_of_independent_ratios F k L x n)
  have hli : LinearIndependent F ((exists_polynomial_of_independent_ratios F k L x n).subtype ∘ b) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hk := linear_independent_algebra_map k L hli
  have : FiniteDimensional k (power_span_1 k (algebraMap K L x) n) := finite_dimensional_galois_translate _
  let v : _ → power_span_1 k (algebraMap K L x) n := fun i => ⟨algebraMap K L (b i), (b i).2⟩
  have wed_100 : LinearIndependent k v := LinearIndependent.of_comp (Submodule.subtype _) hk
  have := wed_100.finite_of_isNoetherian
  exact Module.Finite.of_basis b

theorem ratio_space_dimension {x : K} (hx : Transcendental F x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k L) :
    finrank F (exists_polynomial_of_independent_ratios F k L x n) = (2 * n - 1) * (prime_matrix_condition_of_siegel_geometry k L - 1) := by
  have h := finrank_power_span (algebra_map_condition_of_transcendental k L hx) hn hg
  rw [← image_span_eq_power_span k L hx n, finrank_span_image_eq k L] at h
  have h2 : 1 ≤ 2 * n := by omega
  have h3 : 1 ≤ prime_matrix_condition_of_siegel_geometry k L := by omega
  zify [h2, h3]
  exact h

variable {k L} in
theorem span_mapped_basis_eq_power_span {x : K} (hx : Transcendental F x) {n : ℕ} {ι : Type} {e : ι → K}
    (he : Submodule.span F (Set.range e) = exists_polynomial_of_independent_ratios F k L x n) :
    Submodule.span k (Set.range fun i => algebraMap K L (e i)) = power_span_1 k (algebraMap K L x) n := by
  rw [← image_span_eq_power_span k L hx n, ← he]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨e i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Submodule.mem_map_of_mem (f := (IsScalarTower.toAlgHom F K L).toLinearMap) hy
    rw [Submodule.map_span, ← Set.range_comp] at hy'
    exact Submodule.span_le_restrictScalars F k _ hy'

end w_arith.scalar_extension_condition_1
