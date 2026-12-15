module

public import P.FgAdjoinAndIsTranscendenceBasis_M38282
public import P.TranscendenceDegreeEqOne_M41288

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace tower_pairing_reduction

open Module Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem linear_independent_of_dual_derivations (𝓑 : Med_100 k K) : LinearIndependent k⟮𝓑.t⟯ 𝓑.dual := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun x => Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω i * x)) hg
  simpa [Finset.mul_sum, mul_smul_comm, 𝓑.trace_dual_basis_mul] using h

def derivations_of_transcendence_basis (𝓑 : Med_100 k K) : Basis (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ K :=
  haveI : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  basisOfLinearIndependentOfCardEqFinrank (linear_independent_of_dual_derivations 𝓑) (by rw [finrank_eq_card_basis 𝓑.ω])

theorem sum_trace_smul_dual (𝓑 : Med_100 k K) (s : K) :
    ∑ l, Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) • 𝓑.dual l = s := by
  have hb : ∀ l, derivations_of_transcendence_basis 𝓑 l = 𝓑.dual l := fun l => by simp [derivations_of_transcendence_basis]
  have h : ∀ l, Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) = (derivations_of_transcendence_basis 𝓑).repr s l := by
    intro l
    conv_lhs => rw [← (derivations_of_transcendence_basis 𝓑).sum_repr s]
    simp [hb, Finset.sum_mul, mul_comm (𝓑.dual _) (𝓑.ω l), 𝓑.trace_dual_basis_mul]
  simp_rw [h, ← hb]
  exact (derivations_of_transcendence_basis 𝓑).sum_repr s

theorem integral_of_span_mul_closed (R : Subalgebra k K) {n : ℕ} (f : Fin (n + 1) → K) (h0 : f 0 = 1)
    (hmul : ∀ i j, f i * f j ∈ Submodule.span R (Set.range f)) (l : Fin (n + 1)) : IsIntegral R (f l) := by
  let M : Submodule R K := Submodule.span R (Set.range f)
  have hM : ∀ x y, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    have : M * M ≤ M := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact hmul i j
    exact this (Submodule.mul_mem_mul hx hy)
  have h1 : (1 : K) ∈ M := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (M.toSubalgebra h1 hM) (by simpa using Submodule.fg_span (Set.finite_range f))
    _ (Submodule.subset_span ⟨l, rfl⟩)

theorem basis_element_integral (𝓑 : Med_100 k K) (l : Fin (𝓑.m + 1)) : IsIntegral (Algebra.adjoin k {𝓑.t}) (𝓑.ω l) := by
  refine integral_of_span_mul_closed _ 𝓑.ω 𝓑.pow_zero_eq (fun i j => ?_) l
  rw [𝓑.mul_eq]
  refine Submodule.sum_mem _ fun a _ => ?_
  have : aeval 𝓑.t (𝓑.table i j a) * 𝓑.ω a =
      (⟨_, aeval_mem_adjoin_singleton k 𝓑.t⟩ : Algebra.adjoin k {𝓑.t}) • 𝓑.ω a := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem eval_div_pow_mem_adjoin_inv {t : K} (ht : t ≠ 0) {p : k[X]} {e n : ℕ} (h : p.natDegree + e ≤ n) :
    aeval t p * t ^ e / t ^ n ∈ Algebra.adjoin k {t⁻¹} := by
  rw [aeval_eq_sum_range, Finset.sum_mul, Finset.sum_div]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show i + e ≤ n by have := Finset.mem_range.1 hi; omega)
  have : p.coeff i • t ^ i * t ^ e / t ^ (i + e + c) = algebraMap k K (p.coeff i) * t⁻¹ ^ c := by
    rw [Algebra.smul_def, inv_pow]
    field_simp
    ring
  rw [this]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) _)

theorem scaled_omega_integral_at_infinity (𝓑 : Med_100 k K) (l : Fin (𝓑.m + 1)) :
    IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
  have ht : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  refine integral_of_span_mul_closed _ (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l) (by simp [𝓑.pow_zero_eq, 𝓑.d_zero])
    (fun i j => ?_) l
  have : 𝓑.ω i / 𝓑.t ^ 𝓑.d i * (𝓑.ω j / 𝓑.t ^ 𝓑.d j) = ∑ a, (aeval 𝓑.t (𝓑.table i j a) * 𝓑.t ^ 𝓑.d a /
      𝓑.t ^ (𝓑.d i + 𝓑.d j)) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
    rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
    ring
  rw [this]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hc : aeval 𝓑.t (𝓑.table i j a) * 𝓑.t ^ 𝓑.d a / 𝓑.t ^ (𝓑.d i + 𝓑.d j) ∈ Algebra.adjoin k {𝓑.t⁻¹} := by
    by_cases h0 : 𝓑.table i j a = 0
    · simp [h0]
    · exact eval_div_pow_mem_adjoin_inv ht (𝓑.transition_compatibility i j a h0)
  have : (aeval 𝓑.t (𝓑.table i j a) * 𝓑.t ^ 𝓑.d a / 𝓑.t ^ (𝓑.d i + 𝓑.d j)) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      (⟨_, hc⟩ : Algebra.adjoin k {𝓑.t⁻¹}) • (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem nat_degree_add_two_le {t : K} (ht : Transcendental k t) {p q : k[X]} {d : ℕ}
    (h : aeval t⁻¹ q = t ^ 2 / t ^ d * aeval t p) (hp : p ≠ 0) : p.natDegree + 2 ≤ d := by
  have exc_101 : t ≠ 0 := ht.ne_zero
  let _ : Invertible t := invertibleOfNonzero exc_101
  set N := q.natDegree
  have hle : (reflect N q).natDegree ≤ N := le_of_le_of_eq natDegree_reflect_le (max_self _)
  have h1 : aeval t (reflect N q) = aeval t⁻¹ q * t ^ N := by
    have := eval₂_reflect_mul_pow (algebraMap k K) t N (reflect N q) hle
    rw [reflect_reflect, invOf_eq_inv] at this
    simpa [aeval_def] using this.symm
  have h2 : aeval t (X ^ d * reflect N q - X ^ (N + 2) * p) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, h1, h]
    field_simp
    ring
  have h3 := sub_eq_zero.1 ((transcendental_iff.1 ht) _ h2)
  have hq : reflect N q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    exact hp (by simpa using (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ X_ne_zero))
  have := congrArg natDegree h3
  rw [natDegree_X_pow_mul _ hq, natDegree_X_pow_mul _ hp] at this
  omega


theorem adjoin_inv_eq (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))

theorem trace_congr_intermediate_field_1 {E F : IntermediateField k K} (h : E = F) (x : K) :
    (Algebra.trace E K x : K) = Algebra.trace F K x := by
  subst h
  rfl

theorem differential_inv_eq_smul {t : K} (ht : t ≠ 0) (s : K) :
    (-(t ^ 2 * s)) • KaehlerDifferential.D k K t⁻¹ = s • KaehlerDifferential.D k K t := by
  rw [Derivation.leibniz_inv, smul_smul]
  congr 1
  field_simp

theorem smul_differential_mem_span {t s : K} (h : plane_parametrization_condition k t s) (O : ValuationSubring K)
    (hO : ∀ c : k, algebraMap k K c ∈ O) : s • KaehlerDifferential.D k K t ∈
      Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u} := by
  have h' := h
  unfold plane_parametrization_condition joint_arithmetic_bounds at h'
  exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h' O) hO

theorem trace_eq_aeval_of_integral [CharZero k] (hD : dedekind_extension_property) (𝓑 : Med_100 k K) {s : K} (hs : plane_parametrization_condition k 𝓑.t s)
    (l : Fin (𝓑.m + 1)) : ∃ p : k[X], (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) = aeval 𝓑.t p ∧
      (p = 0 ∨ p.natDegree + 2 ≤ 𝓑.d l) := by
  have exc_101 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have heq := adjoin_inv_eq (k := k) 𝓑.t
  have h_loc_13710 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := heq ▸ hfin
  have h_loc_1143 : Transcendental k 𝓑.t⁻¹ := fun h => 𝓑.transcendental (by simpa using h.inv)
  have h1 := (hD k K 𝓑.t s 𝓑.transcendental hfin).1 (fun O hO _ => smul_differential_mem_span hs O hO)
  have h2 := (hD k K 𝓑.t⁻¹ (-(𝓑.t ^ 2 * s)) h_loc_1143 h_loc_13710).1
    (fun O hO _ => by rw [differential_inv_eq_smul exc_101]; exact smul_differential_mem_span hs O hO)
  obtain ⟨p, hp⟩ : ∃ p : k[X], aeval 𝓑.t p = (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) := by
    have := h1 (𝓑.ω l) (basis_element_integral 𝓑 l)
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at this
  refine ⟨p, hp.symm, ?_⟩
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  refine Or.inr ?_
  have h3 := h2 (𝓑.ω l / 𝓑.t ^ 𝓑.d l) (scaled_omega_integral_at_infinity 𝓑 l)
  rw [trace_congr_intermediate_field_1 heq] at h3
  set g := AdjoinSimple.gen k 𝓑.t
  have hc : -(𝓑.t ^ 2 * s) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = (-g ^ 2 / g ^ 𝓑.d l) • (s * 𝓑.ω l) := by
    rw [Algebra.smul_def]
    simp only [g, map_div₀, map_neg, map_pow, AdjoinSimple.algebraMap_gen]
    field_simp
  rw [hc, map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hp] at h3
  have h4 := Subalgebra.neg_mem _ h3
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h4
  obtain ⟨q, hq⟩ := h4
  refine nat_degree_add_two_le 𝓑.transcendental (q := q) ?_ hp0
  have hq' : aeval 𝓑.t⁻¹ q = _ := hq
  rw [hq']
  simp [g]
  ring


theorem mem_span_of_valuation_tests [CharZero k] (hD : dedekind_extension_property) (𝓑 : Med_100 k K) {s : K} (hs : plane_parametrization_condition k 𝓑.t s) :
    s ∈ Submodule.span k (Set.range 𝓑.s) := by
  rw [← sum_trace_smul_dual 𝓑 s]
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨p, hp, exists_weighted_homogeneous_monic_relation⟩ := trace_eq_aeval_of_integral hD 𝓑 hs l
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hp]
  rcases exists_weighted_homogeneous_monic_relation with rfl | exists_weighted_homogeneous_monic_relation
  · simp
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i < 𝓑.d l - 1 := by have := Finset.mem_range.1 hi; omega
  have : p.coeff i • 𝓑.t ^ i * 𝓑.dual l = p.coeff i • 𝓑.s ⟨l, ⟨i, hi'⟩⟩ := by
    simp [Med_100.s]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem independent_powers_transcendental {t : K} (ht : Transcendental k t) :
    LinearIndependent k fun j : ℕ => AdjoinSimple.gen k t ^ j := by
  refine LinearIndependent.of_comp (k⟮t⟯.val.toLinearMap) ?_
  have h := (linearIndependent_powers_iff_aeval (Algebra.lmul k K t) 1).2 fun p hp => by
    rw [aeval_algHom_apply] at hp
    exact transcendental_iff.1 ht p (by simpa using hp)
  have he : ∀ n : ℕ, (Algebra.lmul k K t ^ n) 1 = t ^ n := fun n => by
    rw [← map_pow]
    simp
  simp only [he] at h
  convert h using 1
  funext j
  simp


theorem reduced_basis_linear_independent (𝓑 : Med_100 k K) : LinearIndependent k 𝓑.s := by
  have h : LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.dual p.2 :=
    linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
      (independent_powers_transcendental 𝓑.transcendental) (linear_independent_of_dual_derivations 𝓑)
  let e : 𝓑.sta_100 → ℕ × Fin (𝓑.m + 1) := fun a => ((a.2 : ℕ), a.1)
  have hinj : Function.Injective e := by
    rintro ⟨l, j⟩ ⟨l', j'⟩ hab
    obtain ⟨hj, hl⟩ := Prod.mk.inj hab
    dsimp only at hj hl
    subst hl
    rw [Fin.ext hj]
  have hs : 𝓑.s = (fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.dual p.2) ∘ e := by
    funext a
    simp [e, Med_100.s, Algebra.smul_def]
  rw [hs]
  exact h.comp e hinj

theorem differential_parameter_bijective [CharZero k] (𝓑 : Med_100 k K) :
    Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  refine ⟨fun s s' h => ?_, fun w => ?_⟩
  · have := congrArg 𝓑.D.liftKaehlerDifferential h
    simpa [Derivation.liftKaehlerDifferential_comp_D, 𝓑.derivation_eq] using this
  · obtain ⟨b, hb⟩ := w_arith.tower_pairing_criterion.valuation_descent_condition_1.exists_filtered_section_pair
      (w_arith.tower_pairing_criterion.different_ideal_condition_4.transcendence_degree_eq_one 𝓑.t 𝓑.transcendental hfin) 𝓑.t 𝓑.transcendental
    refine ⟨b.repr w (), ?_⟩
    simp only
    rw [← hb]
    conv_rhs => rw [← b.sum_repr w]
    simp

end tower_pairing_reduction

open Module tower_pairing_reduction in
theorem tower_pairing_reduction_holds : tower_pairing_reduction := by
  intro hD k K _ _ _ _ 𝓑
  have hbij := differential_parameter_bijective 𝓑
  let φ : K →ₗ[k] Ω[K⁄k] := (LinearMap.toSpanSingleton K Ω[K⁄k] (KaehlerDifferential.D k K 𝓑.t)).restrictScalars k
  have hle : joint_arithmetic_bounds k K ≤ (Submodule.span k (Set.range 𝓑.s)).map φ := by
    intro w hw
    obtain ⟨s, rfl⟩ := hbij.2 w
    exact ⟨s, mem_span_of_valuation_tests hD 𝓑 hw, rfl⟩
  have : FiniteDimensional k (Submodule.span k (Set.range 𝓑.s)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  refine ⟨reduced_basis_linear_independent 𝓑, fun s hs => mem_span_of_valuation_tests hD 𝓑 hs, ?_, fun eval2_smul_of_is_homogeneous => ?_, hbij⟩
  · calc prime_matrix_condition_of_siegel_geometry k K = finrank k (joint_arithmetic_bounds k K) := rfl
      _ ≤ finrank k ((Submodule.span k (Set.range 𝓑.s)).map φ) := Submodule.finrank_mono hle
      _ ≤ finrank k (Submodule.span k (Set.range 𝓑.s)) := Submodule.finrank_map_le φ _
      _ ≤ Fintype.card 𝓑.sta_100 := finrank_range_le_card _
  · have heq : joint_arithmetic_bounds k K = (Submodule.span k (Set.range 𝓑.s)).map φ := by
      refine le_antisymm hle ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact eval2_smul_of_is_homogeneous a
    rw [prime_matrix_condition_of_siegel_geometry, heq, ← (Submodule.equivMapOfInjective φ hbij.1 _).finrank_eq,
      finrank_span_eq_card (reduced_basis_linear_independent 𝓑)]
end Corollaries_1.Curves_1
