module
public import P.MemIffSupportWeightLe_M28137
public import P.LocalSqErrorCutoffEstimate_M62496
import P.DropNonposOfZeroDirection_M42112
import P.ContDiffAndPolynomialOfLinearGenerator_M21505

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure WittCharacter {A : Type} [CommRing A] (T : Pol_101 A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : WittCoordinateLift p ι S), ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def weighted_polynomial_span (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : Pol_101 A dep) (w : ι → ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ I, exists_ring_maps_with_nilpotent_images p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : Pol_101 A dep}

theorem WittCharacter.analytic_fraction_derivation (h : WittCharacter p T) (I : Mat_100 dep) : D p A I T = C (T.coeff I) * T := by
  exact PolynomialSLRepresentation.derivative_eq_coeff_mul (h.add _) I

theorem WittCharacter.mul_mem_of_add_weights (K : Type) [CommRing K] [Algebra K A] (h : WittCharacter p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ weighted_polynomial_span p K T w) (hy : y ∈ weighted_polynomial_span p K T w') : x * y ∈ weighted_polynomial_span p K T (w + w') := by
  refine PolynomialSLRepresentation.mul_mono_mem_span ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := PolynomialSLRepresentation.coeff_operator_eq_sum (p := p) I J T (Finset.Subset.refl _)
  rw [h.analytic_fraction_derivation, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact PolynomialSLRepresentation.mem_of_valuation_approximation_sum I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem WittCharacter.coeff_pow_eq_next_coeff (hp : (p : A) = 0) (h : WittCharacter p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p = T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := PolynomialSLRepresentation.witt_generator_eval_coeff h.zero (h.add _) ⟨(l, i), Nat.lt_of_succ_lt hi⟩ s
  have h2 := congrArg (Polynomial.coeff · (s * p)) (PolynomialSLRepresentation.restrict_pow_eq_expand (p := p) ⟨(l, i + 1), hi⟩ p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (PolynomialSLRepresentation.univariate_restriction_coeff ⟨(l, i + 1), hi⟩ T s))

theorem WittCharacter.top_level_coeff_pow_eq_zero (hp : (p : A) = 0) (h : WittCharacter p T) (v : RelationTerm dep) (wed_100 : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← PolynomialSLRepresentation.witt_generator_eval_coeff h.zero (h.add _), wed_100, PolynomialSLRepresentation.eval_at_depth_eq_constant, Polynomial.algebraMap_apply,
    Polynomial.coeff_C_of_ne_zero (mul_ne_zero hs (Fact.out : p.Prime).ne_zero)]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : Mat_100 dep →₀ E}

theorem PeriodicSubmodule.smooth_second_derivative (h : PeriodicSubmodule p K t) (I J : Mat_100 dep) : Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, PolynomialSLRepresentation.mul_eq_sum_support_product h, PolynomialSLRepresentation.mul_eq_sum_support_product h]
  exact Finset.sum_congr rfl fun L _ => by rw [PolynomialSLRepresentation.commute_of_scalar_on_weight_spaces]

theorem PeriodicSubmodule.mul_mem_of_add_weights (h : PeriodicSubmodule p K t) {S S' S'' : (ι → ℕ) → Prop} (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ local_sq_error_cutoff_estimate p K t S) (hy : y ∈ local_sq_error_cutoff_estimate p K t S') : x * y ∈ local_sq_error_cutoff_estimate p K t S'' := by
  refine PolynomialSLRepresentation.mul_mono_mem_span ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, blo_104, rfl⟩
  rw [PolynomialSLRepresentation.mul_eq_sum_support_product h]
  exact PolynomialSLRepresentation.mem_of_valuation_approximation_sum I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ hI blo_104, rfl⟩

theorem PeriodicSubmodule.exists_periodic_model (h : PeriodicSubmodule p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
    (T : Pol_101 A dep), Function.Injective f ∧ WittCharacter p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : WittCoordinateLift p ι K, f (ev A dep (WittCoordinateLift.map (algebraMap K A) y) T) = val t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.smooth_second_derivative I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := PolynomialSLRepresentation.exists_common_number_field t (f : A →+* E) hf fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf, ⟨hf ?_, fun S _ _ => PolynomialSLRepresentation.eval_add_eq_mul_1 fun J => ?_⟩, hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [PolynomialSLRepresentation.coeff_operator_eq_sum I J T hs, coeff_C_mul, mul_comm, map_mul, hT, hT, PolynomialSLRepresentation.mul_eq_sum_support_product h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [PolynomialSLRepresentation.coeff_eq_sum_support _ T hs, map_sum, val, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [PolynomialSLRepresentation.eval_monomial_base_change, smul_eq_mul, mul_comm, map_mul, hT, AlgHom.commutes, Algebra.smul_def]

theorem regular_polynomial_representation (N : ℝ) : ∃ t : Mat_100 dep →₀ Module.End K (uniform_projective_property p dep K N), PeriodicSubmodule p K t ∧
    (∀ I Q, (t I Q : Pol_101 K dep) = D p K I Q) ∧ ∀ (y : WittCoordinateLift p ι K) Q, (val t y Q : Pol_101 K dep) = trdeg_of_independent_coordinate_polynomials dep K y Q := by
  exact ⟨PolynomialSLRepresentation.derivation_frame_base_change p dep K N, PolynomialSLRepresentation.periodic_derivation_frame N, PolynomialSLRepresentation.derivation_frame_base_change_eq, PolynomialSLRepresentation.atlas_hypotheses_base_change⟩

theorem single_relation_pow_prime [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : RelationTerm dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : RelationTerm dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := PolynomialSLRepresentation.exists_uniform_projective_bound (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ := (PolynomialSLRepresentation.periodic_derivation_frame (p := p) (dep := dep) (K := K) N).exists_periodic_model
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have ten_101 := congrArg f (hT.coeff_pow_eq_next_coeff hp l i s hi)
  rw [map_pow, hf, hf] at ten_101
  exact (PolynomialSLRepresentation.derivation_frame_pow_apply _ p ⟨Q, hN⟩).symm.trans (by rw [ten_101, PolynomialSLRepresentation.derivation_frame_base_change_eq])

theorem derivative_pow_mem_submodule (I : Mat_100 dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : Mat_100 dep, exists_ring_maps_with_nilpotent_images p J = k • exists_ring_maps_with_nilpotent_images p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [exists_ring_maps_with_nilpotent_images], by rw [pow_zero, degree_zero_1]⟩
  | succ k ih =>
    rw [pow_succ]
    refine PolynomialSLRepresentation.mul_mono_mem_span (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, blo_104, rfl⟩ _ rfl
    rw [adjoint_basis_mul_expansion]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← blo_104]
    simpa using hL

end Ari_102.Pri_101.PolynomialElimination_2
