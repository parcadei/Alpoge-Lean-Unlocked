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
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : WittCoordinateLift p ι S),
    ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def weighted_polynomial_span (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : Pol_101 A dep) (w : ι → ℕ) :
    Submodule K A :=
  Submodule.span K {x | ∃ I, exists_ring_maps_with_nilpotent_images p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : Pol_101 A dep}

theorem WittCharacter.analytic_fraction_derivation (h : WittCharacter p T) (I : Mat_100 dep) : D p A I T = C (T.coeff I) * T :=
  PolynomialSLRepresentation.derivative_eq_coeff_mul (h.add _) I

theorem WittCharacter.mul_mem_of_add_weights (K : Type) [CommRing K] [Algebra K A] (h : WittCharacter p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ weighted_polynomial_span p K T w) (hy : y ∈ weighted_polynomial_span p K T w') : x * y ∈ weighted_polynomial_span p K T (w + w') := by
  refine PolynomialSLRepresentation.mul_mono_mem_span ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  rw [mul_comm, ← coeff_C_mul, ← h.analytic_fraction_derivation, PolynomialSLRepresentation.coeff_operator_eq_sum I J T subset_rfl]
  exact PolynomialSLRepresentation.mem_of_valuation_approximation_sum I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem WittCharacter.coeff_pow_eq_next_coeff (hp : (p : A) = 0) (h : WittCharacter p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p =
      T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← PolynomialSLRepresentation.witt_generator_eval_coeff h.zero (h.add _) ⟨(l, i), by dsimp only; omega⟩ s]
  exact (congrArg (Polynomial.coeff · (s * p)) (PolynomialSLRepresentation.restrict_pow_eq_expand (p := p) ⟨(l, i + 1), hi⟩ p T)).trans
    ((Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos _ s).trans (PolynomialSLRepresentation.univariate_restriction_coeff _ T s))

theorem WittCharacter.top_level_coeff_pow_eq_zero (hp : (p : A) = 0) (h : WittCharacter p T) (v : RelationTerm dep)
    (wed_100 : v.1.2 + 1 = dep v.1.1) {s : ℕ} (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← PolynomialSLRepresentation.witt_generator_eval_coeff h.zero (h.add _), wed_100, PolynomialSLRepresentation.eval_at_depth_eq_constant]
  simp [Polynomial.algebraMap_apply, Polynomial.coeff_C, hs, (Fact.out : p.Prime).ne_zero]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : Mat_100 dep →₀ E}

theorem PeriodicSubmodule.smooth_second_derivative (h : PeriodicSubmodule p K t) (I J : Mat_100 dep) : Commute (t I) (t J) := by
  simp only [Commute, SemiconjBy, PolynomialSLRepresentation.mul_eq_sum_support_product h, PolynomialSLRepresentation.commute_of_scalar_on_weight_spaces I J]

theorem PeriodicSubmodule.mul_mem_of_add_weights (h : PeriodicSubmodule p K t) {S S' S'' : (ι → ℕ) → Prop}
    (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ local_sq_error_cutoff_estimate p K t S) (hy : y ∈ local_sq_error_cutoff_estimate p K t S') : x * y ∈ local_sq_error_cutoff_estimate p K t S'' := by
  refine PolynomialSLRepresentation.mul_mono_mem_span ?_ hx hy
  rintro _ ⟨I, a, rfl⟩ _ ⟨J, b, rfl⟩
  rw [PolynomialSLRepresentation.mul_eq_sum_support_product h]
  exact PolynomialSLRepresentation.mem_of_valuation_approximation_sum I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ a b, rfl⟩

theorem PeriodicSubmodule.exists_periodic_model (h : PeriodicSubmodule p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
    (f : A →ₐ[K] E) (T : Pol_101 A dep), Function.Injective f ∧ WittCharacter p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : WittCoordinateLift p ι K, f (ev A dep (WittCoordinateLift.map (algebraMap K A) y) T) = val t y := by
  have hc : IsMulCommutative (Algebra.adjoin K (Set.range t)) :=
    Algebra.isMulCommutative_adjoin K (by rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ -; exact h.smooth_second_derivative I J)
  letI : CommRing (Algebra.adjoin K (Set.range t)) :=
    { (inferInstance : Ring (Algebra.adjoin K (Set.range t))) with mul_comm := hc.is_comm.comm }
  let f := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := PolynomialSLRepresentation.exists_common_number_field t f.toRingHom hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  have hT' : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨_, inferInstance, inferInstance, f, T, hf,
    ⟨hf ((hT' 0).trans (h.zero.trans (map_one f).symm)),
      fun S _ _ => PolynomialSLRepresentation.eval_add_eq_mul_1 fun J => ?_⟩,
    hT', fun y => ?_⟩
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    simp only [PolynomialSLRepresentation.coeff_operator_eq_sum I J T hs, coeff_C_mul, map_sum, map_mul, map_zsmul, hT',
      PolynomialSLRepresentation.mul_eq_sum_support_product h, PolynomialSLRepresentation.commute_of_scalar_on_weight_spaces I J]
  · simp only [PolynomialSLRepresentation.coeff_eq_sum_support _ T hs, map_sum, val, Finsupp.sum, PolynomialSLRepresentation.eval_monomial_base_change,
      smul_eq_mul, map_mul, hT', AlgHom.commutes, Algebra.smul_def (A := E), Algebra.commutes]

theorem regular_polynomial_representation (N : ℝ) : ∃ t : Mat_100 dep →₀ Module.End K (uniform_projective_property p dep K N), PeriodicSubmodule p K t ∧
    (∀ I Q, (t I Q : Pol_101 K dep) = D p K I Q) ∧
      ∀ (y : WittCoordinateLift p ι K) Q, (val t y Q : Pol_101 K dep) = trdeg_of_independent_coordinate_polynomials dep K y Q :=
  ⟨_, PolynomialSLRepresentation.periodic_derivation_frame N, PolynomialSLRepresentation.derivation_frame_base_change_eq, PolynomialSLRepresentation.atlas_hypotheses_base_change⟩

theorem single_relation_pow_prime [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : RelationTerm dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : RelationTerm dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := PolynomialSLRepresentation.exists_uniform_projective_bound (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ :=
    (PolynomialSLRepresentation.periodic_derivation_frame (p := p) (dep := dep) (K := K) N).exists_periodic_model
  have key := congrArg f (hT.coeff_pow_eq_next_coeff (by simp [← map_natCast (algebraMap K A)]) l i s hi)
  rw [map_pow, hf, hf] at key
  exact (PolynomialSLRepresentation.derivation_frame_pow_apply _ p ⟨Q, hN⟩).symm.trans (by rw [key, PolynomialSLRepresentation.derivation_frame_base_change_eq])

theorem derivative_pow_mem_submodule (I : Mat_100 dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : Mat_100 dep, exists_ring_maps_with_nilpotent_images p J = k • exists_ring_maps_with_nilpotent_images p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by ext; simp [exists_ring_maps_with_nilpotent_images], by rw [pow_zero, degree_zero_1]⟩
  | succ k ih =>
    rw [pow_succ']
    refine PolynomialSLRepresentation.mul_mono_mem_span (s := {D p K I}) ?_ (Submodule.subset_span rfl) ih
    rintro _ rfl _ ⟨J, blo_104, rfl⟩
    rw [adjoint_basis_mul_expansion]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨L, by rw [succ_nsmul', ← blo_104]; simpa using hL, rfl⟩)

end Ari_102.Pri_101.PolynomialElimination_2
