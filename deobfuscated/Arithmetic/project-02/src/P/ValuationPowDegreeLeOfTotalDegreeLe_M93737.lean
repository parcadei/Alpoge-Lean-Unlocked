import Mathlib

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

class IsCurveFunctionField (k F : Type) [Field k] [Field F] [Algebra k F] : Prop where
  is_alg_closed : IsAlgClosed k
  field_identity_eq : CharZero k
  group_scheme_of_fiber_conditions : ∃ x : F, Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

structure Place_1 (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : ValuationSubring F
  coefficient_map_eq : ∀ c : k, algebraMap k F c ∈ R
  ne_top : R ≠ ⊤

variable {k F : Type} [Field k] [Field F] [Algebra k F]

namespace Place_1

variable (P : Place_1 k F)

noncomputable def valuation_index (a : F) : ℕ :=
  sSup {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}

noncomputable def valuation_pow_degree_le_of_total_degree_le (a : F) : ℤ :=
  if a ∈ P.R then (P.valuation_index a : ℤ) else -(P.valuation_index a⁻¹ : ℤ)

def finrank_le_sum_local_contributions (n : ℤ) (a : F) : Prop := a = 0 ∨ n ≤ P.valuation_pow_degree_le_of_total_degree_le a

noncomputable def val (a : F) : k :=
  if h : ∃ c : k, P.finrank_le_sum_local_contributions 1 (a - algebraMap k F c) then Classical.choose h else 0

noncomputable def exists_bounded_homogeneous_reduction : F :=
  if h : ∃ z : F, P.valuation_pow_degree_le_of_total_degree_le z = 1 then Classical.choose h else 0

noncomputable def exists_extension_of_bounded_punctured (z f : F) : ℕ → F
  | 0 => f * z ^ (-(P.valuation_pow_degree_le_of_total_degree_le f))
  | n + 1 => (exists_extension_of_bounded_punctured z f n - algebraMap k F (P.val (exists_extension_of_bounded_punctured z f n))) / z

noncomputable def exists_nonzero_coeff_expansion (z : F) (i : ℤ) (f : F) : k :=
  if i < P.valuation_pow_degree_le_of_total_degree_le f then 0 else P.val (P.exists_extension_of_bounded_punctured z f (i - P.valuation_pow_degree_le_of_total_degree_le f).toNat)

noncomputable def exists_dual_tangent_expansion (z f : F) : LaurentSeries k :=
  if h : (Function.support fun i => P.exists_nonzero_coeff_expansion z i f).IsPWO then ⟨fun i => P.exists_nonzero_coeff_expansion z i f, h⟩ else 0

end Place_1

abbrev CartierDivisor (k F : Type) [Field k] [Field F] [Algebra k F] := Place_1 k F →₀ ℤ

namespace CartierDivisor

def finrank_adjoin_le_card_of_galois_labels (D : CartierDivisor k F) : ℤ := D.sum fun _ n => n

noncomputable def witt_vector_of_family (φ : Place_1 k F → ℤ) : CartierDivisor k F :=
  if h : (Function.support φ).Finite then Finsupp.ofSupportFinite φ h else 0

end CartierDivisor

noncomputable def hol_100 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (f : F) :
    CartierDivisor k F :=
  CartierDivisor.witt_vector_of_family fun P : Place_1 k F => P.valuation_pow_degree_le_of_total_degree_le f

noncomputable def galois_double_theta_translate (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : CartierDivisor k F) :
    Submodule k F :=
  Submodule.span k {f : F | ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (-(E P)) f}

noncomputable def differential_submodule (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Ω[F⁄k]) :=
  Submodule.span k {ω | ∀ P : Place_1 k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

noncomputable def prime_matrix_condition_of_siegel_geometry (k F : Type) [Field k] [Field F] [Algebra k F] : ℕ :=
  Module.finrank k (differential_submodule k F)

structure Frame (k F : Type) [Field k] [Field F] [Algebra k F] where
  x : F
  D : Derivation k F F
  hD : D x = 1

namespace Frame

variable (Φ : Frame k F)

noncomputable def K : CartierDivisor k F :=
  CartierDivisor.witt_vector_of_family fun P : Place_1 k F => -(P.valuation_pow_degree_le_of_total_degree_le (Φ.D P.exists_bounded_homogeneous_reduction))

noncomputable def R (n : ℤ) (E : CartierDivisor k F) : Submodule k F :=
  galois_double_theta_translate k (n • Φ.K + E)

noncomputable def exists_residue_specialization (P : Place_1 k F) (f : F) : k :=
  P.exists_nonzero_coeff_expansion P.exists_bounded_homogeneous_reduction (-1) (f / Φ.D P.exists_bounded_homogeneous_reduction)

end Frame

section Ext

variable {E : Type} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

omit [Algebra k F] [IsScalarTower k F E] in
theorem comap_ne_top_of_algebraic [FiniteDimensional F E] (Q : Place_1 k E) :
    Q.R.comap (algebraMap F E) ≠ ⊤ := by
  intro h
  apply Q.ne_top
  have hF : ∀ a : F, algebraMap F E a ∈ Q.R := fun a => by
    have : a ∈ Q.R.comap (algebraMap F E) := by rw [h]; exact ValuationSubring.mem_top a
    exact ValuationSubring.mem_comap.mp this
  let _ : Algebra F Q.R := ((algebraMap F E).codRestrict Q.R hF).toAlgebra
  have : IsScalarTower F Q.R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [eq_top_iff]
  intro e _
  have hi : IsIntegral F e := Algebra.IsIntegral.isIntegral e
  have hi' : IsIntegral Q.R e := hi.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  rw [← hy]
  exact y.2

def Place_1.rank_preserving_evaluation_bound (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : Place_1 k E) : Place_1 k F where
  R := Q.R.comap (algebraMap F E)
  coefficient_map_eq c := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact Q.coefficient_map_eq c
  ne_top := comap_ne_top_of_algebraic Q

noncomputable def Place_1.exists_integral_tuple_nonvanishing (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : Place_1 k E) : ℕ :=
  (Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction)).toNat

end Ext

structure SemilinearFieldEquiv (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] where
  σ : F ≃+* F'
  τ : k ≃+* k
  comm : ∀ c : k, σ (algebraMap k F c) = algebraMap k F' (τ c)

def Place_1.eventually_siegel_family_estimate {F' : Type} [Field F'] [Algebra k F'] (φ : SemilinearFieldEquiv k F F') (P : Place_1 k F) :
    Place_1 k F' where
  R := P.R.comap φ.σ.symm.toRingHom
  coefficient_map_eq c := by
    rw [ValuationSubring.mem_comap]
    have hc : φ.σ.symm (algebraMap k F' c) = algebraMap k F (φ.τ.symm c) := by
      apply φ.σ.injective
      rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]
    simpa [hc] using P.coefficient_map_eq (φ.τ.symm c)
  ne_top h := P.ne_top <| by
    rw [eq_top_iff]
    intro a _
    have ha : φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at ha
    simpa using ha

end w_arith.IntermediateFieldIndependence_2
