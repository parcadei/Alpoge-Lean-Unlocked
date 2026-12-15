import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

theorem embedding_pair_size_sq {k L : Type} [Field k] [Field L] [Algebra k L] (σ : k →+* ℂ)
    (m : ℕ) (hm : 0 < m) (s t : L) : embedding_pair_size σ (m * 2) (s ^ 2) t = embedding_pair_size σ m s t := by
  unfold embedding_pair_size
  congr 1
  funext T
  congr 1
  funext χ
  rw [map_pow, enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem mem_algebra_map_range_of_algebraic_1 {L : Type} [Field L] [Algebra base_field L] (x : L)
    (hx : IsAlgebraic base_field x) :
    x ∈ (algebraMap base_field L).range := by
  rw [← minpoly.natDegree_eq_one_iff]
  have hi := minpoly.irreducible hx.isIntegral
  have := IsAlgClosed.degree_eq_one_of_irreducible base_field hi
  exact Polynomial.natDegree_eq_of_degree_eq_some this

theorem scheme_criterion : scheme_comparison_criterion := by
  intro h_arg_8842 hSK h_loc_13004 h_loc_5772 h_le_5382 E K _ _ _ _ _ _ C j h_arg_12832 F _ _ n P X σ m h_loc_22492 hX φ hφ h_loc_18941
  obtain ⟨t, ht⟩ := h_loc_22492 _ hX
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap base_field K).comp (algebraMap E base_field)).toAlgebra
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (h_arg_12832.1 a).symm
  have : IsScalarTower E base_field K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_finite_46 := (hSK.differential_membership_iff E C).1
  have trace_bound_of_entry_bounds : Transcendental E t := by
    intro h
    have h1 : IsAlgebraic E (algebraMap C.field K t) := h.algebraMap
    have h2 : IsAlgebraic base_field X.x := by
      rw [← ht]
      exact h1.extendScalars (algebraMap E base_field).injective
    obtain ⟨c, hc⟩ := mem_algebra_map_range_of_algebraic_1 X.x h2
    have h3 := X.hD
    rw [← hc, Derivation.map_algebraMap] at h3
    exact zero_ne_one h3
  obtain ⟨d, -, h_loc_20489, -⟩ := h_loc_13004 E C t trace_bound_of_entry_bounds
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
    have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
    have key := congrArg δ.liftKaehlerDifferential (h_loc_20489 a)
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hδ, hδ] at key
    rw [key, Algebra.smul_def]
    have ht' : algebraMap C.field K t = X.x := ht
    rw [ht', X.hD, mul_one]
  have main : ∀ m', 2 ≤ m' → ∀ ψ : C.field, embedding_pair_size σ m' (j ψ) X.x ≤ 1 →
      embedding_order_condition P X σ m' (j ψ) := by
    intro m' hm' ψ hψ
    have hadj : adjoin base_field (Set.range (algebraMap C.field K)) = ⊤ := h_arg_12832.2
    have h_loc_24704 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, ht⟩
    have h_loc_17229 : embedding_pair_size (σ.comp (algebraMap E base_field)) m' ψ t ≤ 1 := by
      rw [← h_le_5382 E K C j h_arg_12832 σ m' ψ t, ht]
      exact hψ
    exact h_loc_5772 E C.field h_finite_46 K X d hadj h_loc_24704 hXD F n P σ m' ψ t hm' ht h_loc_22492 h_loc_17229
  obtain ⟨φ₀, rfl⟩ := hφ
  refine ⟨fun hm => main m hm φ₀ h_loc_18941, fun hm => ?_⟩
  rw [← map_pow]
  refine main (m * 2) (by omega) (φ₀ ^ 2) ?_
  rw [map_pow, embedding_pair_size_sq σ m hm]
  exact h_loc_18941

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
