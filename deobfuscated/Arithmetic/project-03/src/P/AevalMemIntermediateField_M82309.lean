module
public import P.SmallRangeSpecialization_M02853

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem algebraic_independent_affine {u : Fin g → K} (hu : AlgebraicIndependent L u) (a : Fin g → L) {c : L}
    (hc : c ≠ 0) : AlgebraicIndependent L fun i => (u i - algebraMap L K (a i)) / algebraMap L K c := by
  rw [algebraicIndependent_iff_injective_aeval] at hu ⊢
  let φ : MvPolynomial (Fin g) L →ₐ[L] MvPolynomial (Fin g) L :=
    MvPolynomial.aeval fun i => MvPolynomial.C c⁻¹ * (MvPolynomial.X i - MvPolynomial.C (a i))
  let ψ : MvPolynomial (Fin g) L →ₐ[L] MvPolynomial (Fin g) L :=
    MvPolynomial.aeval fun i => MvPolynomial.C (a i) + MvPolynomial.C c * MvPolynomial.X i
  have h1 : MvPolynomial.aeval (fun i => (u i - algebraMap L K (a i)) / algebraMap L K c) =
      (MvPolynomial.aeval u).comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [φ, div_eq_inv_mul]
  have h2 : ψ.comp φ = AlgHom.id L _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [φ, ψ, ← mul_assoc, ← MvPolynomial.C_mul, hc]
  rw [h1]
  exact hu.comp (Function.LeftInverse.injective (g := ψ) fun P => by simpa using AlgHom.congr_fun h2 P)

theorem adjoin_affine_rescaling (u : Fin g → K) (a : Fin g → L) {c : L} (hc : c ≠ 0) :
    IntermediateField.adjoin L (Set.range fun i => (u i - algebraMap L K (a i)) / algebraMap L K c) =
      IntermediateField.adjoin L (Set.range u) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.range_subset_iff]
    intro i
    exact div_mem (sub_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.algebraMap_mem _ _)
  · rw [IntermediateField.adjoin_le_iff, Set.range_subset_iff]
    intro i
    have hc' : algebraMap L K c ≠ 0 := (map_ne_zero _).2 hc
    have : u i = algebraMap L K c * ((u i - algebraMap L K (a i)) / algebraMap L K c) + algebraMap L K (a i) := by
      field_simp
      ring
    rw [this]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
      (IntermediateField.algebraMap_mem _ _)

theorem aeval_mem_intermediate_field (T : Fin g → K) (P : MvPolynomial (Fin g) L) :
    MvPolynomial.aeval T P ∈ IntermediateField.adjoin L (Set.range T) :=
  IntermediateField.algebra_adjoin_le_adjoin L _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)

variable [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (R : Subring K)
  (hR : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R)

theorem power_series_valuation_specialization (hD : exists_integral_polynomial_value_multiple) (u : Fin g → R) (e : Fin g → (w.valuation L).integer)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K)
    (τ : R →+* MvPowerSeries (Fin g) L) {c : L} (hc : c ≠ 0)
    (h_arg_5293 : ∀ Q, τ (MvPolynomial.eval₂Hom (integer_to_subring R _ hR) (fun i => u i - integer_to_subring R _ hR (e i)) Q) =
      (small_range_specialization c (Q.map (w.valuation L).integer.subtype) : MvPowerSeries (Fin g) L)) {r : R} (hr : r ≠ 0) :
    τ r ≠ 0 := by
  intro h_loc_17938
  have h_loc_7541 : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ R := fun a => hR _ (w.valuation_le_one a)
  obtain ⟨P, hP, y, hy, heq⟩ := hD L K g (fun i => (u i : K)) R halg (fun i => (u i).2) h_loc_7541 r r.2
    (by simpa using hr)
  let toI : 𝓞 L →+* (w.valuation L).integer :=
    (algebraMap (𝓞 L) L).codRestrict (w.valuation L).integer fun a => w.valuation_le_one a
  let shift : MvPolynomial (Fin g) (w.valuation L).integer →ₐ[(w.valuation L).integer]
      MvPolynomial (Fin g) (w.valuation L).integer :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (e i)
  let unshift : MvPolynomial (Fin g) (w.valuation L).integer →ₐ[(w.valuation L).integer]
      MvPolynomial (Fin g) (w.valuation L).integer :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (e i)
  let ε := MvPolynomial.eval₂Hom (integer_to_subring R _ hR) (fun i => u i - integer_to_subring R _ hR (e i))
  have hcomp : R.subtype.comp (ε.comp (shift.toRingHom.comp (MvPolynomial.map toI))) =
      (MvPolynomial.aeval fun i => (u i : K)).toRingHom.comp (MvPolynomial.map (algebraMap (𝓞 L) L)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ε, shift, toI, integer_to_subring]
      rfl
    · intro i
      simp [ε, shift]
  have h1 : ((ε (shift (P.map toI)) : R) : K) = r * y := by
    rw [← heq]
    exact RingHom.congr_fun hcomp P
  have h2 : ε (shift (P.map toI)) = r * ⟨y, hy⟩ := Subtype.ext (by simpa using h1)
  have h3 := h_arg_5293 (shift (P.map toI))
  rw [show MvPolynomial.eval₂Hom (integer_to_subring R _ hR) (fun i => u i - integer_to_subring R _ hR (e i)) = ε from rfl, h2,
    map_mul, h_loc_17938, zero_mul, eq_comm, MvPolynomial.coe_eq_zero_iff] at h3
  have h_loc_15849 : Function.LeftInverse unshift shift := fun Q => by
    have : unshift.comp shift = AlgHom.id _ _ := MvPolynomial.algHom_ext fun i => by simp [unshift, shift]
    simpa using AlgHom.congr_fun this Q
  have h_inj_94 : Function.Injective toI := by
    intro a b h
    have h' : (toI a : L) = toI b := congrArg Subtype.val h
    exact IsFractionRing.injective (𝓞 L) L h'
  have h4 := (map_eq_zero_iff _ (specialization_injective_2 hc)).1 h3
  have h5 := (map_eq_zero_iff _ (MvPolynomial.map_injective _ Subtype.val_injective)).1 h4
  have abv_100 := (map_eq_zero_iff _ h_loc_15849.injective).1 h5
  exact hP ((map_eq_zero_iff _ (MvPolynomial.map_injective _ h_inj_94)).1 abv_100)

end w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
