module
public import P.NormalizedPlaceMeasure_M38663
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.DedekindDomain.Dvr

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain
open scoped Pointwise

section GradedCoefficientSystem

variable {p : ℕ} [Fact p.Prime]

private theorem padic_norm_integer_le_one (e : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (b : 𝓞 (AlgebraicClosure ℚ)) : ‖e (b : AlgebraicClosure ℚ)‖ ≤ 1 := by
  let v : Valuation (PadicAlgCl p) NNReal := Valued.v
  have hint : IsIntegral ℤ (e (b : AlgebraicClosure ℚ)) :=
    (RingOfIntegers.isIntegral_coe b).map e.toIntAlgHom
  have hint' : IsIntegral v.integer (e (b : AlgebraicClosure ℚ)) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have wed_100 : v (e (b : AlgebraicClosure ℚ)) ≤ 1 := hy ▸ y.2
  have h2 : ‖e (b : AlgebraicClosure ℚ)‖₊ ≤ 1 := wed_100
  exact_mod_cast h2

private def padic_embedding_ideal (e : AlgebraicClosure ℚ →+* PadicAlgCl p) :
    Ideal (𝓞 (AlgebraicClosure ℚ)) where
  carrier := {b | ‖e (b : AlgebraicClosure ℚ)‖ < 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx ⊢
    push_cast
    rw [map_mul, norm_mul]
    calc ‖e (c : AlgebraicClosure ℚ)‖ * ‖e (x : AlgebraicClosure ℚ)‖
        ≤ 1 * ‖e (x : AlgebraicClosure ℚ)‖ :=
          mul_le_mul_of_nonneg_right (padic_norm_integer_le_one e c) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

private theorem mem_ideal_iff_norm_lt_one (e : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (b : 𝓞 (AlgebraicClosure ℚ)) : b ∈ padic_embedding_ideal e ↔ ‖e (b : AlgebraicClosure ℚ)‖ < 1 :=
  Iff.rfl

private instance padic_embedding_ideal_is_prime (e : AlgebraicClosure ℚ →+* PadicAlgCl p) :
    (padic_embedding_ideal e).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_ideal_iff_norm_lt_one]
    simp
  · intro a b hab
    rw [mem_ideal_iff_norm_lt_one, mem_ideal_iff_norm_lt_one]
    rw [mem_ideal_iff_norm_lt_one] at hab
    push_cast at hab
    rw [map_mul, norm_mul] at hab
    by_contra hc
    simp only [not_or, not_lt] at hc
    have := mul_le_mul hc.1 hc.2 zero_le_one (norm_nonneg _)
    linarith

private theorem exists_padic_unit_denominator (e : AlgebraicClosure ℚ →+* PadicAlgCl p)
    (z : AlgebraicClosure ℚ) (hz : ‖e z‖ ≤ 1) :
    ∃ b s : 𝓞 (AlgebraicClosure ℚ), ‖e (s : AlgebraicClosure ℚ)‖ = 1 ∧
      (s : AlgebraicClosure ℚ) * z = b := by
  rcases eq_or_ne z 0 with rfl | h_loc_8439
  · exact ⟨0, 1, by simp, by simp⟩
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have : NumberField M := ⟨⟩
  let ι : 𝓞 M →+* 𝓞 (AlgebraicClosure ℚ) := algebraMap _ _
  have hι : ∀ a : 𝓞 M, ((ι a : 𝓞 (AlgebraicClosure ℚ)) : AlgebraicClosure ℚ) =
      ((a : M) : AlgebraicClosure ℚ) := fun _ => rfl
  let Q : Ideal (𝓞 M) := (padic_embedding_ideal e).comap ι
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQ : ∀ a : 𝓞 M, a ∈ Q ↔ ‖e ((a : M) : AlgebraicClosure ℚ)‖ < 1 := fun _ => Iff.rfl
  have h_ne_zero_368 : Q ≠ ⊥ := by
    intro h
    have hpQ : (p : 𝓞 M) ∈ Q := by
      rw [hQ]
      have h1 : e (((p : 𝓞 M) : M) : AlgebraicClosure ℚ) = ((p : ℚ_[p]) : PadicAlgCl p) := by
        simp
      rw [h1, PadicAlgCl.norm_extends, Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    rw [h, Ideal.mem_bot] at hpQ
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hpQ
  let R := Localization.subalgebra.ofField M Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 M) h_ne_zero_368 R
  have hs1 : ∀ s ∈ Q.primeCompl, ‖e ((s : M) : AlgebraicClosure ℚ)‖ = 1 := fun s hs =>
    le_antisymm (padic_norm_integer_le_one e (ι s)) (not_lt.mp hs)
  let z' : M := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have hz' : ((z' : M) : AlgebraicClosure ℚ) = z := rfl
  rcases ValuationRing.isInteger_or_isInteger R z' with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨a, s, hs, ball_subset_of_local_bounds⟩ := r.2
    refine ⟨ι a, ι s, hs1 s hs, ?_⟩
    have hsne : (algebraMap (𝓞 M) M s) ≠ 0 := by
      intro h0
      apply hs
      change s ∈ Q
      rw [hQ, show ((s : M)) = algebraMap (𝓞 M) M s from rfl, h0]
      simp
    have h2 : (z' : M) = algebraMap (𝓞 M) M a * (algebraMap (𝓞 M) M s)⁻¹ := by
      rw [← hr]; exact ball_subset_of_local_bounds
    have h3 : algebraMap (𝓞 M) M s * z' = algebraMap (𝓞 M) M a := by
      rw [h2]; field_simp
    rw [hι, hι, ← hz']
    exact congrArg (fun t : M => (t : AlgebraicClosure ℚ)) h3
  · obtain ⟨a, s, hs, ball_subset_of_local_bounds⟩ := r.2
    have hsne : (algebraMap (𝓞 M) M s) ≠ 0 := by
      intro h0
      apply hs
      change s ∈ Q
      rw [hQ, show ((s : M)) = algebraMap (𝓞 M) M s from rfl, h0]
      simp
    have h2 : (z' : M)⁻¹ = algebraMap (𝓞 M) M a * (algebraMap (𝓞 M) M s)⁻¹ := by
      rw [← hr]; exact ball_subset_of_local_bounds
    have h_ne_zero_822 : z' ≠ 0 := fun h0 => h_loc_8439 (by rw [← hz', h0]; rfl)
    have h3 : algebraMap (𝓞 M) M a * z' = algebraMap (𝓞 M) M s := by
      have h4 : z' * (z' : M)⁻¹ = 1 := mul_inv_cancel₀ h_ne_zero_822
      rw [h2] at h4
      field_simp at h4
      linear_combination h4
    have h_loc_11852 : a ∉ Q := by
      intro ha
      have h5 := congrArg (fun t : M => ‖e (t : AlgebraicClosure ℚ)‖) h3
      simp only [IntermediateField.coe_mul, map_mul, norm_mul] at h5
      rw [hs1 s hs] at h5
      rw [hQ] at ha
      have : ‖e ((algebraMap (𝓞 M) M a : M) : AlgebraicClosure ℚ)‖ * ‖e (z' : AlgebraicClosure ℚ)‖
          < 1 := by
        calc _ ≤ ‖e ((algebraMap (𝓞 M) M a : M) : AlgebraicClosure ℚ)‖ * 1 :=
              mul_le_mul_of_nonneg_left hz (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact ha
      linarith
    refine ⟨ι s, ι a, hs1 a h_loc_11852, ?_⟩
    rw [hι, hι, ← hz']
    exact congrArg (fun t : M => (t : AlgebraicClosure ℚ)) h3

private theorem inertia_congruence_of_norm_le_one {p : ℕ} [Fact p.Prime]
    (e : AlgebraicClosure ℚ →+* PadicAlgCl p) (g : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
    (hg : ∀ c : 𝓞 (AlgebraicClosure ℚ), ‖e (g c - c)‖ < 1) (z : AlgebraicClosure ℚ)
    (hz : ‖e z‖ ≤ 1) : ‖e (g z - z)‖ < 1 := by
  obtain ⟨b, s, hs, log_height_le_of_size_bound⟩ := exists_padic_unit_denominator e z hz
  have hb := padic_norm_integer_le_one e b
  have hgs : 1 ≤ ‖e (g s)‖ := by
    have h1 := IsUltrametricDist.norm_add_le_max (e (g s)) (e (s - g s))
    rw [← map_add, add_sub_cancel, hs] at h1
    have h2 : ‖e ((s : AlgebraicClosure ℚ) - g s)‖ < 1 := by
      rw [← neg_sub, map_neg, norm_neg]; exact hg s
    rcases le_max_iff.mp h1 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.mpr h2)
  have key : (s : AlgebraicClosure ℚ) * g s * (g z - z) =
      s * (g b - b) - b * (g s - s) := by
    have hgb : g (b : AlgebraicClosure ℚ) = g s * g z := by rw [← log_height_le_of_size_bound, map_mul]
    rw [hgb, ← log_height_le_of_size_bound]; ring
  have hlt : ‖e ((s : AlgebraicClosure ℚ) * g s * (g z - z))‖ < 1 := by
    rw [key, sub_eq_add_neg, map_add]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [map_mul, norm_mul, hs, one_mul]; exact hg b
    · rw [map_neg, norm_neg, map_mul, norm_mul]
      calc ‖e b‖ * ‖e (g s - s)‖ ≤ 1 * ‖e (g s - s)‖ := by gcongr
        _ < 1 := by rw [one_mul]; exact hg s
  rw [map_mul, map_mul, norm_mul, norm_mul, hs, one_mul] at hlt
  by_contra has_independent_restrictions
  rw [not_lt] at has_independent_restrictions
  have := mul_le_mul hgs has_independent_restrictions zero_le_one (norm_nonneg _)
  linarith

end GradedCoefficientSystem

section Profinite

variable (F : Type) [Field F] [Algebra F (AlgebraicClosure ℚ)] [IsGalois F (AlgebraicClosure ℚ)]

omit [IsGalois F (AlgebraicClosure ℚ)] in
private theorem integers_galois_smul_comm :
    SMulCommClass (AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) (𝓞 F) (𝓞 (AlgebraicClosure ℚ)) where
  smul_comm g a b := by
    apply RingOfIntegers.ext
    change g ((algebraMap F (AlgebraicClosure ℚ) (a : F)) * (b : AlgebraicClosure ℚ)) =
      (algebraMap F (AlgebraicClosure ℚ) (a : F)) * g (b : AlgebraicClosure ℚ)
    rw [map_mul, AlgEquiv.commutes]

private theorem integers_galois_invariant :
    Algebra.IsInvariant (𝓞 F) (𝓞 (AlgebraicClosure ℚ))
      (AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) := by
  constructor
  intro b hb
  have hfix : ∀ g : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ,
      g (b : AlgebraicClosure ℚ) = b := fun g => congrArg (fun c : 𝓞 (AlgebraicClosure ℚ) =>
        (c : AlgebraicClosure ℚ)) (hb g)
  obtain ⟨f, hf⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : AlgebraicClosure ℚ)).mpr hfix
  have hint : IsIntegral ℤ f := by
    have hb' : IsIntegral ℤ (b : AlgebraicClosure ℚ) := b.2
    rw [← hf] at hb'
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F (AlgebraicClosure ℚ))
      (algebraMap F (AlgebraicClosure ℚ)).injective).mp hb'
  exact ⟨⟨f, hint⟩, RingOfIntegers.ext hf⟩

private theorem integers_continuous_smul [TopologicalSpace (𝓞 (AlgebraicClosure ℚ))]
    [DiscreteTopology (𝓞 (AlgebraicClosure ℚ))] :
    ContinuousSMul (AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) (𝓞 (AlgebraicClosure ℚ)) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun b => ?_
  convert stabilizer_isOpen_of_isIntegral (K := F) (b : AlgebraicClosure ℚ) using 2
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  exact RingOfIntegers.ext_iff

private theorem exists_galois_smul_prime (P₁ P₂ : Ideal (𝓞 (AlgebraicClosure ℚ))) [P₁.IsPrime]
    [P₂.IsPrime] (h : P₁.under (𝓞 F) = P₂.under (𝓞 F)) :
    ∃ g : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ, P₂ = g • P₁ := by
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure ℚ)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure ℚ)) := ⟨rfl⟩
  have := integers_continuous_smul F
  have := integers_galois_smul_comm F
  have := integers_galois_invariant F
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F)
    (G := AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) P₁ P₂ h

private theorem exists_galois_stabilizer (P : Ideal (𝓞 F)) (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] [Q.LiesOver P]
    (ρ : (𝓞 (AlgebraicClosure ℚ) ⧸ Q) ≃ₐ[𝓞 F ⧸ P] (𝓞 (AlgebraicClosure ℚ) ⧸ Q)) :
    ∃ g : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ, g • Q = Q ∧
      ∀ b : 𝓞 (AlgebraicClosure ℚ), Ideal.Quotient.mk Q (g • b) = ρ (Ideal.Quotient.mk Q b) := by
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure ℚ)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure ℚ)) := ⟨rfl⟩
  have := integers_continuous_smul F
  have := integers_galois_smul_comm F
  have := integers_galois_invariant F
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) P Q ρ
  refine ⟨g.1, g.2, fun b => ?_⟩
  rw [← hg]
  rfl

end Profinite

private theorem int_cast_mem_iff_dvd (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] (hpQ : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ Q) (n : ℤ) :
    (n : 𝓞 (AlgebraicClosure ℚ)) ∈ Q ↔ (p : ℤ) ∣ n := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
  have hle : Ideal.span {(p : ℤ)} ≤ Q.comap (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simpa using hpQ
  have eva_108 : Q.comap (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) ≠ ⊤ :=
    (inferInstance : (Q.comap (Int.castRingHom (𝓞 (AlgebraicClosure ℚ)))).IsPrime).ne_top
  have heq := hmax.eq_of_le eva_108 hle
  have h1 : (n : 𝓞 (AlgebraicClosure ℚ)) ∈ Q ↔ n ∈ Q.comap (Int.castRingHom _) := by simp
  rw [h1, ← heq, Ideal.mem_span_singleton]

private theorem exists_padic_embedding_realizing_prime (p : ℕ) [Fact p.Prime]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] (hp : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ Q) :
    ∃ e : AlgebraicClosure ℚ →+* PadicAlgCl p, ∀ b : 𝓞 (AlgebraicClosure ℚ),
      b ∈ Q ↔ ‖e (b : AlgebraicClosure ℚ)‖ < 1 := by
  let e₀ : AlgebraicClosure ℚ →+* PadicAlgCl p :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p).toRingHom
  have h0 : (padic_embedding_ideal e₀).IsPrime := padic_embedding_ideal_is_prime e₀
  have hp0 : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ padic_embedding_ideal e₀ := by
    change ‖e₀ ((p : 𝓞 (AlgebraicClosure ℚ)) : AlgebraicClosure ℚ)‖ < 1
    push_cast
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have h_loc_14332 : (padic_embedding_ideal e₀).under (𝓞 ℚ) = Q.under (𝓞 ℚ) := by
    ext a
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : 𝓞 ℚ) = a :=
      ⟨Rat.ringOfIntegersEquiv a, (map_intCast Rat.ringOfIntegersEquiv.symm _).symm.trans
        (Rat.ringOfIntegersEquiv.symm_apply_apply a)⟩
    simp only [Ideal.under, Ideal.mem_comap, map_intCast]
    rw [int_cast_mem_iff_dvd p _ hp0, int_cast_mem_iff_dvd p Q hp]
  obtain ⟨g, hg⟩ := exists_galois_smul_prime ℚ (padic_embedding_ideal e₀) Q h_loc_14332
  refine ⟨e₀.comp (g.symm : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), fun b => ?_⟩
  rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

private theorem exists_prime_mem_as_ideal (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : Finite (𝓞 K ⧸ w.asIdeal) := inferInstance
  refine ⟨ringChar (𝓞 K ⧸ w.asIdeal), CharP.char_is_prime (𝓞 K ⧸ w.asIdeal) _, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ _

private theorem normalized_place_measure_extension (K L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [FiniteDimensional ℚ L] (h : K ≤ L) (hs : NormalizedPlaceMeasure K L) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsGalois K L := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let E : IntermediateField K (AlgebraicClosure ℚ) := IntermediateField.extendScalars h
  have hE : Normal K E := by
    rw [IntermediateField.normal_iff_forall_map_le']
    rintro σ _ ⟨y, hy, rfl⟩
    exact hs (σ.restrictScalars ℚ) (fun x => σ.commutes x) y hy
  have : IsGalois K E := isGalois_iff.mpr ⟨inferInstance, hE⟩
  let f : E ≃ₐ[K] L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact f.transfer_galois.mp inferInstance

private theorem height_one_prime_extension_1 (K L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K]
    [NumberField L] (h : K ≤ L) (w : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsGalois K L → ¬ Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal →
      ∃ (P : Ideal (𝓞 L)) (_ : P.IsPrime), P.LiesOver w.asIdeal ∧
        ∃ σ : L ≃ₐ[K] L, σ ≠ 1 ∧ ∀ x : 𝓞 L, σ • x - x ∈ P := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro hG hn
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hn
  push Not at hn
  obtain ⟨P, hP, hlo, eva_108⟩ := hn
  refine ⟨P, hP, hlo, ?_⟩
  have hcard : Nat.card (P.inertia (L ≃ₐ[K] L)) ≠ 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) w.asIdeal P,
      Ideal.ramificationIdxIn_eq_ramificationIdx w.asIdeal P (L ≃ₐ[K] L)]
    exact eva_108
  have hbot : P.inertia (L ≃ₐ[K] L) ≠ ⊥ := fun hb => hcard (by rw [hb]; exact Subgroup.card_bot)
  obtain ⟨⟨σ, hσ⟩, hσ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hbot
  exact ⟨σ, fun h1 => hσ1 (Subtype.ext h1), fun x => hσ x⟩

private theorem height_one_prime_restriction (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L] (h : K ≤ L) (w : HeightOneSpectrum (𝓞 K)) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P.LiesOver w.asIdeal → ∀ σ : L ≃ₐ[K] L,
      (∀ x : 𝓞 L, σ • x - x ∈ P) →
        ∃ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) ∧
          AbelianVariety_1.IsInertiaAt_1 w γ ∧ ∀ x : L, γ x = σ x := by
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro P _ h_loc_2631 σ hσ
  have : IsScalarTower K L (AlgebraicClosure ℚ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P
    (⊥ : Ideal (𝓞 (AlgebraicClosure ℚ)))
    (Ideal.comap_bot_le_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
  have : Q.LiesOver P := ⟨hQP.symm⟩
  obtain ⟨p, hp, hlo_148⟩ := exists_prime_mem_as_ideal K w
  have : Fact p.Prime := ⟨hp⟩
  have hpQ : (p : 𝓞 (AlgebraicClosure ℚ)) ∈ Q := by
    have h1 := (Ideal.mem_of_liesOver P w.asIdeal (p : 𝓞 K)).mp hlo_148
    have h2 := (Ideal.mem_of_liesOver Q P _).mp h1
    simpa using h2
  obtain ⟨e, he⟩ := exists_padic_embedding_realizing_prime p Q hpQ
  have hcoe : ∀ {F : Type} [Field F] [Algebra F (AlgebraicClosure ℚ)]
      (g : AlgebraicClosure ℚ ≃ₐ[F] AlgebraicClosure ℚ) (b : 𝓞 (AlgebraicClosure ℚ)),
      ((g • b : 𝓞 (AlgebraicClosure ℚ)) : AlgebraicClosure ℚ) = g b := fun _ _ ↦ rfl
  have h_loc_23936 : ∀ a : 𝓞 L, ((algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a : 𝓞 (AlgebraicClosure ℚ)) :
      AlgebraicClosure ℚ) = ((a : L) : AlgebraicClosure ℚ) := fun _ ↦ rfl
  have h_loc_14256 : ∀ (g : L ≃ₐ[K] L) (a : 𝓞 L), ((g • a : 𝓞 L) : L) = g a := fun _ _ ↦ rfl
  let γ₀ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ := σ.liftNormal (AlgebraicClosure ℚ)
  have h_loc_18427 : ∀ x : L, γ₀ x = σ x := fun x ↦ σ.liftNormal_commutes (AlgebraicClosure ℚ) x
  have h_loc_19612 : ∀ a : 𝓞 L, σ⁻¹ • a ∈ P ↔ a ∈ P := by
    intro a
    have h1 := hσ (σ⁻¹ • a)
    rw [smul_inv_smul] at h1
    constructor
    · intro ha
      simpa using P.add_mem h1 ha
    · intro ha
      simpa using P.sub_mem ha h1
  have hinv : ∀ a : 𝓞 L, γ₀⁻¹ • algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a =
      algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) (σ⁻¹ • a) := by
    intro a
    apply RingOfIntegers.ext
    rw [hcoe, h_loc_23936, h_loc_23936, h_loc_14256]
    change γ₀.symm _ = _
    rw [AlgEquiv.symm_apply_eq, h_loc_18427]
    simp [AlgEquiv.aut_inv]
  have h_loc_14332 : (γ₀ • Q).under (𝓞 L) = Q.under (𝓞 L) := by
    ext a
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, hinv, ← Ideal.mem_of_liesOver Q P,
      ← Ideal.mem_of_liesOver Q P, h_loc_19612]
  obtain ⟨δ, hδ⟩ := exists_galois_smul_prime L (γ₀ • Q) Q h_loc_14332
  have hres : ∀ (g : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure ℚ)
      (I : Ideal (𝓞 (AlgebraicClosure ℚ))),
      g.restrictScalars K • I = g • I := by
    intro g I
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  let γ₁ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ := δ.restrictScalars K * γ₀
  have h_loc_12106 : γ₁ • Q = Q := by
    rw [mul_smul, hres, ← hδ]
  have h_loc_11100 : ∀ x : L, γ₁ x = σ x := by
    intro x
    change δ (γ₀ x) = _
    rw [h_loc_18427]
    exact δ.commutes (σ x)
  have is_unit_of_matrix_base_change : Q = Q.map (MulSemiringAction.toRingEquiv _ (𝓞 (AlgebraicClosure ℚ)) γ₁ :
      𝓞 (AlgebraicClosure ℚ) →+* 𝓞 (AlgebraicClosure ℚ)) := by
    conv_lhs => rw [← h_loc_12106]
    rw [Ideal.pointwise_smul_def]
    rfl
  let ρ₀ := Ideal.quotientEquiv Q Q (MulSemiringAction.toRingEquiv _ _ γ₁) is_unit_of_matrix_base_change
  have h_le_1312 : ∀ b, ρ₀ (Ideal.Quotient.mk Q b) = Ideal.Quotient.mk Q (γ₁ • b) := fun _ ↦ rfl
  have hfix : ∀ a : 𝓞 L, Ideal.Quotient.mk Q (γ₁ • algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a) =
      Ideal.Quotient.mk Q (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a) := by
    intro a
    have e1 : γ₁ • algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) a =
        algebraMap (𝓞 L) (𝓞 (AlgebraicClosure ℚ)) (σ • a) := by
      apply RingOfIntegers.ext
      rw [hcoe, h_loc_23936, h_loc_23936, h_loc_14256, h_loc_11100]
    rw [e1, Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_of_liesOver Q P]
    exact hσ a
  let ρ : (𝓞 (AlgebraicClosure ℚ) ⧸ Q) ≃ₐ[𝓞 L ⧸ P] (𝓞 (AlgebraicClosure ℚ) ⧸ Q) :=
    AlgEquiv.ofRingEquiv (f := ρ₀) (by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change ρ₀ (Ideal.Quotient.mk Q (algebraMap _ _ a)) = Ideal.Quotient.mk Q (algebraMap _ _ a)
      rw [h_le_1312, hfix])
  obtain ⟨δ₂, -, hδ₂⟩ := exists_galois_stabilizer L P Q ρ
  let γ : AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ := (δ₂.restrictScalars K)⁻¹ * γ₁
  have hγ : ∀ x : L, γ x = σ x := by
    intro x
    change δ₂.symm (γ₁ x) = _
    rw [h_loc_11100, AlgEquiv.symm_apply_eq]
    exact (δ₂.commutes (σ x)).symm
  have standard_coordinate_data : ∀ c : 𝓞 (AlgebraicClosure ℚ), ‖e (γ c - c)‖ < 1 := by
    intro c
    have h1 : δ₂ • (γ • c) = γ₁ • c := by
      apply RingOfIntegers.ext
      rw [hcoe, hcoe, hcoe]
      change δ₂ (δ₂.symm (γ₁ c)) = _
      simp
    have h2 : ρ (Ideal.Quotient.mk Q (γ • c)) = ρ (Ideal.Quotient.mk Q c) := by
      rw [← hδ₂, h1]
      rfl
    have h3 := (he _).mp (Ideal.Quotient.eq.mp (ρ.injective h2))
    simpa [hcoe] using h3
  refine ⟨γ.restrictScalars ℚ, fun x ↦ γ.commutes x, ⟨p, inferInstance, e, ?_, ?_⟩, fun x ↦ hγ x⟩
  · intro z
    rw [Ideal.mem_of_liesOver P w.asIdeal, Ideal.mem_of_liesOver Q P, he]
    rfl
  · intro z hz
    exact inertia_congruence_of_norm_le_one e (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) standard_coordinate_data z hz

public theorem finite_place_bound_holds : finite_place_bound_3 := by
  intro K L _ _ h hs w hfix
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  by_contra hn
  obtain ⟨P, hP, hlo, σ, hσ, combine_arithmetic_bounds⟩ := height_one_prime_extension_1 K L h w (normalized_place_measure_extension K L h hs) hn
  obtain ⟨γ, hK, hI, hL⟩ := height_one_prime_restriction K L h w P hlo σ combine_arithmetic_bounds
  apply hσ
  ext x
  have h1 := hfix γ hK hI x x.2
  rw [hL x] at h1
  simpa using h1

end w_arith.AbelianHeights_1
