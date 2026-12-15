module

public import P.CoeffDerivativeInner_M82135
public import P.RationalShadowEstimate_M51430
public import P.WittVectorCharZero_M01440

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField

namespace SeparatingFormFamily

def derivation_of_square_zero_section {K : Type} [Field K] [CharZero K] (Ψ : K →+* TrivSqZeroExt K K)
    (h : ∀ z, (Ψ z).fst = z) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := fun z => (Ψ z).snd
      map_add' := fun z w => by simp
      map_smul' := fun q z => by
        have hq : Ψ (q : K) = TrivSqZeroExt.inl (q : K) :=
          RingHom.congr_fun (Subsingleton.elim (Ψ.comp (Rat.castHom K))
            ((TrivSqZeroExt.inlHom K K).comp (Rat.castHom K))) q
        simp [Rat.smul_def, map_mul, hq, TrivSqZeroExt.snd_mul] }
    (fun z w => by
      simp [map_mul, TrivSqZeroExt.snd_mul, h, mul_comm])

theorem section_eq_snd {K : Type} [Field K] [CharZero K] (Ψ : K →+* TrivSqZeroExt K K)
    (h : ∀ z, (Ψ z).fst = z) (z : K) : derivation_of_square_zero_section Ψ h z = (Ψ z).snd := rfl

theorem cubic_extension_coordinate_identity {K : Type} [Field K] [CharZero K] (f : BinaryPolynomial_1) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (hlo_136 : ∀ z : K, ∃ r : E[X], r.degree < 3 ∧ z = r.eval₂ φ s)
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0)
    (Ψ : K → K → K →+* TrivSqZeroExt K K) (hΨ : ∀ α β z, (Ψ α β z).fst = z)
    (h_mem_1374 : ∀ α β, (Ψ α β (φ (ι (C X)))).snd = α) (h_arg_1823 : ∀ α β, (Ψ α β (φ (ι X))).snd = β) :
    ∃ (P : GaloisEquivariantPlaneData K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
      FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.fif_100 f - b) = P.fif_100 f - a ∧ ∀ (F : Type) [Field F]
        [CharZero F] (p : Fin 3 → F),
          p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
          ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
            MvPolynomial.aeval p R = 0 := by
  classical
  set x := φ (ι (C X)) with hx
  set y := φ (ι X) with hy
  have exi_115 : ∀ g : BinaryPolynomial_1, aevalAeval x y g = φ (ι g) := fun g =>
    RingHom.congr_fun (binary_polynomial_hom_ext (g := (aevalAeval x y : BinaryPolynomial_1 →ₐ[ℚ] K).toRingHom)
      (h := φ.comp (algebraMap BinaryPolynomial_1 E)) (by simp [hx, ι]) (by simp [hy, ι])) g
  set L := ℚ⟮x, y⟯ with hL
  have hxL : x ∈ L := subset_adjoin ℚ _ (by simp)
  have hyL : y ∈ L := subset_adjoin ℚ _ (by simp)
  have h_loc_8786 : ∀ g : BinaryPolynomial_1, φ (ι g) ∈ L := by
    intro g
    have : L.val.toRingHom.comp (aevalAeval (⟨x, hxL⟩ : L) ⟨y, hyL⟩ : BinaryPolynomial_1 →ₐ[ℚ] L).toRingHom =
        φ.comp (algebraMap BinaryPolynomial_1 E) := binary_polynomial_hom_ext (by simp [hx, ι]) (by simp [hy, ι])
    rw [show φ (ι g) = (φ.comp (algebraMap BinaryPolynomial_1 E)) g from rfl, ← this]
    exact SetLike.coe_mem _
  have h_mem_2201 : ∀ e : E, φ e ∈ L := by
    intro e
    obtain ⟨m, n, -, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomial_1) e
    rw [map_div₀]
    exact div_mem (h_loc_8786 m) (h_loc_8786 n)
  have hsum : ∀ z : K, ∃ c : ℕ → E, z = ∑ i ∈ Finset.range 3, φ (c i) * s ^ i := by
    intro z
    obtain ⟨r, hr, rfl⟩ := hlo_136 z
    exact ⟨r.coeff, eval_of_degree_lt_three φ s r hr⟩
  have hfin : FiniteDimensional L K := by
    refine Module.Finite.of_fg_top ⟨(Finset.range 3).image (s ^ ·), ?_⟩
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨c, rfl⟩ := hsum z
    refine Submodule.sum_mem _ fun i hi => ?_
    have : φ (c i) * s ^ i = (⟨φ (c i), h_mem_2201 (c i)⟩ : L) • s ^ i := rfl
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨i, by simpa using hi, rfl⟩
  have hindep : AlgebraicIndependent ℚ ![x, y] := by
    have h0 : AlgebraicIndependent ℚ ((Bivariate.equivMvPolynomial (R := ℚ)).symm ∘ MvPolynomial.X :
        Fin 2 → BinaryPolynomial_1) := (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
          (Bivariate.equivMvPolynomial (R := ℚ)).symm.injective
    have hinj : Function.Injective ((φ.comp (algebraMap BinaryPolynomial_1 E)).toRatAlgHom : BinaryPolynomial_1 →ₐ[ℚ] K) :=
      fun u v huv => IsFractionRing.injective BinaryPolynomial_1 E (φ.injective huv)
    convert h0.map' hinj using 1
    funext i
    fin_cases i <;> simp [Bivariate.equivMvPolynomial, hx, hy, ι]
  refine ⟨⟨x, y, derivation_of_square_zero_section (Ψ 1 0) (hΨ 1 0), derivation_of_square_zero_section (Ψ 0 1) (hΨ 0 1), hindep,
    fun z => (Algebra.IsAlgebraic.of_finite L K).isAlgebraic z, ?_⟩, s, ?_, hfin, ?_, ?_⟩
  · simp [section_eq_snd, h_mem_1374, h_arg_1823]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨c, rfl⟩ := hsum z
    have h_le_5738 : L ≤ ℚ⟮x, y, s⟯ := adjoin.mono ℚ _ _ (by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢; tauto)
    have hs' : s ∈ ℚ⟮x, y, s⟯ := subset_adjoin ℚ _ (by simp)
    exact sum_mem fun i _ => mul_mem (h_le_5738 (h_mem_2201 (c i))) (pow_mem hs' i)
  · have hc : ∀ q : ℚ, φ (algebraMap BinaryPolynomial_1 E (C (C q))) = (q : K) := fun q =>
      eq_ratCast ((φ.comp (algebraMap BinaryPolynomial_1 E)).comp (C.comp C)) q
    simp only [GaloisEquivariantPlaneData.fif_100, exi_115]
    simpa only [ι, map_sub, hc] using hs
  · intro F _ _ p hp R hR
    exact rational_shadow_estimate f a b hab φ s hs hind F p hp R hR

end SeparatingFormFamily

theorem exists_ring_model_of_galois_rat_func : SeparatingFormFamily := by
  intro f a b hm hd hab hs
  have analytic_polynomial_condition_of_special_linear : ι (f - C (C b)) ≠ 0 := by
    intro h
    have h' : f - C (C b) = 0 := IsFractionRing.injective BinaryPolynomial_1 E (by simpa [ι] using h)
    rw [sub_eq_zero] at h'
    rw [h', natDegree_C] at hd
    omega
  set u : E := ι (f - C (C a)) / ι (f - C (C b)) with hu
  set g : E[X] := X ^ 3 - C u with hg
  have h_monic_17 : g.Monic := monic_X_pow_sub_C u (by norm_num)
  have exists_weighted_homogeneous_monic_relation : g.degree = 3 := degree_X_pow_sub_C (by norm_num) u
  have : Fact (Irreducible g) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_three
    (SeparatingFormFamily.cube_ne_shift_ratio f a b hm hd hab hs)⟩
  have exi_115 : ∀ r : E[X], r.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = AdjoinRoot.mk g r := by
    intro r
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
  have scaled_root_bound : AdjoinRoot.root g ^ 3 - AdjoinRoot.of g u = 0 := by
    calc AdjoinRoot.root g ^ 3 - AdjoinRoot.of g u
        = g.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) := by simp [hg]
      _ = 0 := AdjoinRoot.eval₂_root g
  have hs' : AdjoinRoot.root g ^ 3 * AdjoinRoot.of g (ι (f - C (C b))) =
      AdjoinRoot.of g (ι (f - C (C a))) := by
    have hb' : AdjoinRoot.of g (ι (f - C (C b))) ≠ 0 := (_root_.map_ne_zero _).2 analytic_polynomial_condition_of_special_linear
    rw [sub_eq_zero.1 scaled_root_bound, hu, map_div₀, div_mul_cancel₀ _ hb']
  obtain ⟨Ψ, hΨ, h_mem_1374, h_arg_1823⟩ := SeparatingFormFamily.exists_auxiliary_bivariate_polynomial f a b hm hd g hg
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, ?_⟩
  refine SeparatingFormFamily.cubic_extension_coordinate_identity f a b hab (AdjoinRoot.of g) (AdjoinRoot.root g) hs' (fun z => ?_)
    (fun r hr h => ?_) Ψ hΨ h_mem_1374 h_arg_1823
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      refine ⟨p %ₘ g, exists_weighted_homogeneous_monic_relation ▸ degree_modByMonic_lt p h_monic_17, ?_⟩
      rw [exi_115, AdjoinRoot.mk_eq_mk, modByMonic_eq_sub_mul_div p g, sub_sub_cancel]
      exact dvd_mul_right _ _
  · rw [exi_115, AdjoinRoot.mk_eq_zero] at h
    exact eq_zero_of_dvd_of_degree_lt h (exists_weighted_homogeneous_monic_relation ▸ hr)

end w_arith.Deduction_1.RationalValues_1
